import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2081626 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (lf 53328528744465) (lf 1441187618913386528) (lf 136905372803273)) (node (node (lf 13624500363) (lf 136349911810076) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 5436448843) (lf 139104664576213)) (node (node (lf 12013723795) (lf 12214452278) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 14832804051) (lf 3457297)) (node (node (lf 32437539397651) (lf 136354072559706) (lf 32437539397651) (lf 32437539397651)) (lf 12282380438) (lf 1810525) (lf 3547567))) (node (node (node (lf 1543626759) (lf 100065222246416) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 827477) (lf 13429734148748914294828)) (node (node (lf 17043571204107) (lf 16241279006) (lf 17043571204107) (lf 17043571204107)) (lf 12550791339) (lf 15906480269) (lf 8121032793)) (node (node (lf 17044108140551) (lf 12483076154) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 14564384967) (lf 3522845)) (node (node (lf 981870491076804746) (lf 133057014022256) (lf 981870491076804746) (lf 981870491076804746)) (lf 33539064422427) (lf 139103053766813) (lf 3457359))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 1646665) (lf 13577312604388730732592)) (node (node (lf 95667176464518) (lf 14630469667) (lf 95667176464518) (lf 95667176464518)) (lf 12684992683) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 118209782145159) (lf 138551351017536) (lf 118209782145159) (lf 118209782145159)) (lf 32439284441139) (lf 66526963769429) (lf 3162411)) (node (lf 103914654638229) (lf 35738222026797) (lf 1594329250314862626) (lf 3318163))) (node (node (node (lf 5033271307) (lf 10469228572) (lf 5033271307) (lf 5033271307)) (lf 11745419399) (lf 15638077641) (lf 134706483716307)) (node (node (lf 7674638256168252850312) (lf 102266258800686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 133605092925651) (lf 3350935)) (node (node (lf 88520954929289) (lf 16241279054) (lf 88520954929289) (lf 88520954929289)) (lf 4094107701) (lf 51133398278219) (lf 3211577)) (node (lf 1318945) (lf 103916399599773) (lf 15571108006) (lf 3342701)))) (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893785) (lf 12953551008) (lf 15906660555)) (node (node (lf 86321394720907) (lf 11677319198) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 5436448781) (lf 1135041812513980628)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 62125695672337) (lf 16443449557) (lf 3178773)) (node (node (lf 50029859659795) (lf 16107044960) (lf 50029859659795) (lf 50029859659795)) (lf 31339772813337) (lf 53332555816989) (lf 3260741))) (node (node (node (lf 4764917767) (lf 9664315408) (lf 4764917767) (lf 4764917767)) (lf 368675) (lf 1876169) (lf 16175177901)) (node (node (lf 43432789811215) (lf 11678277678) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 1504246261309030414) (lf 13872496542763149099064)) (node (node (lf 30238650327059) (lf 136351925076026) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766673) (lf 14430134423) (lf 3473695)) (node (node (lf 33537051025421) (lf 138554706460786) (lf 33537051025421) (lf 33537051025421)) (lf 1414163272302936090) (lf 995415378645057692) (lf 3162451))) (node (node (node (lf 22541666164743) (lf 102264782405656) (lf 22541666164743) (lf 22541666164743)) (lf 30239724216359) (lf 4899528713) (lf 132507057856689)) (node (node (lf 44533509398541) (lf 1876003) (lf 44533509398541) (lf 44533509398541)) (lf 11879686285) (lf 132505178579089) (lf 139104127525053)) (node (node (lf 31337759301641) (lf 786499) (lf 31337759301641) (lf 31337759301641)) (lf 63225878437907) (lf 66526963769369) (lf 3359023)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 860261) (lf 3473761))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 3288670247) (lf 15638012041) (lf 134156727894226)) (node (node (lf 1812111379) (lf 117659421818926) (lf 1812111379) (lf 1812111379)) (lf 96218744414351) (lf 133605361344659) (lf 3547567)) (node (node (lf 119307817394313) (lf 14362083414) (lf 119307817394313) (lf 119307817394313)) (lf 7852236853) (lf 1558296054712647706) (lf 3473723)) (node (lf 53328528793629) (lf 139101174472877) (lf 1908841) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 105563922071704) (lf 581699) (lf 15839543498)) (node (node (lf 112710479093899) (lf 548894) (lf 112710479093899) (lf 112710479093899)) (lf 10994520700901422022666) (lf 14027432139) (lf 991287)) (node (node (lf 10182981059645284720658) (lf 136351656640566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446929) (lf 9003002018649834406036) (lf 3211543)) (node (node (lf 85232590957988797898440714) (lf 16107044965) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 31339772715033) (lf 68725987057741) (lf 3211591))) (node (node (node (lf 10134560903) (lf 9664503824) (lf 10134560903) (lf 10134560903)) (lf 827433) (lf 125358554317000) (lf 139104396091597)) (node (node (lf 25840603750407) (lf 12483584058) (lf 25840603750407) (lf 25840603750407)) (lf 7315234859) (lf 44535523155985) (lf 16712106200)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 1777753) (lf 3195173)) (node (lf 85835946946058649289785356) (lf 103916399583387) (lf 1794263) (lf 3277145))) (node (node (node (lf 84122371432583) (lf 119856968712216) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 5973286921) (lf 132506990543024)) (node (node (lf 82209907429036952849072136) (lf 16107462768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 131955422757008) (lf 139104060407996)) (node (node (lf 48932092846089) (lf 16643981379) (lf 48932092846089) (lf 48932092846089)) (lf 133602945163411) (lf 136903762043081) (lf 3522863)) (node (lf 18144022454287) (lf 68723839311925) (lf 1908965) (lf 3162467))) (node (node (node (lf 10403029131) (lf 10469621788) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 12175202411205714526218) (lf 2007157)) (node (node (lf 3422773267) (lf 15369355310) (lf 3422773267) (lf 3422773267)) (lf 96768768655502) (lf 1744981) (lf 3211529)) (node (node (lf 972861642219094152) (lf 133055269191766) (lf 972861642219094152) (lf 972861642219094152)) (lf 3825655847) (lf 14832853195) (lf 3326269)) (node (lf 35736342749201) (lf 1135012671898730668) (lf 13282160193960214593576) (lf 3391859)))) (node (node (node (node (lf 1105927) (lf 9663922192) (lf 1105927) (lf 1105927)) (lf 319523) (lf 630857) (lf 15168258218)) (node (node (lf 112711552966797) (lf 786462) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431499) (lf 14832771277) (lf 1684412238985347126)) (node (node (lf 116558434312338) (lf 12482887738) (lf 116558434312338) (lf 116558434312338)) (lf 97318524526737) (lf 5973401623) (lf 3244315)) (node (node (lf 120407060603019) (lf 16643981413) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023593) (lf 139103053766869) (lf 3244363))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 14430052551) (lf 9298240007367613317292)) (node (node (lf 96216999387271) (lf 639011) (lf 96216999387271) (lf 96216999387271)) (lf 4094009357) (lf 53331750412305) (lf 68726792364093)) (node (node (lf 100615582834823) (lf 15369502784) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320616) (lf 66526963769431) (lf 3326245)) (node (lf 88521223397525) (lf 103366643761306) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 900812294652502150) (lf 131951596797976) (lf 900812294652502150) (lf 900812294652502150)) (lf 12282306727) (lf 14564270279) (lf 7852679251)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 25841409253391) (lf 63228026200147) (lf 3227907)) (node (node (lf 84628054252200188107194376) (lf 786510) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1089973376418857106) (lf 136903761928345) (lf 3162419)) (node (lf 1288047087694594070) (lf 95509714816837451367415836) (lf 15638225063) (lf 3342697))) (node (node (node (lf 11476787339) (lf 10469810204) (lf 11476787339) (lf 11476787339)) (lf 7046766601) (lf 13758980235) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 138550143057966) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 7852466261) (lf 3195149)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 3691307031) (lf 14698569931) (lf 3440961)) (node (lf 53328528777241) (lf 35738222010417) (lf 16175145129) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (lf 53330676293657) (lf 1441187618644951072) (lf 136905372803241)) (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637815465) (lf 6241755211) (lf 139104933028053)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 16443416787) (lf 3490065)) (node (node (lf 32437539397643) (lf 138553095848026) (lf 32437539397643) (lf 32437539397643)) (lf 12282282134) (lf 53332555817045) (lf 3178821))) (node (node (node (lf 2617368583) (lf 102264245534736) (lf 2617368583) (lf 2617368583)) (lf 1400995) (lf 11953940565911115726914) (lf 13429788191944442740780)) (node (node (lf 43431850270731) (lf 16643981342) (lf 43431850270731) (lf 43431850270731)) (lf 11745452171) (lf 8707854109071898132620) (lf 8121032761)) (node (node (lf 30238650343447) (lf 15369453626) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 14564384919) (lf 3359007)) (node (node (lf 981886983751221386) (lf 136355548954736) (lf 981886983751221386) (lf 981886983751221386)) (lf 11584825526706189451290) (lf 139103053717661) (lf 3490127))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (lf 1876141) (lf 5436416071) (lf 1657386792527724592)) (node (node (lf 95667109314694) (lf 14631067738) (lf 95667109314694) (lf 95667109314694)) (lf 11611234445) (lf 53331750363153) (lf 139104664527069)) (node (node (lf 963853893275631750) (lf 639043) (lf 963853893275631750) (lf 963853893275631750)) (lf 63225878454323) (lf 53332287332377) (lf 3244331)) (node (lf 121508719763613) (lf 35738222026781) (lf 1990883) (lf 3375457))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 12282290311) (lf 14027399305) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 105564793733166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 133605361361107) (lf 3449251)) (node (node (lf 119307817394327) (lf 16643981390) (lf 119307817394327) (lf 119307817394327)) (lf 3825639445) (lf 51133398212635) (lf 3277113)) (node (lf 18144022470681) (lf 139100906021037) (lf 127558517047462) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 106113677893777) (lf 106115489988768) (lf 15906660523)) (node (node (lf 95117487743115) (lf 12214255646) (lf 95117487743115) (lf 95117487743115)) (lf 32438747504683) (lf 7315628109) (lf 1135043461982748884)) (node (node (lf 1220629) (lf 15369420854) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 14564368533) (lf 3277077)) (node (node (lf 32437673615371) (lf 16241279072) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558569) (lf 68725718605853) (lf 3293509))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (lf 434211) (lf 1745101) (lf 16980484301)) (node (node (lf 43433863553039) (lf 12214255651) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 1504245711217672206) (lf 136905641238745)) (node (node (lf 47830836371475) (lf 138550948364346) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607917) (lf 118211661586583) (lf 3490079)) (node (node (lf 51129237069837) (lf 138555109113976) (lf 51129237069837) (lf 51129237069837)) (lf 1414162721943142426) (lf 1135028616763703452) (lf 3277139))) (node (node (node (lf 40133852209159) (lf 105563317338136) (lf 40133852209159) (lf 40133852209159)) (lf 30239724199943) (lf 5973352521) (lf 132507057660081)) (node (node (lf 82208726765350394861289480) (lf 1335397) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906250925) (lf 132505178546321) (lf 139104597410012)) (node (node (lf 48929945346057) (lf 1876035) (lf 48929945346057) (lf 48929945346057)) (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 3408175)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 893029) (lf 3490145))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 3825541159) (lf 1663051) (lf 134156727894194)) (node (node (lf 5570207763) (lf 119858445107246) (lf 5570207763) (lf 5570207763)) (lf 96768768688294) (lf 981902380739747986) (lf 3383707)) (node (node (lf 720660063086346376) (lf 14362124374) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499191) (lf 1558296054712582170) (lf 3506491)) (node (lf 18144022437905) (lf 139101174472861) (lf 66528037642313) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 105563922071696) (lf 614467) (lf 15839543466)) (node (node (lf 95118293082253) (lf 639006) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 14832738507) (lf 942167)) (node (node (lf 10182981059645553156114) (lf 138550679928886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494582086001678942224) (lf 1761367) (lf 3277079)) (node (node (lf 102814874558611) (lf 16108003440) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 53332555702301) (lf 3342663))) (node (node (node (lf 11208302727) (lf 15369109520) (lf 11208302727) (lf 11208302727)) (lf 434221) (lf 1630279) (lf 139104396091565)) (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 53331750412361) (lf 136905574121688)) (node (node (lf 84023517546404981246148614) (lf 119859653066816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030800529) (lf 53332287348821) (lf 3227941)) (node (lf 85837127537679366701088780) (lf 846779546229620890) (lf 1786070) (lf 3293529))) (node (node (node (lf 92919001391241) (lf 10201333784) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 7047028745) (lf 132506722107568)) (node (node (lf 88520417992841) (lf 16241279011) (lf 88520417992841) (lf 88520417992841)) (lf 8707709976289488486540) (lf 131955422724240) (lf 3162371)) (node (node (lf 84626873552489231146975240) (lf 16912449603) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133603213598867) (lf 119311441666201) (lf 3178801)) (node (lf 17044242358287) (lf 35738221912093) (lf 1941733) (lf 3178857))) (node (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (lf 3288670217) (lf 12175256454401242972170) (lf 68727597867123)) (node (node (lf 5570453523) (lf 131953073193006) (lf 5570453523) (lf 5570453523)) (lf 96218677297294) (lf 5973385299) (lf 3227913)) (node (node (lf 972865490711134344) (lf 136353804124246) (lf 972865490711134344) (lf 972865490711134344)) (lf 3825655831) (lf 14832853147) (lf 3350935)) (node (lf 53328528793617) (lf 1135011022429847708) (lf 13282196222757233557544) (lf 3277173)))) (node (node (node (node (lf 1006706695) (lf 9663963152) (lf 1006706695) (lf 1006706695)) (lf 352291) (lf 827465) (lf 1941613)) (node (node (lf 918828891648401546) (lf 827422) (lf 918828891648401546) (lf 918828891648401546)) (lf 12550774955) (lf 15906513101) (lf 2039929)) (node (node (lf 116558702747794) (lf 117660227125306) (lf 116558702747794) (lf 116558702747794)) (lf 132503030849709) (lf 5839052823) (lf 3375389)) (node (node (lf 120409073885339) (lf 16644874360) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 121510733455517) (lf 3293515))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 1384611) (lf 13490512007) (lf 1974385)) (node (node (lf 783705509597364358) (lf 1335374) (lf 783705509597364358) (lf 783705509597364358)) (lf 7315365933) (lf 62127843434513) (lf 1711436585663037532)) (node (node (lf 118207768879239) (lf 131954281152576) (lf 118207768879239) (lf 118207768879239)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3162407)) (node (lf 103914654638235) (lf 102816283967642) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 11342766215) (lf 15638012103) (lf 7852679219)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11142049619144025096206) (lf 63228026216531) (lf 3260675)) (node (node (lf 88520954929301) (lf 827470) (lf 88520954929301) (lf 88520954929301)) (lf 3825639475) (lf 977398781112287384) (lf 3359031)) (node (lf 1288047087694594062) (lf 106115557187757) (lf 15637995687) (lf 3178861))) (node (node (node (lf 13624270987) (lf 15369207836) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 14698504331) (lf 112434676557187076642734132)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 5973385237) (lf 3244301)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 11437233557518980268054) (lf 14698569883) (lf 3473729)) (node (lf 35736342732817) (lf 11806208974138999439392) (lf 16712016073) (lf 3277175))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (lf 53330676293649) (lf 106115557105825) (lf 136904835670185)) (node (node (lf 9887797121270329483274) (lf 286750) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637749897) (lf 7315497035) (lf 1135043461982863588)) (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 14295916693) (lf 3522833)) (node (node (lf 50031738724379) (lf 827488) (lf 50031738724379) (lf 50031738724379)) (lf 100617260679318) (lf 53332555817037) (lf 3195205))) (node (node (node (lf 4764852231) (lf 105562780467216) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 1679561) (lf 16980517101)) (node (node (lf 43431850270727) (lf 16912449566) (lf 43431850270727) (lf 43431850270727)) (lf 12550758539) (lf 1504246261309063238) (lf 8120901689)) (node (node (lf 47830836387863) (lf 131953878499386) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 119311441649815) (lf 3408159)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 139103053652125) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 95667712540696) (lf 13745036271623) (lf 13745036271623)) (lf 125355869667490) (lf 5973286983) (lf 1657386792259289136)) (node (node (lf 1187857) (lf 786467) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 62128917192721) (lf 139104664527037)) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (lf 32439284424723) (lf 66526963769417) (lf 3309867)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 1876069) (lf 3408225))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 6715398561535624495238) (lf 15638143177) (lf 134706483585203)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 133605361377491) (lf 3482023)) (node (node (lf 119307817394325) (lf 16912449614) (lf 119307817394325) (lf 119307817394325)) (lf 7852204085) (lf 50033349713947) (lf 3359035)) (node (lf 18144022470673) (lf 139100906021021) (lf 15570878630) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 12953452704) (lf 15906463915)) (node (node (lf 112709673787531) (lf 12482723870) (lf 112709673787531) (lf 112709673787531)) (lf 32438747488267) (lf 6241755149) (lf 991347)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 16443482325) (lf 3326229)) (node (node (lf 50029859659787) (lf 16643981408) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558553) (lf 68725987057749) (lf 3342661))) (node (node (node (lf 79187223900077411688054791) (lf 119856431841296) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 368681) (lf 1876173) (lf 16980484269)) (node (node (lf 25840603750411) (lf 12215148598) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 1712209) (lf 136905574121688)) (node (node (lf 30238650327047) (lf 12885450816) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 14430036119) (lf 3522847)) (node (lf 51131384569883) (lf 103916399648939) (lf 1135028616763637916) (lf 3178841))) (node (node (node (lf 9740205152083120300038) (lf 10201186328) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10846928735012546469922) (lf 7047094345) (lf 132506990739664)) (node (node (lf 82209907356971112272592904) (lf 1876131) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12684992653) (lf 131955422757064) (lf 139104597409980)) (node (node (lf 48932092846103) (lf 16107044931) (lf 48932092846103) (lf 48932092846103)) (lf 102816619585683) (lf 136903762043093) (lf 3457327)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 958565) (lf 3514795))) (node (node (node (lf 5033517067) (lf 105563585773596) (lf 5033517067) (lf 5033517067)) (lf 2751782921) (lf 50033081294923) (lf 134156727763122)) (node (node (lf 1812127763) (lf 11677728814) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 1089988771796639890) (lf 3457287)) (node (node (lf 7969714099905612644488) (lf 15369683030) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655859) (lf 1558295504352788506) (lf 3522875)) (node (lf 35736342749209) (lf 139100905906333) (lf 66528037642281) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 83572547584016) (lf 1335443) (lf 1335443)) (lf 105563922038928) (lf 680003) (lf 15839346858)) (node (node (lf 112710479126669) (lf 14362001438) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664843) (lf 15906480331) (lf 942135)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645356941328) (lf 5973401671) (lf 3424537)) (node (node (lf 120407060603027) (lf 16241279077) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 68725987057693) (lf 3424585))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 827437) (lf 43435608825863) (lf 132507057627309)) (node (node (lf 43433863667727) (lf 12886237248) (lf 43433863667727) (lf 43433863667727)) (lf 3288702989) (lf 44535523123217) (lf 16712007896)) (node (node (lf 100615582834835) (lf 12885688384) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 48934106603545) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 53332555800657) (lf 3359067))) (node (node (node (lf 110511187435657) (lf 10201374744) (lf 110511187435657) (lf 110511187435657)) (lf 11745435815) (lf 99135754527527676485877768) (lf 1085497268139327664)) (node (node (lf 114908697059465) (lf 16241680498) (lf 114908697059465) (lf 114908697059465)) (lf 1433647) (lf 1728595) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 14362001486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 837769598262853778) (lf 136903762043033) (lf 3244337)) (node (lf 10551681742394114621454) (lf 68723839311917) (lf 2007269) (lf 3211625))) (node (node (node (lf 13624254603) (lf 119857237147676) (lf 13624254603) (lf 13624254603)) (lf 3825541129) (lf 14698520779) (lf 68727597867093)) (node (node (lf 82814444134824463330082835) (lf 133052584837166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 5704933397) (lf 3260681)) (node (node (lf 972865490711117960) (lf 138552827412566) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405351) (lf 121510733439179) (lf 3375425)) (node (lf 53330676293663) (lf 1135012671898615964) (lf 16712081641) (lf 3309941)))) (node (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 417827) (lf 696397) (lf 68727060930637)) (node (node (lf 918828892453707914) (lf 1875998) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234443) (lf 14027432077) (lf 8121131097)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 14564384979) (lf 3391773)) (node (node (lf 120409073868947) (lf 16912449637) (lf 120409073868947) (lf 120409073868947)) (lf 94300641405253634983526424) (lf 139103053766861) (lf 3359055))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 14430036103) (lf 1657386792527921232)) (node (node (lf 79174434898054) (lf 14362001443) (lf 79174434898054) (lf 79174434898054)) (lf 7315234829) (lf 62128917192781) (lf 1711436585663037500)) (node (node (lf 118209782161559) (lf 133053792796736) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827363070096) (lf 48934106505241) (lf 3211559)) (node (lf 121506840682651) (lf 1548349) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 1006739467) (lf 136349643374616) (lf 1006739467) (lf 1006739467)) (lf 100617059360903) (lf 13490512009) (lf 7718199347)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 63228026183699) (lf 3293443)) (node (node (lf 84122774184073) (lf 1876046) (lf 84122774184073) (lf 84122774184073)) (lf 3557187605) (lf 1117012018828214424) (lf 3424567)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 15235342503) (lf 3244397))) (node (node (node (lf 11476885643) (lf 131951865233436) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 119860459298954) (lf 139104933028083)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 7852433429) (lf 3293453)) (node (node (lf 32437673631771) (lf 131956025983066) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 14698504347) (lf 3506497)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 16712016041) (lf 3309943))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (lf 88521223381137) (lf 12953551024) (lf 9150666052578913616040)) (node (node (lf 9887797121271134789642) (lf 1335326) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1044931881915957384) (lf 7315529805) (lf 1117027414004498644)) (node (node (lf 14161240211) (lf 12214599734) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 14832836821) (lf 3424531)) (node (node (lf 32437673615379) (lf 1876064) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 68725987057755) (lf 3227973))) (node (node (node (lf 2617434119) (lf 9664225296) (lf 2617434119) (lf 2617434119)) (lf 1859747) (lf 1745097) (lf 16175177933)) (node (node (lf 25840603766799) (lf 11677319203) (lf 25840603766799) (lf 25840603766799)) (lf 6862972516324592599178) (lf 1504246261309063182) (lf 66527500640313)) (node (node (lf 47832447000599) (lf 133053390143546) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849681) (lf 14430134471) (lf 3440927)) (node (node (lf 33537051025429) (lf 136355683172466) (lf 33537051025429) (lf 33537051025429)) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3211601))) (node (node (node (lf 22541129293831) (lf 100065759117336) (lf 22541129293831) (lf 22541129293831)) (lf 1368103) (lf 7047028807) (lf 132507057856721)) (node (node (lf 26940249612303) (lf 1335392) (lf 26940249612303) (lf 26940249612303)) (lf 12685025453) (lf 101553901283135817486237712) (lf 139104664395965)) (node (node (lf 1253401) (lf 14630469699) (lf 1253401) (lf 1253401)) (lf 63225878470707) (lf 53332287234073) (lf 3326251)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 827491) (lf 3440993))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 1384489) (lf 14564270217) (lf 133605898215603)) (node (node (lf 1543675923) (lf 11677581358) (lf 1543675923) (lf 1543675923)) (lf 97318524477583) (lf 133605092909203) (lf 3514795)) (node (node (lf 119307280490633) (lf 119861129461846) (lf 119307280490633) (lf 119307280490633)) (lf 4094074901) (lf 1558296054712647754) (lf 3391803)) (node (lf 35736342749213) (lf 106115557073053) (lf 15168225446) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 88521156264080) (lf 106115489988768) (lf 15235375275)) (node (node (lf 95118293049483) (lf 12885426206) (lf 95118293049483) (lf 95118293049483)) (lf 10994466657705893576714) (lf 7315496973) (lf 991319)) (node (node (lf 46731190542357) (lf 133053121708086) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 16443416725) (lf 3162391)) (node (node (lf 50031738740763) (lf 16912449632) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023607) (lf 53332555767837) (lf 3162439))) (node (node (node (lf 9597689991) (lf 9664462864) (lf 9597689991) (lf 9597689991)) (lf 434217) (lf 1876181) (lf 15906480301)) (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 3020251149) (lf 53331750412365) (lf 16712106216)) (node (node (lf 47830836371463) (lf 12885540928) (lf 47830836371463) (lf 47830836371463)) (lf 106114751733905) (lf 972895731106496662) (lf 3178789)) (node (lf 51131384569869) (lf 103916399648923) (lf 1135028616360984732) (lf 3211609))) (node (node (node (lf 9740205152083657170950) (lf 117657945423896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 10846928731713944436742) (lf 7047159881) (lf 132506990739632)) (node (node (lf 82209907429036952849072140) (lf 16107044899) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 114912656949392) (lf 139104597278908)) (node (node (lf 48932092846101) (lf 16241279043) (lf 48932092846101) (lf 48932092846101)) (lf 133603213631667) (lf 119311441764505) (lf 3506479)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 1876195) (lf 3539297))) (node (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (lf 7046766631) (lf 50033081278475) (lf 133605831098546)) (node (node (lf 3422740499) (lf 11677769774) (lf 3422740499) (lf 3422740499)) (lf 96768768688270) (lf 1089990970819895442) (lf 3178761)) (node (node (lf 972865490711134356) (lf 131955757547606) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772698647) (lf 14832853203) (lf 3277117)) (node (lf 53328528793625) (lf 864795044787617948) (lf 62129453998121) (lf 3539313)))) (node (node (node (node (lf 89070240874630) (lf 85771570872336) (lf 89070240874630) (lf 89070240874630)) (lf 1335331) (lf 811075) (lf 129757540335786)) (node (node (lf 112711552868493) (lf 14630469662) (lf 112711552868493) (lf 112711552868493)) (lf 11745468587) (lf 13758980237) (lf 712759)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 48934106488855) (lf 3522841)) (node (node (lf 102814874558603) (lf 16242221170) (lf 102814874558603) (lf 102814874558603)) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3162443))) (node (node (node (lf 10134610055) (lf 133050571571216) (lf 10134610055) (lf 10134610055)) (lf 827445) (lf 12027664485213765386246) (lf 139104127393965)) (node (node (lf 96216999387275) (lf 1335363) (lf 96216999387275) (lf 96216999387275)) (lf 7315267629) (lf 62128917192783) (lf 2072701)) (node (node (lf 118207768879251) (lf 12885729344) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 53332287348809) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 53332555735073) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 15369175064) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 14027399367) (lf 1990771)) (node (node (lf 114909770817673) (lf 16643981347) (lf 114909770817673) (lf 114909770817673)) (lf 26941189349391) (lf 50033618231379) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 14630469710) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1089971177395601554) (lf 136903762026649) (lf 3326257)) (node (lf 10551681742394114621454) (lf 68723839311901) (lf 15638225095) (lf 3309929))) (node (node (node (lf 10403045515) (lf 10469769244) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 120410282221707) (lf 68727597867061)) (node (node (lf 10134659219) (lf 136351119769646) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 6241853525) (lf 3326217)) (node (node (lf 1269787) (lf 14630518874) (lf 1269787) (lf 1269787)) (lf 3691405335) (lf 121510733373595) (lf 3408193)) (node (lf 35736342732825) (lf 1581121) (lf 16175145161) (lf 3342709)))) (node (node (node (node (lf 4764803079) (lf 95667175669776) (lf 4764803079) (lf 4764803079)) (lf 811043) (lf 827469) (lf 68727060930605)) (node (node (lf 1171471) (lf 16107044894) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 15906611405) (lf 8121131065)) (node (node (lf 17044108140563) (lf 12483035194) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 119311441748167) (lf 3490077)) (node (node (lf 120409073868939) (lf 16913309820) (lf 120409073868939) (lf 120409073868939)) (lf 1531963) (lf 121510733389981) (lf 3408207))) (node (node (node (lf 13355901063) (lf 10200793112) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 117661167575174) (lf 1657386792527921200)) (node (node (lf 95667176464522) (lf 14362632278) (lf 95667176464522) (lf 95667176464522)) (lf 11879686315) (lf 53331750395921) (lf 1711436585662906428)) (node (node (lf 118209782145171) (lf 136352327729216) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 66526426882073) (lf 3326247)) (node (lf 86322065875085) (lf 35738222026805) (lf 1585320401054597152) (lf 3244381))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (lf 12282355879) (lf 14564335817) (lf 13651113095330339110962)) (node (node (lf 7674638256168252850316) (lf 100067235512366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 119307280507029) (lf 16107044942) (lf 119307280507029) (lf 119307280507029)) (lf 7852171315) (lf 1794139) (lf 3178809)) (node (lf 1288046537603203086) (lf 139101174472891) (lf 15571108038) (lf 3309933))) (node (node (node (lf 13624369291) (lf 133051376877596) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 1679437) (lf 136905641320661)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 14564368595) (lf 3326221)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 12282380454) (lf 990912328639266970) (lf 3522881)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 15638012073) (lf 3342711))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b6417830311d9 0x238a4d7c5cb0c45 0x20924d8c3030622 0x26c64d8881f0602) (w 0x10c24d9c4b70949 0x204c39149b588be 0x1dd24dcc775136f 0x152442c49bb9026)) (q (w 0x7624dec9a31312 0x1ba43bf49bf831e 0x1df24e0c4030eff 0x270e39584030dce) (w 0x20024e2c177076d 0x170c2ef48019006 0x154e2a98430938f 0x16fa4e4c8130e91))) (q (q (w 0x26dc3e149cb83ea 0x1d924e7c1dd139b 0x26ec3a447659026 0x274613f86069377) (w 0x1f924e9c4911369 0x128c21849d59026 0x2766374872c93af 0x188c3c387f90fb9)) (q (w 0x1f3438146238846 0x276e15082f28e07 0x5dc4eec2890771 0x1d244efc1db05be) (w 0xe0a4f0c6eb0e46 0x279609c89e384ba 0x1f924f3c6610c21 0xc0420149e99392)))) (q (q (q (w 0x25f42c4887c93d7 0x1d343f5872893db 0x27c61e1887c93df 0x76a4f9c11d0701) (w 0x27de0fa89f5831e 0x27e647b868f11d1 0x27ee34786971221 0x27f64b986911205)) (q (w 0x96448649ff93f6 0x7d40f8882e9403 0x16fc35386449407 0x1dd43e187e50806) (w 0x8941a980168d4f 0x1cbc4028758940b 0x1af21a5c2390696 0x1623acc6770792))) (q (q (w 0x1ec30a4a078066 0x76a505c2ef1413 0xef44e24a0d93de 0x1dd439483ff03b6) (w 0x1d243a686eb0dca 0x7bc09181dc8e93 0xb0416286cc938b 0x28463b28774941f)) (q (w 0x7d41e283ff074a 0x2856312864c9427 0x1ad250bc25f0bc1 0x19f43364a198aaa) (w 0x10044dc81dc9437 0x25041ee892a943b 0xfac1f28914943f 0x20343e24a1f943e))))) (q (q (q (q (w 0x18043564a219016 0x289645f80169447 0x2292375c6eb1011 0x1f2a513c88f07d6) (w 0x28ae3be8a298f9a 0x28be2008a2d8b7a 0x1e8a3d0c7eb0f41 0x28c63a787a38f9a)) (q (w 0x1c8a371c6e30eb9 0x27342de46eb8dd6 0x1dda0ebc1d70ebb 0x5a519c80b101a) (w 0x1ed251ac1950332 0x28e63e18a379026 0x1d9a51dc6e70ed5 0x28f63928767901a))) (q (q (w 0x263a51dca3b0f75 0x247251fc91f07ca 0x5a51ac8b1146a 0x64c0cb88c39186) (w 0x202251aca350336 0x237400b4a41946e 0x22d645a80169487 0x5a463c8c7002d)) (q (w 0x1f8c39a48b19162 0x1c2e08882390e16 0x1ce421186e10f19 0x154e2a78552948b) (w 0x1002523c25f05d5 0x1b943a64a499456 0x292e3bd82e10e9b 0x1d6a466c8cd002d)))) (q (q (q (w 0xcfc1d3475b9026 0x174c2ea86ca949b 0x25d434789aa949f 0x1c8e4ea872294a3) (w 0x294e32286e90fdd 0x258c52ac6911201 0x296607f814494af 0x24c452dc69711f9)) (q (w 0x222c34b889494bb 0x22b6456801694bf 0x102a530c6e90ea1 0xe3c4b94a63862e) (w 0x244a532c9311206 0x97c1c24a678d2e 0x29ae2ce843094d3 0x1caa536c80d1015))) (q (q (w 0x155435846e78dce 0x29be13f82448e57 0x28be4478a2f1131 0x241c49a838f1319) (w 0x1d84403873094e3 0x1a3c4c64a738472 0xc5c1224a7592d2 0x25b445f824494ef)) (q (w 0x29e63c18422917f 0x29ee2e985d50d99 0x23764cf88dd0489 0x29f648d868f1251) (w 0x29fe44a868f1145 0x2a0644586911145 0x1b8611c86e10e71 0x1ac239cc07705e5)))))) (q (q (q (q (q (w 0x67c1dc4a838cfa 0x29de18e8a76950b 0xf6c20382bf0769 0x1ad42ea8a6e950f) (w 0x19aa537c2210d62 0xed2544c5cf0baa 0x1f0a545c3b700fa 0xa841754a8d9392)) (q (w 0x2a461508614951f 0x24fc549c68d1279 0x23f4348893e952b 0x241c348898c952f) (w 0x24c4349893c9533 0x2a7633e866a9537 0x184a54fc64510b1 0x292c2004aa18b86))) (q (q (w 0x2a96409879c9547 0x2aa62548aa78f86 0x2692555c80d0f6d 0x1e843944aad8bea) (w 0x25ba558c4a9155f 0x18c43284ab38bea 0xfa4195840a956b 0x884112837e956f)) (q (w 0x2aee55881dc9573 0x25b253bcab914ed 0x179255cc99b0d1e 0x97c1794abd84be) (w 0xf141e18882957f 0x21fc1e189269583 0x2b164e181dc9587 0x2664539ca730739)))) (q (q (q (w 0xa7c39c83b8958f 0x2b2645480168e73 0x71a45dc8bb002d 0x5fc4bb4acb8b3e) (w 0x17543344acd90ee 0x27bc0ee4acf8b9e 0x9fc3294ad185c2 0x17442ea86ae95a7)) (q (w 0x4d41a6838095ab 0x117c232865295af 0x2b6e37287e895b3 0x1fc30a4add8c8a) (w 0x23a429c88f695bf 0x263c2c5897695c3 0xb3c30a4ae390ee 0x126c31c4ae58582))) (q (q (w 0xbfc2014ae78ba6 0x2bae4f4863e95d3 0x2bb6039807901b1 0xffa577c34d076d) (w 0x28441d34af19466 0x1b4a57ac3ff15e7 0x243978af7900a 0x20343f84af98472)) (q (w 0xb7c4dd84008fe3 0x2bee17f83c51377 0x1b4e36a86d30011 0x217236aca6d0fcd) (w 0xea257ec38d071e 0xe3c4714a119422 0xef44ee4aff91be 0x1ba6374876c9603))))) (q (q (q (q (w 0x18623b6c7651011 0x133a581c07d00fe 0x2c16327865108c2 0x2c1e03c807b0c31) (w 0x184a584c38f0805 0x27543ce4b0b8c4a 0x1b96372877a8f3b 0x1fa24eac50d0b51)) (q (w 0x189436546e58dca 0x29ae2cc8a6a961b 0x1a1a587caeb05bd 0xb1c1774b118a12) (w 0xd1c1d34b138582 0x2c5e28184ec962b 0xef458cc61b0da1 0x2c762fb864c9637))) (q (q (w 0x1b424f4c9e905bd 0x20143d44b1f8a1a 0x1e5a590c7830f53 0x1a0c3674797900a) (w 0x117422d82869647 0x2c9e329893a964b 0x2ca647982ff1069 0x2ca2595c2d50602)) (q (w 0x2bac1704b299362 0x2cb61e6886c95d7 0x1852597c5070861 0x14042184b318c36) (w 0x2cd62f482869667 0x2cde2f486710d59 0x1ad259cc5e90d69 0x27a43214b3b8506)))) (q (q (q (w 0x1d46529875093d3 0x1e0a421c843002d 0x1e0e211800915ee 0xd161a0834515f1) (w 0xe1211dc23b002d 0x17a43574a53869e 0x2cf61a783ba95ef 0x1b2a522ca450471)) (q (w 0x6144394b3f8a12 0x116421f4b4192ce 0x2d1652485ba9687 0x16ae2d5842b0b59) (w 0x1fb22d6c4c50b7d 0xd3c1c04b478f9a 0x2d2e28686689693 0x13f424782bd1489))) (q (q (w 0x1afc36083950732 0x20241ff81b5036e 0x16ea38dc7750e36 0x2d3e0ec8b4d939a) (w 0x19ba5a8c12503b1 0x20343924b53869e 0x11b4237878296ab 0xf5c0bf871a96af)) (q (w 0x115c2f2471b83ce 0x170c3344b5988c2 0x2d4451e83a896b7 0xb3c3654b5d82fa) (w 0x2d861eb83fe96bf 0x193a5b1c6650d0d 0x2a9c2dc4b658662 0x1625b3c4b7094e))))))) (q (q (q (q (q (q (w 0x194a5b4c03508ba 0x14642dd4b6b8bea 0x2dbe104840896db 0x1eda5b8c3c51225) (w 0x15ac4df87b796aa 0x1fac3dc4b55831e 0x193c31a843096e7 0x27342df4b7595b2)) (q (w 0x12e45bcc1db16ef 0x5f40ec4b7b8152 0x37c017805896fb 0x161c2b5402f81c6) (w 0x15a451c85ba96ff 0x1f2e5a387ca9703 0x18e25a3c34f0cd5 0x9ec1dc86530d8a))) (q (q (w 0x2e0e1328355047e 0x1ad45c2c62d0d15 0x19bc5c18259048a 0x115c27585e10cd2) (w 0x10fc5a1842708b6 0x181a5c1c5c30c26 0x19fc1228b878c52 0x9143588b869713)) (q (w 0x10c45c4866909fe 0x2dcc2b64b8784fe 0x238431e818f0fd2 0x22244768b49096e) (w 0x23ac26a84eb0a52 0x19a45c282448fd3 0x17dc2fd88f30fd2 0x9fc1328b87084e)))) (q (q (q (w 0x22a42ef85e70bd2 0x1fa630d85c311e2 0x238c57f81e107fd 0xee41ee81c7077a) (w 0x5fc47088671692 0x1ddc3da8b7f031e 0x202c404880d1026 0x23dc47c85870d76)) (q (w 0x19fc340850f0a1a 0x19a447684310ce2 0x149c21c852d1112 0x239c47587e91706) (w 0x11e403a807f0c36 0x1864309846b08f6 0x442e188f11152 0x19bc15283548f6b))) (q (q (w 0x4445485c30f6a 0x16fc55384a48fd3 0x204e5bb81d89017 0x2cf257fc4b70c79) (w 0x17e42f04b73854a 0x18e45c2c2591707 0x19a414e8681048a 0x23c445485c30f6a)) (q (w 0x12cc2df47b58856 0x2e2e197840c970f 0xa9a3dac7b50fd1 0x19bc30c8a05058a) (w 0x1fa645487b50b86 0x5c1a8869111bd 0x19bc33f88f71152 0x1ed43f486090cd2))))) (q (q (q (q (w 0x1ed61f288668c13 0x1fa62c3858911f2 0x2dba5c6c2570705 0x1e342114b8f87ba) (w 0x2dba5c8c4af0f1b 0x10ac23e4b9387d6 0x18e412d8b82972b 0x1042f04b83848a)) (q (w 0x2e0c11f8b890bbe 0x10ac2e186690d02 0x182647888a90c12 0x1b025c4c66306fd) (w 0x27c0ee4a339466 0x2e6625685bc972f 0xa9a5cdc2a51409 0x2d825cec3550022))) (q (q (w 0x2e7e2dd87cf0efe 0x16e25d0c3cd074d 0x18f25d1c63d0f96 0x14c435a4ba58f3a) (w 0x207a5d4c5e9174f 0x31c0f082f501be 0x12dc32140c7813e 0x2eb629885ba9757)) (q (w 0x2e725d7c4b71745 0x178402082591736 0x91434585fd0bbe 0x170c334866f0c32) (w 0x10c424a862b0c5e 0x182647888a90c12 0xe125cec13103b1 0x1ad25d8c5e7007e)))) (q (q (q (w 0x18bc1224bb38bfa 0x2ecc35885030862 0x441538618976b 0x10c427584950c5e) (w 0x239c2f48bae976f 0x2d225d7c5270bbe 0x170c2758bb70206 0x2edc27f8bb4976f)) (q (w 0x2ebc474869711be 0x23c4454855f0b0e 0x2ebe2e186090c36 0x2ede2fe82590bc1) (w 0x1a5c31788df048a 0x139427188e90862 0x170c30488f11152 0x10c427f86b09773))) (q (q (w 0x2ed25ddc62b0cfa 0x23e44768baf0a62 0x22a45dc88eb1776 0x2ebe479860911e2) (w 0x1aea3c3c7870845 0x1a745dac63d0daa 0x10421f4bb98d42 0x2ef62ef8bbb8bc2)) (q (w 0x27462ef89d10bcd 0x2744304852713f1 0x2ebe47885c3175e 0x9125dfc5f50d59) (w 0x13842e18bbd0bf2 0x2ebc31486270862 0x182630488f11152 0x1b2a5d7c1410705)))))) (q (q (q (q (q (w 0x11ac30a4bc18cfa 0xe025e2c2891787 0x14406d4bc7867e 0x2f2e0c7856a9793) (w 0x19a23c5c78b0845 0x1cb40ee4bcd8d16 0x2382396c781023a 0x1ed60c7817f0f6a)) (q (w 0x108a5e7c2bf0ca1 0x2aa42df4b219642 0x1eee3e687ba9553 0x1b2a288c1170a21) (w 0x20423e45998b32 0x23e25e8c6130c22 0x2f4e2c085870d96 0x15a25eac7a30951))) (q (q (w 0xb041534bd782ee 0x16c44fc4bd9875a 0x19fc040847d17b7 0x184455086690856) (w 0x1afa5eec6090b86 0x238c1e283a50eda 0xafc14d840711c2 0x23c445485fd048a)) (q (w 0x1db619f86710512 0x5c5d9835104c9 0x17845de80410a42 0x2f342c3876d0bbe) (w 0x2f6433486d111f2 0x22a4550866f0102 0x11d4475849311da 0x18444788bdd0862)))) (q (q (q (w 0x19323b6c6090b86 0x2a40ed48a98bea 0xe0401e837e97b3 0x2ac655881da97bb) (w 0x9f45034bdf8152 0x2f8607d811a940f 0x9921acc22506b1 0x175434342658442)) (q (w 0x1a262ea86888d0f 0xa9a1abc22506ad 0x175434242a78446 0xd5611283548d0b) (w 0x181a345c5d50d15 0x174c31c46078ba2 0x2ca61fb8b288c73 0x2d8a588c5d51621))) (q (q (w 0x86c1474b638baa 0x17c62e485f0851f 0x11ca21bc411086d 0x104c23844738826) (w 0xa4610d829088e3 0x19ea2f9c5c90be5 0x173433c467b8b9a 0x18862e586208cf3)) (q (w 0x93a26fc41509bd 0x864126424f8432 0x87e10f85c0849b 0xd2a2e0c1391719) (w 0x235c563421d843a 0x2b1e2098b568697 0x26fa5abc00f1705 0x1b740044b8383d6))))) (q (q (q (q (w 0x1b7e36f80088dbb 0x2236bc6d70011 0x1b6c00446d98db2 0xb6376802c8013) (w 0x8e207ac70701e9 0x1cc411c46db8e5e 0x1c1e39982388ddb 0x8e2397c7350471)) (q (w 0x1e1421142398e6e 0x108e3c484228e63 0x1a6222ac79508a9 0x1ff434c47338ff6) (w 0x1a663ff86988e6b 0x1c5238ec80d0e39 0x200c07a47159006 0x1156401845481eb))) (q (q (w 0xb2380c7eb0e01 0x1f3438f402d8fd6 0x1c163c087048e3f 0x1c8238bc7810e2d) (w 0x20143e847218f02 0x1e06402878e8e6f 0x1cea387c8050e1d 0x20143a0473b900a)) (q (w 0x1be640386f88e83 0x1bb236bc8070dad 0x201c39846ed900e 0x1bce3fc86f28e63) (w 0x1c1a36cc7f90db1 0x1fe43c347078ff2 0x1bd63f186f48f0b 0x1cba004c7e30011)))) (q (q (q (w 0x1f8c211472f8fc6 0x1bf63e086fc8847 0x1eca3c3c7c10f35 0x1f0436e47898f82) (w 0x1e2e3e0878a8dbb 0x1bfa37bc7730ded 0x1dcc38646ff8ee6 0x1cfe3b9873e8e1b)) (q (w 0x1d5a3a3c7730e8d 0x1dcc3b847578ee6 0x1b7e3b986de8ee3 0x5a110c221002d) (w 0x85c00b4227844e 0x88e1118016842f 0x5a112c225002d 0x22dc00b423d847a))) (q (q (w 0x1e3e46580168ee7 0x5a3cac887002d 0x234400b479b91aa 0x1f0643280168f67) (w 0x5a3e6c8d9002d 0x3c1224017903a 0x4e0098244801f 0x87a00ac0150489)) (q (w 0x2d8a10fc5c7082e 0x1f456f42458a06 0x171e0f18b5c882f 0x2d5a3e8c1f316f5) (w 0x98c1aa47e38ba6 0x1fe6555879e8fd7 0x2e823fdc767074d 0x3c11247fd830a)))))))) (q (q (q (q (q (q (q (w 0xf0c1ff47ff8026 0x201612383829007 0x2d2a3fdc7fb0e49 0x140c33745018a02) (w 0x2abc0ed48078cd6 0x1b7a40ec4ab101b 0x21960ee812f0256 0x15aa443c3d50dc1)) (q (w 0x162c0c286c11482 0x19fc5df48b7879a 0xf1437284009197 0x235656d864291a3) (w 0x13aa46cca330801 0xef43604a338212 0x1b5636a86bc9483 0x2b2256fc2f50801))) (q (q (w 0x2d2e0098015001e 0x17925abc4d50cd9 0x20342534b5d848e 0x2362406c0a90976) (w 0x1934329861b05ea 0xf7c36848d98bea 0x4fc0a08ac896c7 0x2e3653686be96f7)) (q (w 0x1aea5d0c4dd158d 0x2e343924be38c36 0x1b0430d865097cb 0x2fa64dc83fe97cf) (w 0x18e25f5c6290ca1 0x18f25f6c619058a 0x8825f7c6cb0c36 0xcfc4f94bf18072)))) (q (q (q (w 0x2fd63c587d697e7 0x2fde310878b0fbd 0x96402b4bf98576 0xb1c19d4bfb82e2) (w 0x102a5fec40d0812 0x1ff25ffc32b07b6 0x5dc0ec4c018dd2 0x3016314864e9807)) (q (w 0x1912603c6710d61 0x15a2604c4030dca 0x462605c17f0b16 0x30360e781cb01f2) (w 0x2f4a607c6870d95 0x23c421886810c12 0x238c1f584089823 0xa9c3094c1383ea))) (q (q (w 0x219c33087e907da 0x16042c48bd30da2 0x2d2e4788b4a8fd3 0x137a60ac1ff1689) (w 0x11e43084b219642 0x1fa65e987e90cc2 0x26cc60bc025086d 0x23da60cc4b7094e)) (q (w 0x1b7c3c94c1b8d1a 0x306426e8063004a 0x159c2b589b3094e 0x16942184025896e) (w 0x306636880638b46 0x7d443388e307d6 0x307644488f103d2 0x207c199832d1695))))) (q (q (q (q (w 0x16f425684b90ca2 0x30644334c1f983a 0x1ed6478817f0f6a 0x308651b856b1112) (w 0x159a60ecc1d0b79 0x170c26a861108d6 0x1f1460e4c238eda 0x12dc3048c231556)) (q (w 0x1f1460f4c1d91d6 0x23cc3048c231556 0x23d447588e7183a 0x1db260ec8f91836) (w 0x182447a8c110fd2 0x138428847e991ea 0x1fa460e45118d02 0x23e447588ed1836))) (q (q (w 0x2cfe2838b3e8fd3 0x30462dc8c210f85 0x274260ec20307fd 0x1db44fc85c30a4e) (w 0x23dc478868d11ea 0x1f763ee8620983f 0x10e4610c5f70bbd 0x309e21c85de984b)) (q (w 0x7840f48c1310cd 0x28a42de88891827 0x186c350863d0fda 0x157c3f44c29896e) (w 0x10942e18bd08fd3 0x157c47c8c290fd2 0x23cc47b8c1b11ea 0x30ae2128bd09853)))) (q (q (q (w 0x2ee430d85c3183e 0x23d42af88f71852 0x2ee647984b71836 0x193260fc5c31849) (w 0x193a612c45b08ae 0x8e2614c65108c2 0x307c3044c2d87aa 0x179a618c8f5185f)) (q (w 0x139c564843d04c6 0x18445e8876d08f2 0x129260fc5c3183e 0x307a60bc4a7182e) (w 0x157c34888df1862 0x23dc60d88f515c2 0x17a44e34ae19772 0x186c3048ba30872))) (q (q (w 0x30ac6114bb9896e 0x28dc5dc855f0b86 0x12dc2dc89f90f86 0x2b865708c1b11ea) (w 0x27e446f8c2f183d 0x23dc57088f30d22 0x23de60d88f50abe 0x2d2a570c5c30c21)) (q (w 0x18b42ffc9c70bfe 0x13843344bb98872 0x30be12c85e4983f 0x23d260fc681183d) (w 0x306c47a86091772 0x27e447b858711f2 0x10e41f685fe9773 0x161c3f445ff8da2)))))) (q (q (q (q (q (w 0x30c612c83828fd3 0x27e45dc85ff0fd1 0x161c2c488f910ce 0x306c47a88f70b02) (w 0x1fa61cc82388bff 0x23c421884e30ed9 0x1e143df859691ef 0x189c23a86108b2f)) (q (w 0x27e624b80da8f7f 0x1f625dcc001086d 0x11d447b4c1b8dc2 0x30ce51085ba91ef) (w 0x28ac2dd4c358d7e 0x2f6c4754c3787fe 0x16c36945ff8bfe 0x30e6029828697b7))) (q (q (w 0x27c61dc46b094d 0xb142128638987b 0x170c57086190c12 0x179c22d85e0987f) (w 0x31061ef83b888b7 0x279e31289e71619 0x170c570849317a1 0x31161ab83ba9887)) (q (w 0x2852623c75d03b1 0xee2624c45f08ca 0x31361528c4b832e 0x313e23e801109d5) (w 0xee238dc58b0e35 0x314e1ed8c518536 0x46a62ac34f06fd 0x3de0b9817501ee)))) (q (q (q (w 0x16f22ffc5ff11d9 0x166c2184c578b2a 0xcd42064c598b3e 0x317633886ae98b7) (w 0x16f43e28a6d0d7e 0xa3a46cc8d9095a 0x236262fc7070e86 0x2fd42f948d98bea)) (q (w 0x1e763ce864297eb 0x1942630ca210d81 0x1041324c63866a 0x319e31886ca98cb) (w 0x31962f08c650bbd 0x10c2634c5310d61 0x18042184c6b88ea 0x15442a6843098db))) (q (q (w 0x309e2fd8c2698df 0x31c62ef84591779 0x31ce2ac85570861 0x23d42d8869311d1) (w 0x17d435a4c7591d6 0x141c24c89b498ef 0x31e630086b4936b 0x1ad263dc6270c99)) (q (w 0x301c35f4c7d8bf6 0x1b42640c3c518ff 0x10c2641c62d15ca 0x52c0ee4c858c56) (w 0xf141ff414b81a2 0x32261e28400990f 0x2fbe2f486ab17dd 0x322e31683e30da1))))) (q (q (q (q (w 0x32361dc810506ad 0x1a4c47a4c8f876a 0x2bbe5778ac89923 0x2daa649c34d0709) (w 0x31dc2ff4c95895a 0x32662ed852e992f 0x1ad435883830a06 0x2cdc31e4c9b827a)) (q (w 0x29b43e48adb0d76 0x31345644b378f8a 0x1afc0a0813f077a 0x237c26a86590a5e) (w 0xf846284c9d8d2a 0x219c64e88e0993f 0x26cc0bf818f0866 0x2a942c385670ad6))) (q (q (w 0x1f1453687c3146e 0x47426a852e993b 0x2d2a650c1d90ad2 0x63c4708ca38536) (w 0x185430885d71942 0x1ad42fe8c9d08d6 0x276451b8b370c36 0x161c2de87cf0f86)) (q (w 0x22242ff88f3096e 0x327647a88f918ea 0x211464d86890d61 0x1a5446f8c9d03de) (w 0x32444748889192e 0x32762ff88f511da 0x18b4652c3ed0da1 0x329c5d98b4a994f)))) (q (q (q (w 0x32a62c0858910ce 0x32ae30d8b390c79 0x10e401285651941 0x175c35a4cad8882) (w 0x32842b5846b0c22 0x229c4728cad0f6a 0x28dc55287cf13b2 0x1f2456d8cab0f86)) (q (w 0x32a44448c130b7a 0x23d463a8c9111d2 0x325c47988ed096e 0x1852648c5ff193a) (w 0x63c23588e11946 0x2ecc64885690ace 0x1f2451b8adb1956 0x222460985bd0f86))) (q (q (w 0x325c47984b71952 0x32742ff88ed18ea 0x325e30186b49923 0x191264ec05302e5) (w 0x13645d048d191a2 0x74c1fc81569743 0x101c44488e303a2 0x196422486bf077a)) (q (w 0x2dfc2b384a5004a 0x1a4c45388e516ce 0x28dc55287cf0e2e 0x16e43e28a6d0f86) (w 0x9617a8587096e 0x18440e8c5d90705 0x1914012846b0a46 0x2e8c3e4861b15b6))))))) (q (q (q (q (q (q (w 0x17d447984b70b72 0x31d42c385310bd2 0x1554422869511be 0x17fc47a869311d2) (w 0x31ec63740259922 0x12dc47981d391e2 0x313457744a5895a 0x219c47086bf077a)) (q (w 0x5fc0c781770cb2 0x22245bf856704c6 0x1a4c47485210bca 0x28dc47a869511be) (w 0x16e43e28a6d0f86 0x1152577c5310b0e 0x1c1c02584350bde 0xa3c3a186d90f0a))) (q (q (w 0x1afc1d5861f0792 0x137432e85650d76 0x2394477865909b2 0x2d2a025c46f114e) (w 0xa6c5bd838304b2 0x186c52043c9854a 0x185221ac6150772 0x1aec470861b0792)) (q (w 0x1a4c47486590096 0x12e235869511be 0x63c47083c90869 0x13240e943c982ee) (w 0x2f64025881f11e6 0x22240f783c90ad2 0x28dc5368aef08d6 0x1f143e389d90dd2)))) (q (q (q (w 0x12942dc87cf0f86 0x155423f8845004a 0x1a5447488df18de 0x31d447885870d26) (w 0x17fc648853111ea 0x160424f8c10804b 0x16fc3e48adb17de 0x14c42fa88f3096e)) (q (w 0x12e2a888f118de 0x16042c48ca710cd 0x16ec51c856a83a7 0x18ac5a587b503a6) (w 0x304c02585e504b2 0x14c463a85211112 0x237c476802511f2 0x15444788c6f0d2a))) (q (q (w 0x17fc47a869311d2 0x30c06e404b9922 0xafc14e82c3136a 0x9641318b4b1906) (w 0x207c0e885e5140e 0x148c44487b50fa2 0x18ac30886150a42 0x15442aa804b08d6)) (q (w 0x1a5447488df18de 0x31d447a88f10d26 0x9447c8c910a62 0x2d0a012c5ff11da) (w 0x14842ef404b807e 0x12dc3e285b883a7 0x17d461188f31556 0x14c42c383c98c12))))) (q (q (q (q (w 0x11d4570443588ca 0x13fc218843511d6 0x23c4232876d0c12 0x31c428f876c886b) (w 0x10d44e385c308b2 0x16f221ac0250bfe 0x1f142538645018e 0x125c24887a115b6)) (q (w 0x11ac5e887b91556 0x30fc3048c23096e 0x170c2fa85fb11e6 0x17a447c85870abe) (w 0x11562568650818f 0x31e01280c70bfd 0xed2252caf10d7d 0x15461a7851f8536))) (q (q (w 0x1ad22b2cbb318c9 0x23e421a85ff018e 0x17ec47b8c3e818f 0x13a433745b98bea) (w 0x23ac2dc86b48bdf 0x17fc47c8435018e 0xf22063c02511da 0x14c4232860917a6)) (q (w 0x23b4358867d0d5e 0x29ac5e043c98cfa 0x16e64788609086b 0x182622c8465138d) (w 0x16e430485fb0d59 0x31c33e83c911d6 0x1952012c5ff004a 0xf2631a80c7865a)))) (q (q (q (w 0x7622dcc3c511b1 0xd3c1db45ff8246 0xa6c57283b88cab 0x1db604980d88e87) (w 0x2f0436683e50b51 0x18cc36647b58cfa 0x19a4519866a8f73 0x207e1ed84068f8f)) (q (w 0x10c2422c5c3184d 0xb1415348678c4e 0x23861348a44914f 0x11c2475c6830d61) (w 0x10c2476ca790f2e 0xcb432848ef8d06 0x219247bc62911e7 0x190a47cc1db02f6))) (q (q (w 0x19cc35f4a338f96 0xc1c18686e09483 0x2bc60bb81da95df 0x8725a5c13103b9) (w 0xbd431f4b6786b6 0x2dee35784070bd2 0x19e25d1c20b0811 0x13e45e9c78b0fea)) (q (w 0x67c5b9436986d2 0x2fbe33f866896e7 0xda435d4c1189c2 0x2cfc21843698d82) (w 0x1f3a609c6251892 0x124c59949c19382 0x308e3e585be9667 0x14e42df4c3f8c7a)))))) (q (q (q (q (q (w 0x10ac3188c0e98eb 0x324613d826498f7 0x1912650c5fd0d5d 0x13142d68ca38f96) (w 0x32ae51d83a89953 0x239a656c12503b9 0x26d43564025804a 0x1aac32648e78d96)) (q (w 0x16ea657c6310d96 0x14243444c6198c2 0x16b2659c6af1963 0x30d2519c4c51466) (w 0x19aa65ac59503fa 0x6142b44cb78b86 0x32ee2e189d09973 0x40e01e81030441))) (q (q (w 0x13ec1b180eb0e15 0x15a413882b5029e 0xffc20081b7036a 0x1f0c3bf8721146e) (w 0x222a385c3c30f9e 0xa2416f4cbd83ea 0x2e7e2ca8b9e997f 0x33061eb85951689)) (q (w 0x16f2661c39b1221 0x2a942544cc58f9e 0x88a663c4330eea 0x28b46444cc980fa) (w 0x170c30c4ccb8b0e 0x333e1e686c0999b 0x44636987090221 0x29122f8c5f10d51)))) (q (q (q (w 0x62c36f46a98a82 0xf441ff4709830e 0xd9435f4cd1872a 0x1b6a669c3d107fe) (w 0x322266ac2f705f6 0x1b72508c3c51422 0xffa66bc189031a 0x2ad266cc3bf0726)) (q (w 0xbec11c4ab58992 0x4c4564cdb85ee 0x1b8266ec90b002a 0x66c1dc4cdf8732) (w 0xe41738c9099c3 0x338e2c48b809923 0x19a266ec00f19b9 0xbc2672c50909fe))) (q (q (w 0xc9c2674ce78172 0x33ae15083b899d3 0x13aa676c5c319c9 0x1f0c4e544ff89fe) (w 0x33c612a85e099df 0x159a679c5810b75 0x11f251cc5bb1472 0x33d630c8613092a)) (q (w 0x337267bcaa7094d 0x7bc4834cdd9216 0xd4c1db4cf99116 0xf940c981c899f7) (w 0x37c1408b6899fb 0xf9c66e4cff81b6 0x72c07c81ce9a03 0xa14234802e9a07))))) (q (q (q (q (w 0x12dc4804d0581c6 0x2b842e18bec9a0f 0x3426232843097db 0x342e2e18ced18e2) (w 0x22b64568a050bdd 0x3372686c25505d5 0x4141da4d0f87b6 0xb1c3284d118772)) (q (w 0x34560bf81da9a27 0xea268bc1fd10c1 0x91c1704d19877a 0x186c3214d1b94c2) (w 0xa2453082de9a3b 0x1d463a882e09a3f 0x892690c491099d 0xd543374d238202))) (q (q (w 0x349e272866e9a4b 0x3112694c2ad15f1 0x97c1c14c45853e 0xf141db891a9a57) (w 0x8841794d2d877a 0x9fc1324d2f8446 0x1002698c5df0bce 0x34c20fdc3c303f6)) (q (w 0x229c3084d338872 0x11ac59848a78c32 0x19c436a863e9663 0x1b5635a86b10bd2) (w 0x1ab269acad51335 0xcac40f4d378a62 0x1b6437d80849a73 0x34f616786389a77)))) (q (q (q (w 0x34fe01c803b0bcd 0x1f3a6a0c2ff1911 0x17d42f04d1f9a3e 0x219e56c88669a87) (w 0xd52684cd090d5d 0x1b342498617075a 0x185a6a2c62b0d96 0x1b2c3668575075a)) (q (w 0x4246a28d088aeb 0x339433e866b0cd2 0xd542ba87b48c2f 0x351467286170ba6) (w 0x19f433586690212 0x18622bac67d0d62 0x2c3a30bc613092a 0x2d440c47b58602))) (q (q (w 0x29c4144b0f8156 0x1912684cb0f1126 0x12dc61f4d458976 0x71c20683f4987f) (w 0x33de67b85be9a8f 0x7cc4124d49896e 0x21c26a5c935111e 0x353648c889302fa)) (q (w 0x249444f817d10f9 0x354634b89689a9f 0x1ffa6a9c5950b75 0x31c42e9862f0bfa) (w 0x1f1c2bc8ae117da 0x19a408485750a3a 0x1aba6aacce50cd6 0x174c3ff84310c0a))))))))) (q (q (q (q (q (q (q (q (w 0xd5430886190536 0x14743e387bf0af2 0x19a40848ce51aaa 0x18a430947c78cd6) (w 0x1f1e3e386b099cb 0xee26aac4b7094d 0x34f630b86131a7a 0x355e49780b5111d)) (q (w 0x11ac30d879d1365 0x1e7625b86190c26 0x24f26acc2a305e5 0x1e6a6adc8370646) (w 0x35764cb8013001e 0x357e18e8317001d 0x358618e83171ab9 0x358e18e83170ffd))) (q (q (w 0x248c009800f1161 0x88c11082ea9acb 0x4a6b3c013001e 0x22740074d69913a) (w 0x35ac6b487949ad7 0xbac03b8bf09ad3 0x546b24bf185de 0x35b66888bf09ad7)) (q (w 0xee26b3c0151acd 0x35be1498d6d9ada 0x35a26b8c89d1ace 0x1a1a6b4c89d002a) (w 0x35ce36886cd0a1a 0x184a6bac0151169 0x4c6ba4d778596 0xe126bac939001e)))) (q (q (q (w 0xeda6bcc25d0272 0x10fa6bdc3bb0582 0x170c2f04d7d88b6 0x36061f18c8e9aff) (w 0xbca58fcb1f0d0d 0x18b43094d83852e 0x1a126c3c2971b0b 0x13144af4685963e)) (q (w 0x16244414b1f8972 0x152441e4d898b0e 0x15244284d8b9102 0x16244354d8d9302) (w 0x2a942534d8f923e 0x364e312864e9b23 0x16fa6cac25d0709 0x16544c14d978972))) (q (q (w 0x1b326cccd8910ea 0xa8467a4d9b8cfa 0x2d5e3388b569b3b 0xbc2571cd9915c5) (w 0x339a6cccd3f04c2 0x81444c4d9f84a6 0x1a4c5e088a09b43 0x13326d1c89514fe)) (q (w 0x191e24d84610c8e 0x369601b803d05e1 0x218436883ed1ad1 0x369e2c38589114a) (w 0x348a6d4c2c51ad1 0xe0c1bf8da59b4a 0x126453585a89b57 0x18526d6c50d00c6))))) (q (q (q (q (w 0x8fc6b84daf8c52 0x33926b8c2cf0596 0x740274db1852e 0x10942694db388a2) (w 0x10ac26744d189a2 0xb1416582ea89a7 0x36de25b85bc9b6b 0x36e619683331ad1)) (q (w 0x33826ddc05502d9 0xf7c2034ce187ca 0x18cc13d8d689b7b 0x103a6dfc64d0ca6) (w 0xcac6144dc184f6 0x289c6e08d690c66 0x7f41028861111e 0x1a1a513c6b703c2))) (q (q (w 0x36fc22b869b138e 0x22826e0c4270bee 0x228c33e8dc38d26 0x1b6a6e0c8951b82) (w 0x7c21b83610f02 0x12a4201840104ea 0x1c0c3d1877501a2 0x3424170874f1392)) (q (w 0x36fc28984ad1126 0x221422085f71b82 0x36fe40c82471136 0x12a4228801f009d) (w 0x370625c80d10b7e 0x223a6e2c6331639 0xcac44486cd1b7e 0x289c17a831b058e)))) (q (q (q (w 0x132c40c85e51852 0xaa46e2846108ae 0x36b43684a278c66 0x197410e4dad8d9a) (w 0x9c41b180eb06da 0x2e041ff81b5074e 0x1c2c3bf87210dd2 0x6142de8a2f0f9e)) (q (w 0x7fc44d88850b12 0x193a075c88f1132 0x3ac44b470b8bea 0x1b1c6d185b101d7) (w 0x22746d683bd095a 0x1b2c53580ea8d8f 0xfa444688610d8e 0x36b41de83e307da))) (q (q (w 0x18cc154889d095a 0x1b1e3198d1281d7 0xafc30a46cb81d6 0x143421884930ca2) (w 0x3ac36586cd0da2 0x2262075c633113a 0x129a075c0eb144e 0x11ac57246cb9786)) (q (w 0x18943664a278ad6 0x2f0e64b8d68945f 0x16fa689c6031ad1 0xef444c82051492) (w 0x12b4298889d1b5a 0x192c40c888f08be 0x285417a8db90662 0x344c5e18d691b26)))))) (q (q (q (q (q (w 0x2f0e26584309493 0x206227fcc6f09fd 0x161c44b4d139b42 0xd5400888a69b43) (w 0x35a46d1c25904aa 0x36fe2e1866f1736 0x17826e2c5fd0bc1 0x2e6c6b485f91b46)) (q (w 0x2b8430c8bed058a 0x7344304da38b86 0x18e445b82d1059e 0x2a0245bc8a50c36) (w 0x10f453f4dc786a2 0x371e0408dc70f2a 0x372621f800d09d5 0x372e21e84e70f29))) (q (q (w 0x372621884751b91 0x10ec5e884e90f29 0x201c6e58dc9084a 0x18340408dc70cde) (w 0x1e526e3c5c3113a 0x313e62784e908f6 0x1e726e6ca3105c1 0x101c44c888f0602)) (q (w 0x35a413d82551112 0x189431686c5113e 0x116c6278669179a 0x227421384390876) (w 0x185c30988930866 0x10fa6e7c5c31b8e 0x374e0068dd18b62 0x2ef411f8ce50c0d)))) (q (q (q (w 0x374c3ca843d0fc6 0x11ec27186690d02 0x185c6e784310c26 0x1f8e2e1889d1b8e) (w 0x22346b8834f18c9 0x35a46728607116e 0x10c440385010c26 0x374e2e1889d0c2e)) (q (w 0x17e42f082591501 0x143c6e9823f0c72 0x10fc2708c1f0cd2 0x225c23e800b00fe) (w 0x185c6e784310fc6 0x22742358dc70c26 0x307c6d147e38b86 0x368e2e1842b100e))) (q (q (w 0x35a43358c3106a9 0x18ac5e6852b0d16 0xa9421f8da30862 0xb1444e800b0022) (w 0x170c3f1861915c2 0x368c6428bcc8a57 0x170c44e843d1b96 0x14ac53f87e315c2)) (q (w 0x342417a80dc8a57 0x22623f1c2e305ba 0x206458784a90972 0x10e453f4c8581ba) (w 0x2ecc6b4452b8a56 0x313c5708619058a 0x170c21284590876 0x36a26d1c52b0cfe))))) (q (q (q (q (w 0x2ef430b8ae10bfa 0x372c6d184311b92 0x14ac33f85c3113a 0x17840208dbe9b47) (w 0x2b841628d690bfa 0xa9a6dfc52b0b86 0x178402082551736 0x14ac2e18d690bfa)) (q (w 0x1041a887949b8f 0x1e926e7c5e118ca 0x7344d988611802 0x1e5408280fb1132) (w 0x300619f88930866 0x3401f838306a9 0x22346e785db1802 0x8fc160829b052e))) (q (q (w 0x225c454889f1b8e 0x12442498495092e 0x185c6df846b08ea 0x14ac33f889d0862) (w 0x222a600c5c30cde 0x1e541a88dbf8d2e 0x300421c843b112a 0x22942e18da30cde)) (q (w 0x37242bc8b949803 0x170c3348d83114e 0x229c1a787c6914f 0x1045de85fd1ad2) (w 0x4243ca843b1a7e 0x3004334866b1b96 0x10ee29585c3113a 0x35a43168a0f1541)))) (q (q (q (w 0x170c33e8575176e 0x149c2fd843e914f 0x227433484ff0d5a 0x11ec30b80110016) (w 0x229c21d829d0c32 0x226227fc5c30a56 0x206444483030f3a 0x117422d80dd04be)) (q (w 0x13fc33f843108ae 0x339403a82cb113e 0xa7430c86130c2e 0x10cc44e8bb71ad2) (w 0x229c21d8b071126 0x35a222ec5c30a56 0x17ec5d985651ae2 0x184c30b843108b2))) (q (q (w 0x227433f83551736 0x10ec008800b0b86 0x1f1c22e852b114e 0x117629585c308ba) (w 0x9f46428a310fc5 0x35a4573888904f6 0xa2416282a300e6 0x313a27fc2471126)) (q (w 0x186430b84310872 0x229c21d800b113a 0x1174403866f0a56 0x10cc27f479d8b86) (w 0x17840408ae1160e 0x1e7414e8d690bfa 0x170c29588a70876 0x10c456c8bb289ff))))))) (q (q (q (q (q (q (w 0x178413d84ff0c4e 0xa745708d690bfa 0x1174403879d0102 0x227429588a70876) (w 0xa746b4443b8b86 0x271c2e185e704fe 0x9fc6d4445d8876 0x10ec4e385c30bce)) (q (w 0x341c08d3089ff 0xa5c281866509d6 0x40c4e3827f1ad2 0x11742e1843b0bce) (w 0x13ae3f587948207 0x29843de452b8212 0x34fc01985670fc6 0x139c44c87951b4e))) (q (q (w 0x124423a88970206 0x1a2c2fd84311666 0x1354295866b100e 0x11741448247113a) (w 0xb0c27f8ae108d6 0x1adc14d82971112 0x170c2f3827f1ad2 0x34c2081c43b138e)) (q (w 0x179c275800d06a2 0x14ae2c086d089d7 0x19f427f8c2b0c0d 0x13a43358103114a) (w 0x117414b84eb0cde 0x179c13f8d690536 0x13fe21d89c70b86 0x27243f28d451125)))) (q (q (q (w 0x37440c830305ba 0x118423487951a7e 0x3ac44f860709fe 0x19bc08188a50cfa) (w 0xa6c44484eb0cd6 0x35a415f82c3052e 0x91c2f4828908ba 0x271c2e185e704fe)) (q (w 0x18b46b441038876 0x10ec4e385e704fe 0x11762e181030c26 0x13fe12f8d7106a9) (w 0x2064684830315d5 0x17a42758b0701ba 0x10ec2f38247138e 0x170c08186130c36))) (q (q (w 0xd3c540479d9112 0x1a2c33584ff0f3a 0x181c213846108d2 0x10ec4e385e704fe) (w 0x18e416882cb113e 0x40c309845d0c2e 0x304452f479d8b86 0x10ec4e385fb0862)) (q (w 0x22742e181030c2e 0x13ac03f88b68fc7 0x225c3f1834f111a 0x19a427f84e30a0a) (w 0x10c433f8501100e 0x227431c879d0bf6 0x184c21d85e7138e 0x40c30c846b0c2e))))) (q (q (q (q (w 0x35a222ec45d0b86 0x9fc22e84eb99ca 0x40c21d89c70bce 0x9fc275445d8b86) (w 0x40c21d89c70bce 0x19fc65d44eb8b86 0x17ec21844ff884e 0x35a431684ff179a)) (q (w 0x9fc44e81090cd2 0x184c21d89c70bce 0x11742e181030c2e 0x18b4345445d89d6) (w 0x201c21885fb1ad2 0x184c30b845d0cd6 0x271c2f3827f0206 0x40e44e85c30876))) (q (q (w 0x34d221dc07f0345 0x214a22ec9870a72 0x2632275c5390a7e 0x13ae275885d0a76) (w 0x13fe4b48549109d 0xd62282c31d0819 0x25ca29fc6650212 0x2552275c4eb09fe)) (q (w 0x37227fc84d0a76 0x14ec4c5479d88d2 0xfa420347e390b6 0x1e417547eb862e) (w 0xdfc0808358914f 0x131462b48b78706 0x834104881910c2 0xf9c6b44a0f83c2)))) (q (q (q (w 0x282e1518a0a95cf 0x129a453c8a705e1 0x342425c82df178a 0x222644488191126) (w 0x2bae198832b1ad1 0x2282599c5f51501 0x30063468b958206 0x219a102c20515f5)) (q (w 0x219e35a86af0a12 0x2bee141827f05e1 0x13aa2ffc1e30bfd 0x1ab2615c5310d6a) (w 0x175421785d10ab6 0xa7c6914c4f8852 0x93a62bc3b70772 0x1f5439d8731000a))) (q (q (w 0x172413785f30fa6 0x280e5018d12800b 0x3ec5f083dd06a9 0x32ee58c8642990b) (w 0x12e44804d138b02 0x368e05a89009ae3 0x24326d3c62b0da1 0x2d340ee4d079a0e)) (q (w 0xca41978cdc9b53 0x2d425b8b789b8f 0x372e25b85be9b93 0x10946e7c42b0ab5) (w 0x352e5018d4a9ba7 0x1662136c26d1b65 0x13241e445998d02 0x1ffe00a87fe8793)))))) (q (q (q (q (q (w 0x36526d7c2971b5d 0x153c2884d958282 0x2f365678bcc8a23 0x2f4a590c4151641) (w 0x104c4764bd38b9a 0x33060ff8cc091db 0x326a5bac24316e9 0x2c0604c9b8a9a)) (q (w 0x168c28840bf817e 0x14460088c448183 0x19aa622c9231ad5 0x1b6a6b5c8070d16) (w 0x36ce36983d3072e 0x2eea6eac6251219 0x133a5ddc9c70b86 0x28a42dd4dd78936))) (q (q (w 0x259425c883a9bb3 0x205c25c88709bb7 0x377e248847c9bbb 0x2f426e7cdcf099d) (w 0x378e2168de18ba6 0x174c3274de58b9e 0xdc1c14de78ba2 0x37ae00982209bd3)) (q (w 0x181a6f6c07d17e1 0xa9a303c5e108b6 0x37be30986110102 0x2b8404082bf054d) (w 0x43c5224df19542 0x306e60d85f2821f 0x37ce41784bb12b1 0xdfa6acc25f1ab1)))) (q (q (q (w 0x185c31c4df584be 0x546974df78c26 0xc746af80131a5f 0x543e64df9862e) (w 0x266c6fdc00f0026 0x35f66be85e69bfb 0x262c6ffc69312d1 0x380e07f81a09c03)) (q (w 0x272702c46900b1 0xf6c6b3409d8942 0x3826291855a9c0f 0xe02705c0ff076d) (w 0x182c3274e0d827a 0x383e31986d08c17 0x1a1631986850f71 0x89a708c2c50769))) (q (q (w 0x173c0078013002a 0x385600a82209c27 0x258270bc317103d 0x240270cc8370976) (w 0x1cbc3b74e1b8152 0x1dbe235856a8e5f 0x68270ec31d080d 0x387e68883b900fe)) (q (w 0x35b2710c61b1521 0x13943344d6d8542 0x5ec0bc86de89cb 0x389609086de9c47) (w 0x389e56b89e50f29 0x1ffa714c32705dd 0x38ae1dd83b907c2 0x1ffa716c0b905e5))))) (q (q (q (q (w 0xed2717c329065e 0x64c1d94e31869e 0x38ce07f83ba8767 0xf41c04e358702) (w 0xe0271bc34f18aa 0xf412b8e398ffe 0x38f629281429c77 0x387a71fc3bd0769)) (q (w 0x4e40b84e418aee 0x37a601c8de89c87 0x117e230845f0d69 0x1a22722c4d10945) (w 0x9741794e47869e 0x392e16388a69c93 0x37da71ac34d1c69 0xc0c40c4d779aee))) (q (q (w 0x393e14186069c9b 0x1ffa728c13f0701 0x394e1c0838304b2 0x50a72ac2591af9) (w 0x1ad41c181630a46 0x10243ff828304f6 0x35a272bc3b7080e 0x1afa72cc3db04b2)) (q (w 0x29025abc56916ae 0xdfa510c5bb1442 0x32cc35a4e599cb2 0x2eca72ec6031cb7) (w 0x228c72fc5fd1966 0xf6c6b488a10d1a 0x228a730c3df069e 0x398472c4e638d1a)))) (q (q (q (w 0x398633b82389cb3 0x22825d6cbad0d69 0x399644581030d2a 0x148c35a4e599cb2) (w 0x292c1fe4e678bea 0x4c00a884287fb 0x210e42b800f10ae 0x1b3a28dc51b03b9)) (q (w 0x9d4522485796be 0x100c2de848d0572 0x1f0c06780d10802 0x14dc29987010eea) (w 0x2f643e88729136e 0x2912525c0a90972 0xae413a84510a66 0x100c4e585bd091a))) (q (q (w 0x1f0c06780d10802 0x1ca44db87010eea 0x114612883828573 0x88a5afc2931a21) (w 0x255a734c015001e 0x3c45d4e6b8b62 0x39b64ae80150026 0x193c3298631099d)) (q (w 0xcc43018d929cdf 0xe0c09c820e9ce3 0x39d60be88749ce7 0x319273bc1db13ea) (w 0x88c5854e798bea 0x384c00a8013001e 0x28be51785d51617 0x39ee203832b1ce2)))))))) (q (q (q (q (q (q (q (w 0x2c2a62ec5e918b9 0x39ec1f4869b1a6a 0x19f43574b0b9ce2 0x39d60c78e749ce3) (w 0x213a73dc3df0d99 0x230a73ec1310246 0x3c3e088c70b12 0x231a73fc013002a)) (q (w 0x3a060098015001e 0x3a0e0c2818f10c1 0x212444681251235 0x211c09289029d0b) (w 0x7bc4174e7d9cfa 0x27bc4fa4e8783d6 0x4c00b4e8985be 0x3a064c38e809d17))) (q (q (w 0x3572546ca8d05bd 0x28c42534d5d802a 0x2d44e74a3185be 0x12aa747cdb71d1b) (w 0x1946944e91816a 0x17fa749c2e105ba 0x79c44c4e9582fa 0x361614d8d849d2f)) (q (w 0x3a6644c80b512b1 0xffa74dc3010801 0xa3a74ec38d03da 0x3a7e1d283a700d2) (w 0x17ca750c4a10c71 0x4ec1114ea384de 0x2d45684ea5826e 0x3aa630d8aa09d4f)))) (q (q (q (w 0x32fa755c7b71815 0x29c5624cbf8e9a 0x1a5c4b84ead85fe 0x19c46344eaf8d2a) (w 0x1ab2634c6bf0b76 0x24ea758c5d50ba2 0xd524d8cb2b1362 0xc8c2054b2b8022)) (q (w 0x3ad6194840a9d67 0x37a655ccab0ad5 0xbc275bc2d10596 0x29c0ed425384a6) (w 0x12dc4aa4eb9831e 0x3af60fa88949d77 0x1e2a75fc93112d2 0xe6c60e4ec18b1a))) (q (q (w 0x221e1e888869d87 0xa423fbcaef0fed 0xd945e94ec580ca 0x16343c64ec78b1a) (w 0x13e45e94ec98b22 0xd943fb86789d97 0x29b42de86bd0b1a 0x18f43f687e71452)) (q (w 0x1f9e23d861886cb 0x1fde16e8ec505c1 0x3b025c3c545170d 0x4e41c14ec18b22) (w 0x195c45b4ec584c6 0x285c12f8e4e9d9b 0x3b3e08b84ec9c9f 0x93a768c19f1449))))) (q (q (q (q (w 0x8e16e82df0046 0x337a769c2b1135d 0x10044f583c1077e 0x2bec3034ed58602) (w 0x35544aa4ed78bc2 0x3b6e2a0878a9db3 0x3b6276ec251117d 0x3b7e04f8ed988d6)) (q (w 0x10c2770c0b512a9 0x1cec0114ee388b6 0x14c44e54ee58db6 0x3ba614483aa9dcf) (w 0x1cfc3ef8ed30045 0x1504245878d0f16 0x16fc2de85ed0bd6 0x2b6c51486450c86))) (q (q (w 0x2a12011c77b0efa 0x170c75745eb854a 0x1a342e189708bdb 0x4e40b74a8592e6) (w 0x188e24586229da7 0x116c2f38d3f087d 0x3bb62c385bc9dd7 0x1b82777c1f31129)) (q (w 0x11ac6aa47598eb2 0x3bce2ca88729de3 0x376277ac0b503b5 0x1afc252880f0d4a) (w 0x1af45c38bf69bb3 0x1ddc3be8a6d1452 0x1a7c34e8c369def 0x62c369469f9bb2)))) (q (q (q (w 0x37662fa86ae986f 0x371277cceaf1205 0x22fc6e2c5c304aa 0x3bf614b89ff1df7) (w 0x3aba3eec7070fb9 0x21ca77ec9031dfa 0xc6c45f4eff82fa 0x182463e4f018642)) (q (w 0x17b430b88070862 0x3be4481896d13fe 0x12e47738bbe9e07 0xc9c35e882b0ce2) (w 0x17d445486530c36 0x186c780870a9dcf 0x14c45df86710d7a 0x3b9e77384ad1396))) (q (q (w 0x25a277ecefd1e05 0xc446a24f0383ea 0x3c1e2258b209e0b 0x1204279844b17a5) (w 0x1afc2de85bb0682 0x1f0c1d38b7f0ad2 0x26dc3b38aab14da 0x2d5a1a0c5870e4a)) (q (w 0x22fa5abca6d1556 0xc5c45f4bd387ce 0x8242064f09863a 0x3c36105840c9e17) (w 0x3c3e4db87c31b6d 0xa3a785cf091e15 0x213a788c78d0e8e 0x7a40f788731e16)))))) (q (q (q (q (q (w 0x28f651e81de9e27 0x13147764f158752 0x3b9c2f68d769ddb 0x3b9e4ff89550d6e) (w 0x177a78bc12d0da5 0x31cc22b86ad0cc6 0x1c2c2fa849b099e 0x331c4e34f1996d6)) (q (w 0xc4446884010bd2 0x2a425c8f1912de 0xf144b689ff12aa 0xbb2663c82b12d2) (w 0xe9404f82470512 0x1d6c3b281dd06f6 0xe3474e8775136e 0xbb6481884f1cfa))) (q (q (w 0x3b9c481475b878a 0x1df4514877714da 0x1dd43b283a50512 0xcfc1e282f50802) (w 0x3b9e4b4891b1dfa 0x132c63988cb0861 0x3aa2465cb6b0992 0x2b6c1d286430512)) (q (w 0x10043ba877b0eca 0x1862754c4b7078a 0xbbc2f6809f1de2 0x1d9455283a50512) (w 0x3a7a778c3c50eea 0xf1416a87250ece 0x3c6605986d29d3f 0x7640ee81870316)))) (q (q (q (w 0xdcc36d87411d3e 0xc3477883ff070e 0x232c4b78ea9060e 0x251466389ff12aa) (w 0x240c45e896d12d6 0x3bf444a83c5067e 0x24c444a891b1dce 0x22544988f0312d2)) (q (w 0x7b4773875a998f 0xcfc48d8cc7109e 0x3abc44a89311dfa 0x112c3c1475b9206) (w 0x13f40738021198f 0x16f435f848900ba 0x6d40ed81d90b76 0x1b9c5148809036e))) (q (q (w 0xe9c3b587650e3e 0x861e6817d0b2a 0xa246868bd3080d 0x27143928767074a) (w 0x240c4aa8f090152 0x844398f0b109e 0x25144b588bd1e26 0x3bf419f875b112a)) (q (w 0xc8c78644fd9236 0xef478484069d3f 0x21cc74f882b09fa 0x3bf419f8f130042) (w 0x25144b588bd1236 0x13f64b488950eb6 0x364a3adc3ed117d 0x28b42014e9f8bf2))))) (q (q (q (q (w 0x1b4461480629d53 0x1a444b94ee78c66 0x1d6c1418e711de3 0x186c295475b92ea) (w 0x2b6c51486430b7a 0x31ca295c77b0efa 0x27fa77ec6b10c56 0x25d43678f098cfa)) (q (w 0x3c762a0878c9e37 0x25d278fcbd912a9 0x29aa784c4fd1e12 0x15bc3364f219852) (w 0x32de7848cb68cdb 0x1d6c367867d1de1 0x26dc4df89670b42 0xe344ba84030eea))) (q (q (w 0x17fa3adc90305ea 0x5f41fd8775136e 0xbd43ad88730786 0xfee481838d112a) (w 0xe9a3adc05501c1 0x32e2778c76506ee 0x18943854cb98b12 0x180c63986b49e13)) (q (w 0x5f41d34f238c62 0x19f477e8bc09e4b 0x25d44b68ef913fe 0x32dc4b84ef989fa) (w 0x240c48d833f068e 0x39f41fd8eae996f 0xbb4481884f112a 0xef478d42ed912a)))) (q (q (q (w 0x32dc77c893105da 0x240c757891b09fa 0x13cc240878285db 0x4a4096806707f7) (w 0x2f2c2b485bb0b7a 0x1eec51489bf13ea 0x63c1d3876b0dce 0x18c4b3844112d2)) (q (w 0x25b44b589450b42 0x3be62c08895117a 0x1b4a579c17d15e5 0x76c094812d00ba) (w 0xad436d817d16fa 0x1dac38f86e7036e 0xffc1c58387074e 0x22f44b589450802))) (q (q (w 0x5f42c089311206 0x240c77c887315e6 0x1941fd42b5912a 0x16ec2de8129025a) (w 0x76c1d58bcb0ad2 0x1d9451b8a2903b2 0x63c3ba877d136e 0xeac51d8bca87f7)) (q (w 0x4b4369806500ce 0x63c0ec81db0252 0x16ec26c854a80cb 0x26dc55587c30ad2) (w 0x2a0c4b880650e4a 0x156436d82390f12 0x2514532838f0716 0x51c48188bd12d6))))))) (q (q (q (q (q (q (w 0x19e498818f0882 0x25bc10384cb0eb5 0x1b6c185830d1056 0x25140ed8065013e) (w 0xbd40c788bd12d6 0x13cc2408f1080cb 0x15a42dd85bd00da 0x2aac3e183ab1796)) (q (w 0x19439289b70ece 0x63c1fd80670806 0x18c4b3844112d2 0xf0c1df88730b42) (w 0x25ac4a282b50782 0xb5448188bd12da 0x1962c088951262 0x16ec1e084f311c1))) (q (q (w 0x100c240856906f6 0x1b8c3e18e9d19b2 0x26dc1fd8c471556 0x26fc5aa87250e4e) (w 0x259c2208969031e 0x25ac4a285a100c6 0xe342c088bd12da 0x5f43fd8e9480cf)) (q (w 0x39f403388730786 0x32dc1768065109e 0x13f44ba89031236 0x225478188951262) (w 0x1ec51240659262 0xad633e86ce80cf 0xbb61ff836d074d 0x213c73e8b8312cd)))) (q (q (q (w 0x3c7a1fdcf0b0b42 0x27641fd887302fa 0x19421fdc5bd0f9e 0x2ee423944819732) (w 0x1d6e2fe8e7089b3 0x240c1f488bf1d5e 0x19427e897513fa 0x1e2415a8eae8f13)) (q (w 0x13f44ba89fd1206 0x20ac26283fa91c3 0x2c2c4b785810646 0xfee44a89691e26) (w 0x246c1fd8789080d 0x25d4470806513fa 0x12b4454406589fa 0x14c435e89cb0c36))) (q (q (w 0x2acc6ec86b50ce2 0xdd41d243fb92de 0x17b46bb828905ba 0x29b451483fb0c76) (w 0x1ddc3be89c90eca 0x240c17a8c890eea 0x7d44ba83c511d2 0x1c2a1bac931112a)) (q (w 0x25bc55984fd90ce 0x2d44dd478992da 0x186c550828912aa 0x17b43e386710d7a) (w 0x32243bb8eaf14da 0x27fc1ba87890602 0x23a4481896903ea 0x22544ba8931078a))))) (q (q (q (q (w 0x2f421bac0651236 0x192463248678992 0x27f62e18df111c3 0x255251dc36f03b9) (w 0x2b842db846b094e 0x1afc1bb861b03ba 0x1b9c3d183a50d7a 0x1d2c3a7876714da)) (q (w 0x316410581ca8b6f 0x21cc41583e70126 0x5f418188bf12ce 0x2acc2fe8177031e) (w 0xde422d85e11e2a 0x16dc16f82e3048e 0x19c477085ed12da 0x23a448d85ed0f8e))) (q (q (w 0x240c1ba897500ca 0x103c105882a8b6f 0x91c2f08ab30606 0x2bce16f82e305ea) (w 0xa0c5aacc711765 0x103c6f882cb117e 0x1b9c4e2884f0412 0x23a44818af30e9e)) (q (w 0x17b4770837500ca 0xdd6481806511d2 0x21ca207c187186d 0x16dc1de83cd06ea) (w 0x15921bac91b12ea 0x185c21885fb0c12 0xa242f687c70cfe 0x194481896d06ea)))) (q (q (q (w 0x103c36d406592d2 0x27fc0328eae86eb 0x3c5a032c8951206 0x1d3417145658252) (w 0xea478a876906f2 0x92c12483448b6f 0x1afa125c28b051a 0x170c2ba43458b0e)) (q (w 0x2bce31884308aeb 0x240c757857500c9 0x2b436e406593fe 0x4241aa4b838162) (w 0x18fc22685f29773 0x113615982bb0c86 0x3b8a61bc6250ca1 0x2252340c5c30d02))) (q (q (w 0x29c1fe4cb79cfa 0x63c5ab4e9585fe 0xa245084ee38b0e 0x366455f840f05ea) (w 0x25146be8d3f0032 0x19412f891b117a 0x77405987089423 0x19c2bf4d9983b2)) (q (w 0x1c2455f80190b02 0x284c1d3828902ee 0xe1419f83510cce 0x29e45088d99023a) (w 0x259c4aa8b871d92 0x97c2c385910b1a 0x26dc3b28a290d3e 0x7d41ff87750efa)))))) (q (q (q (q (q (w 0x25a445e896b128a 0x1944b9891b078a 0x11cc2554067912a 0x62c38487970052) (w 0x76c0ee8ec914f2 0x16344aa80b5170e 0x28a434f85870b22 0x1dd43be89b7154a)) (q (w 0x25ac4a281f507fe 0x246c1e28969117a 0x25d403388e912e6 0x1a344b84067912a) (w 0x19e4b9806708e7 0x2afa3cbc5c31af9 0x199c2bf808100f6 0x4e46918d7d0332))) (q (q (w 0x21cc12f8d2b1bea 0x16042c3859512ce 0x213c48d83c50d3e 0x7d403289730736) (w 0x336a040c969112a 0x32245c386679d82 0x2a82508c7750f86 0xa24180896f0c52)) (q (w 0x9641d282e1117e 0xe041c1833f048e 0x27243b281dd023a 0x255405a8a11136e) (w 0x7d404088e90d3e 0x22f44b58945112a 0x246c4ba83c512d2 0x1944b98067072a)))) (q (q (q (w 0x25c4346897280cf 0x3b8a033c0670103 0x34da509c18f149a 0x2bfc2df86710bd2) (w 0x29b456d8a290d7a 0x12dc3bb877b0efa 0x20ac1938650949b 0x25bc25684b90c36)) (q (w 0x29b46db85bd0d82 0x34de3be8a290eee 0xbbc30a84ad1879 0xc6c31482970ca2) (w 0x366619088be987b 0x194c771c603117d 0x3b8c35a4ef9895a 0x366477c85bf0a62))) (q (q (w 0x28a43ba8aa5187a 0x3b7c30a4c3d8efa 0x29bc6d54edf85de 0x3be65058edf052e) (w 0x113c399c4230e65 0x14c477c82f50c8a 0x12dc52685bf0c36 0x25ac4a28c3d12de)) (q (w 0x2a9432b869b06d6 0x28a43bd8adb0eea 0x34dc2c685910efa 0x25d41e283ff187b) (w 0x7d403280671236 0x19269bc95512d2 0x18a47714c3d987a 0x1e22771c6510ca6))))) (q (q (q (q (w 0x30f464482f50c76 0x7d44ba83c512aa 0x3be6033891b12d2 0x1ebe39887af0a95) (w 0x3c0e505825f1b55 0x1ad42f483650c36 0x22f44b585bf0a62 0x34dc03286570d36)) (q (w 0x19c61e8c8905ea 0x246c0fa8975078a 0x25a477c896f096e 0xa5c76e436592aa) (w 0x34de5058edf1b56 0x186c57f8c5d0d79 0x2a9456d8a6d1a6e 0xd943e187c90f8a))) (q (q (w 0x255461e8c8905ea 0x25a40fa8975078a 0x19c77c896f1236 0x18521b2c89500ca) (w 0x31b261ec2bf0596 0x18d632886530c6a 0x18d45e1c4c91785 0x31b640282e098bb)) (q (w 0x28743ba811d1392 0x2d417a8d378802 0x7d41b288e912aa 0x25a44ba83c5112a) (w 0x1b726d5c91b00ca 0x8e40c581870242 0x276466c81db03ba 0x16fc42787cf0efe)))) (q (q (q (w 0x19fc35885310aae 0xbdc41584c90862 0x117c69b82ff05f6 0x25ac4a28ee3095a) (w 0x255405a88bd12da 0x22540fa836511d2 0x25a44ba83c500ce 0x36ae6d5891b00ca)) (q (w 0x2a9430d8ed90c29 0x26ec3ba8a4d0512 0x36ac4b783010802 0xd944748955016a) (w 0xf144b4889503ea 0xd96033891b12ea 0x28a4360861b0901 0x29363bb877d14da))) (q (q (w 0x36ae199832d117d 0xbd44dd80ab1056 0xe940788b669dbb 0x12bc76540f18752) (w 0x16ec66986bf0966 0x97c45b4b678b7a 0xd9603288e906ca 0x34ac1bf88a71b49)) (q (w 0xfea765c25f1b4b 0x1ddc3be8a6d1452 0xf144b482f50802 0x24c4033891b12ea) (w 0x24c40338789112a 0xcf 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(4,14794586003383372562438),(7,125355869667463),(9,125355869667467),(10,125355869667475),(11,657604719695413264),(16,20771215915279992755492794126762762269),(17,29324744180276378778937426120139809287213999841312),(18,1425454),(22,128450951049373550557331463),(23,515043509127709532471063355532),(37,119311374540951),(49,1139536064882999453),(50,117660227911766),(51,76170222706978576247996448),(64,136355683942486),(78,1067447680156934282),(95,11678122127),(96,9335146994218279608473),(99,8892393620597372199057),(117,139104395567134),(120,52174511276858908223245567086349860904),(122,127242468005662085500534803),(123,7969948290934929301640),(129,1990686),(135,136125575894832257351907518491613175422997),(136,1703885830509216127492984450138118),(165,47525417885100442990887960881211252750),(232,128108339847318),(233,127558517203159),(235,240188175866838093827227697166),(253,11806208973588706598929),(258,309514328670813191283866214414),(267,80273610948643),(270,282280554095039643588122443794),(271,2900067),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(284,14905419600110310195234),(285,92918531571846),(286,95117554827398),(290,136355885244595),(293,2028404386284037923464322595741730),(294,1324087980348211239),(295,1324087979945549830),(297,792729753027199111),(306,819750800968704134),(310,1188999232510689289),(327,1342097980676988938),(328,1342104577746755594),(339,837765199746654346),(346,1139547611231649980),(348,214768032062890090241803503869556212477074084810858510),(374,792376528217830102324822147098),(416,3200327097113337261698534762414663941807669274),(418,14020088509750865256508),(421,614054529363309102598229131288),(426,102266796662930),(427,133053122240658),(428,133053390676114),(434,9298122885730224578606),(436,517249969341432039186687935647780430217282),(442,16616688732437931716369072554770653190),(473,6936818042713054355603),(484,1085495067303846033),(510,19647258430254539801411598),(519,117570471193471488694116358),(523,15838961803),(529,14794739153262386675778),(538,76473745663678469782593736),(539,1468220762355195910),(541,981896331680506002),(550,111234457600773036735569960),(552,100617059377302),(554,132506990280785),(557,15168250022),(558,15368659031),(559,16711819465),(568,1486230763086635018),(569,133055269249110),(576,106394364519677170971017248),(594,37783211921949166198521888),(616,16107839632),(617,117112015749264),(620,817138956703450858333309304903),(623,12470512451469814947858),(626,1099011914909573335),(629,136353804386393),(638,1121528813937524912),(639,963853889651286094),(640,133605831188693),(642,106114617516192),(648,8929066404873044705419),(653,10551929462364255281166),(655,103366643826861),(661,794833976715789493584905240608),(671,134704335896755),(680,1094478076094898349),(681,1026940026482163865),(690,117570471175457090184601610),(698,139104933011638),(715,2515266406971510306941989988876316),(716,1139544312226996437),(725,138553297944732),(726,12987016787981636993041),(731,148570638399438489150583685134),(732,616566981956874076480680189984),(736,100616656593031),(739,26296350451642499535708185),(757,120409141239947),(758,15235465271),(759,1094498968963268755),(760,7627077364375599745621268613234728),(761,1621361843598065704),(767,10551785325185745502233),(771,1117024664151195814),(772,16309231817),(773,1085495068780265643),(779,15168282794),(784,1639371844329504812),(785,307042076661126502511570075692),(794,75264524628591471362441389),(796,1135039063399170220),(803,15906709713),(810,1094478076094898330),(819,170157800778040553344717729201773397532706),(822,1099011914574028978),(828,13724918087124272185396),(829,13724936103172250435636),(832,9335156016811704156326),(834,9335169527061702738093),(835,136355885498580),(836,138554908754132),(837,138555110105300),(844,1837534626315943990),(847,37783396411922745173442592),(851,1020099166546597742856454406176),(852,164713282907295635618136637487778894250018),(867,1139543210836074669),(869,12323487984213897633806),(873,14351864145614343323654),(874,75263601827462591728287792),(875,14499438098204019736582),(876,14647012050793696149510),(877,14315123789751604543522),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,3023169),(883,3514655),(884,3547451),(885,3121439),(886,14499591230488700059682),(889,3252489),(890,3285257),(891,3350793),(892,3219725),(894,3318029),(895,3350797),(896,3481873),(897,3514641),(898,3547409),(899,14647165183078376472610),(900,123615100291544634567647238),(901,136905372827824),(902,3350805),(903,3186967),(906,3449113),(907,3547417),(909,560806112327559904653583697038207839625245),(910,3416349),(911,3514653),(912,3547421),(913,3023135),(917,136905573982361),(918,1950141653927059470),(919,11695686131284848214050),(920,14499591248083033849922),(921,2434171432993476226266909538533430),(922,1819520227806462006),(923,3187043),(924,846779546028261515),(925,3186983),(927,3350823),(928,3186987),(929,111063225180314),(931,3350827),(932,750248187656341085507639566350),(934,3481903),(936,34155991687194967395319822),(939,3350833),(940,67964488909674795449303759492183556130),(941,139104933011625),(942,1292586425543950368),(946,3383611),(947,3416379),(950,53199119357155448965939336),(951,1558357077675171866),(952,3350845),(953,80273610948675),(959,3547457),(960,3187015),(961,2028448957264014187361744988487686),(962,14647165200672710262850),(963,3318091),(964,1121513966771503190),(965,14942313105852063088706),(966,15052993570294320398402),(967,80273610948709),(970,80273610948638),(971,133605025431686),(973,1089951383434608754),(974,70427603743407104456769676),(976,3481935),(977,3514703),(980,3187027),(983,2434136767347830231678982132613144),(985,1080944184179867760),(986,34156139369243293977493518),(987,2842911),(988,1139544862318100653),(989,3514715),(991,132506319544525),(992,702641815480746012),(995,1121530463943147702),(997,3023201),(998,1116972981198831736),(1000,3579064710499651502097),(1006,277331515718200797126260490274),(1009,1089954680358510679),(1011,124259512172683),(1012,1000292125438272184708288053282),(1013,139101174358189),(1016,3416435),(1019,91284893901607603404111910),(1020,2842959),(1021,1292566082363998234),(1022,11585118278274758623261),(1023,125356339462312),(1024,3449209),(1025,11806208973589243494429),(1026,12282150951),(1027,133605831123122),(1029,29319698112943136233275424),(1030,34155069322960886986653713),(1033,29319698112917294823981078),(1038,23879015370781403396653070),(1039,106115422879917),(1057,94569275523096),(1058,136905506873545),(1067,139104597278893),(1074,8296213655892576140887563882840074),(1075,8892393617299508699281),(1091,123617277192009961460531234),(1092,827035228849661836432723279902),(1107,96768768655499),(1108,136905372827856),(1110,601707171482019217629267410998),(1112,837749804301860922),(1114,864771402066083904),(1115,133053390708902),(1117,80273610948686),(1119,117659288272982),(1121,981864992377716826),(1123,80273610948704),(1125,75264598474123355301814417),(1126,125903880405126),(1128,309519165813032273038830600224),(1130,1914091971287842864),(1132,616566981956874076480680198176),(1134,138550009200764),(1136,72846525406385929327067304),(1139,76473745668182069678473425),(1141,139104932790485),(1142,30226244894692669982834698),(1143,9335174032309725266120),(1145,1085497266528428177),(1147,132505111208081),(1148,8296213655892576140887563882962958),(1238,783705507583754289),(1239,1639378441399271468),(1240,8855301942176215605295),(1241,12322934001327489499206),(1242,125359158403281),(1243,3383583),(1244,2629919),(1245,19647258394225192691040270),(1246,1117024659184681049),(1247,10551947470165694996502),(1248,1589806406348177440),(1249,1292568830941724704),(1250,10551974489564368805902),(1251,16309354694),(1252,3383599),(1253,12986944725439260139551),(1254,2892063),(1255,1589788262728384526),(1256,9150666049830000328902),(1257,1026940026280878283),(1258,1103503419372044444),(1259,584376615431939793531317059724),(1260,3547423),(1261,102816082608270),(1262,103366643630123),(1263,6125995858831688525919073555701774),(1264,1022595298862544476828044877838),(1265,100617059221639),(1266,100617059246215),(1267,9335147008512400974026),(1268,34156139261147557071765518),(1269,11806425149669892284448),(1270,8855419025868775497821),(1271,2482463),(1272,8855139778499468304443),(1273,12282380311),(1274,10551947470165694996494),(1275,86441775180659589822799886),(1276,62871706699349633019265160),(1277,16644489303),(1278,73451135710001848496013480),(1279,16644751542),(1280,1080956830509563958),(1281,9664208929),(1282,1094477525801844870),(1283,109962371203209),(1284,129753781756043),(1285,129754184671371),(1286,1364608281359892494),(1287,871568124268244830591187165214),(1288,308306420716002846433253543688275952361873741141262368),(1289,8458542304514273450104985848602655),(1290,139104396050640),(1291,127558516924591),(1292,136904768675993),(1293,1139547611231568050),(1294,19647258394216945615552526),(1295,851266649557827642),(1296,309521584070576447957808676896),(1297,1121530463808848073),(1298,963850593868234838),(1299,12765998174450513305626),(1300,3514721),(1301,2892097),(1302,1445708812874547232),(1303,1139543209493758120),(1304,24181431311148993462222862),(1305,34156139337730741036646417),(1306,707150362641645626),(1307,3383643),(1308,29319845736440270149992480),(1309,86440299278989811010232334),(1310,1418650926796947470),(1311,851266649558089786),(1312,14020088512500852293692),(1313,1134987379708313724),(1314,2028448957264014187371642338213922),(1315,100617126535338),(1316,1139547611097038878),(1317,9135466937891663127740337780236323776850680823825),(1318,794830349495662835124685733920),(1319,16980418780),(1320,138555109851260),(1321,1094477526070509718),(1322,12214804558),(1323,16644489294),(1324,963870386218524806),(1325,105565330792512),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,869298093920985248),(1330,9150548936445525671993),(1331,138550679928919),(1332,100617260753046),(1333,1139536064883155144),(1334,3416445),(1335,136903694581927),(1336,1116998272918749241),(1337,2434136757675242939008448914014232),(1338,16644751456),(1339,1026926830194925743),(1340,14315123807345938333762),(1341,16980418748),(1342,136353804664890),(1343,16644751390),(1344,16644489246),(1345,139104933011672),(1346,136354677309526),(1347,106115422896301),(1348,16309330098),(1349,103366643826827),(1350,1589797059895312398),(1351,102816149790886),(1352,129755929600175),(1353,133053792854080),(1354,136355683762240),(1355,136352328237120),(1356,16644489312),(1357,133055269830720),(1358,1139547611231699122),(1359,111230030526305587991805976),(1360,16309387434),(1361,19647258394225192422604814),(1362,3383631),(1363,2892111),(1364,29319698112943135964528654),(1365,3416411),(1366,1135044010932404336),(1367,2744607),(1368,24181431293125797785845774),(1369,1121524414682103894),(1370,1139543210634641553),(1371,1139543209829310624),(1372,16644874454),(1373,24181431293125797785813006),(1374,127556637876399),(1375,100617059385486),(1376,1134992872366907451),(1377,8929061886975671803965),(1378,19647110820264355939139598),(1379,2028466290842674116885172300431366),(1380,783706608773414958),(1381,66196252509633430609363084),(1382,981870487116439579),(1383,16309330130),(1384,14508844000472858901004302),(1385,1085481871218122919),(1386,2040037),(1387,102816619372691),(1388,132505715417264),(1389,3481969),(1390,1914091971019407408),(1391,1441249191900184608),(1392,16309387466),(1393,138553096110173),(1394,13557538989),(1395,869298643206905886),(1396,11806208971939372072977),(1397,132504104607774),(1398,6494024117452704669832),(1399,123616834470152191827386402),(1400,1288114707726852110),(1401,9335137999114659856584),(1402,19647258443769736931311642),(1403,16712106089),(1404,2028404384168011861222355525255174),(1405,128104850071694),(1406,1116976274834137143),(1407,13577312604388730871887),(1408,102814672461867),(1409,15167873163),(1410,1085497266260017296),(1411,15167774859),(1412,11806461178466844147744),(1413,139104932995265),(1414,139104597450972),(1415,79170139185167),(1416,136355885498585),(1417,103915594293390),(1418,11585073225236054728730),(1419,1103514963975757970),(1420,139102986403949),(1421,139102985756733),(1422,132506990543049),(1423,131947905556497),(1424,282280555275775397087943393298),(1425,1139547609688088764),(1426,905332938320978086),(1427,8560226104488653357120),(1428,1080959577744744497),(1429,102266796662923),(1430,7084252354570109820987),(1431,1026942225639637192),(1432,11409399883),(1433,132506789003294),(1434,792726454290940009),(1435,874060931337305936670510252112),(1436,16711876713),(1437,136903694622889),(1438,1094477526070542490),(1439,139104060383445),(1440,8043744272225300602907),(1441,119311374540934),(1442,29319845722916825407553568),(1443,1099011914909311159),(1444,133603213631638),(1445,10551929453568162258958),(1446,1292586425544015904),(1447,29319845722898681519357974),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,1121523865732432041),(1451,1032515441575152628765896966170),(1452,14027399334),(1453,16376553682),(1454,15570878503),(1455,846779546028318867),(1456,11806479192865420607517),(1457,1139540462862344379),(1458,1085497268139204777),(1459,34714589253346086977417229694064527287759648817184),(1460,109412682498185),(1461,136905372598448),(1462,12986944727638752886807),(1463,106115489833113),(1464,9297978704020017471542),(1465,1094495118525128843),(1466,8892375597952793968813),(1467,1292586425275514912),(1468,29319698112917294823981070),(1469,111230362982079015997546604),(1470,10551803340134145040406),(1471,12765709902292852490266),(1472,29319845736440270149648410),(1473,122406174417886809864421391),(1474,132506319249577),(1475,12987052816778052313120),(1476,1103515514603757734),(1477,106114214789265),(1478,1878069771875614780),(1479,106115422724249),(1480,1010189298781407367250928271426),(1481,139101174210713),(1482,933918),(1483,1288108110657085462),(1484,1585381974309830688),(1485,1094477525802115206),(1486,10551929453568162258970),(1487,37782510927659966457446429),(1488,2332724719933924086383570313297926),(1489,106115489833105),(1490,1508768004824694864),(1491,16712007769),(1492,16710967385),(1493,13577312604388260962352),(1494,12987629351748598726688),(1495,118209782268039),(1496,1017914133046411399),(1497,16711876777),(1498,37783212016548400826384464),(1499,136904365760681),(1500,116010960470195),(1501,133606233784520),(1502,127558517178568),(1503,136905574195416),(1504,1139547611231781084),(1505,1085492868750647441),(1506,15838306347),(1507,12282150963),(1508,62870046267194771252543623),(1509,12765561280205473407007),(1510,9298276039463033012434),(1511,1085497266528428203),(1512,129757540466892),(1513,7896075762190894997590),(1514,1932088225909227534),(1515,1558330689396105298),(1516,10551893412126692425745),(1517,14352192925980401221638),(1518,12282380423),(1519,24181431293125797785845777),(1520,116560246309013),(1521,1711498158918238300),(1522,1292601820317450300),(1523,114856845130878787506634812),(1524,1292568831210225696),(1525,132505111232685),(1526,1135040712867938506),(1527,1121529913046376658),(1528,792729753094414482),(1529,12281339927),(1530,297137347420983308888509530152),(1531,277331515718236839119298248748),(1532,277331515718236839119298248765),(1533,4381495705718993112705685953577094),(1534,8855306445777454497936),(1535,1085473625619144864),(1536,991262),(1537,1288114707726852118),(1538,132506721845421),(1539,16711876725),(1540,34155991687204313848217632),(1541,12765709898993713274909),(1542,66498742345056558871937164),(1543,9335169527061367455956),(1544,1121529913046393045),(1545,1139543212178481356),(1546,29319845722916825407553565),(1547,100957333602311148436799560),(1548,9335115476166841434269),(1549,297137347420929252496962289698),(1550,11806353092076122865689),(1551,1139544311555875029),(1552,132506319397062),(1553,1661881594719895584),(1554,132506990485703),(1555,136904366022857),(1556,132506990485680),(1557,127557711364185),(1558,1000293334364091801536485982242),(1559,127556637876393),(1560,12282306710),(1561,1715924790516842528),(1562,37783211944482009621430304),(1563,139104395854000),(1564,8560081976655523029137),(1565,1504313881341321230),(1566,13557440685),(1567,34156139369260888915304480),(1568,1139516821147566234),(1569,133606502277338),(1570,102266125484090),(1571,29319845686869884500394006),(1572,139104395927753),(1573,846779545692643467),(1574,103366643654795),(1575,136904567341208),(1576,103366643785882),(1577,106115422855322),(1578,133603213631654),(1579,6936818041062713122950),(1580,1026942225773822109),(1581,132504104468625),(1582,75264524628591469214933137),(1583,247603725590029681966163705866),(1584,37782916796576830268604448),(1585,1085497266528592017),(1586,1044959370579132584),(1587,1139544862318362829),(1588,940940824516056648283975024672),(1589,1026941125792456904),(1590,11142657661718971670542),(1591,1121521666105204940),(1592,127558517203158),(1593,1121521666105114777),(1594,12987052816778589241376),(1595,16712081624),(1596,136905372664009),(1597,9335169527061703000269),(1598,16711876809),(1599,14020647011082119643196),(1600,114857140314784724117102651),(1601,139102986518701),(1602,7822288785896996495509),(1603,11806479192865622130720),(1604,11806479192865622065184),(1605,139102986395821),(1606,8929070911221921112234),(1607,1089974476467519658),(1608,100067437764751),(1609,842273746773524627),(1610,136905372336209),(1611,136905372663977),(1612,8597155634079757295766),(1613,1121514519010926745),(1614,7969754636150751019153),(1615,102815948316826),(1616,16712106153),(1617,1589832797848731696),(1618,1139540462862180509),(1619,139102986281117),(1620,34155991763778151360233489),(1621,27808651491857247890653210),(1622,10551929440923711381518),(1623,76473745654662473696542925),(1624,138554908754137),(1625,1135044011537268953),(1626,37783211944479808718872593),(1627,963870386016665623),(1628,12765583798204147130397),(1629,111230510447942460804562992),(1630,819708462857895969),(1631,1914123853098246158),(1632,4612122915974116933661),(1633,9150404751430072582169),(1634,1945608371512672288),(1635,16617155289764583561958757454873444358),(1636,94018647244934),(1637,309514329630138468605683433504),(1638,16309108906),(1639,14020088505352482938909),(1640,11806479223652350337056),(1641,114859759342597481028821024),(1642,117269494144196338226946082),(1643,122407096840658888262115334),(1644,11806208973589042167833),(1645,122105197422654854925770786),(1646,100067102228534),(1647,1012671525831125987457279295522),(1648,1139531114798727325),(1649,29319808829438021958082586),(1650,132506319167658),(1651,792729752825897095),(1652,8892272008013733568687),(1653,103366643802266),(1654,16309231829),(1655,15200554014284406333471),(1656,127558516859049),(1657,1585388571379564576),(1658,124259445063818),(1659,29319698112943136232964110),(1660,100059182276633),(1661,1094478076094660755),(1662,76472675500278829288685715),(1663,62871485144761566481203340),(1664,7121294492848293650486),(1665,8117414157133615882380),(1666,70427603630808318149271692),(1667,1080963972637270070),(1668,9664061455),(1669,1094500068340973772),(1670,96768768688297),(1671,7121294495598012334134),(1672,103366643761299),(1673,111230510303786039700488240),(1674,10551947455322220896270),(1675,702614870398582801),(1676,1414234190802927642),(1677,1950150451093954574),(1678,1657454962584191024),(1679,1589864679927570446),(1680,114912589840528),(1681,98416425255046),(1682,8966135548799832473746),(1683,1094498968963571890),(1684,16616688737389691836617105506075492358),(1685,12282355862),(1686,64684099083895969310842941),(1687,68915228853171165716365446),(1688,1017922379652120710),(1689,8338896705749735817350),(1690,1876088),(1691,453105701636843405805099409422),(1692,132504104689837),(1693,1541626551262151097847801211600902),(1694,9298240001317547622554),(1695,15167774855),(1696,96718677547955175890878481),(1697,136905372745894),(1698,13577312602188029493265),(1699,5111711970865745519567944379695244),(1700,34155733468823776722681870),(1701,12886081569),(1702,102265051004955),(1703,1080966175620202523),(1704,14362083383),(1705,12987070831177165439005),(1706,12322934001327489499150),(1707,105557411618831),(1708,100617059156107),(1709,8929021365024385925136),(1710,1089996465693327474),(1711,1026926829792256135),(1712,8929093423722029793394),(1713,8412584590757808431250),(1714,837764099966386234),(1715,1026917483809177768),(1716,11544100894),(1717,1135043461848514738),(1718,103366643810479),(1719,846779546095444141),(1720,819708463931637777),(1721,1139547061408858300),(1722,105564660367424),(1723,1135039062660751530),(1724,824256600088977543),(1725,102816283992218),(1726,124259176595590),(1727,16309354662),(1728,9335142475223409205418),(1729,96218878623886),(1730,139103389049005),(1731,139103388950701),(1732,1134992874514653275),(1733,9150287705671201398812),(1734,9150566928848098377817),(1735,837755298839748666),(1736,1860030631871332366),(1737,139104396050608),(1738,968374537145409671),(1739,12986944725439192760337),(1740,8892294511166785683542),(1741,1139547611231781052),(1742,1017933375103950986),(1743,792729753027223687),(1744,981853444753825822),(1745,819684822149750799),(1746,100617126535334),(1747,139102986543292),(1748,29319845722898681519325198),(1749,1085485169819918422),(1750,9335115476167445512380),(1751,132504708571309),(1752,132506319184045),(1753,1115127105272613118710286232465629873531076614),(1754,130303873360038),(1755,12987016787981905813536),(1756,132503030603806),(1757,65289410570967669760229521),(1758,139101174456496),(1759,12214525982),(1760,3925385817382702699704222881551757502893400078),(1761,16241057822),(1762,136905506545833),(1763,869294795520090166),(1764,279803768576604364068803043354),(1765,12987016787981637378080),(1766,1508732266602610702),(1767,8006850813222590808208),(1768,120409946644614),(1769,119311374590104),(1770,1139541010067357750),(1771,130306155282576),(1772,16712106225),(1773,1134986279256858705),(1774,702640713217220636),(1775,119860794843274),(1776,125909249769676),(1777,15369781466),(1778,1876186),(1779,16175112368),(1780,12282093703),(1781,8412490009117648371846),(1782,792729752087707787),(1783,1062973769357050028),(1784,1094504464306806958),(1785,79172421288017),(1786,12282380463),(1787,1135039062660710570),(1788,1026926829792256142),(1789,1117018063457550456),(1790,136350985945208),(1791,14362239072),(1792,16242098272),(1793,981870491076845706),(1794,1049431082355728518),(1795,68915893012529460567990440),(1796,977397680794960023),(1797,846779546229465235),(1798,118209782366361),(1799,1139543211641372845),(1800,1067456478330634413),(1801,15235121320),(1802,8412490009117648306310),(1803,106115422871725),(1804,1089950282312196177),(1805,819684821075894287),(1806,106115489980585),(1807,8043694750228364476572),(1808,111063225196653),(1809,123615100178952994481725446),(1810,1012654900665982928595003260938),(1811,6899906538516717322270),(1812,1085463728873414798),(1813,8412557564211637756058),(1814,788223404419457159),(1815,1026926829926490257),(1816,1094478076094898346),(1817,842270998262898835),(1818,102816619511955),(1819,133603213631623),(1820,1026921331898515606),(1821,1026921331898507399),(1822,8006783227888810475654),(1823,102816283967549),(1824,66800641758581733673107611),(1825,7969817682696907849863),(1826,72544257030985172911259788),(1827,9298262511619103187123),(1828,824254950485901447),(1829,851276548451647627),(1830,648580472037040158),(1831,9150666048727602831535),(1832,118209782366355),(1833,125356607897750),(1834,1017931175812210822),(1835,41376846236096820702572865274309132422),(1836,106115557187614),(1837,138555177189608),(1838,1135044011537342633),(1839,138555177189545),(1840,1000293335139089261252850286626),(1841,16643940382),(1842,1490974),(1843,136905372655767),(1844,1026915284517453962),(1845,14429143118),(1846,11544100942),(1847,9335137996364001443984),(1848,139104933011688),(1849,6752256017036995592327),(1850,981870484633411611),(1851,86446239585456102966550542),(1852,9187564040474582171816),(1853,1139544861982597307),(1854,963870386016215063),(1855,8412697176899597860957),(1856,11544100960),(1857,85768014356507),(1858,963872585039691799),(1859,79167052046361),(1860,225322920576877649162462814222),(1861,68915118154680230455853072),(1862,13023757126250176700438),(1863,279803768724178316658479456278),(1864,12322780866295170981919),(1865,3367548648892260790728930442054176270729756678),(1866,19647258430253989441560593),(1867,52780920479773),(1868,6442835983),(1869,11806425149670160719904),(1870,11806208974138932191257),(1871,139104395591849),(1872,1135039063398908045),(1873,1621361843598065703),(1874,968367938397724810),(1875,23878056036510077672480790),(1876,29319845686888028120154144),(1877,10588994098295986184221),(1878,19647110815760756311769105),(1879,16242098231),(1880,16711983320),(1881,869298093920878737),(1882,869298093786661009),(1883,8744693534779314937998),(1884,86441553675605619815735313),(1885,963832449174519889),(1886,963823652343128097),(1887,117660629778465),(1888,122408351372412926619615298),(1889,11806461196059701379097),(1890,12282175623),(1891,20771621613004175872298087096181604409),(1892,123315045737123898500644930),(1893,12282364079),(1894,102266863665267),(1895,73147908243494456064647314),(1896,66196584672622847271682134),(1897,7969817686545534189703),(1898,67963271955192637887850520033454473248),(1899,9150666048727065870478),(1900,100953202058577937049501710),(1901,1002768005516987078039959044162),(1902,40047334246932540855722574854658277408),(1904,963817602411651087),(1906,50180385215554181418736295569766285346),(1907,76473450448192904250106013),(1908,1414224295198343194),(1909,124259176595599),(1910,106390084321065885076029457),(1911,963823652342865937),(1912,15237280853301016084503),(1913,7895909093815544946774),(1914,10551893420373096783898),(1915,240212136429503198232234913559245470319904716690391072),(1917,9187573041076297367638),(1918,9335174031760573628569),(1919,7895909072372517560347),(1920,1085485169820164182),(1921,129754654441647),(1922,13577312602188029632529),(1923,2312442309725920209139147519655954),(1924,139104932995248),(1926,106114684526737),(1927,10588940058399664103456),(1932,963141229284086599958348816394),(1934,1010195645752699359689353789506),(1936,76473450484243694521901232),(1937,76473745654671820283256985),(1938,11584825526706189361181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081626,get4 s2081626 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081626 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34da1fdcee11db1 0x246c4ba83c51dc2 0xd94033830100ca 0x24c475e88951262) (w 0x2fcc1d3406792d2 0x26dc3b289bf06cb 0x2fce0c784010eea 0xc6c76cc297148d)) (q (w 0x1fa63f484029dbf 0x18947818edf1b31 0xa42074d9980ca 0x25ba207c1dd03b6) (w 0x30a46d64d999b32 0x36666cc80669dbf 0x23a47658a851c9d 0x23a46cc863b00ca))) (q (q (w 0x124c505847c950b 0x366c5e082c70ae2 0x282e31682970c2a 0x39c415a846500c5) (w 0x282c77d4d999506 0x2a14032825f116e 0x15aa474c06711d2 0x1d9451b83a9178a)) (q (w 0x21cc1e184010eea 0x29ac03189671682 0x2c72505c58112da 0xb046d64a858996) (w 0x30dc74f8c29117e 0x18944b68df11542 0x393e08e81709683 0x25cc16a8b4108e5)))) (q (q (q (w 0x8a5a0c06711d2 0x25143ba89c91d76 0x8e032836b12d6 0x1b3c340c62b0d01) (w 0xf0c43980630da2 0x116c0118401077a 0x246c4b688bf04b2 0x1942e183010d6e)) (q (w 0x12f42608f1c8047 0x1dd435385bb1daa 0x1d3c4e485811452 0xa2416082dd0da2) (w 0x18b43038aa1048e 0x25142e18023047e 0x25cc48d88bd12d6 0x2d04239896f0602))) (q (q (w 0x23a4033893112d2 0x132c329402392e6 0x274c30a44c18bee 0xef476e82890d6a) (w 0x36b22fbc96d12aa 0x239c34185f708be 0x25b43128a151b26 0xb0455045f78bea)) (q (w 0x14c475d85be91cf 0x28a416a83391766 0xc041de84010efa 0x19c47485f712de) (w 0x274e011893112d2 0x16b42ad80531055 0xa1c2988b3f164a 0x17f412c8bb30bca))))) (q (q (q (q (w 0x28a44e988bf12d2 0xc041de84010efa 0x19c47485f712de 0x274e03280231262) (w 0x186c3628af70c7d 0x10043bd8adb13a6 0x17dc4b78301077a 0x24c447480670046)) (q (w 0x2b941fd889493a7 0x10043ba8aa513a6 0x25bc1808969077a 0x23a449880230bee) (w 0x3aec29543fb80ce 0x179257bc96913a7 0x9645d98b2588b2 0x1b4450588bf0bf6))) (q (q (w 0x156a59fc91b00ca 0x1a0c6398259164a 0x25b435786b5117e 0x10c40318b22964b) (w 0x2cfc3158b250bf6 0x2bdc20083c310e6 0x2bde032891b12da 0x274e18089d30801)) (q (w 0xa241d0876f0c29 0x91c5308a3705ba 0x16ec2f287cf0f86 0x259c35a853108b2) (w 0x274c1e188730b42 0x1b442c08a0b0bf6 0x246c1fd8af70c5a 0x17dc4b7830112d2)))) (q (q (q (w 0x23a449880670046 0xfee5428c188047 0x11662fd85590d69 0x24c44b48ebd0045) (w 0x17de05a89f48047 0xe0a3b7c251116d 0x23a60ee8247023a 0x123c02f82bd1a75)) (q (w 0xea4360811f0242 0x1ba45368b7d036e 0x1f3c3e289d90e42 0x2f4a02fc17d079a) (w 0x8c204840d065e 0x21fc3398882857b 0x244c1c783fe891f 0x1a4c4d349d39282))) (q (q (w 0x144c2d94a0b8d1e 0x2bde25c8962950b 0xb7a584c2ff1611 0x16fa580c4011602) (w 0xa4c3ff49cf939e 0x9744668e2b1647 0x4741c0838308a2 0x2b5c0ed81dd02ee)) (q (w 0xa2412382da919b 0x5dc08e83b90706 0x10040ed81dd077a 0xb6e3bf8a6113b2) (w 0x1c64464894b0db1 0xa7c22881911c56 0x474097812b00b6 0xe7c0ed81dd119a)))))) (q (q (q (q (q (w 0x23260cd855f034a 0x974715829f1175 0x12e44ae8da504a2 0x23244db87c30b7e) (w 0xb6a464c19b15ae 0x1f3c012894b85fe 0x12e405485bf1192 0x24fc45185b312c6)) (q (w 0x3692464c5130d1e 0xa7c6254b2584ba 0xc6c1908e6c967f 0x16b42df84b912be) (w 0x233405488ba8b5b 0x279456b8b3f1c4e 0x4745cb82f2919b 0x22d413d8451053e))) (q (q (w 0xb1c2008d75111e 0x1dfc4ec88cd077a 0xbd456b85ad0f9e 0x27c50e45ad93ca) (w 0x9ec22882f3023a 0x65c59f8e2b077a 0xe6461648cd853e 0x1dd4201840119a2)) (q (w 0x230c02d8865136e 0x26047648ec11d8a 0x2b5c4bc89471182 0x38aa5a0c58705ea) (w 0x258a5cbc337057e 0x16fc25c8bd38d1e 0xbd405382db0f9e 0x16b42898a7f004a)))) (q (q (q (w 0x1a3c49f45ad9192 0x38aa2d6c5ad1193 0x94414f8c19832e 0x2c965928da50f9a) (w 0x12e4616c5150951 0x29c16d87a512c6 0x1174592802505fe 0x1f32592c5391146)) (q (w 0xbd456b89e5119a 0x2e5c26d8bd6919b 0x136e71b85c1134e 0x1dd42018cd30739) (w 0x21945cb89b704ce 0x136c3e6805b032e 0x12fc398878d0ec2 0x51c4c08b410b7a))) (q (q (w 0x26644a88ad706d6 0x20443e787bd11ae 0x9405382f505b6 0x179226dc93f119a) (w 0x2d0625487bd8866 0x258c141827b0972 0x1e9426d819b172e 0x233401280a705b6)) (q (w 0x26ac4518b2505ea 0x14dc299845d127e 0x27ec56b85ad0a72 0x20e222ec1e10426) (w 0x117622e84db8d1e 0x38ac2d6c2c30399 0x14e457b48cd87c2 0xfd257bc5bb0b7a))))) (q (q (q (q (w 0x2c961db83bb0582 0x6425cbc4891489 0x88a0c8c6d90e32 0xd3c71b83bb054a) (w 0x2f5e14d87fe8e33 0x27be0ee89ef05c5 0xeec123811d0512 0xee2625c37f0702)) (q (w 0x389e1678d3b858a 0xfd4572847b0b65 0x282a75dc2a50772 0x1c9238ccad70e32) (w 0x67c0ec898116ae 0x38dc1c08221023a 0x282c0bb834f18aa 0x228c2ca83d70e32))) (q (q (w 0x78434789ab1102 0x27ec4648ad7040e 0xa94463445d88ba 0x3a0438cc5c115ae) (w 0x3af61dd83b707c2 0x262a76ac9b903b5 0x2b8c4bb8a4116ae 0x231c392819f14da)) (q (w 0xe0408e813903b2 0x3b7656b8177131e 0x19dc33a805d0221 0xf5c25281b7036a) (w 0x1765b087770e3a 0x446289845d14e9 0x117666e86031219 0x31a233acd711041)))) (q (q (q (w 0x26dc3e1872514da 0x35c6150802498d3 0x180c3294ee19a12 0xe2c18584029dc7) (w 0x1aec26b8bf69df3 0x13145558a6d0ad2 0x311c39284bf0986 0x31a226bc58703b2)) (q (w 0x161c0ec84d707aa 0x16b62d683b889af 0x2764552851b0951 0x2aea77dc7cf0f86) (w 0x3bec2df85190a2a 0x19d448080a91577 0x222c33ac6971042 0x3c0e10381e10d2e))) (q (q (w 0x92397c72f07b1 0x3c4608e8f0b9a56 0x5dc0ed81d9014e 0x1a4c762879a9e27) (w 0x2b5c78bc34f1e2b 0x1e3c33884d69e37 0x1ac400b8a350ee6 0xe0408e81630272)) (q (w 0xe7c0bb81971e36 0x135e56b820703c2 0xe0c13f88cd0ffd 0x1ac4357816302ca) (w 0x2334007416595aa 0x1cc0e64f1b8b82 0x342450e40738772 0x47417580251652))))))) (q (q (q (q (q (q (w 0x9fc14186030706 0xef41f083ad0ffe 0x1ad478d822500e6 0x5947238cb1022e) (w 0x2b5410381e1069e 0x4c1114f1f95ae 0x58c09c86b504fe 0xedc1c0837f07c2)) (q (w 0x2b5426b8f1f0776 0x135e781811115ae 0x1e54793ce371e29 0x3cae56b81971e53) (w 0x1ad2796c34f1b85 0x58c6b48f2f84fe 0xedc1c0837f07c2 0x3c0c26b8f2b1e5a))) (q (q (w 0x3c9c52144d78222 0x2872795cad7032e 0x4740128f31814e 0x180c1c182eb1652) (w 0xeb43ff827f0506 0x290c03983bd07c2 0x32c408b86b51e36 0x7841a781651c8e)) (q (w 0x81c41d8ad715aa 0x3cbc46e4073914a 0xe041bf83e102c6 0x135c7958073076e) (w 0x185a039c1111e06 0x18bc30a41658b86 0x3c0e331861889af 0x243a78dc38719b5)))) (q (q (q (w 0x21c2795c6970d26 0x117427e4f2f87ae 0x3cce17a8301121a 0x2e5a79ac60309f9) (w 0x6dc154836304e2 0xfd40da840107fe 0x2ab435a4b97877a 0x3cde2dd8db70a62)) (q (w 0x317401283011349 0xfd420082c717e2 0x184a1fac3b5077a 0xa6c1dc8f39859e) (w 0x2bc05981909e77 0x38b61508e2c9e7b 0x334c138830714e5 0x1dfc5368b610802))) (q (q (w 0x24346db87cf0f8a 0x242434d890111b2 0x21a41eb85951156 0x7847a0c6971e7f) (w 0x3d0e0398111028e 0x1ad433885311969 0x17d44af4cb58d5e 0x3d1e63986b09e8b)) (q (w 0x3d2621886050d69 0x1c2a7a5c59510c1 0x299a7a6c2cf058e 0x3c9c3e04f439e86) (w 0x3c5c1c04f2795ae 0x2b5c63481d9023a 0x3c9c1eb859502ee 0x3c5e28985b3033e))))) (q (q (q (q (w 0x3c5c2d9819f1e51 0x3c5e56b81e10a26 0x2682793c34f1649 0x1447214f2991b2) (w 0x1ac4723850f044a 0x1a4c43f4e4395ae 0x2afa7a8c3d71e9f 0x3bea7a9c0b7053e)) (q (w 0x12dc6db8025016a 0x22844b08f291ea6 0x2b5c0f086931e2a 0x3d3e2ca8f4e9e53) (w 0x3c9c7a882131e52 0x1a4c4d44f179e2e 0x290a7a8c34f1e53 0xe041da813900fa))) (q (q (w 0x14dc5cb4f5595ae 0x2b8c2de85bb09e2 0x1c743ba87c307ea 0x290c39289b7033e) (w 0x47409c83b103b2 0x2b540f083811eaa 0x236c4ce895315ae 0x229410981771106)) (q (w 0xfd678b8f511e2e 0x3c5c1fa8f271e51 0x1ce08880731e86 0x296a1fac29b09ad) (w 0xd3c54d44d780e6 0x23346ba4a5b8a26 0x1ad445a827f032e 0xdfc0b1815b0272)))) (q (q (q (w 0x296c56b89390702 0x1cc26b81110426 0x1f471f8c6882b7 0x4e40bb88b503b2) (w 0x296c1c08b25023a 0x16544478ad703c2 0x56c4a0820710da 0x1ce088807309ae)) (q (w 0x3cc20adc03b1685 0x1a5c48344d785fe 0x231a52dc073119b 0x3af41c081970272) (w 0x1a4c4c54b9795ae 0x1cc5cb8e3f869e 0x1afa5cbc21314b6 0x19c40cf8a6d15c6))) (q (q (w 0x76435888c70e4a 0x4740b1813902ee 0x78471f8381164a 0x21dc1eb889915ae) (w 0x2e5c4c78935040e 0x1ce52d811100e6 0x4461dc840505dd 0x83452dc1e10ce9)) (q (w 0x14e441c4b979b7e 0x31d278bcaf70b76 0x31d2793c8811bba 0x3c9c2ca89ab1bb6) (w 0x17d44864c759e2e 0x3c9e1988f349e2f 0x20d2798c2f509f9 0x2c7e58f8829096e)))))) (q (q (q (q (q (w 0x927a1c46b1999 0x342477081770222 0x7845a58b9d013e 0x3b8613f85e68223) (w 0x1ad469c86030ffd 0x16f42dd8b1f0a62 0x3d4613f83829a73 0x19c435886af02c6)) (q (w 0x170472b83bd0d7e 0x2b5456b8c530ffe 0x34246af80249caf 0x67c0ed8407002e) (w 0x395c0bb83af1e26 0x1f3c3e289d914da 0x2b5c10681e11a72 0xd3c1048f4f15aa))) (q (q (w 0x37aa69cc34f1e52 0x58c09c86b504fe 0x34e41c0837f150e 0x2e5c56a8ad7150a) (w 0xd3c5054d3980e6 0xeec14f82209abf 0x7646848177004a 0x31d43e789d903ba)) (q (w 0x37ae1c0811d06fe 0x37aa5a7c17f169d 0x34e46af83810272 0x2b5c106820903c2) (w 0x332269cc073172e 0xe041db83b50272 0x2b5c69c8e591e5a 0x268a664c073172e)))) (q (q (q (w 0x17f47404d398a72 0x233272bc5c30bc2 0xa6c7404f139992 0x1ad413f80129e53) (w 0x3b7415283ba9e5b 0x4e44638a8b077a 0x3cb44c68ad70702 0x2a1c0b18139118e)) (q (w 0x2b5c71f838106fe 0x33244c388991e26 0x1ce0f080730412 0x258a664c5fd0bc9) (w 0x12fc3c14edd8a72 0x1a5c79f88fc9e27 0x296c103814703c2 0x296e6df89fb14ce))) (q (q (w 0x3cb60e181bd076d 0x2f5a7a7c50d1c8d 0x1abc0b1838304fe 0x3d3c34d8d350d62) (w 0x6f40e183b914b6 0x2f5e52d8d5f00e6 0xe0c13f83f50ffd 0x1a6c69a86af02c6)) (q (w 0x3d3c35885070b5e 0x2f5c2d5857114b6 0x357c52d450780e6 0x15cc59245078a0e) (w 0x141c2d7cf2d0b56 0x58c729450780e6 0x3d3c6af86b115aa 0x8242d5857318a6))))) (q (q (q (q (w 0x296e2838b9700e6 0x4e472c8a6f1bd5 0xe041bf83b702c6 0x15cc56b8c5314b6) (w 0x8241068b970b56 0x141e03981e10a0e 0x296e34b8e3f120d 0x16be03985af0a0e)) (q (w 0xf6c74087191199 0x15cc52d83bb076e 0x141c2d782090b56 0x12e44ab407380e6) (w 0x141e2dd85bf0b0e 0x10c22d7c0730429 0xccc32947198c0a 0x2e5e18c82ee94b7))) (q (q (w 0x28146584bd78526 0x2bec12986b50d5e 0x2f5c56a87ff063e 0x1e7622f879c84a7) (w 0x31426f5c697108d 0x3cb628985b30336 0x1abc658866318e1 0x1ffc2fe85130d6a)) (q (w 0x222a796cad51e5a 0x296c6fb4da39b46 0x32c42ad866308be 0x17f435a86af0a12) (w 0x3cb41f083ad0ffe 0x16bc2898ad500e6 0x2bf466188468b5f 0x2bf612387bc94b7)))) (q (q (q (w 0x20fa661c8c10321 0x49e2898e7d024e 0x1cc10885af13f5 0x94e7a982528b5f) (w 0x376435a85091c8d 0xe4c66d4f2d8bea 0x2e40a18d2a9e9f 0x8e2129c34d04a6)) (q (w 0x3cb44d04f53872e 0xd3c3e185bf096e 0x3d5e05a81dc9eab 0x26dc4508f59824a) (w 0x78401289611eaa 0x8527aac34f0d26 0x1f8c42d8f5504a6 0x1cc2d7834f0d26))) (q (q (w 0x94417842538a26 0x1a344cd4f55863e 0xd3c1298a0a9eb7 0x4c73442538b5e) (w 0x6f415a83568b5f 0x26a734c3e50326 0x4408a81cd0c56 0xad43688357058a)) (q (w 0x2f8408081708137 0x1ac4541868306ae 0x3d7675887ff00a6 0x6827afc05302e1) (w 0x24327b0c0150026 0x313478a4f638602 0x3d9e1a78f6595ae 0x4a7b4c6330ca1)))))))) (q (q (q (q (q (q (q (w 0x3db65458f6b87c6 0x18c21886310da1 0x1ac435a86830c02 0x3dc61f18e809edf) (w 0x2ba47b9c37105c1 0x1f3c3bf8a611eeb 0x3dde05382ff1dda 0x1c4609986d70e21)) (q (w 0x20d27bcc6251345 0x17040074f7b8c4a 0x38461f18e109efb 0x265a5a7c589169d) (w 0xccc61b4f7f959e 0x3e0e18089889f03 0x6342a085451e25 0x28a40ed85bb0b7a))) (q (q (w 0x1df40968129136e 0x29c5848ead0eea 0x26e04d83b69e27 0x33842d083e50336) (w 0xef415a4f858426 0x1fbc3bf8a6b0802 0x2a0c2f485590c7e 0x19f430d85d30d5e)) (q (w 0x215c2b983b89f0f 0x3e1a7c4c3e3058a 0xb146464f878602 0x18ac6398f5c991b) (w 0x1cc10385d30c5a 0x3d745678c729f17 0x2f041f1856f0b3a 0xf8c628456f9b36)))) (q (q (q (w 0x3e3623a857e98a3 0x156456a8c7314d6 0x6740848c511eba 0x81c7c5856f06ae) (w 0x1cc28985b31f0a 0x191c14180dc8213 0x3d7c35a8a59006e 0x1a0c08d8c7300a6)) (q (w 0x67404e86cf0b5e 0xed41db8a8b0ae6 0x38442e985130b66 0x1b147a3456f8c56) (w 0x81c2e9862b0ade 0x1cc28985b31f0a 0x15cc1db456f8212 0x19b45e04f478da2))) (q (q (w 0xccc327466d8cfa 0x265c6ae4f8b8c06 0x384c2d786129abb 0x15bc3368f2a9f1f) (w 0x1cc28985b30212 0x15be1f18d3a8213 0x16f269dc62512bd 0x16041448f91951a)) (q (w 0x30da7c9c6d10772 0x3b7c31a4f95895a 0xee43dc82bf0d06 0x383a31ac3e30ade) (w 0x3c8c7c54e0f87c6 0x3e662b98e0e9f2f 0x15645354f9b8c6a 0x1836306857e9f3b))))) (q (q (q (q (w 0x1b3c1db86d1048a 0x33842d083e50336 0x3e8625b890c9f3f 0x27aa7d1c8d50e51) (w 0x3e9618084b70a56 0x1832084c10913f5 0x1b3c15a86d1162e 0x33842d083e50336)) (q (w 0x10c43028e6c8c1b 0x1ac4341862b0c5a 0x15fa670cad50d6a 0x1ffc12b8221033e) (w 0x29ac2768637092a 0x155c63983810706 0x3e1c67081630ab2 0x2b5c56a851303c2))) (q (q (w 0x2eaa24ac0251a76 0x3df43d94bab8602 0x76c3948adb1756 0x2b5c56a8177033e) (w 0xb6c3f74ce1816a 0x34ee05a83011756 0x1eca58bcb170afd 0x1ffc2e08d3b054a)) (q (w 0x2b5467083b9076e 0x23ba670c61b15ae 0x1ad43588d690c0a 0x18b4670862b18e6) (w 0x1254477c62515aa 0x38e224ac02503c2 0x1abc0b1838304fe 0x12541f186c50d62)))) (q (q (q (w 0xa64691449595aa 0x18140b887ff0272 0x31cc21886b500aa 0x14341dc811b15aa) (w 0x1b347a385730b3a 0x2b5c3068ce18da2 0x11ec30a4fa78a26 0x170445d82a51f53)) (q (w 0x16fa7d5cad71cda 0x2b6c51486451752 0x12dc200877b0efa 0x2f743d94ba98602) (w 0x1eca7d6c19f075e 0xeb43ff85c11f52 0x227c05a8fad1896 0xdfa7d6cad715aa))) (q (q (w 0x3c0098faf8442 0x3eb47c58fb18ffe 0xef41f18fab1752 0x2b540f084951f4e) (w 0x3df224ac02515ae 0x17ac45a4f8b95aa 0x3eae56b862d1f16 0x14c42f48c3f1275)) (q (w 0x35d435886af1f2e 0x186c7d583e30d8a 0xeb47d44fab95aa 0x3e2c45a819f1896) (w 0x355c7d58fa707c6 0x78424a888f125e 0x231a24ac02515ae 0x2b5c7c58fab8bd6)))))) (q (q (q (q (q (w 0x3ecc3168ce09f67 0xc0469b4ce195ae 0xef47b88f971312 0x24d44ac80b519c2) (w 0x2b540f084951132 0x42456b860d0426 0x1cc01285130b66 0x193e791864e892b)) (q (w 0x1ffc1a7856f1ae5 0x293a2b7ca7b076e 0x3386216842f0b52 0x8940288de901b9) (w 0x38c43438427099a 0x384416886370596 0x1b3c56b82c51c1e 0x38ec11d4fb38da2))) (q (q (w 0x3ed61c083830ffe 0x22ec69d86250f65 0x3ecc7da81390f2a 0x15cc0cf86d10c36) (w 0x22ea7daca7b15ae 0x34ec3d94fb7854a 0x35cc30d82a50f2a 0x15bc2e08fb70c4a)) (q (w 0xee41db834f1ae6 0x3ed656b80251f6a 0xebc5ee82270c31 0xec60cf857d0762) (w 0x29fc7dcc0b51895 0xd3c71b83bb1f6e 0x3ede56b851303c2 0x7847da83b11416)))) (q (q (q (w 0x3ed656b8073004a 0x38dc3ff862d1ae5 0x17ac45a85c117ba 0x17922f5c93915ae) (w 0x96421385e9087e 0x15fc49d84ed187e 0x11ec30d86c90c4a 0x17041d688b51f52)) (q (w 0xec46ba8fb91f6e 0x24fc29c85eb07c6 0x7847da888f125e 0x3e7c10980250a26) (w 0x2b5c5428073092a 0x67c7d945eb8212 0x15be11f856f0ae6 0x15bc74085c11f55))) (q (q (w 0x261c729456f95ae 0x26243128fa88d93 0x1b2408e8a1d0602 0x17047dc88c7075a) (w 0xef41f18f710762 0x24d44ac80b50ade 0x78456b85eb1132 0x3e7c1098109004a)) (q (w 0x4265428073092a 0x140c34486650a3d 0x11a402b80350a5e 0x1ac450c823f02e2) (w 0x75a01ac5b30aaa 0x5c45d85870972 0x290c51a88c70f2a 0x16cc01a811d0276))))) (q (q (q (q (w 0xf840cb81930372 0x7841098d090336 0x36da01ac177073e 0x2bfa0dccbab0f96) (w 0x25820ebcdb70f96 0x36da1d8c9010d2a 0x762234c4b71946 0xf5c2528c6906e6)) (q (w 0x224c480892f10e2 0x3c0c1ab449592ca 0x147e1da8d111c3e 0x41c09b85d70a5d) (w 0xb3c03f86130342 0x81c14d851f15ca 0x16cc2aa8a190d62 0x76a2b7c025006a))) (q (q (w 0x165405a85eb98d2 0x25d444a887307ae 0x16c44b4893112aa 0x5dc01a82070ade) (w 0xd6012810903c2 0x25f22b7cf771e89 0x16f432289a50b0e 0x1d3c4e48a290fca)) (q (w 0x9458f89b105be 0x20ec2c3882c8f97 0x84c01a8c9e946b 0x21c40bf84949947) (w 0x11a224ace6b1126 0xf5c6344f458602 0x2d468a89a51eef 0x3d144be889f10fa)))) (q (q (q (w 0x3ed62878be09f67 0x5c4396c72d0f9d 0x78425680d70b7a 0x24ec7878d1481af) (w 0x223c4998d5710da 0x1254787c5f51f66 0x28642f4802503c2 0x81c2aa86b10ce2)) (q (w 0xf5c5f28d149f67 0x25dc4ac8877016a 0x3ecc4c78899126a 0x2b8c2aa86b10ce2) (w 0x81c01281e10b66 0x25bc6d5865097cb 0x17a47da8f4501ae 0x81c0f086b50d62))) (q (q (w 0x25ba06bc895016a 0x330417a830118ba 0x165406b85310aae 0x24c44aa897510e6) (w 0x389c5f285b112d2 0xd46518207164a 0xd612180250212 0x9458f89b11f21)) (q (w 0x155e6d088a481af 0x1dd44e4837905c1 0x28b625c8a2c964b 0x2f9643e83d71349) (w 0x328e43e817f12f9 0x36866db8a2b13d5 0x2404497856f1051 0x15be73589651126))))))) (q (q (q (q (q (q (w 0x1f0c2de85f5163d 0xdcc4864dab936e 0x12b45f186509f23 0x20263e188090b7a) (w 0x2f8e25c83731041 0x188445586d30fb5 0x1afc35d837307aa 0x14bc281843108fe)) (q (w 0x1ac219802914da 0x129c25487c50826 0x20245528be30b7a 0x2374076811d0ce2) (w 0x3e443018601066e 0x76c2f48f451d62 0x140e0128dab03ba 0x9458f89b11d51))) (q (q (w 0x1ffc2d783ba8c43 0x140c31086030fb7 0x3ac46d581db02ee 0x140c599889e8a07) (w 0x15bc2f48d091e8a 0x1bd43d84503804a 0x1f0c2a582671b82 0x11143ff87010f42)) (q (w 0xed439489b709ee 0x6ec0ed87d117be 0x188625c81e102ee 0x7041428e4f09ad) (w 0xeec1dc87ff077a 0xbfc0f081470c42 0x1f2c30185ae8383 0x28d42ab81c10512)))) (q (q (q (w 0x3ac4684869b0a06 0x15bc2f485550d62 0x70601281e11432 0x15540e08bb31ae9) (w 0x70601a81090b66 0x27645748a3b05c1 0x140e17f877f14c2 0x1634310c4450f5d)) (q (w 0x12a42de85bf0906 0x140c3d287cf094e 0x225441587cb8972 0x24c44aa890312ea) (w 0x7042d8894512d6 0x1a6c08481e1028e 0x3a020e0c0251a12 0x7044b485551766))) (q (q (w 0x70610980350212 0x155435886710929 0x28642f48f0e892b 0x12562d98ae3092a) (w 0x1ad42f48f451565 0xc043c448098b2a 0x20242988cc105ea 0x2554439880992ea)) (q (w 0x125624a85b11262 0x1a544c58a6f1cad 0x12544b489070aaa 0x78401a81c1040e) (w 0x3c4a01ac0250212 0x256c4148587071e 0x24bc4b189431172 0x39ac4b288931202))))) (q (q (q (q (w 0xee44ec8af08383 0x35c2de82890f9e 0x1a4441c40d7963e 0x28ea537c4b91477) (w 0x29bc2de87cf0a06 0x129c1448f4294df 0x243c5308aa505be 0x16f434687cf0f86)) (q (w 0x208448884b905fe 0x2cce6848a8114de 0x26045f1c6911209 0x244a727c5871b57) (w 0x2ccc72789ab0d22 0x16cc54c81c1152e 0x16c44ff41c183c2 0x1e0a0e0c1c11667))) (q (q (w 0x5e40bd812d095e 0x28a40ed81dd0b7a 0x1df42a08545136e 0x16545cf87838eea) (w 0x299443980b516c2 0x240c4ba889512e6 0x25ac45e893112aa 0x4a402e4e4f928a)) (q (w 0x26dc0ed81d90162 0xe3c0bf8b610eea 0x258c4a188b910e2 0x25944498901125e) (w 0x1e0c5b0405d9cd6 0x251c43a838f173e 0x1e0e4c089791182 0x29b43ba87c316cd)))) (q (q (q (w 0x345434a8725136e 0x2d44a8888107ae 0x1e0e05a87830d22 0x24445b0c3d70d3d) (w 0x1aa23c1c78310d2 0xbec354c3cf095e 0x2e1c2de85bb05ee 0x1dd43e1840313a6)) (q (w 0x220c1c78d15136e 0x236c4d589831226 0x2d43c18953133a 0x228c5b088608f07) (w 0x2a5c3c189d3914a 0x393c2d88ae300ba 0x7041038a9900bb 0x4240f08147006a))) (q (q (w 0x3e142d94035804a 0x19f45df41c1806a 0x393e34a89610f07 0x2c7c4af8d1301ad) (w 0xbfc28187ef1c9e 0x224c480892f1052 0xf940128d0903c2 0x12e42818cc49a27)) (q (w 0x1a543c188369c9f 0x9ac3974e579c9e 0xb7c1708361055a 0x1dfc5308ae90802) (w 0x12e417f85bd0f9e 0x3aa648488ab1042 0x395e0128e5701ad 0xe1c787c2ad0e5d)))))) (q (q (q (q (q (w 0x2ba477c840105be 0x16f43e7877f14c2 0x226c40c84b905fe 0xe7c7548e57110a) (w 0x395e0128d090d6e 0x5dc31a8c971ae9 0x16f43e789d903b6 0x223c41280d70972)) (q (w 0x946848eb11cae 0x108c34a89949caf 0x13dc222854b0f62 0x12a42df84130906) (w 0x140c3d287cf094e 0x26c1dc44f78972 0x1c6450c409b87ca 0x38441da85af0c56))) (q (q (w 0x1b44341809b1cd2 0x344c72b85810d9e 0x3ac410981a507ca 0xd40f081c10aaa) (w 0xe7c5378ea88383 0x9454b81a50d6e 0x20645168b0894df 0x29bc447888b1146)) (q (w 0x28b60128a571a12 0x3de2537c9790b2d 0x140c3f78bab0d22 0x3e947bd4d138c36) (w 0x1b446898839071e 0x2eac6ea4d138b02 0x3c3a6eac61b0fde 0x100416f8399072a)))) (q (q (q (w 0x2ba63bf8a6115d2 0x208448882ff1baa 0x1adc68989091156 0x2a0454b85810da2) (w 0x6941f28a57145a 0xe7c0f082131a12 0x70601a81c1004a 0x1e0e34a87831315)) (q (w 0x1e0c4c48b391e09 0x256405585030fde 0x18cc7404783905e 0x1e0a516c9871e46) (w 0x24d401281e10aaa 0x7044b48899120e 0x1dd23c1c0350212 0x263458489e193c2))) (q (q (w 0x84c44c83e50f06 0x241c41780ab05fe 0x7840e0893512b2 0x22fa0e0c035004a) (w 0x1e0e4b68f971f36 0x4b41b78a611d25 0x16f474787cf0252 0x186c7d14d13896e)) (q (w 0x16040d686d103b6 0xe1c1c584011a26 0x12dc05a8fa50a56 0x17a42f2452b8602) (w 0x12a432282470866 0x27245528adb05c2 0xef420087750ef6 0x25bc25b83010a56))))) (q (q (q (q (w 0x225443980b50f06 0x24c44aa89030b66 0x344e4a2896b117a 0x18fa72bcc8d1c21) (w 0x3a4e30d8e699672 0xec62aa8a830761 0x18b414d851f0d99 0x4dc07c8f5e8a3f)) (q (w 0xed41db81a10b5e 0x15542d88f5d1516 0x160472b86d081f3 0x286454185e91e8a) (w 0x13242d44e578aaa 0x147c07c4ea98ca2 0x147e2d88ce101f3 0x2b6c77ccb390c89))) (q (q (w 0x12dc18084010ef6 0x243434a89a09e1f 0x16bc7b083ba9e27 0x3d0e34a893c9e47) (w 0x180c7898f0f11fa 0x3d745418f231432 0xec428f83bd07c6 0x344c2d8855519c2)) (q (w 0x3e21d8c20703c2 0x3e0a07cc5b1130e 0xef47b884011f2e 0x26dc3ba898701f2) (w 0x22642d88acd03b6 0x24d44ac8899016a 0x81c0f083b112d2 0xcb47908e0e81f3)))) (q (q (q (w 0x278420143b18c66 0x27862578f1c8a3f 0x2e1c2de85bb1c46 0x1df44db8a2903b6) (w 0x3c843684f0f8eea 0x25bc28f82f50c4a 0x25b44b589450a56 0x9405a8903117a)) (q (w 0x164c2c7878c9e27 0x16f44f085ba9e3b 0x4b47118f1d13c3 0x28a40ee81db170e) (w 0xffc3ba877d136e 0x21cc05a8f13077a 0x25cc53285b3112a 0x25a449889551206))) (q (q (w 0x944a2896b117a 0x388e7ca85bc94cb 0x266446b852b1101 0x14ae7d2838f12a2) (w 0x244468a89b70d4d 0xc04295890510d2 0x16ea295c0b5096e 0xffc5c385bd0d52)) (q (w 0x1dd43e182f705f6 0x16241c789b70a3e 0x233c4c889a303b6 0x24344a68ca312fa) (w 0x3aa2353c0b510fa 0x1ee43198e0f0a1a 0x1b3426489d48d53 0x3aa63128c370da2))))))))) (q (q (q (q (q (q (q (q (w 0xe3c28f8f1385ea 0x1aa619686a89e43 0x3aa47aec3331bf9 0x9405a8f210d52) (w 0xccc66e4f218b62 0x1a9c3548f211d52 0x2a0401285b10a56 0x3aa41998d748a57)) (q (w 0x1f0c6db893b0d52 0x24cc2c48d15136e 0x14ac436888f1aae 0x2eaa295c0250b62) (w 0x2a9456d8d551662 0x26ec3ba877b0512 0x1a9e05a83010802 0x268c0ed838f17d1))) (q (q (w 0x2912354c90d1946 0xbdc2598b31895e 0x16f42dd836309f6 0x1f0c0da83ff0802) (w 0x1c944db871d0eea 0x16240bf8d1504ce 0x235c44089811bfa 0x2fa605a89511332)) (q (w 0xd8c27d82f71661 0x10045c385bd0b76 0x1dd43e181b507fe 0x99c39289b70e3a) (w 0x33742c48d1502fe 0x22ac47f890510d2 0x2d45f486911212 0x28a46dc8e2286c7)))) (q (q (q (w 0xffc6d0877d113e 0x225c430838f0b12 0xd8e1b1888b1146 0x16f449d84ad1f01) (w 0x16244db87c31b6e 0x355c4998d751a2a 0xf8c1b1886d111e 0x942d8852b077a)) (q (w 0xef4789898886c7 0x1dd41ff89eb0806 0x5fc05a81db136e 0x21dc44c8a7112ee) (w 0x16c452b8363126a 0x70410380f914ca 0x4240f08025006a 0x2c7c322895e806b))) (q (q (w 0xf8464d8e471ede 0xb6c13f87ef0ffe 0x224c35883830bd2 0x286417f82131a12) (w 0x20a47068555027a 0x7844aa8959125e 0x9401a8ad50212 0x7062c085bc81f3)) (q (w 0x252c7dc8f1f0f9e 0x7842d988950336 0x84c05589690972 0x391a295c9311056) (w 0x38342aa86b11936 0xd4084852b14cb 0x16ca07cc0f9004a 0x14ae56b82130c1a))))) (q (q (q (q (w 0x326c277c4ef1931 0x4f450c834f0706 0x29c62d88e0d0aaa 0xd456b80f90a56) (w 0x14ae2988c7681f3 0x1e22598ce371da1 0x784404478985ea 0x9410388731262)) (q (w 0x1b442b98f929013 0x34ec18083bd0c36 0x1e0c4b784b71752 0x16cc44a80b51012) (w 0x7844b4893112aa 0x3e401a8109004a 0x3e601a8ad714e2 0x1f3c3c1cd1b0705))) (q (q (w 0x2b5c5988fb89013 0x25cc3468971069e 0x2e1c4f04a71804a 0xe6416d86e10f9e) (w 0xef41e783d30a3e 0x9c17049e1816a 0x28743ba8f0f1392 0x278605a89e10802)) (q (w 0x1b843e18b871e39 0x147c0ed8399136e 0xef41e783d3035a 0x1b7c78e4b31816a) (w 0x2e1c076817b004e 0x272451481db05c2 0x28743ba877d136e 0x2cc605a8b310802)))) (q (q (q (w 0x25542d98a711129 0x3e4084803503c2 0xef4352851e97d3 0x252c3e785070d3e) (w 0x224c4b282ff0b0e 0x16c44b188291cd6 0x161c6624d1b9a12 0x228c4c084b91296)) (q (w 0x16ea662c9ab1072 0x36e616d87cf0d4a 0x28a42de869f1bb5 0x147c20183bd0efa) (w 0xb8a6dccd091b72 0x294c3a48289048e 0x20da3a4c34f1c62 0xfe43a48e238d1a))) (q (q (w 0xbfc41d869f077a 0x94684813d1b72 0x3b42b18cc28e93 0x26ec4db806d03b6) (w 0x2b141de87750052 0x1044352851f0806 0x1f3c25484a70b7e 0x12e417f894b0f4a)) (q (w 0x16c41cf8749146a 0x331460080251a12 0x9468485b11a36 0x65c0c9822080db) (w 0xd3c5298ebd04c6 0x1b44c6868d1316 0x3832036c1a5027a 0x1a344b08749869e)))))) (q (q (q (q (q (w 0x1eba662c9631987 0x16fc22284830b06 0x1f3c25484a70b7a 0x260425c894b0f4a) (w 0x26644c688391146 0x12e47bd47af92a2 0x1f3c1a785bd1ae6 0x388a68dc2db1c1a)) (q (w 0x35c31d8d1b05fe 0x946848cc50e92 0x45c0208bfa9a37 0x2c44343852f084e) (w 0x4f47068383048a 0x1d2468d85810d9e 0xbfc574404187ca 0x1060208c00848b))) (q (q (w 0x1d24574c68d1315 0x33143d780411623 0xd40f0814700da 0x342410985b101f2) (w 0x106084802517d2 0x2a4a036c43317a9 0x42649f8381069e 0x2fa409e80f90082)) (q (w 0x2d844b24041806a 0x2b8c4ac896310e2 0x19645b34a938b62 0x1dd43e18c0b0d7e) (w 0x1c944db8aab14da 0x260444083d71a2a 0x2b8c4a8898d1356 0x2d9e346887e96c3)))) (q (q (q (w 0x26a25eac69f07ae 0x1d245748bd50d1a 0x16c457180b516c2 0x2f544e9889897ab) (w 0x274e2d88ae31526 0x3de4328832d1eb9 0x16f46db84ad1346 0x162468a89b70f86)) (q (w 0x2d44c689811102 0x9fc6c94a93804a 0xf8c1c087ff0706 0xbd4180897d1d52) (w 0x23044a3887513c2 0x27825eacce112f2 0x253c4ca89a11e26 0x1f0c3468db711a6))) (q (q (w 0x2d45b38d15136e 0x1a346c989a093c3 0x1ffc1c1827f04f6 0xef41f186a70702) (w 0x27866708bd513c2 0xc044be8e0f1ca5 0x23044a388751662 0x1d244f0858112f2)) (q (w 0x2cc62d8813d19c2 0x2784598858916cd 0x27862d88749027a 0x16c4549874915d2) (w 0x2b4c1c14a93804a 0x1a344504ad38666 0x331454988a30e92 0x3e401281e113a6))))) (q (q (q (q (w 0x104103803517d2 0x3e45f4813d0212 0x4c426b4035806a 0x241c417891f078a) (w 0xf5c46c4041931e 0x3e6495886b124a 0x10601186750081 0x8c0f086751199)) (q (w 0x42601a80231b7e 0x244a549c69711f5 0x2eb2598c6971e7e 0x9243708f1d0bea) (w 0x248448b88af15a2 0x15d478489a08493 0x2eb60758a4896cf 0xbd4180869316cd))) (q (q (w 0x76c4db87750802 0x21a405a83c302fa 0x2a4c34b89011116 0x940f081471662) (w 0x8c08488cd040e 0xd401189fb006a 0x20244e5410994ba 0xae2404c53102c6)) (q (w 0x24ac26b81dd07a2 0x249c4e58a830a32 0x223440486931df6 0xbfc48c84b90156) (w 0x8c01281e11046 0x248448b88af0212 0x23e45c849fb806a 0x145c37387a30952)))) (q (q (q (w 0x2d41708ea70e9e 0x249228bc5330a6e 0x145c17a830118ba 0x22dc123827f188a) (w 0x1ad43588a830d06 0x22bc56a80250a62 0x3c7228bc921122e 0x23e44e585bb0966)) (q (w 0x29ca5b3c6e71452 0xb841e783d304d6 0x1d3c3be84010806 0xf5c5d480f89723) (w 0x3e6435892b0b2a 0x37645c883011249 0x3e428b867d16ce 0x246405a8693124e))) (q (q (w 0x27ec103886b111a 0x51c45789171242 0xd4011802503c2 0x3e6084869b06d6) (w 0x31a419f89f316f9 0x14646548aac93f7 0xae435a81dd0bd2 0x236c41d8ddb1012)) (q (w 0xf141df8953133a 0x202668481e11a6e 0x11645b58dd70e15 0x202640482f51652) (w 0x28a42ca8b6d16f9 0x1df44b28871136e 0x34dc20080b50eea 0x16542dc4b6d9582))))))) (q (q (q (q (q (q (w 0x2f564b2887112be 0x353c2f5c5950bd5 0x3cda5f4c87d134a 0x2fee4db87c318d2) (w 0x331656a88cb10fd 0x2ab44d484591775 0x2b045fd8cc50b2a 0x346e77d89ca998b)) (q (w 0x77428c8b6b095a 0x2b043498be9198a 0xc045ea80b505ea 0x20241038b6d96da) (w 0x346a404c02503c2 0x12e415c81dd0a32 0x234c4a7899517ab 0xefc15a8961106e))) (q (q (w 0x342469b8693077a 0x1aac42b87fe97d3 0x15641c08e6f0c06 0xbd45948c7702c6) (w 0x78410985a117d2 0x202401285b315aa 0xd4011810901f2 0x1d941b28b7c90af)) (q (w 0xf0c2008775136e 0x2a0a1b2c8711a9a 0xef456182b51f3a 0xd9405a8d370d26) (w 0x232c4b0436595aa 0x2d44af86930ecb 0x331618082f515aa 0xcfc4d085c31539)))) (q (q (q (w 0x1c943b383a70d26 0x21f46a783c303b6 0xbd41808cc51e12 0x215c1038cc586ca) (w 0x940f085b31012 0x3e408480350046 0x20263498b9481f3 0x215e4ab818510e1)) (q (w 0xd401180f91011 0xffc1ad8a7281f3 0x26dc3b38775074e 0x21dc0be81db0e4a) (w 0xbfc17d882f040e 0x51c1e28d3705ee 0x23144c2836b03c2 0xef46cc898a9a37))) (q (q (w 0x84c17f8d370d26 0x366656a81e1105e 0xbd41808f091311 0x81c43b83c31a6e) (w 0x2d468d898f1b32 0x8c01281e112b2 0x3e448f81090d36 0x3e607c8899006a)) (q (w 0x22da19bc283066d 0x23a41704d1b84b2 0x1f3c474ca6113b2 0x81c41184b91396) (w 0x2d40f08cc110d6 0x272c12287ce9983 0x208c10984b9034a 0x2d449088af03c2))))) (q (q (q (q (w 0x3c7408e8da89b33 0xe6412386e10706 0x100c17083cf07a6 0x2f544b143998802) (w 0x25444cc88d71072 0x34dc684868f077e 0x136a5eacd0903c2 0x29f40118bd505fe)) (q (w 0xd4012810901f2 0x36a6347888097ab 0x5f46d44db98786 0x10043ba89b703b6) (w 0x36fe05a8bd29b53 0xe9a6d4cdb91b52 0x375e1ff834b06b6 0x1c944db87670eea))) (q (q (w 0x1a3c440817d03b6 0xbdc17d8db91b7e 0x29f45ea82071b52 0x8c01281e1028e) (w 0x3e4084836b006a 0x3e453f80f914ea 0x28b44798e8081f3 0x2f56010894091e7)) (q (w 0x78441284b91575 0x2a0c5ea4db9926a 0xe0c1bf8163067e 0x1a4c170893d048e) (w 0x1d3449688b3126e 0x7840be81db0e52 0x12dc465893a97ab 0xbd449c8a9b1576)))) (q (q (q (w 0x36e4103886d17aa 0x940f0892f1aae 0x245449a81090046 0x8c464803501f2) (w 0x3e4447803501f2 0x30dc6148d2081f3 0x24aa084c6250c2a 0x393c2c384f71506)) (q (w 0x232634d891d028e 0xb84297806d0e9d 0xe0435882470a7e 0x232447d813d0706) (w 0xbfc2d885130aaa 0x2702036c9190972 0x161c66085bd0d4a 0x191449248c983c2))) (q (q (w 0x160429786a113ce 0x16f4493843308d6 0x1fbc34684a9094e 0x91429887a50f9e) (w 0x4f4464892b1b32 0x1b4494869111f6 0x247441182ff0972 0x78445789211232)) (q (w 0x84c0d28d090b62 0x1d343ba8f7480db 0xbfc39489b7048b 0x2404735882913ee) (w 0xf1435348c99a12 0x3a524e0c98312fa 0xf1426b837306f2 0x244a4f3c9051306)))))) (q (q (q (q (q (w 0x332c39489b7048a 0x12e417f89e70bee 0x393c54184f6848b 0x375436544f78d36) (w 0x1ca44ec82890f42 0x13dc48285f71d12 0x51c17f84b9048a 0xd061e2834089ef)) (q (w 0x20dc1a085751075 0x209c0c785f70d2a 0x232427b8821105a 0x1a6c68485b10a26) (w 0x14fc64c44f78aaa 0x383450c86b10706 0x13dc4f3c13d0d97 0x27da27bc0250aaa))) (q (q (w 0x39ac4148b091372 0x26e6684890112c6 0x120c537c54114dd 0x1f3c2538b871396) (w 0x251c72785030f4a 0x2c2625c8981120a 0x21c13686f30df5 0x33c17085bd091a)) (q (w 0x1c043a687c301a2 0x1ca44db828d0516 0x63c2fb8e890fa2 0x12e412286b71612) (w 0x28ec410424585fe 0x16c44dc824504db 0x1d3463642459a12 0xbfc4dcc7290de7)))) (q (q (q (w 0x3424735882913ee 0x3bdc34e89ca9477 0xa2c2c685911452 0x81431d869f0efa) (w 0x260c4e083c51a82 0x8164a389790972 0x16f44e5848d14dd 0x1f0c145c0cf170e)) (q (w 0x12e439489b70e02 0x28a4145469d928e 0xa2e4a384b90e06 0x1d3c20083a105bd) (w 0x1a740ed828b0efa 0xbfc4c082050d6e 0x8144dc85f6840b 0xf14509428b85fe))) (q (q (w 0x3484570469d8ece 0x20ec7bd8c290ca2 0xbd41808b290d3a 0x1d34346883718da) (w 0x20e42fb87250e52 0x4f451d828b105a 0x51c03684f7048a 0x9468485b103c2)) (q (w 0x3e410981a5006a 0x15d434a898a80db 0x27064c789070d3b 0x91c4e0813d0705) (w 0x241c09e8c6c9383 0x35044e0898d0d22 0x26dc3a6877505c2 0x20bc2fb82ff0e52))))) (q (q (q (q (w 0x1b448f895912ee 0xd401281e11a12 0x922036c0f90b62 0x1004156836106de) (w 0x92616f82e10806 0x9241b7c2f516d5 0x12b43ba87290e9a 0x34544db87c30b7a)) (q (w 0x3ddc61b892a8493 0x1a6c1248b9105ea 0x1b9c49088af028e 0x26dc3e185bd095a) (w 0xd8466f42499a2a 0xb7c2018401055a 0x1e344958c3705ea 0x92449485410e36))) (q (q (w 0x12b425784b3124a 0x1f0c2de85bb1b6e 0x1ca44db874d0eea 0x21ac05a8d8f1a2a) (w 0x245c4908919123a 0xb5c1d44249915e 0xb5e3be876b0802 0x13ec0738489198d)) (q (w 0x6dc4df85bd0b76 0x1c7c3738a29036a 0x21c41e1858905ae 0x22e44ad8e6b10ae) (w 0x2c405a80ad1286 0x197478340e78b62 0x16ec27980f30912 0x32e40db83a70b7a)))) (q (q (q (w 0x215c43883c30b12 0x16c4289895b1cd6 0x13ee2fa8a188913 0x21d41e186a712fa) (w 0x2aac4db87c30912 0x39dc392871d0ece 0x220a38dc5b101ce 0x1a5443f83410aea)) (q (w 0xd0634d886f10d2 0x19741b689090439 0x3cc17b82fb06ba 0x10041ff83a7036a) (w 0xd041e185891972 0x1c9455587670e3a 0x63c4f389b70eea 0x39c73b85550e36))) (q (q (w 0x2120dac5b1004a 0x16f40db828d095e 0xcfc37e8f1d0746 0xe547068cdb0dc2) (w 0xffc48282f705f6 0xf0c0be86910802 0x23044a38875170e 0x1c744c08e6b12f2)) (q (w 0x1f0c3ba87250ece 0x16c40738e77136e 0x1d9c38e8488836f 0x26dc3e187251556) (w 0x8762d880e71cee 0xa3643486911101 0x16f435482f51f29 0xf0c2c486a70802)))))))) (q (q (q (q (q (w 0x1f0c3ba805d051a 0x3b6a02ece77136e 0x2f2c1a0c5bb08da 0x160c3c5435d970e) (w 0xd765c3835d0b0a 0x336c1ca83bf07fd 0x21e4431888106ba 0xcfc70643a390de)) (q (w 0xe8c1e18489874e 0x87402e813d18da 0x1f0c0da81b7031e 0x1d9c555874d0eea) (w 0x39dc3928729136e 0x7840a3824901ce 0x16c42898035004a 0x1b410380c501f2))) (q (q (w 0xdb4706890681cf 0x1dd41d3833f07fe 0xf0c39289b70ece 0x25dc43b8acd0bee) (w 0x81c073891f12b2 0xd401281e100da 0x2282036c0f90b62 0x222a073c6951506)) (q (w 0x22942aa80e713ce 0x225c44984b91996 0x223401282ff0b62 0x6d660088a281cf) (w 0x22640f0881901ce 0x39e07c803500da 0x2ea450c85f5113d 0x6d443083c31126)))) (q (q (q (w 0x226444680e7040e 0xd401281e100da 0x3b846ba406d81f2 0x1a6c54a85c3138e) (w 0x25043d88ca70a96 0x16042c185870846 0x24dc3e885bd088a 0x12e45ef8433125a)) (q (w 0x84c25c84a708da 0x144c0f08147104a 0x24cc497888f126a 0x3ba466640e78b62) (w 0x1a3454a8b2101e6 0x108c3d8854b0d36 0x16f42dd84b309e6 0x16240c7892d126e))) (q (q (w 0x32e45e5846b08da 0x39c103886d0b12 0x1d9c55587a10f86 0x63c3928729136e) (w 0x24bc6ab893313ea 0x1b449a8915111e 0x9407c85130b62 0xd60a381e1006a)) (q (w 0x34da036c90914e5 0x29c17f80e783ea 0x3e612c8c5481e7 0x3d92109c1f50ce9) (w 0x312c079834f077a 0x940cd895503ea 0x255468488290426 0x16ea1b6c0250b66))))) (q (q (q (w 0x130c78e878b0a66 0xae43708239097e 0xae61e783d30716 0x21a45c886e71a29) (w 0x1aa60fa89091156 0x135c75687c30571 0x2d2c17f8131136e 0x342441488711202)) (q (w 0x25544a188b912b6 0xae61b6802503ea 0x1bc42618275009d 0x4bc36b80cf0196) (w 0x147c0bc81a902f6 0x1b9c1de81db03ba 0x1a6c5c880f30e06 0x250c4aa836b028e))) (q (q (w 0x9417f895b1172 0x1dd41cc40cb83ea 0x23e439489b70e9a 0x14e44e584c31e3a) (w 0x1f3c065896315ee 0x20a443882ff1296 0x250c45c895b1a12 0x941b682b912aa)) (w 0xcb83ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648783038509220282407),(4,14794586003383372562438),(7,125355869667463),(9,125355869667467),(10,125355869667475),(11,657604719695413264),(16,20771215915279992755492794126762762269),(17,117660630597718),(18,1425454),(22,128450951049373550557331463),(23,515043509127709532471063355532),(26,105564794527897),(32,41875022778305228305402149842394021919),(37,119311374540951),(46,12455106322806892967426584351508150006584163563765697974829070),(47,480499473145944359174848778923432426545168),(49,1139536064882999453),(50,117660227911766),(51,1135024766727962710),(54,3691695670703217920504174458716184),(57,1135009921240342615),(64,136355683942486),(77,5132066190361256717465180500598928),(78,1067447680156934282),(95,11678122127),(96,9335146994218279608473),(99,8892393620597372199057),(101,4340898697350068708442126160502815),(107,326702977529555810560582338858180713635854),(115,453115373227921807321883467790),(117,139104395567134),(120,52174511276858908223245567086349860904),(121,55311935208486548678107153),(122,127242468005662085500534803),(123,7969948290934929301640),(124,133603213631657),(129,1990686),(132,1139543208688435344),(135,136125575894832257351907518491613175422997),(136,708160040041841365378033704991),(147,819738700904062999),(165,47525417885100442990887960881211252750),(173,119311374540943),(178,16309133482),(200,1825580289944514897476308764278790),(218,2031646),(219,2765585073376398643291796645817460040105451536),(220,279807093454708262015361998880),(224,1585388571379499040),(232,128108339847318),(233,127558517203159),(235,34156139369260889183739936),(253,11806208973588706598929),(258,22655706291900148852827555154732661307536473989134),(265,6715263414508771090463),(267,80273610948643),(270,4361104331396695290291098256408607),(271,2900067),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(284,14905419600110310195234),(285,92918531571846),(286,95117554827398),(290,2765585077696207087898784359933445701965676568),(292,36225235799608773995927618080261537823),(293,2028404386284037923464322595741730),(294,1324087980348211239),(295,1324087979945549830),(297,76169411027717489888600151),(306,819750800968704134),(310,136351656837136),(325,185595546902259733698288111254256696770737758428864526),(326,136351656935452),(327,1342097980676988938),(328,1342104577746755594),(339,837765199746654346),(346,1139547611231649980),(350,7896044221049846505558),(363,1059696320886729280101571313679),(365,8782746403266620566089461848596494),(374,792376528217830102324822147098),(411,8597047526795563597968),(416,4516380040381677784912933399249190470139002912),(418,14020088509750865256508),(421,614054529363309102598229131288),(426,102266796662930),(427,133053122240658),(428,133053390676114),(430,4516380077766641104394520402734461919988809759),(433,2821381863449006470768126471806070015472033824),(434,189339823154711602318444313864992295457742024276705311),(436,517249969341432039186687935647780430217282),(439,136905372598321),(442,16616688732437931716369072554770653190),(465,2158012658710026208057310088755749180731469163049177571356),(472,76473450448209947418534033),(473,6936818042713054355603),(484,1085495067303846033),(506,112713499369645),(509,76473450484243692306800785),(510,19647258430254539801411598),(519,7890565458983839566541192421433358),(523,15838961803),(529,14794739153262386675778),(538,76473745663678469782593736),(539,1468220762355195910),(541,981896331680506002),(550,111234457600773036735569960),(552,100617059377302),(554,132506990280785),(556,16711753881),(557,15168250022),(558,9187527987487635800118),(559,16711819465),(564,34155991763780352463994912),(568,1486230763086635018),(569,133055269249110),(576,106394364519677170971017248),(580,94908609763942933796970522),(583,9298248970029465772060),(586,41875732662640146228857231525567389728),(594,37783211921949166198521888),(608,132504641470609),(616,16107839632),(617,117112015749264),(619,19647258389713345988182033),(620,817138956703450858333309304903),(621,136349106233360),(623,12470512451469814947858),(626,1099011914909573335),(629,136353804386393),(631,4908920070036438360630949676499090),(635,338956964228600464883213109444336033202207),(637,136905372655769),(638,1121528813937524912),(639,963853889651286094),(640,133605831188693),(641,1072075721095061590671534202894),(642,106114617516192),(643,106393515469506790379749393),(648,8929066404873044705419),(651,1551071828269016855827916720994236274821903350743955660829),(653,10551929462364255281166),(655,3813556014708317592197497857761294),(661,16712081497),(671,134704335896755),(680,1094478076094898349),(681,1026940026482163865),(683,1135026959375114270),(690,117570471175457090184601610),(695,343046002804008586580512262500598308790304),(698,139104933011638),(715,2515266406971510306941989988876316),(716,1139544312226996437),(725,138553297944732),(726,66497856896844568011686036),(727,125355869692072),(731,148570638399438489150583685134),(732,616566981956874076480680189984),(736,100616656593031),(739,26296350451642499535708185),(757,5050629505637752159707425436549134),(758,15235465271),(759,1094498968963268755),(760,7627077364375599745621268613234728),(761,1621361843598065704),(763,86441553765684210439553055),(767,10551785325185745502233),(771,1117024664151195814),(772,16309231817),(773,1085495068780265643),(774,76473745555579981345824914),(779,15168282794),(784,2434136767347830231678982065504280),(785,307042076661126502511570075692),(794,76473745654666869729501338),(796,1135039063399170220),(803,15906709713),(807,626472924403049033762774261913),(810,1094478076094898330),(819,170157800778040553344717729201773397532706),(822,9335174031210750632114),(826,6715263414508770820127),(828,13724918087124272185396),(829,13724936103172250435636),(832,9335156016812308332710),(834,9335169527061702738093),(835,136355885498580),(836,138554908754132),(837,138555110105300),(844,1837534626315943990),(846,1139547607136993335),(847,37783396411922745173442592),(851,279803768244499927495080149023),(852,2029580169203632927310978001126773447066845198),(867,1139543210836074669),(868,100616857895008),(869,75263602232826695399973014),(873,14351864145614343323654),(874,75263601827462591728287792),(875,14499438098204019736582),(876,14647012050793696149510),(877,14315123789751604543522),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,3023169),(883,3514655),(884,3547451),(885,3121439),(886,14499591230488700059682),(889,15680556703851521368078),(890,3285257),(891,3350793),(892,3219725),(895,3350797),(896,3481873),(897,3514641),(898,3547409),(899,14647165183078376472610),(900,123615100291544634567647238),(901,136905372827824),(902,3350805),(903,3186967),(904,1744450650320982378149293051691014),(906,3449113),(907,3547417),(908,9187528012779088347305),(910,3416349),(912,3547421),(913,3023135),(917,136905573982361),(918,1589853683737419790),(919,2515266397298923014271456770277404),(920,14499591248083033849922),(921,2434171432993476226266909538533430),(922,1819520227806462006),(923,3187043),(924,846779546028261515),(925,3186983),(927,3350823),(928,3186987),(929,111063225180314),(931,3350827),(932,1094492919501873305),(934,3481903),(936,34155991687194967395319822),(939,3350833),(940,67964488909674795449303759492183556130),(941,139104933011625),(942,1292586425543950368),(946,616566985757259173575883898958),(947,3416379),(950,53199119357155448965939336),(951,1089973376687399081),(952,3350845),(953,80273610948675),(959,3547457),(960,3187015),(961,15975704609030874193934),(962,14647165200672710262850),(963,3318091),(964,1121513962476322865),(965,14942313105852063088706),(966,15052993570294320398402),(967,80273610948709),(970,80273610948638),(971,133605025431686),(973,1089951383434608754),(974,75264229359069306633175180),(976,3481935),(977,3514703),(980,3187027),(983,22655706414417254538309207451680018773907431686158),(985,1080944184179867760),(986,34156139369243293977493518),(987,2842911),(988,1139544862318100653),(989,3514715),(990,15570616391),(991,132506319544525),(992,702641815480746012),(995,1121530463943147702),(997,766337574229008976385001608027861513278384783785831047182),(998,1116972981198831736),(1000,3579064710499651502097),(1005,1026923530921771162),(1006,277331515718200797126260490274),(1009,1089954680358510679),(1011,124259512172683),(1012,67132504457823135167041255073621753888),(1013,139101174358189),(1016,3416435),(1019,91284893901607603404111910),(1020,2842959),(1021,1292566082363998234),(1022,11585118278274758623261),(1023,125356339462312),(1024,3449209),(1025,11806208973589243494429),(1026,12282150951),(1027,133605831123122),(1028,712734),(1029,29319698112943136233275424),(1030,34155069322960886986653713),(1033,29319698112917294823981078),(1038,23879015370781403396653070),(1039,106115422879917),(1057,94569275523096),(1058,136905506873545),(1074,8296213655892576140887563882840074),(1075,8892393617299508699281),(1091,123617277192009961460531234),(1092,827035228849661836432723279902),(1107,96768768655499),(1108,136905372827856),(1110,601707171482019217629267410998),(1112,837749804301860922),(1114,864771402066083904),(1115,133053390708902),(1117,80273610948686),(1119,117659288272982),(1121,981864992377716826),(1123,80273610948704),(1124,35726694141823529331606988986419249183),(1125,75264598474123355301814417),(1126,12214599767),(1128,309519165813032273038830600224),(1130,1914091971287842864),(1132,616566981956874076480680198176),(1134,138550009200764),(1136,72846525406385929327067304),(1139,133606502015149),(1140,130872971697813208642609166),(1141,139104932790485),(1142,30226244894692669982834698),(1143,23112771405696194727667213424759199406242673319968),(1145,626472924402940914384824836192),(1147,132505111208081),(1148,8296213655892576140887563882962958),(1189,8782746403266620561577615816794126),(1238,783705507583754289),(1239,1639378441399271468),(1240,8855301942176215605295),(1241,12322934001327489499206),(1242,125359158403281),(1243,3383583),(1244,10589255339507685122062),(1245,19647258394225192691040270),(1246,1117024659184681049),(1247,10551947470165694996502),(1249,1292568830941724704),(1250,10551974489564368805902),(1251,16309354694),(1252,3383599),(1253,12986944725439260139551),(1254,2892063),(1255,29319698112917294823948302),(1256,9150666049830000328902),(1257,41875712437177296537726540074258391072),(1258,1103503419372044444),(1259,584376615431939793531317059724),(1260,3547423),(1261,102816082608270),(1262,103366643630123),(1263,6125995858831688525919073555701774),(1264,189336717106916263098644756708924116019383625312370719),(1265,100617059221639),(1266,100617059246215),(1267,9187451444436852465817),(1268,34156139261147557071765518),(1269,11806425149669892284448),(1270,8855419025868775497821),(1271,14206428078128464511811598),(1272,8855139778499468304443),(1273,12282380311),(1274,10551947470165694996494),(1275,86441775180659589822799886),(1276,62871706699349633019265160),(1277,338951646079199678191701676521015765884957),(1278,73451135710001848496013480),(1279,16644751542),(1280,1080956830509563958),(1281,9664208929),(1282,1094477525801844870),(1283,109962371203209),(1284,129753781756043),(1285,16644980823),(1286,1364608281359892494),(1287,871568124268244830591187165214),(1288,308306420716002846433253543688275952361873741141262368),(1290,139104396050640),(1291,127558516924591),(1292,136904768675993),(1293,1139547611231568050),(1294,19647258394216945615552526),(1295,851266649557827642),(1296,309521584070576447957808676896),(1297,1121530463808848073),(1298,963850593868234838),(1299,12765998174450513305626),(1300,3514721),(1301,2892097),(1302,9335174030111305572448),(1303,1139543209493758120),(1304,24181431311148993462222862),(1305,34156139337730741036646417),(1306,9298140877039728304144),(1307,3383643),(1308,29319845736440270149992480),(1309,35726714439102619034117273020721913887),(1310,1418650926796947470),(1311,851266649558089786),(1312,14020088512500852293692),(1313,1134987379708313724),(1314,2028448957264014187371642338213922),(1315,100617126535338),(1316,1139547611097038878),(1317,9135466937891663127740337780236323776850680823825),(1318,794830349495662835124685733920),(1319,16980418780),(1320,138555109851260),(1321,1094477526070509718),(1322,12214804558),(1323,16644489294),(1324,963870386218524806),(1325,1116992773347090489),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,869298093920985248),(1330,9298280527666880110745),(1331,138550679928919),(1332,100617260753046),(1333,1139536064883155144),(1334,3416445),(1336,337596499942854267898614958643076244176927),(1337,2434136757675242939008448914014232),(1338,16644751456),(1339,1026926830194925743),(1340,14315123807345938333762),(1341,16980418748),(1342,136353804664890),(1343,16644751390),(1344,16644489246),(1345,139104933011672),(1346,1785943),(1347,106115422896301),(1348,16309330098),(1349,103366643826827),(1350,1589797059895312398),(1351,102816149790886),(1352,129755929600175),(1353,102266795909178),(1354,136355683762240),(1355,136352328237120),(1356,16644489312),(1357,133055269830720),(1358,1139547611231699122),(1359,111230030526305587991805976),(1360,16309387434),(1361,19647258394225192422604814),(1362,3383631),(1363,2892111),(1364,29319698112943135964528654),(1365,3416411),(1366,1135044010932404336),(1367,2744607),(1368,24181431293125797785845774),(1369,1121524414682103894),(1370,1139543210634641553),(1371,1139543209829310624),(1372,16644874454),(1373,29319661219454985995280398),(1374,127556637876399),(1375,100617059385486),(1376,1134992872366907451),(1377,8929061886975671803965),(1378,19647110820264355939139598),(1379,2028466290842674116885172300431366),(1380,783706608773414958),(1381,66196252509633430609363084),(1382,981870487116439579),(1383,16309330130),(1384,14508844000472858901004302),(1385,8892267492867153510545),(1386,2040037),(1387,102816619372691),(1388,132505715417264),(1389,3481969),(1390,1914091971019407408),(1391,1441249191900184608),(1392,16309387466),(1393,138553096110173),(1394,13557538989),(1395,869298643206905886),(1396,16241336416),(1397,132504104607774),(1398,6494024117452704669832),(1399,123616834470152191827386402),(1400,1288114707726852110),(1401,9335137999114659856584),(1402,19647258443769736931311642),(1404,2028404384168011861222355525255174),(1405,128104850071694),(1406,15569838119),(1407,13577312604388730871887),(1408,6491118845475226862268143154495502),(1409,15167873163),(1410,1085497266260017296),(1411,15167774859),(1413,139104932995265),(1414,139104597450972),(1415,79170139185167),(1416,7932942225441008066656),(1417,103915594293390),(1418,11585073225236054728730),(1419,606663767379476818177538867346),(1420,139102986403949),(1421,139102985756733),(1422,132506990543049),(1423,131951059804241),(1425,8412557569159909957800),(1426,11843057419692470886414),(1427,8560226104488653357120),(1428,1080959577744744497),(1429,102266796662923),(1430,7084252354570109820987),(1431,1026942225639637192),(1432,5111783769271665679725228890259480),(1433,16644792502),(1434,792726454290940009),(1435,874060931337305936670510252112),(1436,16711876713),(1437,136903694622889),(1438,1094477526070542490),(1439,846779546028187787),(1440,12323469967616364896270),(1441,119311374540934),(1442,29319845722916825407553568),(1443,1099011914909311159),(1444,133603213631638),(1445,10551929453568162258958),(1446,1292586425544015904),(1447,29319808829410534100279318),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,1121523865732432041),(1451,1032515441575152628765896966170),(1452,14027399334),(1453,16376553682),(1454,15570878503),(1455,846779546028318867),(1456,41875712444595565273700229508111785998),(1457,1139540462862344379),(1458,1085497268139204777),(1459,39187627820238942663536384255086930921579285291022),(1460,109412682498185),(1461,136905372598448),(1462,1544941848663214629093355269278374854428264527584729235487),(1463,106115489833113),(1464,9297978704020017471542),(1465,1094495118525128843),(1466,8892375597952793968813),(1467,1292586425275514912),(1468,29319698112917294823981070),(1469,111230362982079015997546604),(1470,10551803340134145040406),(1471,12765709902292852490266),(1472,29319845736440270149648410),(1473,122406174417886809864421391),(1474,132506319249577),(1475,12987052816778052313120),(1476,1103515514603757734),(1477,106114214789265),(1478,1878069771875614780),(1479,106115422724249),(1480,4772522824638343840398824986836989585221943310),(1481,139101174210713),(1482,933918),(1483,788225053955334286),(1484,1585381974309830688),(1485,1094477525802115206),(1486,10551929453568162258970),(1487,37782510927659966457446429),(1488,2332724719933924086383570313297926),(1489,106115489833105),(1490,1508768004824694864),(1491,16712007769),(1492,616528295297547660582319415328),(1493,111225344855148633803726895),(1494,139104932995102),(1495,118209782268039),(1496,1017914133046411399),(1497,16711876777),(1498,37783212016548400826384464),(1499,136904365760681),(1500,116010960470195),(1501,133606233784520),(1502,127558517178568),(1503,136905574195416),(1504,1139547611231781084),(1505,1085492868750647441),(1506,15838306347),(1507,12282150963),(1508,62870046267194771252543623),(1509,12765561280205473407007),(1510,9298276039463033012434),(1511,1085497266528428203),(1512,129757540466892),(1513,16643711054),(1515,842269349196734606),(1516,10551893412126692425745),(1517,14352192925980401221638),(1518,12282380423),(1519,24181431293125797785845777),(1520,116560246309013),(1521,119858982232154),(1522,9298239962829606625341),(1523,114856845130878787506634812),(1524,23112771382551011358413485002610323004047722020895),(1525,132505111232685),(1526,1135040712867938506),(1527,1121529913046376658),(1528,792729753094414482),(1529,453113559839192391425502478367),(1530,297137347420983308888509530152),(1531,277331515718236839119298248748),(1532,277331515718236839119298248765),(1533,710653754063359447884152406048),(1534,8855306445777454497936),(1535,1085473625619144864),(1537,1288114707726852118),(1538,132506721845421),(1539,16711876725),(1540,34155991687204313848217632),(1541,12765709898993713274909),(1542,66498742345056558871937164),(1543,9335169527061367455956),(1544,1121529913046393045),(1545,1139543212178481356),(1546,29319845722916825407553565),(1547,100957333602311148436799560),(1548,8412557564211637756043),(1549,297137347420929252496962289698),(1550,11806353092076122865689),(1551,1139544311555875029),(1552,132506319397062),(1553,1661881594719895584),(1554,132506990485703),(1555,136904366022857),(1556,132506990485680),(1557,127557711364185),(1558,12322825909438941618190),(1559,127556637876393),(1560,12282306710),(1561,1715924790516842528),(1562,37783211944482009621430304),(1563,139104395854000),(1564,8560081976655523029137),(1565,1504313881341321230),(1566,13557440685),(1567,34156139369260888915304480),(1568,1139516821147566234),(1569,133606502277338),(1570,102266125484090),(1571,29319845686869884500394006),(1572,139104395927753),(1574,103366643654795),(1575,136904567341208),(1576,139100771688602),(1577,106115422855322),(1578,133603213631654),(1579,6936818041062713122950),(1580,1026942225773822109),(1581,132504104468625),(1582,75264524628591469214933137),(1583,247603725590029681966163705866),(1584,37782916796576830268604448),(1585,1085497266528592017),(1586,1044959370579132584),(1587,1139544862318362829),(1588,86749614598901636551639072),(1589,1026941125792456904),(1591,1121521666105204940),(1592,127558517203158),(1593,1121521666105114777),(1594,871585959133831136440144814112),(1595,16712081624),(1596,136905372664009),(1597,9335169527061703000269),(1598,16711876809),(1599,14020647011082119643196),(1600,114857140314784724117102651),(1601,139102986518701),(1602,7822288785896996495509),(1603,11806479192865622130720),(1604,11806479192865622065184),(1605,139102986395821),(1606,73148756690155549895319725),(1607,1089974476467519658),(1608,100067437764751),(1609,842273746773524627),(1610,136905372336209),(1611,136905372663977),(1613,1121514519010926745),(1614,7969754636150751019153),(1615,102815948316826),(1616,16712106153),(1617,8855419025868774957083),(1618,1139540462862180509),(1619,139102986281117),(1620,34155991763778151360233489),(1621,27808651491857247890653210),(1622,10551929440923711381518),(1623,76473745654662473696542925),(1624,138554908754137),(1625,1135044011537268953),(1626,75264192123264151119437841),(1627,963870386016665623),(1629,111230510447942460804562992),(1630,819708462857895969),(1631,1914123853098246158),(1633,7932942225441008066638),(1634,189339823154711602318444313882522531525921035608391711),(1636,136902486597798),(1637,309514329630138468605683433504),(1638,16309108906),(1639,14020088505352482938909),(1640,11806479223652350337056),(1641,114859759342597481028821024),(1642,117269494144196338226946082),(1643,122407096840658888262115334),(1644,11806208973589042167833),(1645,122105197422654854925770786),(1646,100067102228534),(1648,139103590629532),(1649,29319808829438021958082586),(1650,132506319167658),(1651,792729752825897095),(1652,8892272008013733568687),(1653,103366643802266),(1654,16309231829),(1655,15200554014284406333471),(1656,127558516859049),(1657,1585388571379564576),(1658,124259445063818),(1659,29319698112943136232964110),(1660,100059182276633),(1661,1094478076094660755),(1662,76472675500278829288685715),(1663,62871485144761566481203340),(1664,7121294492848293650486),(1665,8117414157133615882380),(1666,70427603630808318149271692),(1667,1080963972637270070),(1668,9664061455),(1669,1094500068340973772),(1670,96768768688297),(1671,7121294495598012334134),(1672,103366643761299),(1673,23112771374385730806160303530764094730927507628064),(1674,10551947455322220896270),(1675,702614870398582801),(1676,1414234190802927642),(1677,133053390708905),(1678,1657454962584191024),(1679,1589864679927570446),(1680,114912589840528),(1681,98416425255046),(1682,8966135548799832473746),(1683,1094498968963571890),(1684,16616688737389691836617105506075492358),(1685,12282355862),(1686,64684099083895969310842941),(1687,68915228853171165716365446),(1688,1017922379652120710),(1689,8338896705749735817350),(1690,1876088),(1691,453105701636843405805099409422),(1692,9150665986049667965015),(1693,31074416362236970239463779903455100959),(1694,9298240001317547622554),(1695,15167774855),(1697,136905372745894),(1698,13577312602188029493265),(1699,5111711970865745519567944379695244),(1700,34155733468823776722681870),(1701,12886081569),(1702,102265051004955),(1703,1080966175620202523),(1704,14362083383),(1705,12987070831177165439005),(1706,12322934001327489499150),(1707,105557411618831),(1708,100617059156107),(1709,8929021365024385925136),(1710,133052451061874),(1711,1116995524207468631),(1712,8929093423722029793394),(1713,8412584590757808431250),(1714,837764099966386234),(1715,1026917483809177768),(1716,11544100894),(1717,1135043461848514738),(1718,103366643810479),(1719,846779546095444141),(1720,12550758446),(1721,1139547061408858300),(1722,105564660367424),(1723,1135039062660751530),(1724,824256600088977543),(1725,102816283992218),(1726,124259176595590),(1727,16309354662),(1728,9335142475223409205418),(1729,96218878623886),(1730,139103389049005),(1731,139103388950701),(1732,1134992874514653275),(1733,9150287705671201398812),(1734,9150566928848098377817),(1736,1860030631871332366),(1737,139104396050608),(1738,968374537145409671),(1739,12986944725439192760337),(1741,1139547611231781052),(1742,1017933375103950986),(1743,792729753027223687),(1744,279803768724178326555694850080),(1745,100059182391311),(1746,100617126535334),(1747,139102986543292),(1748,5030423845294406222871223085563935),(1749,136354073067610),(1750,9335115476167445512380),(1751,132504708571309),(1752,132506319184045),(1753,1115127105272613118710286232465629873531076614),(1754,130303873360038),(1755,12987016787981905813536),(1757,65289410570967669760229521),(1758,139101174456496),(1760,3925385817382702699704222881551757502893400078),(1761,16241057822),(1762,136905506545833),(1763,869294795520090166),(1764,279803768576604364068803043354),(1765,12987016787981637378080),(1766,1508732266602610702),(1767,8006850813222590808208),(1768,120409946644614),(1769,119311374590104),(1771,29233534301194275395919842131576742909769532260376),(1772,16712106225),(1773,1134986279256858705),(1774,702640713217220636),(1775,119860794843274),(1776,125909249769676),(1777,15369781466),(1778,1876186),(1779,16175112368),(1780,12282093703),(1781,100065759387672),(1782,792729752087707787),(1783,1062973769357050028),(1784,1094504464306806958),(1785,79172421288017),(1786,12282380463),(1787,1135039062660710570),(1788,1026926829792256142),(1789,1117018063457550456),(1790,136350985945208),(1791,14362239072),(1792,16242098272),(1793,981870491076845706),(1794,1049431082355728518),(1795,68915893012529460567990440),(1796,977397680794960023),(1797,846779546229465235),(1798,118209782366361),(1800,1139541010403442861),(1801,15235121320),(1802,8412490009117648306310),(1803,106115422871725),(1804,1089950282312196177),(1805,819684821075894287),(1806,106115489980585),(1807,8043694750228364476572),(1808,111063225196653),(1810,1012654900665982928595003260938),(1811,130304678666394),(1812,1085463728873414798),(1813,8412557564211637756058),(1814,842269348726972551),(1815,1026926829926490257),(1817,842270998262898835),(1818,102816619511955),(1819,133603213631623),(1820,1026921331898515606),(1821,1026921331898507399),(1822,8006783227888810475654),(1823,842273747645497431),(1824,66800641758581733673107611),(1825,5111783779548679231942298262708362),(1826,72544257030985172911259788),(1827,9298262511619103187123),(1828,824254950485901447),(1829,851276548451647627),(1830,648580472037040158),(1831,16118755626189814193650019795971743758),(1832,118209782366355),(1833,125356607897750),(1834,1017931175812210822),(1835,189339823110112834845459825169332064289668197027012640),(1836,106115557187614),(1837,138555177189608),(1838,1135044011537342633),(1839,138555177189545),(1840,1000293335139089261252850286626),(1841,16643940382),(1842,1490974),(1843,136905372655767),(1844,13577925153312285229104),(1845,14429143118),(1846,11544100942),(1848,139104933011688),(1849,6752256017036995592327),(1850,981870484633411611),(1851,86446239585456102966550542),(1852,9187564040474582171816),(1853,1139544861982597307),(1854,963870386016215063),(1855,8412697176899597860957),(1856,11544100960),(1857,85768014356507),(1858,963872585039691799),(1859,79167052046361),(1860,225322920576877649162462814222),(1861,68915118154680230455853072),(1862,13023757126250176700438),(1863,279803768724178316658479456278),(1864,12322780866295170981919),(1865,13577925164864069574704),(1867,52780920479773),(1868,6442835983),(1869,11806425149670160719904),(1870,11806208974138932191257),(1871,139104395591849),(1872,1135039063398908045),(1873,1621361843598065703),(1874,968367938397724810),(1875,23878056036510077672480790),(1877,10588994098295986184221),(1878,19647110815760756311769105),(1879,16242098231),(1880,16711983320),(1881,869298093920878737),(1882,869298093786661009),(1883,8744693534779314937998),(1884,86441553675605619815735313),(1885,76170222706979128957157515),(1887,117660629778465),(1888,122408351372412926619615298),(1889,11806461196059701379097),(1890,12282175623),(1891,20771621613004175872298087096181604409),(1892,123315045737123898500644930),(1893,12282364079),(1894,102266863665267),(1895,73147908243494456064647314),(1897,7969817686545534189703),(1898,1445673074652561422),(1899,9150666048727065870478),(1900,100617126535341),(1902,1116946039875231822),(1903,76473450484243693716340912),(1905,1121528812326486185),(1906,50180385215554181418736295569766285346),(1907,76473450448192904250106013),(1909,124259176595599),(1910,106390084321065885076029457),(1911,963823652342865937),(1912,15237280853301016084503),(1913,7895909093815544946774),(1914,10551893420373096783898),(1916,13577925153312284999728),(1918,9335174031760573628569),(1919,7895909072372517560347),(1920,1085485169820164182),(1921,1103515512926003370),(1922,13577312602188029632529),(1924,139104932995248),(1925,12282150958),(1926,106114684526737),(1928,12281298967),(1930,8929048374529670332503),(1931,1121524412534620214),(1932,963141229284086599958348816394),(1933,1000285777286411092848720338978),(1934,123314123386407213708361757),(1937,68916815340720998720012444),(1938,11584825526706189361181),(1939,1121528813668802729),(1940,102815814189152),(1941,16241836119),(1942,9298280541960531271859),(1943,702630266581557309),(1944,1121528813937524785),(1945,616563055051226908466658811951),(1946,1121528813668663465),(1948,124257498931370),(1949,124257364713626),(1950,14955417426364607916704153666395979791),(1952,5050770648636284901868891025965080),(1953,133053792387127),(1954,279805884528888647386187292704),(1955,9335115471218233794738),(1956,9187505488183881728169),(1957,702630267856855070),(1958,136905372442797),(1959,1000285777286411089550051131417),(1960,128105386942614),(1961,1000285777286411091199117246489),(1962,824254950418817166),(1963,10551893420373096783894),(1964,86441406191725022686732313),(1965,16644874355),(1969,8855256846250518388783),(1971,56826413428428287220326487),(1972,1139543210835968173),(1973,9335079425928473149579),(1974,9335079424828357542027),(1977,11142090155939120668686),(1980,1139547061072363632),(1982,1026921331898392711),(1983,15369650290),(1984,1139543210835910801),(1987,42041886288399769774388458681052553248),(1988,9335151509912937783469),(1989,1121496924073173127),(1990,990912328639291546),(1991,129757674307752),(1993,344404971363421421651615620782007716675598),(1995,76473745654666868521377937),(1996,9335137989216303423643),(1999,1139547059864952989),(2000,8855256863844516618294),(2002,5131915129334377348525698933186592),(2003,42041886271063167914659897307330388055),(2004,129757070311563),(2005,8080520683828865450080),(2006,22747295641648946162910811056347302222445068804128),(2007,824256598142697606),(2008,1026921331898515602),(2010,134702188167317),(2012,463044889616714080114094374943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081626 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec35f848717f1 0xed470885ae8353 0x9d464687fe84eb 0xcb47c742b994f6) (w 0x323a1b6c625186e 0x15d415c8f8f0536 0x14c42da8ef88733 0xad415c86d0890f)) (q (w 0x1bf63f784868573 0xe6653d8bb30731 0xafc111805101b1 0x24c1dc8cfb0532) (w 0x3dcc4f5471b87c2 0x1dd4394874d0602 0x18941fd471f936e 0x3e5c736485787ca))) (q (q (w 0x24021d8c95d0762 0x27064aa886f8d2e 0x284e029827b01b1 0xf8c537c2990771) (w 0x2c2604981ca95ef 0x38ac1db82990449 0x2c8611f824307c2 0x2f823f4ccdb0fd1)) (q (w 0x142e0b9816b0a16 0x2f56028813917ba 0x3625f0c7ff1e45 0x2fe67158093057e) (w 0x1442e08de91f16 0x16bc03c8a129803 0x31541db83bb07c2 0x39b203cc089069e)))) (q (q (q (w 0x284e4ae8e2b0532 0x22ec03c869312c1 0x66c4ae89551802 0x2fe40074c0195ae) (w 0x2fe602885c11bd2 0x30064aa8c0117a5 0x22ea625c29b1cd9 0x19b2636c19f033a)) (q (w 0x2c5a646c34f1f0e 0x29ac26686af08ee 0x36c06c845f0506 0x2c5e08e8e5288ef) (w 0x32e63738c9983ba 0xdac0fa809f1722 0x33064ad88b912ba 0x23463988eb01ed))) (q (q (w 0x14c6468cc108ee 0x2bdc4af8e6d0602 0x51c34d8ebb0762 0x22ec636887112ba) (w 0x16cc6008bd515ae 0x940fa80cb1382 0x2364aa8bd3006a 0x32e25486211395)) (q (w 0x20ac48187cb12e9 0x2d40fa894512d6 0xee416181c481ef 0x84c07b43b187c2) (w 0x3de0a380250d36 0x23223bc3e114dd 0x30a406b40f781ee 0xafc0e5858118b2))))) (q (q (q (q (w 0xf8471383b90586 0x27fa06bc19b0486 0x168404d40f781ee 0x16cc07b819b1f3e) (w 0x316422f80e28137 0x24c1dc81cb057e 0x66c028800f07c2 0x327c3ed40f795aa)) (q (w 0x3cca310cad50336 0xf5403647cb95aa 0xa2428f89bb06c2 0x270645581f50772) (w 0x26dc0ed80690321 0x29be09581918eea 0x244c34d87cb1381 0x10040978a6e9383))) (q (q (w 0x29be0fa89bb143a 0x23fc4e083bd0f96 0x8fc13386971156 0x2d41cf81470c42) (w 0x18860cd81a50abe 0xec423b81150479 0x3de0cd88bf01ee 0x1d3c373837303b9)) (q (w 0x2d40fa851f05be 0xc0479a896e8f97 0x1f2a4e0cad505ea 0x1f2e01283b90512) (w 0x287420081290321 0x643e583bd1376 0x9405a839f03ea 0x16c08a8a248033)))) (q (q (q (w 0x77408e856502d6 0xf543a786db0dce 0xa241c389bb05be 0x25140fa83b90a3e) (w 0x6423e5c8bd12d6 0x28742008129025a 0x643e583bd1376 0x3dc13380531382)) (q (w 0x251445e890312ea 0x2d41cf81f50c42 0x66c0d2855f004a 0x183408a8cfc8033) (w 0x26c4ff80190b42 0x6604685b3006a 0x209c40d8bdb002d 0x7746e080ed025e))) (q (q (w 0x1c0c37386f503b6 0xe743a7875f0ec6 0xb7c3d287cf06c2 0x7d416d851f1376) (w 0x3ee204dc36b016a 0x7d4012819b1ece 0x29bc3018f3081ef 0x1ffc413881b106a)) (q (w 0xef41f080f31752 0x157c05a839f01ee 0x3ee434d8d35034a 0x3de0fa80250336) (w 0x272c11c84451d81 0xf4413384a90b7a 0xf543ff87a50f9e 0x35c25c894b01e6)))))) (q (q (q (q (q (w 0x25ac45e882b12ea 0x34d405a80f7128a 0x940cd8fb90d36 0x35e56b860d03ea) (w 0x390c061816701b1 0x24c1d88477057e 0x34d45fc8e2b0ffe 0x32e43a740f78d36)) (q (w 0x34d405a81f505be 0x390c3018cb2825b 0xbd41808aed0f66 0x1a6c1dc8289025a) (w 0x7d47dc834f15ae 0x39a096c053047e 0x3b3c2bf40e7816a 0x1ec22f8c591a8e))) (q (q (w 0x8ec04480d901c6 0x18341de80e705ea 0x7d47dc834f15ae 0x1a6c69a819b17f2) (w 0x3dc0968053047e 0x3ee430680d717f2 0x7d434d8d3515ae 0x20e206bc19b004a)) (q (w 0x357c7dc40f78d1a 0x66c096c02503ea 0xb6e4438ec88323 0x266c6fe8bf91641) (w 0xd3c23943b195ae 0x6444b981f51f72 0xd40cd801901ae 0x6604685b3004a)))) (q (q (q (w 0x35e00780151d15 0x1f3c2c9858f0195 0x12e42818e4f0f4a 0x25ac415890310e6) (w 0x7d40a38213128a 0x640468025016a 0x286c79540cb8d36 0x11162ca887e8323)) (q (w 0x11ce0a381f51e81 0x244c73884b71e2d 0x140e34b8f2b1576 0x140a2c7c3e30fb5) (w 0x9405a81f508e6 0x1252239c019011a 0x7d406584731a26 0x32e4ff8019004a))) (q (q (w 0x85c3c782ff1721 0x142a10bc7c1002e 0x4e45ee83830066 0x76c373821688e7) (w 0x85e0fa8177033e 0x5c24ac3d701e5 0x85c75d450b8f82 0x2d42d9836b0d36)) (q (w 0x142c5214621804a 0x30a469086508a17 0x94310850a8deb 0x2ca4301864e8a17) (w 0x99c04d862185ea 0x2b5c34d8025028e 0x1ffc1dc828915aa 0x7d40128fb918a2))))) (q (q (q (q (w 0x1884073409b95aa 0x31443ff809b077a 0x51c10b8fb90a16 0x16cc01280b503ea) (w 0x2b5c34d836b011a 0x64065847315aa 0x2d4c78a409b806a 0x2b5c2bd819f044e)) (q (w 0x142e1418e5a842f 0x3ee456b8ebb0449 0x7d42d98473042e 0x944778fa68c43) (w 0x1b1477e464f83ea 0x163c5d48f971f5a 0x188432783bd07c6 0x2b54239809b042e))) (q (q (w 0x16cc01281f5006a 0x26e0658019011a 0x4b401a8473042d 0x6404685b30136) (w 0x2ea43c4409b8196 0x7d44ba83d701ce 0x33c0d581da825b 0x1f3c38186e70b7a)) (q (w 0xbfc25c894b1722 0x85e1b580b503ea 0x2ea430d83bd1f25 0x25bc25b8d3b0602) (w 0x22fc10b882b1f2e 0x28940cf812d15ee 0x51c34d8ad708e6 0x25b44b580b503ea)))) (q (q (q (w 0x5ca096c873117a 0x4b453842178a62 0x16cc00c80cb0136 0x7d40128035011a) (w 0x2c00681a28033 0x26e7098e78811b 0x8a065c32d1809 0x36ea096c01910de)) (q (w 0x340c2d2806318e6 0x24c1f68243022a 0x36c01b814488e7 0x3c0a2462182e6) (w 0x10c402a860502e6 0x31cc35a86b10d06 0x193e1f68b088c0b 0xb2c0b984a318e5))) (q (q (w 0x14406d80e3006e 0x1c0c2568aba8e07 0x24c11e80b503ea 0x5d40188a588e07) (w 0x2540df8c7302de 0x1a5c7d08aba8063 0x9405a8023037f 0x1d7e096801903ea)) (q (w 0x1d8e6398c790861 0x45c3b186270945 0x26a3c4c3f1039e 0x132463987cb992e) (w 0x1c0c018875f0f12 0x6640ca85730afa 0x4b40fa80410b66 0xd401280190046))))))) (q (q (q (q (q (q (w 0x1c0e34b890a8063 0x27642008b4b1ec5 0x272a3afc1f50efe 0x3642568037042e) (w 0x275a10bc05101c6 0x38c06f805500f6 0x20c06a81728f13 0x13344e584910a62)) (q (w 0x8f43c484ad08be 0x1d7c3e78217028a 0xb3c16382c1022e 0x24c0e581c7077a) (w 0x15422f862081ab 0x5162cf8c5918e6 0x354163811718b9 0x16cc0a281cb038e))) (q (q (w 0x1e7435a40d58126 0x71c63982c718b2 0x4540618acb038a 0x16cc06a800d0022) (w 0x7d40df40d58126 0x1c0c05a80d4828b 0xfc40e540d5804a 0x5163b18144837f)) (q (w 0x2541f881c9022e 0x51210bc0b5037e 0x2d410b859f0b36 0x104381803101aa) (w 0x16cc01281f5006a 0xc600c8023025a 0x6542bd83550321 0x384c14180e28083)))) (q (q (q (w 0x2a74336864702ce 0x3e3206ace711506 0x25456580d509da 0x293c1aa86050856) (w 0x3562d985a10c9e 0x14c04a8c7302e9 0x4b608a8015038e 0x16843278a4f01aa)) (q (w 0xc410980410b66 0x6401180350b66 0x45c02b81748063 0x2b546398763084e) (w 0x128c681843a8083 0x31cc64b804080af 0x45c76940d595aa 0x2b5463987630082))) (q (q (w 0x1932020c0d50b82 0x72206ac651066e 0x116421881170a1a 0x2b5463983f10d62) (w 0x940798828828b 0x5d64b28919078a 0x6640ca8ec51175 0x25846f880de8323)) (q (w 0x1a4c30d84ad013e 0xc0436a88d11a6e 0xf140fa802512be 0x84e35a85e91232) (w 0x85e2cd8117038d 0x2b5463987630425 0x34dc04f80d8866f 0x257c109830102ce))))) (q (q (q (q (w 0x2b2c0e582c718ba 0x64410b83370b3e 0x2b540fa80250126 0x8ea0b3c919078a) (w 0x39b40cc81950b82 0x3df445d4191828a 0x2540df8199032a 0x5d40b381910b3e)) (q (w 0x8c01a85b312ca 0x59e0188ad50032 0x1ac434184590861 0x1b420bacad518e6) (w 0x6461f685a50c6e 0x1ad4541827f116d 0x4c00782208427 0x2b545418213116e))) (q (q (w 0xd6413f8e70866f 0x71c0af83810706 0x3ec42e0823b0122 0xcde2d28ad5066e) (w 0x541c1827d02d5 0x128e19b8115026a 0x5d2096c12d066d 0xbfc5f443378322)) (q (w 0x22ea276c1f51052 0x17040968199032a 0xcdc0ba84ed1cda 0x59c2d989190b42) (w 0x640118025006a 0x26e2096c03115aa 0x6540ed823d0272 0x59e0fa81770332)))) (q (q (q (w 0x7d40208b1f1575 0x8f2020c025016a 0x13b60cc81951d8a 0xb1c073870b1651) (w 0x143601283bd059e 0x13b42cf80990395 0x362276c50d0082 0x8f417a80511bd2)) (q (w 0x24c0cc819502ce 0x37a450480c282cf 0x38c06d82cb057e 0x2b54218805508be) (w 0x1e2411e450d8126 0xb1c55d84ad1d8a 0x167c08a81cb059e 0x59c10b850d1596))) (q (q (w 0x9405a8ad503ea 0x3eba0b3c4ed0126 0x6640ca84ed844a 0x45411d8fb0832b) (w 0x26c407383bd0392 0x244250849d01aa 0x94020859f037e 0x2b540b38f7d032a)) (q (w 0x2542cf81be8083 0x3df40ca8041028a 0x128a020cad502ce 0x5d47be819515aa) (w 0x104048cad5066e 0xd4018812d0b66 0x2cc2018c0190046 0x140a020c02303ea)))))) (q (q (q (q (q (w 0x10435b886f016a 0x8c0fa8025028e 0x21aa020c0310032 0x3564958823092a) (w 0x205c41d817d0bd5 0x342406a8ac101e6 0x246206ac1f5004a 0x13f2096c1f516da)) (q (w 0x39c49282f50bea 0x24ac43583d71752 0x2db40128ad503ea 0x7d401280d5025a) (w 0x292c0d685bc81ab 0x3cc5c883cf1452 0x208c43582ff0972 0x22bc48b89211232))) (q (q (w 0x4b6684836b03ea 0x1b420b3c6330e15 0x5d42ce863107de 0xbd4594816782ce) (w 0x940a3812d06ca 0x2492096c69b03ea 0x2e4417a830102ce 0x21ac05a851716ce)) (q (w 0x22bc48b89211232 0xdac34d81f5028e 0x4b46628025025a 0xc402080d50b66) (w 0x6401181f5004a 0xf041df834a8063 0x3a9c50e8ac504d6 0x37f2020c0b503ea)))) (q (q (q (w 0xf144d585a10c9e 0x2b4c0ed817701ce 0x268c020811d1372 0x12b425c84b71072) (w 0x7d40a38da91576 0x944b180b506d6 0x26ac3198dfc8083 0xc044d183c501ab)) (q (w 0x7743758368825b 0x59e34985190b6a 0x1b0435e8ec707fd 0x1c944db8a6d0eea) (w 0x21947648c608697 0x59c1a581db0316 0x4b406a869303ea 0x1944329861b0bf2))) (q (q (w 0x2aec25684af0966 0x10417a83011346 0x266446b8963016a 0x9453e81f512a2) (w 0xc44ff85b30d1e 0x6601a80190046 0x65c2568bc91175 0x39404a871b188e)) (q (w 0x2e0c2188e6d19ae 0x17ec33f809f0162 0x1ac411c8ad10ade 0xe2c1b883731432) (w 0x22e44a18eb103ea 0x39ac4b2858712b6 0x24045d9869512c2 0x312c55040318aaa))))) (q (q (q (q (w 0x250c25e83690c36 0x106225896112b6 0x16f40208c7712bd 0x1df45368a290b76) (w 0x2ecc01884030eee 0xf541e888710d2a 0x944b2858707ae 0x2404735855503ea)) (q (w 0x1a5454189608063 0x24042aa80350062 0x1044af40318032 0x161c46c8b450b7a) (w 0x1df4514877714da 0x3a4c6cd40418802 0x39b45df83e312be 0x2ecc02089650cfa))) (q (q (w 0x1a543bd896115b6 0x15540fa80310802 0xc600c89011cd6 0x257c41486950ec9) (w 0xc417a830105fe 0x155475880251202 0x65c50940318032 0xcc7da80419176)) (q (w 0x2b5c50c86b104fe 0xe0c1c0817302de 0x155401a8031027a 0x5dc58040318032) (w 0xdcc75340d583b6 0x2c9456240e586e2 0x59e0728403025b 0xee21a5c0b503ea)))) (q (q (q (w 0x186c0bb84ad179e 0x1aec0ed85bd19ba 0x243453686e71452 0x19c47a2874b0e9e) (w 0x1ac4133827705c2 0xf5428f806d04d6 0x7d40a383bd07a2 0xd9605a834b1156)) (q (w 0x1a9c1eac8d91219 0xd2c482858706ca 0x33721b2c02503ea 0x286478b8bb31cae) (w 0x241448986a907ca 0x16c40fa81470696 0x16c41b280b50aaa 0x25fa1b2c0250aaa))) (q (q (w 0xfbe75886951196 0x16c4482897d105a 0xda224ac0190aaa 0x16f425784b30fba) (w 0x26dc53687c30b76 0x15921b4c5870e4a 0xda40ee81db031a 0x233c4a68cd50947)) (q (w 0xc0405a81f51322 0x140e1e882fb05ee 0x1f0c286cc950b79 0x28a42864517936e) (w 0xee414482e30e9e 0x7740ed837902ee 0x7d434a85030a2e 0xef405a858705ea)))))))) (q (q (q (q (q (q (q (w 0x24342c385168a07 0x194c14d845c8a1b 0x1d3c3d184a9095a 0x9c014828905c6) (w 0x76c0bb8cd70772 0x243466d850d03ba 0x140c48488ab11fe 0xbd40fa83bd07a2)) (q (w 0x1292281c0b50602 0x2fec0ee8373180e 0xf5435b80b503ea 0x15540fa85870a06) (w 0x180c04d43d58602 0x140e32886531c4e 0x2ab21ccc3991349 0x16f42568653186e))) (q (q (w 0xae2286c9b70f86 0xae650c8aad0c06 0xe6415c85810a19 0x12b40e0450d8aaa) (w 0x28a41cc85030572 0x941bc82e30e9e 0xae61dc82890aaa 0xd5c2398f970135)) (q (w 0x208443486b10cfa 0xedc15c8913121a 0x76c68a811d02ee 0x1554758850d03ba) (w 0x268215cc025016a 0x2ab454186c50e16 0xf8c22e43578d2a 0x286435883571226)))) (q (q (q (w 0x12541ea82b90aaa 0xbfc18082f503ea 0xd400c803106ca 0x143c2774031804a) (w 0x2864358816f069e 0x4f41c1838115ae 0x16c401a85550062 0x1a5425140318032)) (q (w 0x25440fa83d119aa 0x258c05a88d71332 0xae617d82f70602 0x1a541b9836903b9) (w 0xae452683ff070e 0x26644a881f50b0e 0xbd44b180b511ae 0xc044d182fb05ee))) (q (q (w 0xd5e06084308573 0x13041fd89a70c62 0xd96488899b0d2a 0x26ac41c836307ca) (w 0xc044d182b905fe 0x26040fa834b05ea 0x9400c89630b62 0xec21b4c0311222)) (q (w 0x76c0bb838304b2 0x4f44dc8d151102 0x16c44c08963016a 0x13e435d439983ea) (w 0x12cc328878d0c36 0x16f42dd84ad095e 0x1c944db8a6d0f86 0xa6460c89d28763))))) (q (q (q (q (w 0x394c12c87cd0d0a 0x266c56b83831d8a 0x9c38843d5827a 0xf563a483d488bb) (w 0x394c1f083e316c1 0x268c09e899b07aa 0x16c43d783990602 0x7d42898963016a)) (q (w 0xd400c8369028e 0x2582018c031004a 0x330c48043698d1a 0x2bcc1fd43998d22) (w 0x16c45f143d58982 0x11ce00c803107f7 0x1dfc53089d901a9 0x215c48940d583ea))) (q (q (w 0x161c410890d10d2 0x16ec25c84b70b12 0xe3c48586a51396 0x3543e783bd0a3e) (w 0x3560fa8025016a 0xd021c7c6910061 0x1e8c51484ab170e 0xa24171874f0683)) (q (w 0x335c01383b90052 0x336c0ed81dd02ee 0x161c1e888870762 0xbd41de80b503ea) (w 0x3041ea449585f6 0x13be346890f0947 0x7d424a891306c6 0x242c17a83bd0d36)))) (q (q (q (w 0x243447f88ab1212 0xbfc1c788210602 0x641cc847301aa 0x117206ac0250062) (w 0x76c170818d0312 0x28743ba89b71392 0x161c34f438f8802 0xd8c1f284ee89f3)) (q (w 0x242c34d84f91226 0x208417a86a7121a 0x22ac47f838f05fe 0x1a440a381f5016a) (w 0xc41cc847301aa 0x35601280190a26 0x1e6a1b1c68d12fd 0x2b5c7298ec508ee))) (q (q (w 0x76c4cb887f02ee 0x7d44dc868d1a2a 0x265424a89a088e7 0x11cc180868d129e) (w 0x4f43a485b106c6 0x394a24ac025016a 0x265c4d089a90d0a 0x1a6c24a84ef8d1a)) (q (w 0x16c41b184730602 0x2d409e83bd0e92 0x1a344694473804a 0xd8a239c74908e6) (w 0xc406a85b10e92 0x86417143638032 0x1d2427744958436 0x94353813d0d36)))))) (q (q (q (q (q (w 0x13be0fa847309f2 0x140e09e8b491351 0x27843a480f3106d 0x13bc346850307ca) (w 0x35423981f509f2 0x6401880250732 0xfbc4be403186c6 0x13dc1a582f50602)) (q (w 0x39ac48e81f5004a 0x16c448285550b62 0x16c44c0855513ce 0x1ab43238eb681ab) (w 0x2ecc33e8d9b1cda 0x3ce04f869512c2 0x2ecc33e87b90135 0x1a5438f896112be))) (q (q (w 0xf144b280f313ee 0x24040fa8025077a 0x100478d83fe8137 0x3bc409487751706) (w 0x7d416b86e7137e 0x1dd417640f3831e 0x4a639289b70ece 0x155404d80f313ee)) (q (w 0x258c4648901031e 0x24644a188b912b6 0x208a04dc1f5004a 0x2492079c1f509ee) (w 0xbb675889271196 0xf144d288cb1351 0xc0417f80f305da 0x941a5869505ea)))) (q (q (q (w 0x23ea079c5551d62 0x1f2a079c0f316e2 0x15d44d0870b0c66 0xd2c34a82f50602) (w 0xd8e2aa80f3004a 0x3e94170826b00d9 0x32c66e43998602 0x32e4868f171766)) (q (w 0x13dc06588ab0731 0xf041df87290e9a 0x3cc1b188fb0bee 0x2d40fa81470aaa) (w 0x6401880d50136 0x32e1de8025006a 0x26ac17a83651345 0xf141a5871f048a))) (q (q (w 0x244402e85f70786 0x51c1de80cb1252 0x2d42d8851303ea 0x6401880d50136) (w 0x208a065c025006a 0x4a42fb40f385da 0xbd417f80f3031e 0x7d4012834b0d2a)) (q (w 0xffc1ad806c81e7 0x26dc3b38775074e 0x17dc17b82fb0e4a 0x23fc47d838f031e) (w 0x3ca036c0b51156 0x7d401286a70aaa 0x9160b2843081e7 0x13044d580c10512))))) (q (q (q (q (w 0x20e402e818f0b6e 0x266c4d182b9134e 0xbd417f80f31252 0x1a9c036834b0d2a) (w 0x144c0fa81470196 0x35404d80b50b62 0x9401a80190062 0x4f42aa86ca80bb)) (q (w 0x266c64e8dfa80db 0x26c2a783d48137 0xf1444089ab1dce 0x266c09e83bd0786) (w 0xbec4d188391bae 0xbd418082f705fe 0x26dc4dc87670eea 0x63c2fb80b50e4a))) (q (q (w 0x4f4036892912c6 0x51c06a805d06d6 0x640fa8025006a 0x1a4447d405d8062) (w 0x23fc1ae87e88137 0x1f0c34889091156 0x1c944db8aab0eea 0x26c2fb83c1077e)) (q (w 0x26e1fd81f514aa 0xffc1ae835b19b5 0x2aac3ba87c3074e 0x17dc39289b70ece) (w 0x23fc47d838f031e 0x2d434889091156 0x7d41fd809b14aa 0x26e01281470a26)))) (q (q (q (w 0x12b425b836d12f9 0x1a941c189cb04b2 0x272451487750806 0x76c1d082df0e9e) (w 0xf144c1897b1372 0x1a6c1e18205105a 0x25f2065c1f5016a 0x32c17a830107aa)) (q (w 0x20b4346897f0182 0xf1410288751306 0x1a6c0fa83bd0786 0x2d42d8897b027a) (w 0x103c25440cb9cd6 0x284425989b7154a 0x2d40fa869f1d92 0x260c1f68ee681ab))) (q (q (w 0xd4412c8fb101aa 0x38341c18cd50dc2 0x1a9c4be897b072a 0x6dc17d82f705ea) (w 0x1a344bf80e705fe 0x32c4bc88c1128e 0x1a6c2d8813d1cd6 0x2fdc3ac40d583ea)) (q (w 0x1a7c2c8858d1d92 0x7d41ff877714da 0x30455a843081e7 0x2e1c07989830183) (w 0x3541ff877d1452 0xbec41681b70982 0x39c17a82f705fe 0x1a9c4be868d12fe))))))) (q (q (q (q (q (q (w 0x25e446089470196 0x7d448e897b1cd6 0x33ca065c69b0b62 0x23c3a781cb1452) (w 0x9644588d6505c2 0xe0c7628351048e 0x249c09e86a51c1a 0x1174170408f8d1a)) (q (w 0x23c20187751392 0x7740bb818d0312 0x7d40a389b903b6 0x32c09e836b0a26) (w 0x246405a8917115e 0x1d3c14882e2811f 0x63401480270682 0x76c0ee874119ae))) (q (q (w 0x221c1d88cd519b6 0x2d40fa858707a2 0x35617d82f705ea 0x249c06a84a31255) (w 0xbfc49288230d1a 0x92404782f50602 0x22bc48b89211232 0x32c2d881f51246)) (q (w 0x23e1de80250136 0x39b4653862d1885 0x1a344b0838304b2 0xf144b2821d0b62) (w 0x35601281f5027a 0x254c073c35d19b5 0x1c9455588db133a 0x7d42fb89b70f86)))) (q (q (q (w 0x1c9455580e681e7 0x7d42fb89b70f86 0x2644251899481cf 0x20720dbc5c51062) (w 0x39a102c4110826 0x3cc0db8205092a 0x1a3417a83010746 0x2aac3a687750f86)) (q (w 0x1c9439489b71372 0x35405a85f70516 0x63c1e183bf078a 0x7d401a83bd011e) (w 0x32c09e869b0b62 0x64018805d0136 0x1304060408f804a 0xbfc411868d124e))) (q (q (w 0xe3c492892b05ea 0x92405a86a709f2 0x248c45789171232 0x16c428981f5028e) (w 0x9404d80cb06d6 0x258426083568183 0xbd4180895f156a 0x8744b28a3b17e6)) (q (w 0x7d427c813d12ba 0x1d9c24440d58d1a 0x63c06a85f70e4a 0x94065808f0182) (w 0xc402e809b03ea 0x2a2c46340198032 0x1a4c4c58ec5069e 0xef434b890715ae))))) (q (q (q (q (w 0xc600c89690032 0x6402ec8cd12d1 0x135c71f89f2811f 0x30671f8fb88137) (w 0x944ac89690336 0x231c0cf80c08197 0x26c41780cb17aa 0x944ac8ad712d2)) (q (w 0x6401a808f0b66 0x57c36440318062 0x1a243588c731596 0x11dc0448079042e) (w 0x18340cd8bf9118e 0x21dc0478ad70b66 0x263401881e71406 0xc600c8987006a))) (q (q (w 0x88a03cc3e11d01 0x23e1da8a8b17ba 0x65c04dc193118d 0x25a434780308183) (w 0x232c41740318032 0xbd418082ff1312 0x2444c740cb930e 0x34dc1e183c510ee)) (q (w 0x29d4349898b0196 0x16cc4ac88cd016a 0x644b48031123e 0x31aa06ac035004a) (w 0x39e0498ae5042e 0x3ce04980950289 0x3cc0e580e7037d 0x11647628c59032a)))) (q (q (q (w 0x280c43b8a750122 0x16cc46680d503ce 0xc44b48987006a 0x170c72a40318032) (w 0xef41bc83fc8123 0x2d4072851f158a 0x5dc1bc81de81ab 0x29844ec83b905c2)) (q (w 0x18fc3da87ef0512 0x3a9421e852e81e7 0xedc54583b50182 0x1ab463286630cc2) (w 0x2a82060c5551766 0x2624079861b1e52 0x2d406085e90bea 0x1a544c5802512b2))) (q (q (w 0x1a444c685551766 0x15545d98079120e 0x79c43b8691131a 0x94018895901aa) (w 0x262a03cc019120e 0x1a4434a898d0196 0x32e26485528183 0x241c01280c100f1)) (q (w 0x1e600c891f0032 0x26343468b491315 0xc409e801914ca 0x394c0c8843081ab) (w 0x21dc4c68c9b08b2 0x26e44c58d150d1a 0x16c44bb89870e92 0x4f40128959016a)))))) (q (q (q (q (q (w 0x327419b8e8081e7 0x26a0a2c13d0aaa 0x9647b683b704c6 0x1a344c5834f14a6) (w 0x21dc51f8145131a 0x1adc07981e71406 0x4f448f898701aa 0xd400c803100f2)) (q (w 0x2634588891e8137 0x32740658ad281ab 0x13ec06a40cb827a 0x9404d83011312) (w 0x1e600c80790062 0xa6c316847d0c29 0x72a04dc5b10322 0x2b84621849100ae))) (q (q (w 0x3a04218862f0132 0x15544228bb31822 0x15e2e185b1130e 0x19c40f380e50949) (w 0x15c3e3887715c6 0x2a6434a898b0b86 0xf141cf8035120e 0x16c403c8959131e)) (q (w 0x15e00c80250062 0xe9a04cc6f30ed1 0x4f404c80d5978e 0x256405a898f078a) (w 0x942d88977031e 0xfc416086168133 0x21142e18c110862 0x2a6402b86951316)))) (q (q (q (w 0xe7c4c38099120e 0x15e03c80190062 0x18a447b85c310cd 0x239a04cc5b11d02) (w 0x2644c540f3859e 0x32c4c680998d1a 0x20bc060890700da 0x15c18082ff1312)) (q (w 0xe7c0128987006a 0x15e00c803100f2 0x516483869d1531 0x3a04218825908b5) (w 0x57e4c3862d0c56 0x57c0dbcc430da1 0x2ba42d885c3183e 0xfb4364415f931a))) (q (q (w 0xef41c781e710ee 0xdac09e806d02be 0x25244628147028a 0x944ac80b50a26) (w 0x16c44bb8079073e 0x51602b80190062 0x3e5c5168edf11e5 0x32c04c415f930e)) (q (w 0x57c4c680c1120e 0x20bc17a83011312 0x3a0204cc98705fe 0x32c4c68ae901e6) (w 0x261c060890700da 0x20bc1808989073e 0x51404c802505fe 0x64018807900ae))))) (q (q (q (q (w 0x31da00cc035004a 0x6452f403198e2 0x23c1a788a080af 0x1e656b88950d26) (w 0x1e2040ca0b0101 0x6402b888d0032 0x15ac5d0856880af 0x5d40c88d6880f3)) (q (w 0x5cc1c18fb504fa 0x1554358816f1c1a 0x29940da4099827a 0x30404c81b48183) (w 0x6402b888d1cca 0x28ac6db4057806a 0x32e53389748133 0x4c00780150f81))) (q (q (w 0x384037809c81e7 0x3992037c65101c6 0x202444a409d8032 0x2282060c0c1028b) (w 0x29fc6b486930eb6 0x2274729415f912a 0x3041f1815f027a 0x223404e80570032)) (q (w 0x543d940578032 0x291204ec013001e 0x3064678991129a 0x57e30982c11bdd) (w 0x5d63348bb90cd5 0x8a0dfc5551765 0x15c1cf80191012 0x399403681b483bf)))) (q (q (q (w 0x6402b839f03be 0x184424986d08033 0xc62fa803080af 0x35ca02bc15f00ad) (w 0x15c5e841b7836e 0x77e4758f4880af 0x12e4328832d1049 0x1fe45e54217895a)) (q (w 0x2b8448a846b1aaa 0x35d430b861b0536 0x19c42188587176a 0x15d43e38c111282) (w 0x23f449c8695127a 0x24ec49784b7184e 0x2ecc35a8c770bd2 0x24d42af85b30aaa))) (q (q (w 0x644718d57111e 0x24cc2d88a5c843b 0x3d0a10ec019043a 0x6447e821d0b86) (w 0x9265cd8616843b 0x87600c821d152d 0x24ca018c4fb0061 0x1b42145c9310b62)) (q (w 0x18440af82b98ae2 0xcde0f4886c85db 0x394c56b81910235 0x4f4036843102de) (w 0xd0622c8c9b0aaa 0x4746a582f51d4d 0x35d41c083c916ea 0x198c639824704b2))))))))) (q (q (q (q (q (q (q (q (w 0xc435a85e50cfe 0x238c49c85f51bb2 0x64447892f043a 0x1b41a08a648063) (w 0x24e410e85b300db 0x2c221a0c0350032 0x21b462c819501ce 0x12dc55d81e91a96)) (q (w 0xc4048893b1aea 0xd044478d571536 0x24bc49888e3126a 0x6449c806d087e) (w 0x8747628459006a 0xd631888a88063 0x12dc49d8633042d 0x640188a9480db))) (q (q (w 0x15e176805681cf 0x170c6ba8d850c5a 0x24fc3478930832b 0x3552018c0190062) (w 0x11ac49d8b7f0ff2 0xd062e18ccd19ca 0x1dac23587bb16fd 0xa2416283ab15c2)) (q (w 0x245419f818f0682 0x35d44a08b490702 0x355c4998c31032a 0xc42d8813d111e) (w 0x874471893501ce 0x16ba00cc019125e 0x39e1418031857e 0x540cac6950f35)))) (q (q (q (w 0x87666e800f0026 0x22841a0c6951115 0x16ec68f8c408697 0x1a121abc5810ae6) (w 0xf6c2d7435b87d2 0x76a1aec3b70776 0x3ae4414436382fa 0x7a473b43659126)) (q (w 0x255c44b8875016a 0xfa4709438f923a 0x16243ae8d148733 0xa0c13d85e08747) (w 0x7cc40b43b1881a 0x9d47a343c983d2 0x393444f427594f6 0x276417081db07ab))) (q (q (w 0x34541c743ef94c2 0xfee2fa8b5c87e3 0x1a5c33a81f31041 0x14840b943fd94be) (w 0x297a207c5e50a5a 0x27d4452445d8cea 0x16c445f44739256 0x547d8448997c2)) (q (w 0x17e40b08286892b 0x12520b0c2591862 0x70436844a39572 0x12961068c5a8383) (w 0x135e1e48d171031 0x13be48c80b51119 0x21cc4aa85951d1d 0x4f44b784f792ea))))) (q (q (q (q (w 0x13e609e8895023a 0x21dc44c817d17b1 0x57a281c1e10412 0x23840af450d8ba6) (w 0x103419882c71c26 0x258228bc0190812 0x21c4010834713fa 0x256c48089651126)) (q (w 0x147e48c89431172 0x5400981750329 0x57c2e986c5001e 0xb1c5c58dc70732) (w 0x65600c8409081a 0x218426b867500c9 0x159450c828c8acb 0x2d022b2c40d0506))) (q (q (w 0x297a2b7c7290f42 0x166e684856f06c6 0xb7c2de82af0c45 0x15142a08643019e) (w 0x2b6c380874d0f86 0x260439489b70fa2 0x8144be8979105a 0x2a040be83a31cee)) (q (w 0x15942cd85b11432 0x135c58f86b705ea 0x9ec1418d091726 0x15bc5a54205881a) (w 0xe8c48e85b100ca 0x81447d886b111a 0x34245c984d7163e 0x816206827b0506)))) (q (q (q (w 0x1f0c7388edd0b7d 0x39ac4db896100ca 0x35341d181db0d2a 0x814480889310e2) (w 0x2c7c26b8d090506 0x145c206819517fa 0x65600c8b93004a 0x794102c7bd17bd)) (q (w 0x37cc417889902fa 0x21dc5c5828304f6 0x256448f8e811312 0x10241638b93032a) (w 0x65600c8517081a 0x57c6fb85d30b5d 0x7a474742af9c26 0xff2098c1310b2a))) (q (q (w 0xb1c03282af1716 0x145c00c840d0812 0x9ec20743fd832a 0xff415782810506) (w 0x642068409058e 0x2df21fec1950a2e 0xec4157440f83d2 0x241c34a898b0b86)) (q (w 0xb1c28b819507fa 0x65600c8409081a 0x31ec03e86610afd 0x29ac26782a7161a) (w 0x101c614860f0582 0x173c5858109186e 0x2d6203ec62500ae 0xa9c58e800b04ca)))))) (q (q (q (q (q (w 0x1b442b88a6b0c2a 0x1f420283310656 0x1f631280570b9e 0x364c20385f90731) (w 0xcc41958e128763 0xec631280570762 0xff631486f515c9 0x824202851787e6)) (q (w 0x11740324565841a 0x166e10681e108bb 0x31a4136459d8032 0x37746ed84b9079a) (w 0x39dc4db87c30b7a 0x247425c83a28b3f 0x39942cf882310d6 0x147c2ce85b115c6))) (q (q (w 0x7842b284070662 0x8341d880251a12 0xec600c81950412 0x65228fc3031a89) (w 0x121a2b2c0190b36 0x166e40b828d0606 0x166c1d181bf1b55 0x16f42df8e7f13da)) (q (w 0x1ca44db8adb0f86 0x338400c83e9004a 0xfc4435459b8b62 0x166c2dbce770b3f) (w 0x342410481e11cca 0x6541068b1f004a 0xec42b285b10032 0x27b22b2c019080e)))) (q (q (q (w 0x1f0c2de85811976 0x166e39489b715b6 0x16742d88e650b6e 0x94684820903c2) (w 0x101417a820d163e 0xa0c2b7459d8032 0x18b4321833b12be 0x91c2c086d10c36)) (q (w 0x1d343e182e10b7a 0x78439489b715b6 0x83458f80251a12 0x15922b7c40505ea) (w 0x15960ca83b10b3a 0x39943e789d90b6d 0x11742d88ae30b7a 0x11ac406445d9a12))) (q (q (w 0x2c7c22e459d82fa 0x8240f083b10aca 0x640128195041a 0x11761448d188763) (w 0x6da084c109080e 0x189403e8109080a 0x101a03ec91f1616 0x92c17082f50a2e)) (q (w 0x263c1e683a9074e 0x2524462898500fa 0x1f643b891f120e 0x186c2f285e90c81) (w 0xa2412384330c2a 0xb7c1708bdf08d6 0x26244d68df3101a 0x1d9c56d874d00fa))))) (q (q (q (q (w 0x140c0be87250e52 0x247c43b882f1132 0x83468483b112b2 0x940ca81e10412) (w 0x174c6f7407d8032 0x65634a8cdc8213 0x18643d9859d002d 0x3c00a801301e6)) (q (w 0x384c6f785d30b5e 0x6de6228e6d1ad2 0x92e366849313a9 0x2f8430c857d06b9) (w 0x384c1ee85af0ffe 0x2e2c5ff840b1bce 0x102a1aec20d066a 0x194a1d8c3dd0412))) (q (q (w 0x36ac2fc83a3095a 0xd745998d09051a 0x12247938e5903c2 0x103403983b1080e) (w 0x2a646de8de7103e 0x207c03984891e4e 0x36f41d88de7081a 0x122627d85b28763)) (q (w 0x23743248cb5002d 0x540098e8101e6 0xd741de8f8f001e 0xcac5858ad5171e) (w 0x1cc45f40178662 0x12242d880170812 0xec4198832b1616 0xcac1ef8a2e802f)))) (q (q (q (w 0x9403e83b10662 0x378c5f040f38032 0x273463a44899c26 0x12242d888bf1696) (w 0x39646878e810792 0xe8c25c826c8793 0x137a136c28d1b56 0x29e400386730f52)) (q (w 0x16ec27988ed0352 0x29b43e18b7f0ad2 0x130c39289b71556 0xe8c68a817f097e) (w 0x259443888291cd6 0x9b44a1895b12c6 0x2b8c54c8d091502 0x7840398b330b66))) (q (q (w 0x5c07983c90812 0xcac684863b171e 0x1f41ae83b10662 0x16ba003c019004a) (w 0x5e7098cf51bc6 0x22fa079c1f31065 0x4c443d428d8d2e 0x16c42d788bf1326)) (q (w 0x3a0446e84891bee 0x39646878e6d1c26 0x387a098c3df07b6 0x314c14d8c3d0afa) (w 0x1024203820d0676 0x640128b8f0262 0x2e2a098c00700fa 0x32141dd435d841a))))))) (q (q (q (q (q (q (w 0x5ac0b982890a9e 0x103417a828105be 0x9b6136882882e7 0x191402182471669) (w 0x9b418180d105c2 0x4740b98405037e 0x76c0ee81771946 0x29844ec870515b6)) (q (w 0x135c2de87cf0f92 0xd746848b8f163e 0x1a440df898c8087 0x16cc5718043120e) (w 0x940988b8f000e 0x1f400c8e5907be 0x15645dd8cb08087 0x5ce14186b50d5e))) (q (q (w 0xb840b48247050d 0x1f3c2f48a610d6a 0x165418185bd08d2 0x21cc4ba89551056) (w 0x5cc206807312de 0x2e3c26b8b1f1a12 0x16546db416986ba 0x5a60b489fe82e7)) (q (w 0x10c2d8805d07be 0x4c403e8007004a 0x186c4f440438032 0x328c6208f930512) (w 0x1762cd81db02ee 0x1f3c53089d913bd 0x2a0402e8ae30b7a 0x81202ecd09163e)))) (q (q (q (w 0x26244178acd1be6 0x286402e89591132 0x10240f08b8f0b66 0x16fa02ec40705ea) (w 0x323c2988289151a 0x10240f08e710d6a 0x2c620dfc40705ea 0x225429c8a3306ae)) (q (w 0x16c444f88a31032 0x25bc2b78110840b 0x3c0c367426d921a 0x323c1da85730afa) (w 0x186c7c942819882 0x9b40ed864302ee 0x10240f081bf040a 0x1d3c3738b1f0b62))) (q (q (w 0xa2416f89c90fca 0xbd40128d090502 0x1742d88169080e 0x10c203828304f6) (w 0x1f4003813106ba 0x1ca20b4c019004a 0x1cc0888281197e 0x5a4483889912d2)) (q (w 0xa0c13d805d0b62 0x10c204840705ea 0x1c098835d1a12 0x1e00c802500fa) (w 0x10e6f383fd0929 0x176709850d0ffd 0x10a03ec043058e 0x10e00c8007094a))))) (q (q (q (q (w 0x135c57380f31f61 0x446568814481e7 0x2b942528d0901e6 0x4c60f2887681e7) (w 0x10c17a80f31d01 0x91c110847b15ca 0x2f742d9811d026a 0x1f4706838106fe)) (q (w 0x640038025094a 0xbb42e984948087 0x16cc157807d8732 0xb1c0218019000e) (w 0x3cc02e8e0c81e7 0x1f202ec007058e 0x2a9c507407d87d2 0x224c452889f094e))) (q (q (w 0x882079c20d163e 0xe041bf8bdd026a 0xe0c7398d22828b 0x208c0be881682d3) (w 0x24620dfcd4f0606 0x1e943b384a7074e 0x34240ed83ef0e4a 0x6fc6e684a684db)) (q (w 0x5a4123826d1a9a 0x11ac0798145067e 0xb3c1608ae51f52 0x10c1de8b1f055e) (w 0x834684820903c2 0x1f4012805d081a 0x6fe00c80070b66 0xb84140c5e916b9)))) (q (q (q (w 0x2b6c3a684330c8a 0x140c0be872917be 0x20bc43b89ad1be6 0x256448f88991312) (w 0x8240f08043037e 0x174206820d1a12 0x35320dfc0250032 0x16f413687c31b22)) (q (w 0x8240f08b1f01e6 0x2032136c20d1a12 0x22644c4882f159a 0x11ac571826d12b2) (w 0x91c0db8ae507d2 0x4f47068383067e 0x82410681bf0b62 0x10c02e840d03c2))) (q (q (w 0x640038025077a 0x17667087fe8087 0x37741f887fd1119 0x28a41c784730b7a) (w 0x1d2c3a787670dce 0x6de68482e11a12 0x21dc1e687fb1ced 0x247c44c8acd131e)) (q (w 0x6de6848ae3036e 0x1b4202ec32b00b9 0xcec1658c3d0496 0xcfc12381b700ba) (w 0x16cc09e8e0d0706 0x8340f08b6f004a 0x10c20382f50812 0x15a02ec019000e)))))) (q (q (q (q (q (w 0x101c19586251c26 0x474123811080af 0xbd40f0838106fe 0x342402e84070b62) (w 0x10c0128409041a 0x1862088c019000e 0xbd416f82891c26 0x1ca43a6847b0656)) (q (w 0x34240f08d6903ba 0x5a408e832b041a 0x246a0dbc20d0706 0x2b543ff41bf9dfe) (w 0x76c63a81be8497 0xb82136c6e71452 0x34246b4826d0e9e 0x6dc123824b14ea))) (q (q (w 0x2dbc19580570222 0x83420382f503c2 0x6400380430812 0x15e02e85b1004a) (w 0x129c136848712bd 0x2c7c07985bd0b7e 0x1e8c1068d0903c2 0x140c41740f39452)) (q (w 0x1f940798959123e 0xb843a789c90dce 0x5140b486d1048e 0x30f47d4846b0ae2) (w 0x15c19d82bf0596 0xbd4684805d0b62 0x10245b78407041a 0x6400380250086)))) (q (q (q (w 0x17442d88bbc8087 0x125470984890852 0x387c61e405787b6 0x1e5202ec4890536) (w 0x91c6368ac91d4e 0x2f741db8a8b023a 0x1ca079c38106fe 0x4463ff88bf14f6)) (q (w 0x444629857d1879 0xbd402e85b101e6 0x15c204840703c2 0x1c0218ad7171e) (w 0x4f461840438032 0x1c02185b300af 0x44604888b680bb 0xdfa0a2c47b0475))) (q (q (w 0x1704088416984b2 0x1c02e85b104b2 0x584206405d8086 0x3a8404141118662) (w 0x8ec0cf82a51f52 0x51411f83df0222 0x170456b80570b66 0x16fc69c896e8107)) (q (w 0x26dc56d87c30c86 0x342410281dd0e52 0x3eac2d98025163e 0x4462d98d730c36) (w 0x1cc01284f912d1 0x4740b186b50222 0xa0c13d8c550706 0x101c0f082f50662))))) (q (q (q (q (w 0x2e3c02b80830812 0xd7405f805d15ae 0x6400380430b82 0x661ed8eb4800f) (w 0x1022021c3e90929 0xf344fd405795ce 0x21f4492805d8042 0x26944678991129a)) (q (w 0x23044a3805c80e7 0x247443a898312f2 0x7d40f7884a80bb 0x7d4101883e8107) (w 0x21242fb883e8223 0x2eca0b0c84d10a2 0x3c46141b783a6 0x22da0e9c0150026))) (q (q (w 0x80e12c85fd1ce2 0x1252102c04307be 0x1024107832f0652 0x9b6102824b880e) (w 0xabe4c08b4f1101 0x6ca176cc310085 0x137c20e84f5010a 0x1b6400486fb0f56)) (q (w 0x380c1c04085815a 0x83c71783b71516 0x20f20d9c4070812 0x21821abc1ef03d2) (w 0xd5e1ab883f03f2 0x10242038335041d 0xec653d84948733 0x2dda04ec9930139)))) (q (q (q (w 0x2f4c1e4cf59096e 0xfbc34789a287df 0x12dc0be8b7887df 0x21644268849016a) (w 0x13ac1f783f1907a 0x37221f7c2d5000e 0xfbc4aa896f037e 0xfbe16a800709d6)) (q (w 0x3bd21fec331186d 0xcc474f41bf837e 0xf7c03e83df07de 0x3ca03ec5b305aa) (w 0xbd471783811c16 0xcbc25140f3880e 0x1024203820f0652 0x1f616a800700fa))) (q (q (w 0x1c03e8c4f04d9 0x15244b1407d85aa 0x3ae4042426d909a 0x1f3c4ec87211a2a) (w 0x47c09085bb1702 0xaa45a785890d1a 0x258c6a68e6d1cd6 0x246445c894310e2)) (q (w 0xb54003884d0a26 0xb54003824a810b 0xfbe03e85b119c2 0x39ac5a7811d05d9) (w 0xbb62d88ce110e2 0x12b425b83fd13d9 0x26dc3e185bb0b7e 0xf7c17680b50b6e)))))))) (q (q (q (q (w 0x16c467083ef0086 0xff44de42ed80fa 0x2d41d184ad096e 0xbb46c5826d1b1a) (w 0xb5400383ef0086 0xbb603e85b119c2 0x8142d88ce10495 0x1f42d88ce105da)) (q (w 0x35a203ec2d5000e 0x101c1078329065e 0x6d2102c0070812 0x3964021820300fa) (w 0xb5403e889d040a 0x10e16a800706ae 0x74a03ec20b1d69 0xcac58241d392f6))) (q (q (w 0xfac0c8807d0c66 0x92e2a48928840b 0x363413681610bee 0x6f60de86d085db) (w 0x8141658b1f0381 0xfac1d841c187d6 0x20e42a48814840b 0x16ec2de826d0972)) (q (w 0x1f3c0e082048763 0xfac20384090416 0x1b4468e89bc840b 0x16f429885810d6a) (w 0xcc41418b1f0b7e 0x23a43e787ef040a 0x101c10582f51a12 0xfac16a80070812)))) (q (q (q (w 0x78420442058086 0x10c1f5820507df 0x29845528888840b 0xb2c0e087cf0f86) (w 0x1024105889d092a 0x7061f5840705ea 0xff61c1852d0bc9 0x30ac2d08b191465)) (q (w 0x9ec14183fd0b66 0x1c575889f0382 0x82c40c840705ea 0xb5402183eb0812) (w 0x10c1f583ef040a 0x2764382814a8087 0x27d462889148297 0x24c40bb85b11266))) (q (q (w 0x1f3c4ec8f5903b6 0x8162c08ca68383 0xfae03681c10b7a 0x101625684b7164d) (w 0x24ba20ec5b11261 0x20c6ab884b07d6 0xb540038043111e 0x245450f89dc87d7)) (q (w 0x24cc12389f505c6 0x4740bb85b10706 0x3d640ee81db1262 0x2092244ca6113b2) (w 0x12dc25c893b1f02 0x20c49785bf095a 0x251c007111e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,1425561),(4,14794586003383372562438),(7,125355869667463),(9,125355869667467),(10,125355869667475),(11,119858311528586),(12,869297544030847121),(16,20771215915279992755492794126762762269),(17,117660630597718),(18,1425454),(22,128450951049373550557331463),(23,515043509127709532471063355532),(24,125356205236392),(26,1139547611097333965),(32,6899838974626232320078),(33,1139516820878532655),(37,119311374540951),(43,869287097797943326),(46,343046002499700639282416117588766390222879),(47,480499473145944359174848778923432426545168),(49,1139536064882999453),(50,117660227911766),(51,1135024766727962710),(54,76471642419525667053494336),(55,596749969572201874271532884104),(57,343046002945913650562752934472349242359839),(60,57491443542417847953778846112267059206),(62,869298093786636433),(64,16644980950),(65,864774697848676383),(66,337595834760901856653848516694102727983135),(70,119859250946183),(71,846779546565230738),(72,1094492369477509254),(76,11843318655411913613344),(77,9335020878032866091146),(78,131952939434096),(95,11678122127),(96,594245071879327059109264850984),(99,8892393620597372199057),(101,138552827887740),(106,11585379519488806314010),(107,1026915284315930640),(114,23878388113937700028153887),(115,128108406907051),(117,139104395567134),(120,52174511276858908223245567086349860904),(121,4624931665707395467671698890956832),(122,127242468005662085500534803),(123,136349106462736),(124,133603213631657),(129,1990686),(132,1031448571965456556),(135,136125575894832257351907518491613175422997),(136,83569393803297),(147,819738700904062999),(148,86742825904327642453377050),(150,6510814431904284138174343830298638),(152,702614320642777105),(162,986399930166952070),(165,8782503735888453515113983645982734),(173,119311374540943),(175,1062973769558474926),(176,86446239720615220084998168),(178,16309133482),(179,195614173281016867888986054670),(180,12282380457),(185,106390084321065884270723101),(186,1099011914909302966),(200,139101979648157),(202,100067102228595),(212,63140865388219903148654454255768895554),(217,564566551492592394642474107032),(218,2031646),(219,1121523865732440233),(220,279807093454708262015361998880),(222,9335115454173991379099),(223,5801299041201998267590826514448415),(224,480520742822382803408125323882063200460814),(232,128108339847318),(233,119858311528538),(235,34156139369260889183739936),(239,9335174022963071123625),(253,11806208973588706598929),(257,1139547607406141609),(258,139099832033373),(265,9335174016363987919017),(267,596758432643239455994438869056),(270,1089996466364448936),(271,2900067),(272,91819019944070),(273,94018043199622),(274,98416089710726),(275,124804368777350),(284,14905419600110310195234),(285,92918531571846),(286,95117554827398),(290,1094500068005314730),(292,8966135546051120488582),(293,9150422783422915624985),(294,1324087980348211239),(295,1324087979945549830),(297,76169411027717489888600151),(306,819750800968704134),(310,1116976276981882958),(314,9335038892982071083176),(320,13288415271),(325,105559156768832),(326,117659288272951),(327,1342097980676988938),(328,1342104577746755594),(339,837765199746654346),(343,5030577370715277311384546957320214),(346,1139547611231649980),(348,1139540462795317436),(350,7896044221049846505558),(363,1059696320886729280101571313679),(365,20771215915288153484462613428554760226),(374,47524931426690525857861217938963693599),(411,7084252339176946802719),(416,12214755358),(418,14020088509750865256508),(421,16241836062),(426,102266796662930),(427,85772108308513),(428,133053390676114),(429,9335169527061702779053),(430,106114214731921),(433,10551803340134145040398),(434,86443509174609665346363424),(436,16241336398),(438,9335137994165514993809),(439,136905372598321),(442,16616688732437931716369072554770653190),(455,86446239720617422464172079),(460,1085473625686114456),(465,29319808793381737081315342),(472,106394622395774242019573792),(473,6936818042713054355603),(484,2292152472179838242480248364195865),(490,1080943078694838302),(501,76471310378165326704017455),(503,12953550881),(504,39880612788016990415061760581847736344),(506,112713499369645),(509,136905372516391),(510,127557778727078),(514,70124781880059662768398400),(519,10551974491763392094230),(523,15838961803),(526,120409408847936),(529,14794739153262386675778),(538,76473745663678469782593736),(539,1468220762355195910),(541,981896331680506002),(546,8928926761944420720733),(550,111234457600773036735569960),(552,100617059377302),(554,132506990280785),(556,16711753881),(557,15168250022),(558,1414234198319259674),(559,16711819465),(564,34155991763780352463994912),(568,1486230763086635018),(569,86447494099196842124509198),(571,842268248611438731),(576,106394364519677170971017248),(579,111230362392054681878339632),(580,4828372702748950239803155171764649399154843662),(583,9298248970029465772060),(586,125356607897768),(593,871586259299331782379156734016),(608,132504641470609),(616,16107839632),(617,117112015749264),(619,85771571437601),(620,817138956703450858333309304903),(621,136349106233360),(626,1099011914909573335),(629,136353804386393),(630,100615112966278),(631,102258474082319),(635,41875022689151479444439091861596135446),(638,1121528813937524912),(639,963853889651286094),(640,133605831188693),(642,106114617516192),(643,106393515469506790379749393),(645,1135044011536818345),(646,1031448572166881454),(648,8929066404873044705419),(653,10551929462364255281166),(655,13577312602188029485073),(661,16712081497),(671,134704335896755),(680,1094478076094898349),(681,1026940026482163865),(683,1135026959375114270),(698,139104933011638),(711,9335079425928473149594),(715,2515266406971510306941989988876316),(716,1139544312226996437),(719,47524322875165184820519540624801914894),(725,138553297944732),(726,66497856896844568011686036),(727,125355869692072),(732,616566981956874076480680189984),(739,26296350451642499535708185),(758,15235465271),(759,1094498968963268755),(760,7627077364375599745621268613234728),(761,1621361843598065704),(763,86441553765684210439553055),(767,10551785325185745502233),(771,1117024664151195814),(772,16309231817),(773,1085495068780265643),(779,15168282794),(785,307042076661126502511570075692),(794,76473745654666869729501338),(796,1135039063399170220),(803,15906709713),(810,1094478076094898330),(819,170157800778040553344717729201773397532706),(822,9335174031210750632114),(828,13724918087124272185396),(829,13724936103172250435636),(832,9335156016812308332710),(835,136355885498580),(836,138554908754132),(837,138555110105300),(844,1837534626315943990),(847,37783396411922745173442592),(867,1139543210836074669),(873,14351864145614343323654),(875,14499438098204019736582),(877,14315123789751604543522),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,3023169),(883,3514655),(884,3547451),(886,14499591230488700059682),(891,3350793),(892,3219725),(894,130573175505888748673638448),(895,3350797),(896,3481873),(898,3547409),(899,14647165183078376472610),(900,123615100291544634567647238),(901,136905372827824),(902,3350805),(903,3186967),(906,3449113),(907,3547417),(908,9187528012779088347305),(910,3416349),(913,3023135),(917,136905573982361),(918,1589853683737419790),(919,2515266397298923014271456770277404),(920,14499591248083033849922),(921,2434171432993476226266909538533430),(922,1819520227806462006),(923,3187043),(924,846779546028261515),(925,3186983),(927,3350823),(928,3186987),(929,111063225180314),(931,3350827),(934,3481903),(936,34155991687194967395319822),(939,3350833),(942,1292586425543950368),(947,3416379),(950,53199119357155448965939336),(951,1089973376687399081),(952,3350845),(953,80273610948675),(959,3547457),(960,3187015),(961,15975704609030874193934),(962,14647165200672710262850),(963,3318091),(965,14942313105852063088706),(966,15052993570294320398402),(967,80273610948709),(970,80273610948638),(971,133605025431686),(973,1089951383434608754),(976,3481935),(985,1080944184179867760),(987,2842911),(991,132506319544525),(995,1121530463943147702),(998,1116972981198831736),(1000,3579064710499651502097),(1006,277331515718200797126260490274),(1009,1089954680358510679),(1011,124259512172683),(1013,139101174358189),(1016,3416435),(1019,91284893901607603404111910),(1023,125356339462312),(1024,3449209),(1025,11806208973589243494429),(1026,12282150951),(1027,133605831123122),(1029,29319698112943136233275424),(1030,34155069322960886986653713),(1033,29319698112917294823981078),(1039,106115422879917),(1057,94569275523096),(1074,8296213655892576140887563882840074),(1091,123617277192009961460531234),(1092,827035228849661836432723279902),(1107,96768768655499),(1108,136905372827856),(1110,601707171482019217629267410998),(1114,864771402066083904),(1115,133053390708902),(1117,80273610948686),(1119,117659288272982),(1123,80273610948704),(1126,12214599767),(1130,1914091971287842864),(1132,616566981956874076480680198176),(1134,138550009200764),(1139,133606502015149),(1140,130872971697813208642609166),(1147,132505111208081),(1148,8296213655892576140887563882962958),(1238,783705507583754289),(1239,1639378441399271468),(1240,8855301942176215605295),(1241,12322934001327489499206),(1242,125359158403281),(1243,3383583),(1246,1117024659184681049),(1247,10551947470165694996502),(1249,1292568830941724704),(1250,10551974489564368805902),(1251,16309354694),(1252,3383599),(1253,12986944725439260139551),(1255,29319698112917294823948302),(1256,9150666049830000328902),(1260,3547423),(1261,102816082608270),(1262,103366643630123),(1265,100617059221639),(1266,100617059246215),(1269,11806425149669892284448),(1270,8855419025868775497821),(1271,14206428078128464511811598),(1272,8855139778499468304443),(1274,10551947470165694996494),(1275,86441775180659589822799886),(1276,62871706699349633019265160),(1279,16644751542),(1280,1080956830509563958),(1282,1094477525801844870),(1283,109962371203209),(1285,16644980823),(1286,1364608281359892494),(1290,139104396050640),(1291,127558516924591),(1293,1139547611231568050),(1294,19647258394216945615552526),(1296,309521584070576447957808676896),(1297,1121530463808848073),(1298,963850593868234838),(1299,12765998174450513305626),(1300,3514721),(1304,24181431311148993462222862),(1305,34156139337730741036646417),(1306,9298140877039728304144),(1307,3383643),(1308,29319845736440270149992480),(1310,1418650926796947470),(1312,14020088512500852293692),(1315,100617126535338),(1316,1139547611097038878),(1320,138555109851260),(1321,1094477526070509718),(1323,16644489294),(1325,1116992773347090489),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,869298093920985248),(1332,100617260753046),(1333,1139536064883155144),(1334,3416445),(1337,2434136757675242939008448914014232),(1338,16644751456),(1339,1026926830194925743),(1340,14315123807345938333762),(1341,16980418748),(1343,16644751390),(1345,139104933011672),(1346,1785943),(1347,106115422896301),(1348,16309330098),(1349,103366643826827),(1351,102816149790886),(1352,129755929600175),(1353,102266795909178),(1354,136355683762240),(1357,133055269830720),(1358,1139547611231699122),(1359,111230030526305587991805976),(1360,16309387434),(1361,19647258394225192422604814),(1362,3383631),(1364,29319698112943135964528654),(1365,3416411),(1366,1135044010932404336),(1367,2744607),(1368,24181431293125797785845774),(1369,1121524414682103894),(1371,1139543209829310624),(1373,29319661219454985995280398),(1374,127556637876399),(1375,100617059385486),(1376,1134992872366907451),(1377,8929061886975671803965),(1378,19647110820264355939139598),(1379,2028466290842674116885172300431366),(1382,981870487116439579),(1383,16309330130),(1384,14508844000472858901004302),(1386,2040037),(1388,132505715417264),(1389,3481969),(1390,1914091971019407408),(1391,1441249191900184608),(1392,16309387466),(1393,138553096110173),(1394,13557538989),(1395,869298643206905886),(1396,16241336416),(1397,132504104607774),(1399,123616834470152191827386402),(1400,1288114707726852110),(1401,9335137999114659856584),(1402,19647258443769736931311642),(1404,2028404384168011861222355525255174),(1405,128104850071694),(1406,15569838119),(1407,13577312604388730871887),(1409,15167873163),(1411,15167774859),(1413,139104932995265),(1414,139104597450972),(1415,79170139185167),(1417,103915594293390),(1418,11585073225236054728730),(1419,125356607897623),(1421,139102985756733),(1423,131951059804241),(1425,8412557569159909957800),(1428,1080959577744744497),(1429,102266796662923),(1430,7084252354570109820987),(1431,1026942225639637192),(1435,874060931337305936670510252112),(1436,16711876713),(1437,136903694622889),(1438,1094477526070542490),(1439,846779546028187787),(1440,12323469967616364896270),(1441,119311374540934),(1442,29319845722916825407553568),(1443,1099011914909311159),(1444,133603213631638),(1445,10551929453568162258958),(1446,1292586425544015904),(1447,29319808829410534100279318),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,1121523865732432041),(1451,1032515441575152628765896966170),(1453,16376553682),(1455,846779546028318867),(1457,1139540462862344379),(1458,1085497268139204777),(1460,109412682498185),(1461,136905372598448),(1463,106115489833113),(1465,1094495118525128843),(1467,1292586425275514912),(1468,29319698112917294823981070),(1469,111230362982079015997546604),(1470,10551803340134145040406),(1473,122406174417886809864421391),(1474,132506319249577),(1476,1103515514603757734),(1477,106114214789265),(1478,1878069771875614780),(1482,933918),(1483,788225053955334286),(1484,1585381974309830688),(1486,10551929453568162258970),(1487,37782510927659966457446429),(1489,106115489833105),(1490,1508768004824694864),(1491,16712007769),(1493,111225344855148633803726895),(1494,139104932995102),(1495,118209782268039),(1496,1017914133046411399),(1497,16711876777),(1498,37783212016548400826384464),(1499,136904365760681),(1500,116010960470195),(1503,136905574195416),(1504,1139547611231781084),(1505,1085492868750647441),(1506,15838306347),(1509,12765561280205473407007),(1510,9298276039463033012434),(1512,129757540466892),(1513,16643711054),(1515,842269349196734606),(1516,10551893412126692425745),(1518,12282380423),(1520,8412697185146203603100),(1522,9298239962829606625341),(1523,114856845130878787506634812),(1525,132505111232685),(1526,1135040712867938506),(1527,1121529913046376658),(1528,792729753094414482),(1529,453113559839192391425502478367),(1530,297137347420983308888509530152),(1534,8855306445777454497936),(1537,1288114707726852118),(1540,34155991687204313848217632),(1541,12765709898993713274909),(1542,66498742345056558871937164),(1543,9335169527061367455956),(1544,1121529913046393045),(1545,1139543212178481356),(1546,29319845722916825407553565),(1547,100957333602311148436799560),(1549,297137347420929252496962289698),(1550,11806353092076122865689),(1551,1139544311555875029),(1552,132506319397062),(1553,1661881594719895584),(1554,132506990485703),(1555,136904366022857),(1557,127557711364185),(1558,12322825909438941618190),(1559,127556637876393),(1560,12282306710),(1561,1715924790516842528),(1562,37783211944482009621430304),(1563,139104395854000),(1564,8560081976655523029137),(1565,1504313881341321230),(1566,13557440685),(1567,34156139369260888915304480),(1569,133606502277338),(1571,29319845686869884500394006),(1572,139104395927753),(1574,103366643654795),(1576,139100771688602),(1577,106115422855322),(1578,133603213631654),(1579,6936818041062713122950),(1583,247603725590029681966163705866),(1585,1085497266528592017),(1586,1044959370579132584),(1587,1139544862318362829),(1588,86749614598901636551639072),(1591,1121521666105204940),(1592,127558517203158),(1593,1121521666105114777),(1594,871585959133831136440144814112),(1595,16712081624),(1598,16711876809),(1599,14020647011082119643196),(1600,114857140314784724117102651),(1601,139102986518701),(1603,11806479192865622130720),(1604,11806479192865622065184),(1605,139102986395821),(1607,1089974476467519658),(1608,100067437764751),(1609,842273746773524627),(1611,136905372663977),(1612,86446608641996889503555598),(1616,16712106153),(1618,1139540462862180509),(1619,139102986281117),(1620,34155991763778151360233489),(1621,27808651491857247890653210),(1622,10551929440923711381518),(1623,76473745654662473696542925),(1624,138554908754137),(1627,963870386016665623),(1630,819708462857895969),(1636,136902486597798),(1637,309514329630138468605683433504),(1638,16309108906),(1639,14020088505352482938909),(1640,11806479223652350337056),(1641,114859759342597481028821024),(1642,117269494144196338226946082),(1643,122407096840658888262115334),(1644,11806208973589042167833),(1645,122105197422654854925770786),(1646,100067102228534),(1649,29319808829438021958082586),(1651,792729752825897095),(1652,8892272008013733568687),(1653,103366643802266),(1654,16309231829),(1655,15200554014284406333471),(1656,127558516859049),(1658,124259445063818),(1659,29319698112943136232964110),(1660,100059182276633),(1663,62871485144761566481203340),(1664,7121294492848293650486),(1665,8117414157133615882380),(1666,70427603630808318149271692),(1667,1080963972637270070),(1668,9664061455),(1669,1094500068340973772),(1670,96768768688297),(1672,103366643761299),(1674,10551947455322220896270),(1677,133053390708905),(1680,114912589840528),(1681,98416425255046),(1682,8966135548799832473746),(1683,1094498968963571890),(1684,16616688737389691836617105506075492358),(1685,12282355862),(1686,64684099083895969310842941),(1687,68915228853171165716365446),(1688,1017922379652120710),(1689,8338896705749735817350),(1690,1876088),(1694,9298240001317547622554),(1695,15167774855),(1697,136905372745894),(1698,13577312602188029493265),(1700,34155733468823776722681870),(1701,12886081569),(1702,102265051004955),(1704,14362083383),(1705,12987070831177165439005),(1706,12322934001327489499150),(1707,105557411618831),(1708,100617059156107),(1709,8929021365024385925136),(1710,133052451061874),(1712,8929093423722029793394),(1713,8412584590757808431250),(1715,1026917483809177768),(1716,11544100894),(1717,1135043461848514738),(1718,103366643810479),(1719,846779546095444141),(1720,12550758446),(1721,1139547061408858300),(1722,105564660367424),(1723,1135039062660751530),(1724,824256600088977543),(1725,102816283992218),(1726,124259176595590),(1727,16309354662),(1728,9335142475223409205418),(1729,96218878623886),(1730,139103389049005),(1731,139103388950701),(1732,1134992874514653275),(1733,9150287705671201398812),(1734,9150566928848098377817),(1738,968374537145409671),(1739,12986944725439192760337),(1742,1017933375103950986),(1743,792729753027223687),(1744,279803768724178326555694850080),(1745,100059182391311),(1746,100617126535334),(1747,139102986543292),(1749,136354073067610),(1750,9335115476167445512380),(1751,132504708571309),(1752,132506319184045),(1753,1115127105272613118710286232465629873531076614),(1754,130303873360038),(1755,12987016787981905813536),(1758,139101174456496),(1761,16241057822),(1762,136905506545833),(1765,12987016787981637378080),(1767,8006850813222590808208),(1768,120409946644614),(1769,119311374590104),(1772,16712106225),(1773,1134986279256858705),(1774,702640713217220636),(1775,119860794843274),(1776,125909249769676),(1778,1876186),(1779,16175112368),(1780,12282093703),(1781,100065759387672),(1782,792729752087707787),(1783,1062973769357050028),(1784,1094504464306806958),(1785,79172421288017),(1786,12282380463),(1787,1135039062660710570),(1788,1026926829792256142),(1790,136350985945208),(1791,14362239072),(1792,16242098272),(1794,1049431082355728518),(1795,68915893012529460567990440),(1796,977397680794960023),(1801,15235121320),(1802,8412490009117648306310),(1803,106115422871725),(1804,1089950282312196177),(1805,819684821075894287),(1806,106115489980585),(1808,111063225196653),(1810,1012654900665982928595003260938),(1811,130304678666394),(1812,1085463728873414798),(1813,8412557564211637756058),(1814,842269348726972551),(1815,1026926829926490257),(1817,842270998262898835),(1818,102816619511955),(1819,133603213631623),(1820,1026921331898515606),(1821,1026921331898507399),(1822,8006783227888810475654),(1824,66800641758581733673107611),(1826,72544257030985172911259788),(1827,9298262511619103187123),(1828,824254950485901447),(1829,851276548451647627),(1832,118209782366355),(1833,125356607897750),(1836,106115557187614),(1837,138555177189608),(1838,1135044011537342633),(1839,138555177189545),(1840,1000293335139089261252850286626),(1841,16643940382),(1843,136905372655767),(1844,13577925153312285229104),(1845,14429143118),(1846,11544100942),(1848,139104933011688),(1850,981870484633411611),(1851,86446239585456102966550542),(1852,9187564040474582171816),(1853,1139544861982597307),(1854,963870386016215063),(1856,11544100960),(1857,85768014356507),(1858,963872585039691799),(1859,79167052046361),(1860,225322920576877649162462814222),(1862,13023757126250176700438),(1863,279803768724178316658479456278),(1864,12322780866295170981919),(1867,52780920479773),(1868,6442835983),(1869,11806425149670160719904),(1870,11806208974138932191257),(1872,1135039063398908045),(1873,1621361843598065703),(1875,23878056036510077672480790),(1877,10588994098295986184221),(1878,19647110815760756311769105),(1879,16242098231),(1880,16711983320),(1881,869298093920878737),(1887,117660629778465),(1888,122408351372412926619615298),(1889,11806461196059701379097),(1892,123315045737123898500644930),(1893,12282364079),(1894,102266863665267),(1898,1445673074652561422),(1899,9150666048727065870478),(1900,100617126535341),(1905,1121528812326486185),(1906,50180385215554181418736295569766285346),(1909,124259176595599),(1910,106390084321065885076029457),(1911,963823652342865937),(1913,7895909093815544946774),(1920,1085485169820164182),(1922,13577312602188029632529),(1924,139104932995248),(1925,12282150958),(1926,106114684526737),(1928,12281298967),(1931,1121524412534620214),(1932,963141229284086599958348816394),(1934,123314123386407213708361757),(1938,11584825526706189361181),(1939,1121528813668802729),(1942,9298280541960531271859),(1943,702630266581557309),(1948,124257498931370),(1949,124257364713626),(1950,14955417426364607916704153666395979791),(1957,702630267856855070),(1958,136905372442797),(1959,1000285777286411089550051131417),(1960,128105386942614),(1961,1000285777286411091199117246489),(1962,824254950418817166),(1963,10551893420373096783894),(1964,86441406191725022686732313),(1965,16644874355),(1972,1139543210835968173),(1973,9335079425928473149579),(1974,9335079424828357542027),(1980,1139547061072363632),(1983,15369650290),(1988,9335151509912937783469),(1991,129757674307752),(1996,9335137989216303423643),(2004,129757070311563),(2010,134702188167317),(2012,463044889616714080114094374943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2081626 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c42a48bb3127d 0x35d424487cf0946 0x212c49786b707d6 0x10c44780831aae) (w 0x10721f5c2d5000e 0x10762df89330a76 0x212c03683a30382 0x1b616a80070106)) (q (w 0x7067ac8d150515 0xccc202828500dd 0x12dc25c893b104a 0xe8c20e406f895a) (w 0x26dc3e18d7500de 0x21b4108806d0382 0x212c6ab808307d6 0x1c021888f125e))) (q (q (w 0x20cc06b404385aa 0x33341628ae080db 0x217c2a489aa80df 0x27642fb81b481af) (w 0x13bc2cf41c18f9e 0x214449428b911a 0x157c2d9828b0382 0x2b8c2dd87cf13b2)) (q (w 0x276414540858abe 0x7062af87cf0382 0x20444ec82ed0369 0x362c2af83cd0d82) (w 0x92e125884885db 0x186c2568c631379 0xbb41d885bd1b6e 0x1c125826d0382)))) (q (q (q (w 0xb5400380d705aa 0x2140e0c55f15c6 0xbb67358954810b 0x1a3c53f8f5910b9) (w 0x3d6445243eb8a26 0x27641f5440590be 0x2e8c41c43eb8f9e 0x363220ec4b90d1e)) (q (w 0x2252244c4eb0b62 0xbb41c785b1037e 0x16c47798974837f 0x27640df438f95c6) (w 0x128e1c785bb0f9e 0x12964268d4d16a1 0x27641f584df9126 0x1c24484a30f9e))) (q (q (w 0x3d6441e44f385aa 0x1c20285951e96 0x165444044f585aa 0x144c3478a5109f3) (w 0x21c42ca896489f7 0x13ee27d85ba8a07 0x1f3c58788e90369 0x6d41b28918836b)) (q (w 0x376a0dac7cf13b2 0xd962df85bb0b0e 0x161c1d84517836a 0x1c28b80d7036a) (w 0x31bc35841b585aa 0x1aec19d86270ce2 0x23a4444861b0596 0x16cc68484730b0e))))) (q (q (q (q (w 0x6d456a855f05aa 0x1f3c4ec8a6105ea 0x1f1453687c3154a 0x269447486fc8a2f) (w 0x2c7c2de85870aae 0x34241b2853118ee 0x145c29cc55f05ea 0x225a28bc2f5036a)) (q (w 0x153e47488950b62 0xfac4498cad1099 0x1f3c4ec8d090a9e 0xfea1f5c2d5000e) (w 0x12a419d82e10866 0x222444984b90596 0xb5468488e91032 0x2a941f58a6105ea))) (q (q (w 0xfae17a87cf0f86 0x12e441685b11055 0x10745e943fb85da 0x16fc204820b07f6) (w 0x78416a80070912 0x16c44be441d8812 0x121c2988c7712de 0xfec3f785bf0b7a)) (q (w 0xfee68482f50a9e 0x16fc58f832b0929 0x2c7c54f448795aa 0x14ec6158c770bd2) (w 0x23a43f784870a62 0x144c17a82d5000e 0x159629d8d96890f 0x121c41f88191126)))) (q (q (q (w 0x1c684841d07f6 0x82c28b83eb05aa 0xfae203840903c2 0x10764d2859510f9) (w 0x16ec1f885030792 0x227c7a58db687e3 0x210a243c8a51126 0xb5400383f10a76)) (q (w 0xbb46db809c8a2f 0x145e2438517071e 0x276447480b50949 0x186c6f888a08adf) (w 0x227c25b86430d26 0xb54003856f1126 0x2b8c02e456f85ea 0x2b6c2b781be80bb))) (q (q (w 0x145c3e787c913b2 0x70475884948a2f 0x7066c485bb0a62 0x21c44b288b900bd) (w 0x35a43e789d90bee 0xa2c7418569082a 0x27642af8d8902c2 0x7043e18a370f9e)) (q (w 0x83c06283290a2e 0x101c0f083eb0732 0x17e16a80070812 0x14c435a81b50911) (w 0x16fa0e0c2d5000e 0x186c5194399963e 0x23a440c889f1112 0xfae53082d51a12)))))) (q (q (q (q (q (w 0xe643e787c3154a 0xcbc19882830382 0x102420381e105ea 0x12e4419405f80be) (w 0x12220e0c4951cda 0x7042df853118ee 0x2a141fd41c18656 0xe6462984890336)) (q (w 0x1c10781c10676 0x12dc4c941c185aa 0x16ec571850301e6 0xcd4204820b0b7e) (w 0x3cc0d943fb880e 0x14c42448eb101e7 0x1c0e0820b07f6 0x101c204805f05aa))) (q (q (w 0xec42c380d68383 0x1c1b285390763 0x36dc4c943fb85aa 0xcd46c481b312ba) (w 0x7042af83fb0416 0x102402f82d5000e 0x14ec4ba41b3880e 0x13e44d541c190be)) (q (w 0xec61d8836487f7 0x22740cd8c530929 0x153c28988e90b66 0xb540038d09041e) (w 0x82c00380f289f3 0x2d447440f38812 0xb54079889d12ba 0x2baa079c40705ea)))) (q (q (q (w 0x89228bc2f511d2 0xd340cb8247175e 0xcec5438c5305c2 0x13e42af85b30a2e) (w 0x1c0798d09041e 0xbd42048a6105aa 0x76c44b40f3880e 0x258a27cc1770336)) (q (w 0x494176436986d2 0x76c0ec80b5109a 0x6cc07987ce8a2f 0x13e44ee40f380be) (w 0x1f3c53089d905be 0xb5400384890b7e 0x157c1fe85b28367 0x396c6848b1f0366))) (q (q (w 0x9ec141820f18aa 0x101c17a832f0662 0xb5400380f30812 0x16ea02fc3ef00be) (w 0xfc2079c4ff0a06 0x1c25185bf08aa 0x5cc42c41b385aa 0xe3c6db4173907a)) (q (w 0x7040b9853b12de 0x12a428a838e82e7 0x5cc32884ad0b7a 0x1c2d880f3016a) (w 0x13d45cc43ef85aa 0x5cc4ec8651037e 0x16c41f780f30f4a 0xb5400381b300ba))))) (q (q (q (q (w 0x121c7a5848080bb 0x212202ec05d114a 0x12947ac883d02fa 0x2a8445041b38a2e) (w 0x27640df81b30d26 0xb54003805d0f9e 0xb0416782c707ce 0x3bc36f405d80be)) (q (w 0x103c3c680ad0162 0x31a42a189f50042 0x22e44a1891910e2 0x12f44b2895b109a) (w 0x194424380731b6e 0x16ec2de84ad0896 0x1ce6c482d5000e 0x28dc1458e83144d))) (q (q (w 0x1cc3e787c313b2 0xb3c02e855f1b12 0x2b5424a83e7058e 0x128a02ec05f077a) (w 0x1432039c48909f6 0x2c616a84951c26 0xb5400384f300e5 0x17405883e7010a)) (q (w 0x28844cb405d80be 0x34d45a385950a92 0x210c70985d510f6 0xf741ed849511ba) (w 0xef416a800700ba 0x7bc421405d80be 0x1741ab8ae707ce 0x17602f82d5000e)))) (q (q (q (w 0x3c32039c3311dc5 0x12b40394085865e 0x15fa058c5bf0732 0xa2430b40ef828a) (w 0x16cc48e83a518de 0x198c1a881c301de 0x1abc72d840d0a7e 0x95c13d833f0d6a)) (q (w 0x4741c1838104fe 0x1c28b81dd02ee 0xf7412083bd05aa 0xfaa077c0851a12) (w 0x2a940778f2707aa 0x1f3c3e189d90dd2 0x21402f82410162 0x30ec27f40b180ba))) (q (q (w 0x25f2077c5b10afe 0x3bc4ab882d0a3e 0xb540038adb0f42 0x16c444a40ef963e) (w 0x77441f88970a76 0x47429f80ef0e52 0xe0c1bf81c30376 0xa0c13f8603081a)) (q (w 0x14c435886b50bd2 0xf7416a80070162 0x1740428d0900be 0x1abc2918f508163) (w 0xd1423940ef8d62 0x1f3c3e289d914da 0x6ce2988bb2828b 0x3bc338814506ca))))))) (q (q (q (q (q (q (w 0x3424058855f0b66 0xf7402e83bd010a 0x17e432940b180be 0x12b402e83310377) (w 0x1c05884890b7e 0x174042839905aa 0xb5400380b10912 0x77408e8c30837f)) (q (w 0x6fc0e1c7cf13b2 0x29fc02e80851a12 0x141a0dfc0b10b62 0x225c4c1882d0386) (w 0xb540038489037e 0x1740428d090162 0x24a466b8e60837f 0x27d409088af122e))) (q (q (w 0x70e2e681dd03b6 0x129c33b846d0fb9 0x224c45183030972 0xadc0e188851032) (w 0x11cc0b085870d82 0x27645528a6d0b9a 0x1f3c3e187c5028a 0x6fc2af81b50762)) (q (w 0xb5400380b11a12 0x17c1ee8267077a 0x1072058c05d010a 0x16fc25b84ad00e6) (w 0x140a039c0f30b76 0x2592079c38f09ea 0x32820a2c975080a 0x3cc0a286bf0ce2)))) (q (q (q (w 0x1f3c3e289d914da 0xef416a800700e6 0x16c402f805d0162 0x2d4396838280e7) (w 0x13fc13f860302e6 0x1c2d880731856 0x2c41f98e5905aa 0x1ce02f805d047e)) (q (w 0x3c9c4be8b171d1d 0x904039895715c6 0x8fc05883f31cb2 0x16ea039c05f00ba) (w 0x1cc0588d890366 0x2d468a40f380ba 0x5864418965028b 0x1f144ec8a6d0d7e))) (q (q (w 0x3bc33880f30f9e 0x1cc2af8d890b66 0x2c41f98e59077a 0x1ce02f805d047e) (w 0xfcc2d880f90101 0x17c02e823f0162 0x12b45f340ef80e6 0x1f0c2dd85bd01ae)) (q (w 0x3ce39289b714da 0x5dc4bf834f1f71 0x255c4c185171482 0x2d3c24740f99302) (w 0xe0c62a811d055e 0x1b0430d8b6504fe 0x16ec3e28a6d0d7e 0x29b407c816115c6))))) (q (q (q (q (w 0xfcc72c85bb0f8a 0x17419880f3047e 0x1cc05880ef15c6 0xb54003805f077a) (w 0x9b40a28d8a82e7 0xcc407981730912 0x39641de82d5000e 0x17c02e823f07e6)) (q (w 0x2c40778ae300e6 0x9b425b89bc81e7 0x2d5a0a2c5bb0b7a 0x21c41b4817f069e) (w 0xe041a7848e82e7 0x77468a811d1102 0x58435f8173016a 0x1f144ec8a6d01f2))) (q (q (w 0x2b8c07981450f9e 0xef416a800701de 0x8fc05883f31cb2 0x17e039805f00ba) (w 0x1ce0f98201107d 0x1cc40c81ef1029 0x17c1ab808500e7 0x17616a800700ba)) (q (w 0x20b202fcbd312a9 0xb82058c9570156 0x25f441680b10606 0x21640fc887c8163) (w 0x3ce1658b6a81df 0x2aec10b893f095a 0x355c1e4893b0d1e 0x212c2d88067125e)))) (q (q (q (w 0xb54003888f0106 0x27642fb892e80cf 0x24cc2c385bb0f9e 0x20c48a894100ce) (w 0x19e16a8007111e 0x12e449d88f71049 0x3e62de8db7095a 0x161c2fb89b70f86)) (q (w 0x24c42d88933125e 0x245442580670a76 0x1c44780831282 0x10c02e8d7505aa) (w 0x516235806e80cf 0x24bc29d8b4d1eb1 0x20c42585b11262 0x58616a8007111e))) (q (q (w 0xee412982c30395 0xf840cd8931076e 0x1654499886d0b62 0x5ce4a085810b0e) (w 0xb7c1718269049d 0xf841dc873d0512 0x21b40bb818d0dae 0x34540ed80ed0242)) (q (w 0x1f3c53089d903ba 0x24b4459836b0b76 0x212c04181731266 0x10c02e82d5000e) (w 0x1e3425784a68367 0x4840c686df158e 0x2a940ee81db01da 0x3e43e787c313b2)))))) (q (q (q (q (q (w 0x355c0d985430a8e 0x5cc0b08933125e 0x212c44780831aea 0x24b445982d5000e) (w 0x19c021805d126e 0x2edc5c48ca080cf 0x2a6c347893f04b2 0x10c02e80670a26)) (q (w 0x1f3c4ec8c9881f3 0x24cc2c389390b76 0x47474741619282 0x9fc30183831276) (w 0x14c42a4893f0d6a 0x24bc6ab858702c2 0x3e449885b11266 0x212c4a0888f0106))) (q (q (w 0xb54003804300ba 0x1ffa021c067047e 0x7bc02b405d9a6a 0x19e4ec8f5880af) (w 0x294a07cc3f70085 0x82c15e4161806e 0x1f61f3807c82e7 0x89a0d9c42b0ab9)) (q (w 0x4a0dac13f0282 0x12e441b41bf87ce 0x12dc4e741c392c2 0x27647ab4201816a) (w 0x4c0078e14842f 0xe0c13d87fe84a7 0xf7c53d8dbd0702 0x9b674183a684d3)))) (q (q (q (w 0x2d0a145c3e70929 0x1b2157c03f0a4a 0xb2c19d42bd83e6 0x21ac0bf891c8677) (w 0xe66346885c86cb 0x32a21d8c7e50c89 0x283416f43c98606 0xfae349889487ab)) (q (w 0x102435a816304d1 0x16546ee416387be 0x14ec4b743ef9bb6 0x118c02c43f190b2) (w 0x38121f9c0d901be 0xb4475043fd850a 0x107616a89b0880b 0x11da093c36b024d))) (q (q (w 0x5cc011444b832e 0x11562ea801282e7 0xd6a0dbc5fd036d 0x112c04d435b9616) (w 0x112e5858e5c8137 0x188a231c5c91835 0x175434044738b96 0x1206121863488ef)) (q (w 0x82243c1f11d59 0x8b4226402183d2 0x122672083b8889b 0x13f20a5c1eb0295) (w 0x7fc5cf448f9bce 0xe8e0f483a28947 0x129a252c2411e4d 0x109c26944f38972))))) (q (q (q (q (w 0x20b42c4881689a7 0xb1616285ae89eb 0x20aa27cc18519c5 0x4945be44db89b6) (w 0x13f66e1889489f7 0x3e4283cae91319 0x29c0f28d148a1b 0x229441d89831106)) (q (w 0x227c0f1887c83cb 0x147e1678df68a2f 0x181a29cc34d0449 0x13ec43e453f84be) (w 0x22622a7c859113e 0x4c626b882f0262 0x153e4b7854f1249 0x21622aec3e714c5))) (q (q (w 0x78c43b45178a2e 0x15ce05489608adf 0xf2e1d583cb051d 0x3b2a2bfc3cd1e49) (w 0x29c68a459b863a 0x223448e886b1046 0x167e1a68e508b3b 0xed22d0c50d0049)) (q (w 0x1ffc2dbc37f05ca 0x3b2c1a68d628b83 0x2022e2c25f06fe 0x44444745eb8282) (w 0x30cc1a246038106 0x3dac1dc43458b0e 0x181414c80128c0b 0x18163bf89ea8533)))) (q (q (q (w 0x1812306cc230c89 0x16fc30687cf0d46 0x1b944f546058602 0xc0435086a50c8a) (w 0xcde19b888e8c1f 0x1f9a310c0b512bd 0x4fc64946238546 0x18d610381c48c63)) (q (w 0x18de150834d0775 0xcdc0ff81f510c1 0x22d40fa879483ff 0x17be1a885ee866f) (w 0x11f2320c1f51145 0x94417546498926 0x199a330c3210c9f 0xf0c1d4466799a2))) (q (q (w 0x414083866e8753 0x19ce0fa8d74820f 0x352280c5010b4d 0xa7c1dd40d58ed6) (w 0x49e0938cb68b4f 0x15a233ac0a9102d 0x2a441d4681831e 0x214c74388988d0b)) (q (w 0x78c447407380e6 0x20f234ec86d1096 0xf3465546a183da 0x2bf417046a3830a) (w 0x1a9e2e78de08d4b 0x310c2e1849f0a01 0x12e43ae8bd88a03 0x7bc0918e8e8d53)))))))) (q (q (q (q (q (q (q (w 0x1b1659d840c8d7b 0x1f52350c1e70d41 0x12dc4be46c98df2 0x17dc44c46cb92ae) (w 0x3a5c43b46cd92ee 0xbc2367c1ff126a 0xcb440c46d5864e 0x2b3c29385de8db3)) (q (w 0x5b2372c5cf0ba2 0x16a2375c115026e 0x310c2e1849f183e 0x12dc44f45a98a02) (w 0x9fc3ff46f39126 0x1b0c22d89c70cd6 0x310c2e184390c5a 0x169435385a30862))) (q (q (w 0xcda280c5010b52 0x82c75945a3816e 0x1a9e4f8893a8b53 0x1a8441f81f710c1) (w 0x3cbc4b241f78d3a 0x1a8652d83fe8d3b 0x272425d83030761 0x25f44ab80b1105a)) (q (w 0x2234755859c8163 0xec648e892b10d6 0x16761dc8b23076d 0x89a37ac26119cd) (w 0x95466446f98326 0x10f413085e68df7 0x1be60cb86f88dfb 0xd8415d83711dc9)))) (q (q (q (w 0x36840dc8e9b0b92 0x6e610c830108d2 0x2a4210cc6650d61 0xb7a1b8c49f0926) (w 0x2b12277c30109de 0x2632332c0a90622 0x32f448346418c82 0x1a4434a89a68e07)) (q (w 0x1c6e34689108e23 0x88a38fc711121e 0x1c861c28d95027e 0xdf4112803705e5) (w 0xdc724472d869a 0x1d2672587388e7b 0x222a3a5c2ef0049 0xd52093ce7d024e))) (q (q (w 0x176203805d07b6 0x7722c5c58b0d45 0xaec23146a38152 0x25fa3a7c6450c86) (w 0x311c0bf87598b62 0x216c0918961096e 0x8344c5834b10fe 0x7841b58eaf0416)) (q (w 0xc0409689ea8eb7 0xc04206893c825b 0x7d44c5475f85ea 0xc04072812c8ec7) (w 0x85c3f740e5816a 0x4b63a8864506f2 0x2d441b8e190606 0x12dc4c5421792c2))))) (q (q (q (q (w 0x1d7c05a812c86f3 0x258410b820d06f2 0x31dc4d086b50bd2 0x4b63888eaf0aaa) (w 0x10343afc3290439 0x3abc2aa836b1766 0x4b40f089970e22 0x262a3b2c36b0696)) (q (w 0x4b43b2883703e6 0x872096c36b0696 0xdac5d9840d062e 0x1d963888eaf0aaa) (w 0x21fc05483a30eb1 0x20dc70c898b0696 0x943b2820d0412 0x265c63b89a1025a))) (q (q (w 0x3abc2aa896106d6 0x1a8c450412d8e22 0x30243f7837313b2 0x20dc70c83111e0a) (w 0x784096893d12c2 0x3abc2aa8c771342 0x6b40ec47658e22 0xdcc3bf89d90802)) (q (w 0x19142348c090fde 0x16243ac4769896e 0x1e261eb86be8eef 0x1b6c0bd81791e31) (w 0xdcc1c381d903ba 0x2b0c14982d2870f 0x25c1c383ff077a 0x26a43418431043a)))) (q (q (q (w 0x29b431e861b0f12 0x1f143bf89d915b6 0x1ddc6db87cf0f92 0x1da417a8307061a) (w 0xd2c43f898b096e 0x26544cb8765040e 0x24f44b088d3129e 0x26845d981e1025a)) (q (w 0x17a4358867118ee 0x3abc2aa86b50bf6 0x2bd2103c36b0e22 0x4a45be837706e6) (w 0x249c43f8ac302fa 0x39463b89a08253 0xdac10388f50696 0x1c44757855512c2))) (q (q (w 0x81e0f0812d127a 0xe2c2ca875d070d 0x1cac287868886ef 0x1c44757855502de) (w 0x26821c3c6b7040e 0x1c4446c83ff0132 0x65c62b409992c2 0xf5c1e2887f124e)) (q (w 0xc1c46a438b877a 0x36dc1bb87c90c3e 0x253c4ca85950132 0x2664b084b711a6) (w 0x36dc3e28a6d18fd 0x268407280250716 0x1e6c4b0834b18ee 0x24f41c3813b026e)))))) (q (q (q (q (q (w 0x1c447578555025a 0xc7c10e437786d6 0x71c0ae80d90632 0x28720aec089016e) (w 0x57441b80a90622 0x16042c3897f0332 0xe2c04c887f06ee 0x31dc4d080e5004a)) (q (w 0x47409b813b0f36 0x15544b08997070e 0x4b449e87111d5e 0x262c1b5834b040e) (w 0x1c442aa8c7c8133 0xa4c6c0413b9d5e 0xd2c10e812902bb 0x4b449e8997000e))) (q (q (w 0x2644d4836b1766 0x18c75787110aaa 0x265c04c89a90276 0xfb41f181288277) (w 0xdac4cb86d1043a 0x2ecc09d812d127a 0x1c442aa80991352 0x2ecc10e862d1d5e)) (q (w 0x15541b580991352 0x22844cb87111d5e 0x2643b1834a8133 0x2661b5812d127a) (w 0x1a0c2a382db1351 0x10c42de89cb177e 0x3a7424d84ad18de 0x1f0c260870b0ca6)))) (q (q (q (w 0x17d417a82fb0eea 0x26845628837136e 0x39405a84871eae 0x234c4a78995132e) (w 0x48c4b08eaf0e22 0x26442d81ed071a 0x31bc63b40e59316 0xc9c38586530936)) (q (w 0x3abc38889970bea 0xdac1a580e5004a 0x69c0e6887e8253 0x3a740aa83bd0216) (w 0x5dc3e7877f0e2e 0x26d440985bf093a 0x1c444cb853118de 0x7b41c681231d5e))) (q (q (w 0x54a085c09910b6 0x2bbc36f804d021a 0x150c2a3878d0dee 0x27144e580af0166) (w 0x1df44db87151452 0xe3409187750ef2 0x43618684b703da 0x4b62a185470f19)) (q (w 0x2cc1b380e915f1 0x1c5c4e28155015e 0x204c2df87cf13b2 0xa84647413b8246) (w 0x2bbc0ccc3bf124e 0x3a741de813b025a 0x2654183830d021a 0x7b41c688d3129e))))) (q (q (q (q (w 0x394012809910b6 0x25844c584b706d6 0x2e9c4e541a788fe 0x1df42f481c79452) (w 0x1c440d384031812 0x26442d81ed071a 0x69e4b0898b096e 0x12dc0f68b391811)) (q (w 0x2bbc1de8198840f 0x234c086812d1d3a 0x31bc10380e5004a 0x262c7578997034e) (w 0x258404c885b071a 0x26544a7836b0e22 0x35b46438926821b 0x10e421886831352))) (q (q (w 0x216c1c686fb0d62 0x1c444cb8c6f0132 0x2cdc2de41999d5e 0xb6e4438ec90c3a) (w 0x2b6c60b848515fd 0x12dc3e187c9154a 0x122c5d28c1686ef 0x17cc1bb8db70906)) (q (w 0xdde25b87930fb2 0xefc10e815d124d 0xef40cc82db1352 0x12dc07280251d3a) (w 0xc341bb8aef05ea 0x81c469869703da 0x2684757899718de 0x26442d838d1316)))) (q (q (q (w 0xdac388869112c2 0x54a072c995129e 0x2cc36f804d01d2 0x1c544e281d9015e) (w 0x3943ba8779136e 0x151c08683770dee 0x7b4091869711a6 0x69c6378207061a)) (q (w 0xe344c58eaf132e 0x1a444b0809910b6 0x3964d0894f0e22 0x4ec3e7877f1d39) (w 0xc1c18680e50b7e 0x12dc0d38c6f040e 0x265c06281291342 0x1c44469894f132a))) (q (q (w 0x7b41c689611d5e 0xd2c4c5809910b6 0x42c63b40e586d6 0x268417a85f50ca6) (w 0x70c0548665158a 0x7b44c580e5106e 0x48c4b08711071a 0x26442d836b0696)) (q (w 0x42e29585be81cb 0x262c38889610972 0x7ac0ee89b70f86 0x216c09189610152) (w 0x18a410e410d8132 0x43441b83350e16 0xdac38889970896 0x39449e84cd021b))))))) (q (q (q (q (q (q (w 0xfca094c36b0696 0x2d40128d5b0dea 0x136209dc837013e 0x1e1439887990f22) (w 0x16fc2c685870a8e 0x1f0c25484a71b6e 0x77439489b70f42 0x11143ad415d83de)) (q (w 0x57409d81998416 0x4a423f849d1316 0x253c4ca84ad08be 0x216c09189610d2e) (w 0xd2c08689a10132 0xdac3888bb3106e 0x4a64d480e5127a 0x9409dcd5b0819))) (q (q (w 0x69e49e80b502bb 0x24f2103cd050d69 0x165435e413b8276 0x874049887f1316) (w 0x216c4b08997040e 0x2ecc08689a10132 0x1d7c4d4836b0e22 0xdac3888bb3132e)) (q (w 0x81c09d8024840f 0x262a09dc93d106e 0x26a4094813b0332 0x39449e810d1342) (w 0x4a641b836b0696 0x262c09dc77710fd 0x2684757820b0eb6 0xd2c072893d021a)))) (q (q (q (w 0x26bc57f419986d6 0x3a9c17e82f90be6 0x1e4421b802b02ba 0x1e2c39887d70fbe) (w 0x16fc24185430a8e 0x1f0c25484a71b6e 0x1ca44db8adb0f42 0x69c4c589c503de)) (q (w 0x4a435b819906f2 0x1a5c348894f132a 0x26442d812312c2 0x39449e810d1342) (w 0x4a641b836b0696 0x69c105813b0eb5 0x16fc3e789d9138a 0x14c44c581ef096e))) (q (q (w 0x258475788370252 0x4344d0809910b6 0xdac1a580e5127a 0x33418480868253) (w 0x10dc000801f01a2 0x1e3439886ff0f22 0x6942a185470906 0x262c10785bf1b6e)) (q (w 0x31442d894f132a 0x157410e401f8976 0x7c6db877710fe 0x1c444cb86fb1316) (w 0x1f0c38086971d5e 0x12a421984a7136e 0x7ac0ee87290f42 0x2a404c885b0246))))) (q (q (q (q (w 0x4344d081290976 0xdac1a580e5127a 0xa04753401f92c2 0x7c47a8303042e) (w 0x1ca43d084a90866 0x2a425d81eb03ba 0x4344d08129018a 0x48c4b080e5127a)) (q (w 0x26442d836b0696 0x2667658024803f 0xc0c04c40e585ea 0x3a6c072410d85ea) (w 0xd8453940e58802 0x100420182bb04d6 0x1d343ba863f05c2 0xc0439489b715b6))) (q (q (w 0xe0c08e86a28253 0x1d443f7824713b2 0x7ea09dc0b51a8a 0x25820aec17d1daa) (w 0x30dc4d44199816a 0x3e4180893c834f 0x81e4c5801f121e 0x85e06e80930421)) (q (w 0x16f4245827917e9 0x1f0c321864501a2 0x1ca44db8adb0e02 0x15cc26281f303ba) (w 0x253c4ca8837021a 0x243c63b89a11316 0xa8c691410d803e 0x2afc695837f0272)))) (q (q (q (w 0x2d4012827984be 0xa0600f890f12c2 0x21fc5b78b8b0515 0x7840fa81e9127a) (w 0x7c487898b132e 0x103453b80248517 0x3572106c20d01f2 0x243c7658319063e)) (q (w 0x12f43a742db803e 0x27ac137800506c2 0x23d41038ad10252 0x2b6c3ba80e505b6) (w 0x26540ee8729136e 0xa2c63b89a111a6 0x243c4c5820d127a 0xa02002c997003e))) (q (q (w 0x14c40868005013e 0x14ec29b868f1142 0x1f8c28c898b0a66 0x122c32140059416) (w 0x12f43e187e50b7a 0x9c0768132821b 0x6640ee82e103b6 0x108c08689b71392)) (q (w 0x152c3d687b10e1e 0x144a78995028e 0x243c07c893d03ea 0x1a6c4c588a1003e) (w 0x8360cc88a08253 0xe5c11c82bb1cd1 0x27ac74d878b0726 0x26543ba87e5021a)))))) (q (q (q (q (q (w 0x3e449e88d3129e 0x4364c5801f121e 0x1dec75184bd15b9 0x1b4c20187d314f2) (w 0x47c090814d00d2 0x77417081db05be 0x4344db89c9041a 0x265434d812910b6)) (q (w 0x7d429888d3129e 0x7c48780f9127a 0x2582086c98b1142 0x269c3078129896e) (w 0x3e449e81f5021a 0x262c450801f121e 0x836003885a821b 0xb54137c9a70a92))) (q (q (w 0x2d425442819316 0x1b841548d5c8517 0x26542018393072e 0xa2471542db91a6) (w 0xb7c43f892702ee 0x272468a89f703b6 0x24f40fa8997136e 0x262c00f890f01f2)) (q (w 0x12bc2c285bc85f3 0x1f0c16d878d05fb 0x25fc05a82f90eea 0x1c42d85b112c2) (w 0x4344d08281192e 0xb5407c893d03ea 0x7c487894f132a 0x25c445085311316)))) (q (q (q (w 0x4f4695410d800a 0x97c2e288b68503 0x262c07c8025132e 0xb6e00f890f127a) (w 0x16fa17cc13f0f35 0x1c043e180d102a2 0x1ca44db83110cca 0x77441b81c312c2)) (q (w 0xb6c4c5809f016e 0xd2e24884cc8613 0xdde00f8ecb121d 0x3a17cc14105f1) (w 0xfc39e86fb057e 0x265c12f837f1a46 0xdde1bb801f121e 0x7740e189b719dd))) (q (q (w 0xa8c55f809f016e 0x7c4878971000a 0x262c16d88a103ea 0x31dc2928abc86f3) (w 0xc246ac43878bea 0x22840fa83871342 0x4f442d898b05b6 0x243c08e837706f2)) (q (w 0x70c2df4309803e 0x243c1848d2a86ef 0xb440e64309803e 0xde608f86de85a3) (w 0x38aa1c3c34d0765 0xe6c562438b8336 0x4f4450860310b6 0xfdc4c58d2b023a))))) (q (q (q (q (w 0x27c4d3808105b6 0x97c17582f5157e 0xece00f890f0612 0x4f445086031589) (w 0x262c00f890f023a 0x243a222c2db07ee 0x2282225c01f1a56 0xa8c17c448583ea)) (q (w 0xc2404083b30896 0x23d217cc01f121e 0xc2645082f90332 0xece00580110285) (w 0x112e16d84851315 0x12b44b08e8d0b7d 0xbe447a898b0ca6 0x121e450844b023a))) (q (q (w 0x121c19683331ab9 0x25c400280810bea 0x141008960890f 0x23d408e844b1142) (w 0xb72245c98b05f2 0x122c4d0449d84d6 0x432243c971090e 0x23d44c585470a86)) (q (w 0x150c399448b85f2 0x120c2a48547097b 0x120e25385bf0b7a 0x336a25ec5490979) (w 0x3b0c222815506ce 0xb6c46987350736 0x1c9c38a82f911ea 0x12cc25784bd0eea)))) (q (q (q (w 0x1e844db87c30906 0x228408e81dd0e52 0x216c4b0844b0612 0x121c289890f027a) (w 0x26544a7801f1316 0x1e2c2c18758888b 0x12bc25e85bb088a 0x26544b084830966)) (q (w 0x216c289898b129e 0x7c4878487027a 0x26dc3e187290f42 0x112c08e830903ba) (w 0x122c1bb43099142 0x7c487813d10b6 0x1f0c16d82ff1316 0x20dc05381dd136e))) (q (q (w 0x47417c88f50612 0xdda222c8a10896 0x262c2228971000a 0x29c0ee89b70f86) (w 0x228418488370896 0xc2617c88f5023a 0x1a4013826b1a51 0x76c17082df01da)) (q (w 0xd844ec8a6103ba 0x100c200819904d7 0xb6c469894f132a 0x1f3c3bf82f911ea) (w 0x1320ccc98b0b7e 0xffc1b381590892 0x335438981330726 0x1ac36980090dde))))))))) (q (q (q (q (q (q (q (q (w 0x76c076851b0052 0x2d47ab828b094e 0x66417f82fb12c2 0x1dfc4ec8717154a) (w 0x26542df87cf0f86 0x262c00f88d3129e 0x2617c88f505b6 0x2425683d1034d)) (q (w 0xb8a014c2db05ea 0x2d436e8069049e 0x27647ab80ed14c2 0xe84148404d8e76) (w 0x134000802705c6 0xa466d8cd50e82 0x234c4a7899507fe 0xbdc17d80b5003e))) (q (q (w 0x27647ab8a6105b6 0xa64b082f911ea 0x2bca026cec90d3d 0x1344d486510982) (w 0x262c4a78995132e 0x2014171404d85b6 0xe7409086dd00d2 0x1e2c3b084f1009a)) (q (w 0x265466d86e10dda 0x7c48788d3129e 0xbdc17d82f50612 0xfe407682f911ea) (w 0xe4c106404d85b6 0x27647ab8029009a 0x70c25682db14c2 0x12cc17c88f5016a)))) (q (q (q (w 0x262c0048961095e 0x18cc2fc8d5c8053 0x69a026c6510ca6 0x16ec1b789a70cce) (w 0x253c4ca80290f9e 0xbe447a82db11a6 0x244b084b3095a 0x132014c2f51316)) (q (w 0x19dc2f8404d85ea 0x3b0437087d7072a 0x269c02689a91d92 0x262c469894f132a) (w 0x23d417b82fb0c76 0x16ec5b582db05f2 0x1df44008a29009b 0x12cc25680290ef2))) (q (q (w 0xbd44c5800912c2 0x20043e1804c8053 0xa40ed8727136e 0x23d405a84ad05ea) (w 0x244b084b305f2 0x1a436f40299316 0xb8416f80ed004e 0x26dc4e48f5703b6)) (q (w 0xe5c1064027816a 0x100c200804d910e 0x26a476480270eea 0x234c4a789950c4a) (w 0x12cc17c88f505b6 0xa44c5800912c2 0x234c4ca804c80d3 0xb6c201840105f2))))) (q (q (q (q (w 0xef436889a91d92 0x262c4a789950802 0x303a026c58105b6 0x3b2427889a91152) (w 0x1343ba80270f1a 0x253c4ca858100d2 0xbe447a84ad11a6 0x244b084af0966)) (q (w 0x100a004c0291316 0x2d143e7877f04d6 0x2d401480090b76 0x234c4a7899512c2) (w 0xbe447a82db1316 0x85c07040099142 0x15142a0810c804f 0x23d44c58c77134e))) (q (q (w 0x2faa014c53105f2 0x136004802905ea 0x357412c85f91871 0x2dac4d3854910b6) (w 0x23d417f88371316 0xa417a82db05f2 0x13400f890f0012 0xbe4245820c8053)) (q (w 0x1a6444388d8809b 0x25fc2a48587134e 0x265400385b110b6 0x25c44c5801f11a6) (w 0x2402682fb000a 0x1616d82f911ea 0x26a41378683177d 0x2f0c298898b000a)))) (q (q (q (w 0x2402682ff106e 0xa416d82f911ea 0x3cc4544005932e 0xa6314870a8013) (w 0x1fda034cc89135d 0xbe447a8207073e 0x1f840348927100a 0x1b6c37084190e82)) (q (w 0xd8413b82bb0e9e 0x2b6c20184010c86 0x1f3c3e4877f14c2 0x234c4ca860d0b7e) (w 0xb6c4c5801f121e 0x144d082070612 0x118a00fc2f911ea 0x1274772406b84ee))) (q (q (w 0x262c094801e81e7 0x181200fc0051342 0xb6c4c5801f0252 0xbe447a80051342) (w 0x2684103804c803f 0x7c17c88f5000a 0x100c1358400800b 0x3a40ec401f8efe)) (q (w 0x12026c11f02aa 0x164c582db090a 0x3a60b689b501c5 0x37b2086c49b0c29) (w 0xaac37041298022 0x56625b8aa88267 0xae20b6c5490b75 0x6663168c3d058e)))))) (q (q (q (q (q (w 0x159a0d3c4890c29 0xd3471941c38b0e 0x83607f8636840f 0x24d210bc3e1070d) (w 0x98c5d8424f8086 0x9be0038e0884d7 0x15b213bca491145 0x3c697428b8f6e)) (q (w 0xf9415a42b98026 0xb6e3198ca4856b 0x7b630181ed1269 0xa2e0c7828b13e9) (w 0xbe6308849117a1 0x1782184c31b1add 0xdbe3038eeb15f6 0xbc21bbc297172d))) (q (q (w 0xa5c79c43879bf2 0x38742e08406872b 0x494351439d9c2e 0x5fc2ff43a1907a) (w 0x11161ee85a887a3 0x12e1c1804b0d69 0x38605c805101c1 0x225443981e912d1)) (q (w 0x2e2c45f417382e6 0x3afc0f081730032 0x20ac777896882e7 0x161c2dd444982e6) (w 0xade15b86c08897 0x118e05b8b5f1449 0x9ec35786630bc1 0x255405a81668907)))) (q (q (q (w 0x59e44a89030892 0x170c6e28f3b117d 0x25d415a8872890b 0xad62c085870b12) (w 0x31c40bb86631a59 0x1ad435781d90196 0x100c20083731ce2 0x1f3c2f4877f13b2)) (q (w 0x11244aa8db708d2 0x22544818eaf13fe 0x120c247448792d2 0x10041de859d076e) (w 0x12b47808b6a876f 0x300a241c4490b7a 0x276420183b706e6 0x2acc24187cf0efe))) (q (q (w 0x1124032848712de 0x240c75789ff12da 0x25a444a8167004a 0x66c738838e86e7) (w 0x38a21dbc5f5076e 0x2f6404f882b0542 0x2254224806503b6 0x120c0bb84848907)) (q (w 0x11241db8775136e 0xad44b3895512da 0x944ff896906e6 0x240c757806502ce) (w 0x71e0e387ec876f 0x2f041c7819b0909 0x12dc2c086430c36 0x27fc15a896712aa))))) (q (q (q (q (w 0xe3e4818eaf00ca 0xef4439819b0b39 0x17a42fe84010ed2 0xe3c3f781c70efe) (w 0x25541db896f096e 0x22541b982b512ce 0x27fc4b6844912d2 0x3abc0328167004a)) (q (w 0xec21f41679206 0x2ecc0ad83868077 0x385c45f82550df6 0xa6c122415b92da) (w 0x25b463288bf0bf6 0x1940b3893102b6 0x3abc2e187c70cfe 0x156a0b3c9ff1206))) (q (q (w 0x17f45aa41c7800e 0x3abc4ff85c302ce 0x170c5aa41679206 0x27fc2fe89031d5e) (w 0x118c1678aa0848b 0x1bd445f829317ae 0x59c17a83111056 0x3abc122815b1262)) (q (w 0x56e03289ff1206 0xad645f8f4d0611 0x27fc15a815b12dd 0x24c20adc24500ca) (w 0xbd40328301103e 0x1960ad802502ce 0x1944b785ed1cf1 0x91448189ff117e)))) (q (q (q (w 0xb2c550406582b6 0xb3c1658d6c82b7 0x9162c4856a82cf 0xbc42f184570075) (w 0xee2fc82550376 0xad66ec8cb118ed 0xc2629985370f19 0x2be2122c1850489)) (q (w 0x9cc00d82b306ce 0x55c201804d02aa 0x170c67a401b83ba 0x24ec222800682ab) (w 0x7d441a887d10b2 0x26240f981e903de 0xdce0f3880282af 0xe1e0c981970f65))) (q (q (w 0xcf200dc01b07fd 0xcf645382f3016e 0x2c4c15c438f853e 0x9743d980771326) (w 0x81c1dd837f04a2 0x7c450e42519a56 0x358c41a893b113e 0x1cb404f80b705ea)) (q (w 0x9441be82f305d6 0x81c08e8993077a 0x1dc39642079a56 0xed41dc837d05e6) (w 0x81e1508d2b040e 0x94609f81410f65 0x9765d982af0df5 0x218443a8bcb10d5))))))) (q (q (q (q (q (q (w 0x25f40c7892485e7 0xede18082dc876b 0x28f2222c3211a19 0x27e2224c57f02fa) (w 0xa0c50a44578922 0x92c6e54463986e 0x12161448a308907 0xa84177827b13b5)) (q (w 0x5bc2338b2e890f 0x34c0b7416b82d6 0x1ec6ef40d382e2 0x122e0c981c48913) (w 0x2fa24ec0a715a1 0x1ffc40f8e171c5e 0x314a05fcad51766 0x385c71780bb00ee))) (q (q (w 0x2b5401b87ff103e 0x58c71e85e48177 0x2ec11f8e5f0bfa 0xd341be8037017e) (w 0x10ac31c4037869e 0xabc35986151c8e 0x8fc33086fb0bfa 0x2a4205dc07b053e)) (q (w 0x3b2c15a838f0596 0xdf41a780bb00f6 0xc6c3ff4037806e 0x2fe33082eb0177) (w 0x14e46f4837d13b5 0xcec0de820e82c7 0x2c2c6298dbd17fa 0x11942f241bd87c6)))) (q (q (q (w 0x31f429c803f06fa 0x227c6a28818855f 0xe3e717840c8677 0x180c42981ed1131) (w 0x784039838f08cb 0x29ac03181a0871f 0x16ca0d0cc8b18a2 0x13dc55944bd8282)) (q (w 0x380400284fd0d26 0x940d084bd0716 0x17942fe8e130536 0x58c157838f0bce) (w 0x4741a6834f15aa 0xfc0a0813906fa 0x14ec40a403f8a72 0x58e34980048273))) (q (q (w 0x4320d0c6df0611 0xa7c05f410d8922 0x11e46098c76817f 0xfc15286250c2a) (w 0x31cc0a142af95aa 0xabc15a438b98de 0xfc44c442af869e 0x1424233855a856b)) (q (w 0xa1e35a86af050e 0x9401f837d0e71 0xa7c01b8abe87e3 0x97414c4037807e) (w 0xfc56a83f1075e 0x5ca01bc025006e 0xe3c6a5813d02c6 0x2b541a781e10812))))) (q (q (q (q (w 0x7340038118827b 0x127c152861482e7 0x2c1c58da70926 0x18ac38c87fe84bb) (w 0x1a0c35a86d11916 0xfc56a825d0d62 0xa940d343f1869a 0x97435883f10d86)) (q (w 0x2b5401f834d189a 0x35f429685e6834f 0x24bc34e8a1c84bb 0x18fc4d243f19126) (w 0x1ca45368adb0d76 0x1bcc5da44678e4a 0x7540f2889f1132 0x1074684867108ce))) (q (q (w 0x148c20380270d62 0x1c2d98c3d07fa 0x2b5408e85fd0ffe 0x191c57185e905aa) (w 0x1fc0cf86150c36 0x31341dc817700ee 0xd3c0d38e5b054a 0xabc01b803f0016)) (q (w 0x2ecc14c413d827a 0x1dec56d833a834f 0xfc41278401143a 0x844017841d1a12) (w 0x1ffc1ed82c7059a 0x109c21584cd1766 0x1c1c781a71c8e 0x47435886b50bd2)))) (q (q (q (w 0x4f41d783bd15aa 0xfc157803705aa 0x10ac212826e805f 0x2c0178ad50716) (w 0xd3401f803705aa 0xf9472f8e2a805f 0xeb41d78ad5005e 0x2262017c34f027a)) (q (w 0x2abc74840378aae 0x37cc4c4403f9eae 0x11841a5413d963e 0x78406c8d4a834f) (w 0xa945818d3c83ab 0x2c04583f283cb 0x9be01783828117 0xabe0178ad51ca5))) (q (q (w 0xd3c72d85d903c9 0xb3601783831e5a 0x231a19dc5d91cb5 0xe0c012826301f2) (w 0x385c1a6802f059a 0x38bc0de8d728697 0x8fc1a7881f0596 0x385c00383db0486)) (q (w 0x3e41a58506837b 0xd2e70b834f004a 0xd2a1c5c34f0b41 0x17ac69141bd837a) (w 0x38bc017820f189a 0x1c204840704d2 0xf7c53d87ff1c3a 0x1432134c1bd069e)))))) (q (q (q (q (q (w 0x3d6c6b0434b869e 0xd3c1a58025073a 0x381a1a5c407069a 0xe2c19286611bce) (w 0x384c6fb438b875a 0xe3c18e864e871f 0xd2c1d6838b0b42 0x9a613481bd069e)) (q (w 0x9a218ec2a10c25 0x12520dec1bd055e 0x2a1c12c869b1a6a 0x1252134c1bd06fe) (w 0x6f41bf8a8704b2 0x264c776806c8697 0xc94191897b03d2 0xeec094819f113a))) (q (q (w 0x28a41068221053e 0x21ec2ca8a41101e 0xe041bf83bd07ba 0x173c5a38d5d17ba) (w 0x39ec4cf8241150e 0x3e447885d50ba6 0x16dc203420d9336 0x261c07c88f1041a)) (q (w 0x6f613481bd0696 0x285a106c5b10a01 0x166c70984950ba2 0xc9608e8d2a84d3) (w 0x3b62134c2690049 0x9a60128269062e 0xd2e15a84b709fd 0x24ac44183631149)))) (q (q (q (w 0x12b432886f28717 0xe762d88a74871f 0x1844144846b0b15 0x1a8c4ac43ad8c26) (w 0x9a616a8268875f 0x109421581c70d69 0x12941bf863904fe 0x9a400381430202)) (q (w 0x109456c8638838f 0x1abc72d867f0ab6 0x71c1c1827f0d6a 0x34d424a8269000e) (w 0x198c0af41c78d36 0xe0c13f86af1cb6 0xf6e0de82690702 0xf6c0a1810102d1))) (q (q (w 0x34d424a8007038e 0x5a620382690d36 0x5a412b85fd050d 0x34d424a8269000e) (w 0xa9c6fb41698d36 0xe0c35783b30cc6 0xa0c285833106fe 0x1c0de816904f6)) (q (w 0x1a6c69a849504d2 0x12542918bb282d3 0x30c40b4869b1a6a 0x80c34d8d35092a) (w 0x1a6c69a81bd092a 0x71e2fb895882d3 0x30ea143c3290819 0x101c3948c3d0f42))))) (q (q (q (q (w 0x37cc03983e7075e 0x8fc5fe820f105e 0x944ac80b51312 0x22642d88969024a) (w 0xcc6134800710a6 0x21dc1f48449131d 0xcc4194807d080e 0x25644b480b5024a)) (q (w 0x214c01285b11132 0x6f448f8269000e 0x7841438072875f 0xe9c3b586e7038e) (w 0xebc4bb8899031e 0x9a4012891f000e 0x1ae45bd4287837a 0xdfc45b898f0cc6))) (q (q (w 0xb842c082470da2 0x2aac56d874d1796 0x184c392872908d6 0xbd40f081c7187a) (w 0x226405382bf0596 0x9448f89890812 0xca441781bd04d2 0x29e0b483bd080e)) (q (w 0xca4053833112ed 0x29e0b483bd080e 0x20bc4d680730939 0x57c550833a838f) (w 0x101c1f482c1059e 0x1c01281c70652 0x91c1348989037a 0xcfc1c0811d06fe)))) (q (q (q (w 0x22640b480a7050e 0xcac7a68406814f 0x9407c8169014e 0x3e444c40a784d2) (w 0xfa431686d082d3 0x1bc2358bcb15c6 0x25dc346898b041a 0x1c945558a750b62)) (q (w 0x247c43b81e306c6 0x256405a898d10a6 0x11ac037898a838f 0x25dc0c7880d0d1a) (w 0x1f4039839d105e 0x1c48f8959038e 0x1ca0e3c025131a 0x9b2143c1e11716))) (q (q (w 0x1c941bf8767067e 0x25644bb86cd04b2 0x101c1de8a750b62 0xa1c48f832f010a) (w 0x5a44c481c71d02 0x6f401280a701f2 0x35fa136c269000e 0x37cc12c813b0bd2)) (q (w 0x2634346898b12b2 0xa1c13689ad105e 0x3e44c481c71d02 0x940538169000e) (w 0x2e1209dc1bd04d2 0x19420b4cd1b0b86 0x3a04195862905f2 0x16c44c581690b86)))))))) (q (q (q (q (q (q (w 0x29c4c68a750d1a 0x9407c813b037a 0x355c14540a784d2 0x945eb882081f3) (w 0x4ee04f80b50152 0x97c6be8d3f1b05 0x243478b848e82d3 0x3b2c48841bd9d96)) (q (w 0xc1c17b8025037a 0x2b642ad41bd85ea 0x71e6ec8c770a12 0x9a622184470c79) (w 0x15ac17983cd1305 0x1c943b38aab074e 0xdfa136ce751cee 0xe40b0426f84de))) (q (q (w 0x58612b826e8073 0x7b212bc5d30589 0x78c27d41ed828e 0x59e0b3831c83c7) (w 0x36b2045c23f0115 0x118c1b6428794f6 0xb1628b854e8517 0x317a179c1f30d51)) (q (w 0x79c0ae43298436 0xee190803a82bb 0xeda034c2b100d1 0x17d424741b98372) (w 0xac60cf85a683cf 0x5e00b8de50025 0x223a195c6851149 0x3e6499891501f2)))) (q (q (q (w 0xcbe0a0813f0479 0xcc61ab856f10a5 0x5b644c816d1145 0x121a19dc0a71115) (w 0xb2c3ff436d960e 0xa8c5838aa105de 0x1bf42f3822504aa 0x170c27385270cd6)) (q (w 0x8962d88de516b6 0x33c21b6c36d1b39 0xdfe6d880170bf2 0x361c0aa8b2b1ad5) (w 0x5c29f829702ce 0x76a1cec5c306fe 0xbba1d7c5690f6e 0x39c32643b39aee))) (q (q (w 0x185c31382f90ca2 0x1d4c350831481cf 0xe7c1de82910e82 0x36469283b903c2) (w 0x1d4008805b1606 0xaac66681550912 0x298417182e10512 0x2d425487a50efe)) (q (w 0x12b426780c514ae 0x9f413d84330376 0x2e146bf89c7048e 0x9400b82670bf2) (w 0x18ec1bf8629000e 0x2f442708c11084e 0x366081842b0b62 0x2f9448f87cf0905))))) (q (q (q (q (w 0x2a8c13687830d3a 0x2da4013841d1a12 0x2b8c19880a7049e 0xd541238007004a) (w 0x794303839d039a 0xb3c0088b071606 0x11ac23e823f0596 0x18e426684050a5a)) (q (w 0x40c06c89d117da 0xcfc2178427041a 0x143c60f8c11100e 0x16c45e884e10cd2) (w 0x7240fb40d98856 0x8242ae41c983c2 0x149c1128d3083ef 0xd3c06c8bcd0d16))) (q (q (w 0x9f61248430844b 0x5c218836d1a65 0x3642d88d850492 0x896112834f0dca) (w 0x92633486ab0a5d 0x866124851d0431 0x3641128c2704f9 0xa0c68642258dca)) (q (w 0x1f40f6427d99e2 0xf447ab887700e6 0x7b644c88530246 0xe3417a881f1269) (w 0x1b8c3a6837b05c2 0x48c0f687270e52 0x25644838853016a 0xc520f6c89912ee)))) (q (q (q (w 0x5143aa8d5509e6 0xe4402e89370e0e 0xdec348838d0712 0xbd410d86e30f42) (w 0x3a9c4f787270e52 0xaa419f80b51eae 0x295a02ec12303de 0xd4c1a7805d0432)) (q (w 0x1762f382470bbe 0x1d34171828902a9 0xf842d641238e52 0x34540ed886902ee) (w 0x2404482813b0246 0x8342d881ef00ba 0x1762f38247069e 0xb0c0398af10771))) (q (q (w 0x76a09dc3e10126 0x7340e7817703c2 0x20f209dc3e10276 0x48c09d83571a2a) (w 0x174428884d016a 0x36408c800b041a 0x1ffc0f6803d06a6 0x179c12386e504b6)) (q (w 0x1bf40038025087a 0x16c419f834f044a 0xa6c0aa403d8206 0x9fc1298d7b1606) (w 0x19bc29385df0bce 0xf637285b1007a 0x2fc418c82cb1c89 0x68c698829500e2)))))) (w 0x2ec08d0876 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1982578),(3,1425561),(4,136905372598445),(7,125355869667463),(9,125355869667467),(10,125355869667475),(11,14631141544),(12,869297544030847121),(13,239478555724302879372056982676053456799775627191435274),(15,71946493676246668789299004826024402958),(16,2535548817783202240660741470543901),(17,117660630597718),(18,1425454),(19,515041091276092816812334497928),(20,136905372336301),(22,128450951049373550557331463),(23,1121499123834839191),(24,125356205236392),(26,1139547611097333965),(27,138553095594014),(28,1094477526070321287),(29,1085491769372958889),(30,133605831139515),(31,23879015370789649801011222),(32,6899838974626232320078),(33,100611824025647),(37,9187523501482006995110),(38,708186330525489717430808944659),(43,58336869623076882640805913),(46,326708627397651765423499078424733750091922),(47,16644751438),(49,1139536064882999453),(50,14362787926),(51,130869430062562644857184281),(52,7383589410300383460056998363881504),(53,36271648728984866989113378),(54,94569275457552),(55,16309108909),(57,10201727009),(60,57491443542417847953778846112267059206),(62,106114483200145),(64,16644980950),(65,864774697848676383),(66,106114214764689),(69,53199119357152700186869899),(71,846779546565230738),(72,1094492369477509254),(76,12282363950),(77,1139528915775496349),(78,131952939434096),(83,1581239),(88,72543592605869414833053734),(93,8892357562661214740648),(95,596756014607177867081553330315),(96,594245071879327059109264850984),(99,8892393620597372199057),(101,138552827887740),(105,7969682573058819367055),(106,15791237168294584082458),(107,9298275989428407902297),(108,133605831139541),(112,62870636662092568835793031),(114,11806740428032691372064),(115,1085492869690245325),(116,37887480728195765903539943364824760456),(117,139104395567134),(119,8855139800492855271457),(120,52174511276858908223245567086349860904),(121,50180385222982426264936842372453842978),(122,127242468005662085500534803),(123,136349106462736),(124,539799892430325433332027220000),(129,1990686),(131,133605830647955),(132,1031448571965456556),(133,12987629356696400953376),(134,14027432106),(135,136125575894832257351907518491613175422997),(136,83569393803297),(147,117659959230487),(148,96768768565387),(150,123314123386405014953541657),(152,10470162465),(153,123616354638624696568184866),(156,5608458770086332391440),(158,16107307089),(165,1072082975572320985181528924174),(170,133605293899914),(171,1080966722422579231),(172,34155733468823776454246414),(173,133602542461098),(174,19647221500728248306376718),(175,1062973769558474926),(176,1121499123834757255),(177,1982551),(178,16309133482),(179,124257364730029),(180,1017931175812260013),(181,68916926097736737762754708),(182,12987624771178794827801),(185,544757697290766380673826701452),(186,1099011914909302966),(200,139101979648157),(202,100067102228595),(204,139102919205037),(208,16617317561422626556905373725637033990),(211,131957033410763),(212,63140865388219903148654454255768895554),(217,1117012018358452376),(218,1022435325195247754),(219,136904366022825),(220,435611610307794587195790467368492967723040),(221,132505111232681),(222,540467693036642349),(223,8412584596254762442891),(224,9298122867041077305433),(225,12765709902292852555850),(227,1121528812729139352),(228,66498004475290311619412001),(232,128108339847318),(233,119858311528538),(234,7084342435913606955041),(235,34156139369260889183739936),(239,9335174022963071123625),(241,10551929455767118389273),(242,1135039062660833419),(243,16712081584),(251,869290946961055897),(253,11806208973588706598929),(255,105563586043937),(256,279803768576604364068803043350),(257,1139547607406141609),(258,139099832033373),(259,1080966727188471920),(262,16309264599),(265,9335174016363987919017),(267,6899906537418346700947),(270,1089996466364448936),(271,2900067),(272,91819019944070),(273,94018043199622),(275,124804368777350),(284,14905419600110310195234),(285,92918531571846),(286,95117554827398),(290,12765583798203610259485),(292,616567590404861635698158518422),(293,9150422813660022513722),(294,1324087980348211239),(295,105565397712943),(296,8855405529915917942896),(297,125355869667495),(299,15906201768),(302,124255955247238),(306,819750800968704134),(308,1657386792527667271),(309,124257096319111),(310,343040851092105561508110205532820247666702),(311,136901748514982),(314,9335038892982071083176),(315,1139543208419590174),(316,100617059246222),(318,124256559382697),(320,118209782341785),(323,1139540462124204220),(325,1139543212178407569),(326,117659288272951),(327,1342097980676988938),(328,1342104577746755594),(332,9335079424827686338699),(339,837765199746654346),(343,1121499123834839212),(344,986391134678147211),(346,1080981568514555993),(347,14020088496554242351149),(348,1026916933852004494),(350,6346436645264831029279),(354,86447051503473951885164656),(358,9298280512273448853643),(360,71636972226331059042861204),(363,1059696320886729280101571313679),(365,1139543211641249949),(374,6040502350),(377,3579082724898160984081),(380,129757540466897),(382,12986944727088460570656),(388,123314123386405015691821122),(398,129757540212911),(402,12282355735),(404,30225064158939170161885194),(405,1134986279256711183),(407,968374536809668746),(408,85772107784223),(411,7084207325725359611937),(413,12952453150),(414,594269253753459172555980325003),(416,12214755358),(418,37783211944481459865616416),(421,8855401009270236061777),(426,102266796662930),(427,85772108308513),(428,133053390676114),(429,1139543762806513837),(430,106114214731921),(433,10551803340134145040398),(434,8043618171433854951451),(436,16644980814),(439,9150666048729683189926),(440,121509793718447),(441,11806208973589243486237),(442,16616688732437931716369072554770653190),(443,96218878451854),(444,1012654900665982928595003195398),(451,8855279414832968810608),(453,86447494099214436525146126),(455,1062946275592904734),(458,124257498947757),(460,136349643333656),(462,1117026312881823912),(464,5801155429879026014521381324292113),(465,3579078221848289452046),(468,11584848044703789326362),(470,8707881085032278220829),(471,27808651527870649867649038),(472,5111707018198156017429247556968480),(473,9298240001316742316174),(474,8855419042361449373723),(484,34155991763778151293124625),(485,6369414446248334289892341505540106),(490,14508844018487257410519054),(501,14362239006),(503,9297861653862831333457),(506,112713499369645),(509,9298275991627162722397),(510,128103306305670),(519,10551974491763392094230),(523,15838961803),(526,1080969473349263407),(529,14794739153262386675778),(538,76473745663678469782593736),(539,1468220762355195910),(546,132502896591017),(549,12987070831177367224352),(550,13578425000094364835885),(552,100617059377302),(554,134701718503563),(555,7564079388915934544008),(556,16711753881),(557,15168250022),(558,1414234198319259674),(559,16711819465),(561,139104395853993),(562,12886147105),(564,34155991763780352463994912),(568,1486230763086635018),(569,37480722217142522764345388),(571,1139545412208533670),(576,9335174030107950293146),(578,51684530623402246461054990),(581,56826413324833400558870668),(586,125356607897768),(593,4612122915974116999197),(616,16107839632),(617,14295900304),(619,85771571437601),(621,136353804320784),(623,86445058993886516537311264),(626,1099011914909573335),(629,136353804386393),(630,100615112966278),(631,91280762078642418556985386),(633,12322861933837510909966),(634,8043483056850581823504),(636,29319808829438023770046493),(639,963853889651286094),(641,1134992874514653262),(642,106114617516192),(648,8929066404873044705419),(655,9298240007367478976682),(661,16712081497),(668,842273747645841542),(680,1094478076094898349),(681,1026940026482163865),(683,1135026959375114270),(686,869290946961080477),(690,106389051186294267465375761),(698,139104933011638),(703,11585118260681968443421),(711,9335079425928473149594),(715,2515266406971510306941989988876316),(716,1139544312226996437),(719,118210050842771),(721,475421870977296535680889659425),(725,138553297944732),(727,125355869692072),(732,616566981956874076480680189984),(739,26296350451642499535708185),(759,1094498968963309715),(761,1621361843598065704),(763,86441553765684210439553055),(769,105563317608481),(771,1117024664151195814),(772,16309231817),(773,1085495068780265643),(774,34155991763778153507848224),(779,15168282794),(784,1080925486374445071),(785,124259512213643),(792,968376736504135827),(794,56825306493165181198278796),(800,136347495440417),(803,15906709713),(804,121510666264714),(810,1094478076094898330),(822,9335174031210750632114),(825,7084324435805862109215),(826,5756032712776511356943),(828,13724918087124272185396),(829,13724936103172250435636),(832,12765561280206010277919),(835,136355885498580),(837,138555110105300),(849,10551893412126692392977),(850,11142878294670003527694),(851,8855301932278463569979),(866,1121515067424448672),(867,1139543210836074669),(868,2957581),(869,1080983763846643793),(870,86446239315251122252668960),(871,12886179873),(873,14351864145614343323654),(874,1085463728604979342),(875,14499438098204019736582),(876,1085464828585426960),(877,14315123789751604543522),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(882,16309330135),(883,3514655),(884,3547451),(885,65289927079803932852248712),(889,131947905556510),(890,96768768483463),(892,1022419930287661190),(893,136902486646953),(894,124259243778183),(895,3350797),(896,3481873),(897,100059920646177),(898,3547409),(900,123615100291544634567647238),(901,136905372827824),(902,3350805),(906,3449113),(907,3547417),(909,136351656599606),(910,3416349),(911,16644980918),(912,64986515114354248252702858),(913,3023135),(919,2515266397298923014271456770277404),(920,14499591248083033849922),(923,3187043),(927,3350823),(928,3186987),(929,111063225180314),(931,3350827),(932,842269349196906635),(933,96768432914478),(934,3481903),(935,61146921975057198405520127935715278882),(939,3350833),(942,1292586425543950368),(947,3416379),(950,53199119357155448965939336),(951,1089973376687399081),(952,3350845),(953,80273610948675),(959,3547457),(960,3187015),(961,15975704609030874193934),(963,3318091),(965,14942313105852063088706),(967,80273610948709),(971,133605025431686),(976,3481935),(985,1080944184179867760),(991,132506319544525),(995,1121530463943147702),(998,1116972981198831736),(1000,3579064710499651502097),(1013,139101174358189),(1016,3416435),(1019,91284893901607603404111910),(1023,125356339462312),(1029,29319698112943136233275424),(1033,29319698112917294823981078),(1057,94569275523096),(1074,8296213655892576140887563882840074),(1091,123617277192009961460531234),(1107,96768768655499),(1108,136905372827856),(1110,601707171482019217629267410998),(1117,80273610948686),(1119,117659288272982),(1126,12214599767),(1132,616566981956874076480680198176),(1134,138550009200764),(1139,133606502015149),(1147,132505111208081),(1148,8296213655892576140887563882962958),(1241,12322934001327489499206),(1242,125359158403281),(1243,3383583),(1247,10551947470165694996502),(1249,1292568830941724704),(1252,3383599),(1253,12986944725439260139551),(1260,3547423),(1261,102816082608270),(1265,100617059221639),(1266,100617059246215),(1270,8855419025868775497821),(1271,14206428078128464511811598),(1274,10551947470165694996494),(1279,16644751542),(1280,1080956830509563958),(1282,1094477525801844870),(1283,109962371203209),(1291,127558516924591),(1293,1139547611231568050),(1294,19647258394216945615552526),(1297,1121530463808848073),(1298,963850593868234838),(1300,3514721),(1305,34156139337730741036646417),(1306,9298140877039728304144),(1307,3383643),(1308,29319845736440270149992480),(1315,100617126535338),(1320,138555109851260),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1332,100617260753046),(1333,1139536064883155144),(1334,3416445),(1338,16644751456),(1340,14315123807345938333762),(1343,16644751390),(1345,139104933011672),(1348,16309330098),(1349,103366643826827),(1351,102816149790886),(1353,102266795909178),(1354,136355683762240),(1358,1139547611231699122),(1360,16309387434),(1361,19647258394225192422604814),(1362,3383631),(1365,3416411),(1366,1135044010932404336),(1368,24181431293125797785845774),(1371,1139543209829310624),(1374,127556637876399),(1375,100617059385486),(1376,1134992872366907451),(1382,981870487116439579),(1384,14508844000472858901004302),(1386,2040037),(1389,3481969),(1391,1441249191900184608),(1392,16309387466),(1393,138553096110173),(1394,13557538989),(1405,128104850071694),(1407,13577312604388730871887),(1409,15167873163),(1411,15167774859),(1413,139104932995265),(1414,139104597450972),(1417,103915594293390),(1418,11585073225236054728730),(1421,139102985756733),(1423,131951059804241),(1428,1080959577744744497),(1430,7084252354570109820987),(1438,1094477526070542490),(1439,846779546028187787),(1440,12323469967616364896270),(1442,29319845722916825407553568),(1443,1099011914909311159),(1444,133603213631638),(1445,10551929453568162258958),(1449,1094498968359362743),(1450,1121523865732432041),(1455,846779546028318867),(1457,1139540462862344379),(1461,136905372598448),(1465,1094495118525128843),(1467,1292586425275514912),(1468,29319698112917294823981070),(1470,10551803340134145040406),(1473,122406174417886809864421391),(1478,1878069771875614780),(1482,933918),(1484,1585381974309830688),(1486,10551929453568162258970),(1489,106115489833105),(1493,111225344855148633803726895),(1494,139104932995102),(1497,16711876777),(1499,136904365760681),(1500,116010960470195),(1505,1085492868750647441),(1506,15838306347),(1510,9298276039463033012434),(1515,842269349196734606),(1516,10551893412126692425745),(1520,8412697185146203603100),(1522,9298239962829606625341),(1527,1121529913046376658),(1529,453113559839192391425502478367),(1541,12765709898993713274909),(1542,66498742345056558871937164),(1546,29319845722916825407553565),(1550,11806353092076122865689),(1552,132506319397062),(1554,132506990485703),(1555,136904366022857),(1558,12322825909438941618190),(1559,127556637876393),(1560,12282306710),(1562,37783211944482009621430304),(1567,34156139369260888915304480),(1572,139104395927753),(1574,103366643654795),(1576,139100771688602),(1587,1139544862318362829),(1591,1121521666105204940),(1593,1121521666105114777),(1594,871585959133831136440144814112),(1595,16712081624),(1598,16711876809),(1600,114857140314784724117102651),(1601,139102986518701),(1603,11806479192865622130720),(1605,139102986395821),(1607,1089974476467519658),(1608,100067437764751),(1609,842273746773524627),(1611,136905372663977),(1619,139102986281117),(1623,76473745654662473696542925),(1637,309514329630138468605683433504),(1638,16309108906),(1639,14020088505352482938909),(1641,114859759342597481028821024),(1642,117269494144196338226946082),(1643,122407096840658888262115334),(1644,11806208973589042167833),(1645,122105197422654854925770786),(1646,100067102228534),(1652,8892272008013733568687),(1653,103366643802266),(1654,16309231829),(1656,127558516859049),(1658,124259445063818),(1659,29319698112943136232964110),(1660,100059182276633),(1663,62871485144761566481203340),(1664,7121294492848293650486),(1665,8117414157133615882380),(1667,1080963972637270070),(1668,9664061455),(1669,1094500068340973772),(1670,96768768688297),(1672,103366643761299),(1674,10551947455322220896270),(1677,133053390708905),(1680,114912589840528),(1682,8966135548799832473746),(1683,1094498968963571890),(1685,12282355862),(1695,15167774855),(1697,136905372745894),(1698,13577312602188029493265),(1700,34155733468823776722681870),(1701,12886081569),(1702,102265051004955),(1704,14362083383),(1705,12987070831177165439005),(1715,1026917483809177768),(1716,11544100894),(1717,1135043461848514738),(1718,103366643810479),(1720,12550758446),(1722,105564660367424),(1723,1135039062660751530),(1724,824256600088977543),(1725,102816283992218),(1726,124259176595590),(1727,16309354662),(1728,9335142475223409205418),(1730,139103389049005),(1731,139103388950701),(1738,968374537145409671),(1739,12986944725439192760337),(1742,1017933375103950986),(1743,792729753027223687),(1745,100059182391311),(1746,100617126535334),(1747,139102986543292),(1749,136354073067610),(1751,132504708571309),(1752,132506319184045),(1753,1115127105272613118710286232465629873531076614),(1754,130303873360038),(1755,12987016787981905813536),(1758,139101174456496),(1765,12987016787981637378080),(1767,8006850813222590808208),(1768,120409946644614),(1769,119311374590104),(1773,1134986279256858705),(1774,702640713217220636),(1778,1876186),(1779,16175112368),(1780,12282093703),(1781,100065759387672),(1783,1062973769357050028),(1786,12282380463),(1790,136350985945208),(1791,14362239072),(1801,15235121320),(1803,106115422871725),(1805,819684821075894287),(1806,106115489980585),(1808,111063225196653),(1810,1012654900665982928595003260938),(1811,130304678666394),(1813,8412557564211637756058),(1814,842269348726972551),(1818,102816619511955),(1819,133603213631623),(1820,1026921331898515606),(1821,1026921331898507399),(1833,125356607897750),(1837,138555177189608),(1839,138555177189545),(1841,16643940382),(1843,136905372655767),(1846,11544100942),(1850,981870484633411611),(1856,11544100960),(1858,963872585039691799),(1859,79167052046361),(1860,225322920576877649162462814222),(1864,12322780866295170981919),(1868,6442835983),(1869,11806425149670160719904),(1873,1621361843598065703),(1888,122408351372412926619615298),(1892,123315045737123898500644930),(1893,12282364079),(1894,102266863665267),(1899,9150666048727065870478),(1924,139104932995248),(1925,12282150958),(1928,12281298967),(1931,1121524412534620214),(1934,123314123386407213708361757),(1938,11584825526706189361181),(1950,14955417426364607916704153666395979791),(1957,702630267856855070),(1958,136905372442797),(1959,1000285777286411089550051131417),(1961,1000285777286411091199117246489),(1962,824254950418817166),(1964,86441406191725022686732313),(1965,16644874355),(1972,1139543210835968173),(1974,9335079424828357542027),(1980,1139547061072363632),(1983,15369650290),(1988,9335151509912937783469),(1991,129757674307752),(1996,9335137989216303423643),(2004,129757070311563),(2010,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2081626 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c4ab818f1231 0x2c474483b080e3 0x9c0e68b291a12 0xcc08c860301f2) (w 0x1c01284071a7e 0xa5c15f82c10446 0x124424b84790512 0x40c037816508d6)) (q (w 0x2a7412385e909aa 0x10c4294838100ba 0x94c2fa80d9184e 0x179c37285df04fe) (w 0xf433784e70a4e 0x21da019c5b1041a 0x125c14b82c102e6 0x1bc0b2862f075a))) (q (q (w 0xcc4bb891f131e 0x17d4218838100ba 0x8342d88c27153a 0x139c294803d01b2) (w 0x1b942ef827f04a6 0xce33785270bce 0xe74316815f0da1 0x9fc12980331ad6)) (q (w 0x19bc29385df0bce 0xf4372820d0b62 0xec4684826c8067 0x7240e680dd15c6) (w 0x18b416782cb0c8e 0xa7423580751542 0x40c0378b03160e 0x13b406c811907fa)))) (q (q (q (w 0x1b9412c87ff04c6 0x179c12f8007004a 0x177c2738355014e 0xcc19f84d50a4e) (w 0x1762d8820d007a 0x83431688e70da1 0x179c296838280eb 0x14842ed86b4811b)) (q (w 0x2c412485de8163 0x232058c08d06fa 0x1a2c03a87ff04b2 0xcc37280d90162) (w 0x352203ac05d0cd2 0x23648c89250496 0x1dac37389f51b55 0x23448f40b1874a))) (q (q (w 0x2f407181e10162 0x11ac24b8289013e 0xbe45708aa115f6 0xa0c36883bd1bde) (w 0x11dc08185f9050a 0xcfc3ff828502e2 0x181a046c5e10cfa 0x19f4046823f01ce)) (q (w 0x179c290845b0862 0x1b9406c820d0b62 0x40407d8011001a 0xcc01e80751a4a) (w 0x552046c05d0cd2 0x2c611f8255054e 0x2c43ff8d8704c9 0x3437285b1011a))))) (q (q (q (q (w 0x17403a8d250022 0x552046c033007a 0x16c413280b1852e 0xf54136836481bb) (w 0x9c571841d1a12 0x101c0e680590d9e 0xb0400380250186 0x69c24b8289057e)) (q (w 0x1bc0aa80b108d6 0x3742f085f50206 0x6dc61387ff0862 0x41c07d808d179a) (w 0x1d4692800d0022 0xf4019833f00ba 0x36410685b10dca 0xce13d8382804f))) (q (q (w 0x3600680110179 0x1ca01ec157113d 0x72c3674059800e 0x190449f405d83c2) (w 0x236284868a80eb 0x78403e855d00b1 0x227c188881880b3 0x36618f8d9e8163)) (q (w 0x9a06ec5530dd5 0x148435a40278b86 0x188444f40e78df6 0x3a1c351882e81f3) (w 0x21ac1eb892a81f7 0xc8405d41039582 0x184412b86188177 0x8c0538064820f)))) (q (q (q (w 0x466151833c8047 0x16ec2df84b31d91 0xc6418f8d688247 0x5161ab88988277) (w 0x14605c80510ed9 0xd920aac07b0c91 0x192430a41579cea 0x21c41e1892e82bf)) (q (w 0x27c05a874a82cb 0x5ce1e180e482e3 0x9ba0dbc25506dd 0x9bc01141c984b2) (w 0x2daa0b1c1630102 0x247a0e6c70b0936 0x21dc44c893502ba 0xd4407f8a68839f))) (q (q (w 0x7b6432830881ff 0x83667686090861 0x21a210cc3010c19 0x98476b421b8d2e) (w 0x147c30942259a7e 0x191475182e0847f 0x384c6a142498606 0x170c002424b84a6)) (q (w 0x27c1738b4084b7 0x9b666c837484cb 0xa8411f8d771ad9 0x22a4172810c847f) (w 0x182a142c627039a 0xc8401d84450bf2 0xa561bc812c8077 0x33aa151c50f05a1)))))) (q (q (q (q (q (w 0x9ec2f242a782ee 0x98471642c18506 0x1bd421f8abc8587 0xd3c1378a94859f) (w 0xb466fa80a704be 0xb966a285e904c9 0xa0c018815b1ae9 0x29c49c8d7f1d96)) (q (w 0x24e43ff415b84be 0xd62173c0a71bea 0x2afc1738319001a 0xb440ad876f1bea) (w 0x29c49c876f0062 0x238c765815b05a2 0x7ac351415b814e 0x37d405d8eca83d7))) (q (q (w 0x170c3df8d0a8177 0x160c2c28a7885a3 0x446088885285cf 0x210a17ccd270009) (w 0x208218ac08500fa 0x17543ff433d9c36 0xd4e337800486a3 0xd561e38343074d)) (q (w 0x1844309846b0909 0xdb650d800486cb 0xb021bac0270009 0x31bc0ef43798a42) (w 0x333438f41df95aa 0x1de03f8077157e 0xe607f80390f99 0x2043188de90f99)))) (q (q (q (w 0x1dc55f825f0072 0x1c7c01389fe8073 0x33aa01cc03900ef 0x365401987ff058e) (w 0xbac31887cd0282 0x1dc59e825f0102 0xb9203fc0391336 0x7743948adb0f42)) (q (w 0x268c25d8d2b023a 0x27c12f899b017e 0x2dc41c81f105ea 0xeec16a815b1146) (w 0x258c55f825f05d6 0xa8403b807f0072 0x1de127815a8073 0x212a013c02714ba))) (q (q (w 0x15c18a407f8222 0x7841ab8073010a 0x2fe191840c80af 0xc6418f86730275) (w 0xc7c18c82b881ff 0xb241638c0c8223 0x12e43ae86a28277 0x93e550800483e3)) (q (w 0x12164c65706b1 0x195c34342e58cd2 0xc7e5028004862b 0x121abc67d0009) (w 0x13a4002435989c6 0xd3e1a7800486f7 0x121bec67f0009 0x1664002437f96a6))))) (q (q (q (q (w 0xe363e380048713 0x121c8c6570a21 0x1394002439d915a 0xec671b8004875b) (w 0x121dbcb470009 0x195c72f43c78aa2 0xf5621a800487a3 0x121edca830009)) (q (w 0x19b400243e18aea 0x20632b808087cf 0x1210ec6570439 0x244002417582ea) (w 0x1be03780048123 0xd6a1b4c65706d1 0x195c68d435b8cae 0xfc65a4800487d3))) (q (q (w 0x1c7a1f9c5ef0009 0x2cf400243fd8cae 0x103632b876e880b 0x1220ec657191d) (w 0x195400244279afe 0x10d632b8e5a885f 0x360221dca890009 0x2fbc002443d8cae)) (q (w 0x58e32b8162887f 0x12106c20d0009 0x1e5c002444396e6 0xb461688004888b) (w 0x2492002c0270009 0x68c0e540278d4e 0x12dc40541a39a06 0x11262d885aa8397)))) (q (q (q (w 0x6e447e83791b79 0x9410e828904ce 0x24041b883f50c2a 0x298422488a9121a) (w 0x7e42dd87cf0efe 0x211c24f8493120e 0x14c42c0855518de 0xff4434890b136a)) (q (w 0x3374149843c8373 0x241210ec5210df6 0x28dc60583718b62 0x354c61a87c30cb2) (w 0x87448983d70b2a 0x155419888690a62 0x8761fe89071116 0x2d8c70e82570839))) (q (q (w 0x385c66e425787be 0x87447e825707a2 0x243210ec3fd0372 0x2d1474d82f5039a) (w 0x1dfc1de83df11fa 0x16246d385bb0f9e 0x6e429885b1120a 0x242c637821d004a)) (q (w 0x1554423890703f2 0x368c68a41b990d2 0x27641b880251116 0x6e44898d530f9e) (w 0x1554423890703f2 0xff410e88690a62 0x6ce21281b28373 0x28dc1d58bc50489))))))) (q (q (q (q (q (q (w 0x16ec3e787c30dd2 0x61427c85890cba 0x23ec298862b06e2 0x21a448381f90372) (w 0x61648583fd18de 0x1ba432d857f1115 0x354c2ca87cf186a 0x7e40c28913079a)) (q (w 0x6e447d88690a62 0x15541fe4185920e 0x6160c288470373 0x6140fcc69300c9) (w 0x6e60dc81f8830b 0x169436884a11819 0x8761f28c6f0a9a 0x11ac74d8e210049))) (q (q (w 0x196446c8a39121a 0xf741a286c111fa 0x1dfc1fe8587077a 0x112c3e28a6d0f9e) (w 0x95e29d8b76848b 0x33e442343459eb2 0x222c0f4890686e3 0x645f041e990d2)) (q (w 0x1c0c47e401986ba 0x15742828cdc86bb 0xd740f4c1e903c2 0x8fa1aec371000e) (w 0x132c063423f84b6 0x18c16d40c78c02 0x31e3198243018e 0x35a21b8cc251841)))) (q (q (q (w 0x3f41a943798a0a 0x3f62878fb50236 0x18941c483710861 0x288a08dc25b0f7e) (w 0x18941ea83571892 0xff4637806486e3 0x7e21c4c90b0d26 0xd448643d58b62)) (q (w 0x12b41c48907096e 0xf5e48983fd1202 0x276448085f70681 0x24141eb85bf0f9e) (w 0xd7429888fb07aa 0x369a1ebc8df120e 0x16941eb83df87ca 0xf5e1c48913030a))) (q (q (w 0x298455286a50951 0x20843e787c30156 0x22a425684c90b7e 0x734313890105ea) (w 0xd74298890d1e2e 0xff446f8389120e 0x23f46808ba2883b 0x14c42f485fd0432)) (q (w 0xa24086421986ba 0x368c2f2824705c6 0x372c3e78a6111be 0x368c254410d86ba) (w 0x134410c810d0866 0xff446f8389030a 0x1f0c55284b70c76 0xd7420e89071b96))))) (q (q (q (q (w 0x281c2f2410d8a62 0x38a06dccff01b6 0x10cc2f28c91140e 0x36e06d809f02b2) (w 0x222c6d18301003d 0x86406d820b11fa 0x23fc4558909012a 0x372c3e784b7084a)) (q (w 0x92206dc53106ba 0x187c03080870d92 0x33c06884f308a6 0xf241818a330156) (w 0x2b6c08680db1042 0x1f245308705154a 0x12dc6e587cf0f86 0x6140d2835d0a62))) (q (q (w 0x237c1c4847f120e 0x1942aa869b07ae 0x240420e83fd0d26 0x240415387d080c3) (w 0x241c10583dd1042 0x33ac16186f88157 0xd741228b3f1b3a 0x16941ef40db920a)) (q (w 0x14c42d880db1226 0x1841c48907030a 0x38e19381cc81b7 0x156c05580db0429) (w 0x10ac21281850a62 0x6e444580610712 0x1f4412282a68157 0x244c48089051042)))) (q (q (q (w 0x155410e85b101b6 0x242c1ae853103f2 0x222c0308907030a 0x6e40d940ab8156) (w 0xe9a055c0ab0712 0x72c32e82691636 0x28dc3e786e90ada 0x372c3e48adb0f86)) (q (w 0x1b4422e861481b7 0x244c06d846b0c56 0x24242c0858705ce 0x1f3c37488fb11fe) (w 0xa3a06dc35d1b96 0x19741d383ab055a 0x1b743a280db0d02 0x47c3748a370da6))) (q (q (w 0x372c40987cf0f86 0x2bc071890d096e 0x22ac480833d0166 0x211c0c7835d11fe) (w 0x2ac47d81f90aaa 0x241c1c482d51116 0x341a030c0610a62 0x1f0c2258913006a)) (q (w 0x27d45bc89b7095a 0xd74298818f00c2 0x23ec4458389120e 0xf5448240358156) (w 0x2daa01ac3fd006a 0x7f42de4061864e 0x2ae4c7883b1bb6 0x4f206dc139105d)))))) (q (q (q (q (q (w 0x1b42071c4ad16d6 0x31dc1a5410d82aa 0xcb40e341398a62 0x9ec13783e882ab) (w 0x2cb44a041598672 0x2d444e41858206 0x173c18e802506ca 0xa3448541a58ba6)) (q (w 0x9042e783b7075a 0x3d6a0d9c2430baa 0x4246f281b315aa 0x3dfa084c5cf0486) (w 0x379a0d9c43b1772 0x10b4214864d19d2 0x42608485d30ba2 0x6e634a8a171215))) (q (q (w 0x90c2e985cf1bdd 0x17442e781b88397 0x6e450b81b28373 0x6ce2e885cf0396) (w 0x261c4ae84b70349 0x9046ba83010366 0x9408489930486 0x6cc2e985cf063a)) (q (w 0x1a441c6899a8213 0x242c2ea85cf0d2a 0x2452084c109014e 0x6fa081c1850206) (w 0x42421841858212 0x6ce0848a6a834b 0x4a00ac1090029 0x42400740138212)))) (q (q (q (w 0x6e60848c6e801f 0x31ca0dfc1091369 0x42403141cb8212 0x7f60848d6680c7) (w 0x38aa105c1090ffd 0x42471d42198212 0x9060848e52843b 0x3e3a121c1091c71)) (q (w 0x4242c742458212 0xa2e084828a8493 0x3db2146c1090b5d 0x42424a42a78212) (w 0xa6608482988587 0x3a2181c1091785 0x42415c40e98212 0xc608480308573))) (q (q (w 0x94a0b5c10902d5 0x42410642538212 0x92e084824a841b 0x2ea088c1090221) (w 0x42416840bb8212 0x66084801885a3 0x46a06ec10901b9 0x4241b8411b8212)) (q (w 0x8240fb83788213 0x82610e826e83ef 0x1a5434b83751289 0x34343058cf0863b) (w 0x104c0e143398bf2 0x94c30341c3882a 0xa841f08d8504fa 0x10fa11fc25b047e))))) (q (q (q (q (w 0x98c22d81a506b2 0x41c23a847b0ee6 0x254412d83f3176e 0xc7447f89450d1e) (w 0xdd42d9427d86ea 0x3c9213ec27d0697 0x16c44a243598786 0x254a1b2c27d0d26)) (q (w 0xc040e1894d1e12 0x25443c18aab05ea 0x2d434687a50f3e 0x9f420984111d22) (w 0x2524053892d1122 0xd944a3831d11fe 0x104401f41c39286 0x24b444881f50826))) (q (q (w 0x252418e88ff014e 0xfe0e1811d1286 0x27c4a686d5104d 0x250c25589b30152) (w 0x252420984110f4a 0xc7447f825f1122 0x19120e1c03f11ca 0x10340184365896e)) (q (w 0x27c55f89db05e2 0x23fc01f88e504be 0x772018c27d063a 0x22440fa8031064a) (w 0x23fc4a480a7125a 0x276401f88e5063a 0x1a5400240318386 0x1403b88fc800b)))) (q (q (q (w 0x2bc0c681da800b 0xc408f8e24807f 0x27c08881708387 0x65c0c984ec8223) (w 0x270c0ed41938762 0x9f61038924832f 0x335436d83d31545 0xe5c1c981210da6)) (q (w 0x874111431d8062 0xe0a10ec2a50536 0x167c152821d04a2 0x5b60b6883e843b) (w 0x2d52152c5fd084d 0x12c2f2432584b6 0x832025c5fd04b2 0x11fc0d243719ba6))) (q (q (w 0xe2663e81a486f3 0x56c6d282f502b9 0xb5434b890704be 0x2a42d88023000e) (w 0x20bc44c8877123e 0x361c1d9415d92b2 0xb941a98351052e 0x181c05e822106f6)) (q (w 0x6dc12d82250c46 0x6de00385b104b6 0x6dc2d886930045 0xc5426986c6836f) (w 0x46c01d86d1048a 0x18ec2d88f79161a 0x5f4179858107f6 0x24a445188811072)))))))) (q (q (q (q (q (q (q (w 0x1a3c0db815d000e 0x39b201dc5b10046 0xec02f41b788c6 0xd64497403b8b62) (w 0x24041c080a7067e 0x1ba42078b9d023a 0x32bc0e5405f93b2 0x16ec4b2858118ee)) (q (w 0x42c256852b1aa6 0x34110410b90e2 0x3ea417582ef04c2 0x39b414b862d0332) (w 0x16f429885031766 0x1f3c085813d0b7e 0x24644388d4d00be 0x4c42d880231126))) (q (q (w 0x3601d815d000e 0x3d2a02fc69307b5 0x42e19585950cea 0x14c402f85150952) (w 0x4c409e85bf0b7a 0x30b42df405f8f4a 0x42c1f781998f4a 0xf6c63381ca848b)) (q (w 0x1604122869306ae 0xec006805f0262 0x9162d8802302ba 0x325c036831b1ed1) (w 0xd7c349867884c3 0x2ac1e680210d7e 0x20c43c587f504c2 0x12bc41188191036)))) (q (q (q (w 0x14cc2568ddd0972 0x16ec2de85310a6e 0x8c408805f048a 0x57400381310b62) (w 0xc4006803b0d36 0x4741c0833c80bf 0x103c1b1833f173a 0x206c418802102fa)) (q (w 0x12e46ed88231032 0x16fa010c0311bba 0x218c0ed818b03da 0x3d2c2c8887910d6) (w 0x16f4085838b0b2a 0x4c42d880230042 0x17c4ec800d02ba 0x1bc402740218062))) (q (q (w 0x33c06686d704e6 0x1234076818b025e 0x165c0548bd90d46 0x21e44358863102e) (w 0x340a3855f10c2 0x1adc02f870513b2 0x14cc29b85bd0042 0x8c0ae81310b7e)) (q (w 0x682027c0310b62 0x4ac057881b1062 0x103c1b18bd9025e 0x23e2055c03102fa) (w 0x208c45783090152 0x2ae01880ab1242 0x1b840538305111d 0x22141a383431116))))) (q (q (q (q (w 0xaac14740ed9136 0x33402380ed074a 0x6ac0d686df019e 0x1c16a81810306) (w 0x1d1c442888d07b6 0xab41d540478062 0x221407686e1074e 0xd6c44740ed9136)) (q (w 0xc3c1858d69113e 0xcea076c0ed04ce 0x7ec0d7888f162a 0x11c1aa80ed019e) (w 0xe9a023c88d07b6 0x1b7c0c083490796 0x1d1c02380a3014a 0x221444d88190612))) (q (q (w 0x13c2c980ab111a 0x16fc2de853107b6 0xb5409885b10046 0x3401d815d000e) (w 0x1ba438289d90efe 0x11e018802100be 0x15640e581b3195d 0x12b458f84b904c2)) (q (w 0x5740038021008e 0xd62010c00d0076 0x29c1c08825067e 0xd8c5ce811d067a) (w 0x206440b817d081e 0x34ac47d403b9046 0x1a8c5a58363023a 0xbd40fd40478152)))) (q (q (q (w 0x297c16a815b1d96 0x11c44680070b62 0xec3bf800d000e 0x843e789d90dd2) (w 0x16c4011813102ba 0x4746958868808f 0x218405486a31696 0x2764374803b008e)) (q (w 0x57400680210f9e 0x4c42d88023000e 0x861d08860801b 0x2a435183631d09) (w 0x2c417a81c68077 0x29c52f404783f6 0x1f3c3bf8047111e 0x20fc25c853b0b7e))) (q (q (w 0x8401d8899111a 0x4c42d8802309be 0x14ec2df4047801a 0x224c2b2883e809f) (w 0x29c466405f9132 0xc440e389888147 0x28c49a81cf05ea 0x29601180a9009e)) (q (w 0xc14185810f0361 0xf0c0fd8cd90192 0x26dc3ba87250e3a 0x28c49a40ab8062) (w 0x261448f817d0156 0x12e425a84b1118a 0x26dc3e18023014a 0x214c25c81988147)))))) (q (q (q (q (q (w 0x17c4ec80a90146 0x3402389b70f86 0x17e2d880230262 0x25940558b0b125d) (w 0x2c7c6a984bf0986 0x22e448c8d4d009e 0x256427f884d12b6 0x4c42d8802300be)) (q (w 0x11c4db87c3001a 0x3774027883c80bf 0x26dc3e1805f10ee 0x4c42d88023008e) (w 0x13c53a4047801a 0x16c40118131008e 0x24bc55b81b680bf 0x24646a684df0156))) (q (q (w 0x12fc261895b1172 0x29d425c8c751bba 0x8c02f84ad027a 0x34023820f0262) (w 0xec53f405f8b62 0x1f3c4ec84df0042 0x3402381310046 0x365c42640218b62)) (q (w 0x13ac010805f10a6 0x3409885b1008e 0xf0c56f80e28043 0xfbc26d8b0b104a) (w 0x4f43ba87c30b76 0x4940f18813136e 0x208c40c881702fa 0x8441780db102a)))) (q (q (q (w 0x16c40118131001a 0x2dac199824a8043 0xe5c099403b8012 0xdcc66c85c70802) (w 0x24340538077004e 0xec46789911e3a 0x12cc25b84ad0042 0x26dc3e185bb0eea)) (q (w 0xc42d880230d2e 0x1bcc5d688a4804f 0x9c01d8924808f 0x26dc3e18d53008e) (w 0x9e25b84ad0042 0x22347ac80610049 0x3054447405f8046 0x186c1c782f5066a))) (q (q (w 0xf343e28a6d199e 0x78c02385951aa6 0x8c01382c500be 0x12dc25680210b62) (w 0x1a4c0848102804f 0x21b401280b5143a 0x2dac17a8335064e 0x9c430887d024a)) (q (w 0x12b401085b10046 0xcb44214027896e 0x21645b580478666 0x8425684b7004e) (w 0xa241d4884a804f 0x11c0938171014e 0x20fc0be8b7d06c6 0x842d88849107a))))) (q (q (q (q (w 0x223c1e18400808f 0x78c0e382f5066a 0x16fc3e789d90efe 0xc9c1678a9280c3) (w 0xd1426580250bea 0x16c4011888d00be 0x276437480470042 0x17e01385bf0f9e)) (q (w 0x27c36a825f0435 0x4941a281dd004a 0x11c02f806110c2 0x276401085b10046) (w 0x9c2df87cf0dd2 0x2cc36e8f52808f 0x62c66c801b0782 0x56c07281dd030e))) (q (q (w 0x21a40928813068a 0x218443c886b10c6 0x27643bf85b10046 0xc42df87cf0e2e) (w 0x29c0b9807680bf 0x28e0f18a5f00c3 0x2cc00d83cf1b65 0x1dc072817902f6)) (q (w 0x23ec40981dd014e 0x248444688af1d0a 0x1c5c3bf805f0146 0x27642d880230d2e) (w 0x17e01885bf0f9e 0x212441e8061108d 0x11c162869700be 0x16fc3e7877f13b2)))) (q (q (q (w 0x9e2d88023004e 0x11e6ce8b030721 0x1ad402fc27f04dd 0x2f5c7aa828c80c3) (w 0x27c05a80250222 0xbe41f98a248147 0x1852052c31f073a 0x322c14d862d0aee)) (q (w 0x115a055c161001e 0x30c09e82170422 0x11ac23c8cf70f66 0x281c500825307ea) (w 0x14c429081d10bca 0x29c4c4895f007a 0x81c01280f9000e 0xf630b8425121a))) (q (q (w 0x324c1fa84790f65 0x14bc5d985dd0486 0xf64868617007a 0x4464985dd19e9) (w 0x69434182cc8163 0x175c21c83850d5a 0xa62061c1b90bba 0x30c0f28b0303be)) (q (w 0x6e429780b10f66 0x16c4486821d007a 0x2c634a8374807b 0xf61ba86950079) (w 0x2434061c26304dd 0x2e32064c3750d2a 0xebc5f287250cb2 0x26940bb838703b6))))))) (q (q (q (q (q (q (w 0x36e1668538819f 0x26942c380cf0776 0x314415783ba819f 0xbc5d982a681c7) (w 0x16ec01e853104a2 0x26dc1d787c309aa 0x5dc1c381db13da 0x243410e80cf01c6)) (q (w 0x2c407c897d1312 0x227c1ba85b10192 0x9c4078402f804a 0x1dfc374840107fe) (w 0x27b407785ba807b 0x32601886de8163 0x1e2a067c0310845 0xc453c40e38062))) (q (q (w 0x3be018873081db 0x335a078c0310da5 0xc438440f98062 0x4260188ec08207) (w 0x2e0a085c0311d91 0xc4239410f8062 0x4ae01881a88223 0x7a097c0311e79)) (q (w 0xc4096401f8062 0x6e018801a825b 0x9b2091c0310245 0xc417341338062) (w 0xc60188294827b 0x1da0adc1930809 0xcc40a24077814e 0x5760f981f0828b)))) (q (q (q (w 0x2420b0c1ef0689 0x1614096409186ea 0x92a0b9c9cb0b7a 0x2694528804b0012) (w 0x5e64b284ad096e 0x4cc1e081bd0801 0x6c05983970736 0x1dfc4ec871703ba)) (q (w 0x272c40987cf0316 0x217c0e0812502f2 0x259446d899d06d6 0x25040fa839f0046) (w 0x9e4003401b814e 0x27c08e81dc8267 0x4ce00381331a56 0x2b6c2f483651559))) (q (q (w 0x374417a8729157a 0x7d422c8ecb0266 0x2594053894113ca 0x4ce003898f114a) (w 0x9ba065c5b10195 0x2446e417984be 0x80425689a50096 0x24ac0bc802502c2)) (q (w 0x217c0e0801b024a 0x32c05381330106 0x259445285b112ea 0x6e2d88a51131e) (w 0x131a041c26302c5 0x3c43d380a1015e 0x160c2c2813d01de 0x2e605c85a28143))))) (q (q (q (q (w 0x37c0708089066d 0x2e40ff860303c2 0x384c08340b99a96 0x386390835c8197) (w 0x4ce2c086d1006d 0x224c25c86d90de5 0x14b422882b882c3 0x29c0ac8abd04ca)) (q (w 0x1a342f483411146 0xd2c44f86f308d2 0xbd444c88930b62 0x10d20acc7c3154a) (w 0x228c13b81798bea 0x5642d8834b0d1a 0x1c63b816c82b3 0x12e43798819064e))) (q (q (w 0x5642dd85bd0a62 0x10d20acc8991126 0x1fda0b6c5f501d6 0x111c03484a905b2) (w 0x1f843a0874f0832 0x20fc1cb86e10db6 0x226c16a80f3000e 0x190c2008361110a)) (q (w 0x17a435a85231e16 0x228c0b6889f08d2 0x224c2d8834b0d1a 0x1f3c530877f0552) (w 0x1f2456d87c3154a 0x223c1b588990b7a 0x100c03b4069814e 0x1f3c3bf834100d2)))) (q (q (q (w 0xd2c0ac81610b7a 0x3ce17a88990b62 0x56616382cb0265 0xf946b4827b1d99) (w 0x3b34626823a82c3 0xcc13d813f0282 0x5842d8834b1ad2 0x225c2c4886102b2)) (q (w 0x3cc01b834b1132 0x16c41a583410b62 0x3ce2918c30806f 0x3cc35a805f0425) (w 0xd042d8834b1cc6 0x17e2d8834b1ad2 0x372c1b0844f00d5 0x1dd43e184010806))) (q (q (w 0x4cc1f6886080d7 0x190c6db861b0b12 0x1dec3be8adb1452 0x4ca079c899112e) (w 0x100c1de80690c5a 0x1bcc1a080f30802 0xd2c02f80eb113e 0x17e44c88930b62)) (q (w 0x1a644780a70681 0x17e2d8834b00be 0xd02034c0690695 0x227c18080251d96) (w 0xdc02f80690696 0x1a3413b405f8b62 0x16c402f834b01d6 0x1a340f388a280bf)))))) (q (q (q (q (q (w 0x1a62d880370696 0x1a444f83010131 0xd0401b80a7111e 0x2a2a034c5b10696) (w 0x98c11083bd059a 0x1dfc2cf826f0802 0x16f466587cf111a 0x1a344518069112e)) (q (w 0x226402f8557114a 0x16c41a5834100ee 0x12b45b586f280bf 0xdc34688a300be) (w 0xde2d8834b1132 0x11e02385d9151d 0x17e0e681b918ed 0xee2034c28301cd))) (q (q (w 0x1792073c2bf058e 0x31dc29081b9050a 0x97469540eb8bea 0x4640da40f384be) (w 0xa7c10587208267 0x291c09fc25f0526 0xd2c07583688283 0x1bf407940eb8b62)) (q (w 0x1ec0da8d2a81e7 0xa5c6da8abf0c2a 0x1a4099407b84be 0x1ec034cecb1a56) (w 0x2404053825f01e6 0x16c41a5869506d2 0x97c053806880f7 0x6d4160811880d3)))) (q (q (q (w 0x29c7658d2b0a5a 0x1d24197411984be 0x16c41a583831d9a 0x1ee075807a8267) (w 0x18b4653801102bd 0x16c41a582530592 0x91c16e82890702 0x100c3ba89c90706)) (q (w 0x336c11c8203072e 0xf141e083bf12ca 0xda445c895b02ca 0x1a544808043014e) (w 0xd2c003884d1232 0x256403d80250b62 0x1a545f9890081d7 0xc045b5895e82b3))) (q (q (w 0x12b40ac815f85ea 0x3ac06a8a2902e6 0x47408f81c3021e 0x10c1b488b912b6) (w 0x246403886951202 0x144c1768007109a 0x2b44ac85b10696 0x35603d8025006e)) (q (w 0xd2c34a8ecd1201 0x6440d241598b62 0x1ad412986830bf6 0x11c20b0c5230d62) (w 0x1374340856d0b0a 0x5840758787021e 0xf144b2820302b2 0x1b9c55582d702ca))))) (q (q (q (q (w 0x2b406a81d90e4a 0x10c05383691172 0x246403886951202 0xd2c01b851305da) (w 0x256403d80250b62 0x1b84256817280e3 0x256c17d82f702be 0x91c76640ad9172)) (q (w 0x336405680d585c2 0x26dc3a687750f86 0x10c03889f50e52 0x246434a83691202) (w 0xbb401b85b10696 0x213401289590a26 0x1cba038c07b000e 0x47c15486b7063a))) (q (q (w 0x2b44105805b059a 0x98c12c88bb011e 0xe5c137859f048e 0x100420183bd0726) (w 0x213445c895b006e 0x10c038839f000e 0x16e4ac807b004a 0xbd4180805f12bd)) (q (w 0x9ba021c9590086 0x2724047c2e1048e 0x94021805b0eea 0x102021c07100f6) (w 0x9bc2cf826304b2 0x105c073404180e2 0x844038808b0596 0x1ac202dc07b000e)))) (q (q (q (w 0x16c12084550a46 0x167c13182591176 0x27c053807104de 0x1ec01280431a12) (w 0x16c41a583690082 0x10434a89008083 0x3c2020c5b10696 0xccc0dd40438312)) (q (w 0x220416d805b9bfa 0x16c41a5868d0076 0x1c401d89aa80e3 0xee2d8834b0d1a) (w 0x274038c1c90405 0x268c05889a5194e 0x1ee2d8834b0d1a 0x28d416d80710495))) (q (q (w 0x1ec01d80f709ea 0x16ec22585810b12 0xee2d8834b028e 0x2473380330495) (w 0x28403c403396d6 0x76c0ec80b3023e 0x1e6059807880f7 0x76a045c17f1a2a)) (q (w 0x23dc02d407980f2 0xd2c34680331072 0x9f4017405b8b62 0x14017c18f076a) (w 0x1a344d18037014e 0x1ea04ec5b10696 0x16c467809d0966 0x1f3c3e189d9146e))))))))) (q (q (q (q (q (q (q (q (w 0x16c41a584ad0076 0xba01dc041006e 0x3c42017c0370b62 0x16e5bc81d9016a) (w 0x1ee2df87cf13b2 0x10401b89a3005e 0x142d8834b0d1a 0x153463b402f814e)) (q (w 0x30ba050c0330606 0x11ac3a180cb0bf2 0x28c25484a70866 0x5dc02080a11252) (w 0xf42050c037031e 0xa6c10c40ad80e2 0x208c056824b0163 0x5dc0c780a101ee))) (q (q (w 0x16c41a5868d006e 0x10401b807b0143 0x32e2df87c3154a 0x90c1968e270e15) (w 0x55c4408e67015a 0x1a3403d817702fe 0x16c41a580370082 0x34846d7802481d7)) (q (w 0x110405a80ad00da 0x205c019808b1a2a 0x3ac07b881b09ea 0x276451b802f0196) (w 0xec2df87cf0f86 0x10401b85b10696 0xee3a18240805f 0x184430a829700d1)))) (q (q (q (w 0x9a4277861b004a 0x1d1421b844d0522 0x3e407287930fb2 0xec45789290386) (w 0x12a408e812108d6 0x1a3428981dd1a92 0x29c00285b10696 0x29843bf84b70c76)) (q (w 0x1f2456d87c3154a 0x372c3e789d9007e 0xdc0c781770082 0xc6408c80f28077) (w 0x2d4012825f05e2 0xdc03d803b013e 0x1a602084b70c76 0xee401280ad027d))) (q (q (w 0x63c01d8823016a 0x3941de80f702ee 0x16c41a5803700d2 0x1f3c3bf80a7000a) (w 0xdc02d80411b96 0x372c3e789d9096e 0x342017c02f0082 0x3c2a01dc4030292)) (q (w 0x57408e803b05fe 0x1f3c2b1877f0e0a 0x2a43e885bf19ee 0x10401b802f0972) (w 0x2f2017c0a7000a 0x97c17888a713c6 0xbd417f811d004a 0x144ec814b03d6))))) (q (q (q (q (w 0x10405480c5014e 0xc14043403b806e 0x11438080d1019a 0x1e045ec84370e52) (w 0x11bc07685630dfe 0x12a417e85bd02e6 0xe8c3d287cf09e6 0x12e401d84b90152)) (q (w 0x1402080370a26 0xbc2a38543014e 0x1dc411583d88077 0x161c2c2812d0062) (w 0x1e0407640458242 0x12a4253843708da 0x1142de87c3154a 0x53420183ff060e))) (q (q (w 0xfc4fa81dd0242 0x151c2a1877f13b2 0x2bfa022c4b70746 0xc3418385f30222) (w 0x190c15d806a80b7 0x1dd402d84010c8a 0x76c21b89b70006 0x161c2b187810faa)) (q (w 0xbf42de80ed01de 0x1f3c3f784a9094e 0x151c2a180450f4a 0x4443214003896e) (w 0x26fc1ec40458fde 0x10042018393029a 0x116022877f13b2 0x624322872303b1)))) (q (q (q (w 0x8b40e180c90be6 0x1dc43ea80450452 0x16242c2812d01de 0x12dc2a385430b0e) (w 0x11600180b3015e 0xe5c35a88d70e9d 0x2b6c20084030726 0x1f3c3e485e90efe)) (q (w 0x14c402285bd08d2 0xbc2022c4b70a8e 0x9402282f504be 0x1a34001809f016a) (w 0x37d419f80f48007 0xbc417a8403029e 0x1c9c4db877504be 0xc407881d909ba))) (q (q (w 0x27c05a80af004a 0x2ac42a3813d0b0a 0xc40c680428063 0x151c09e8781086e) (w 0x19ec19f865e8063 0x65c01283931bea 0x3364148404385c2 0x9417b82e319b6)) (q (w 0x87c02182f51d96 0x129c01585610ac6 0x1d343d087750952 0x1c9439489b70fe2) (w 0x4059812103ba 0x29c002868d0062 0x16c41a580370082 0x1cdc07185870a26)))))) (q (q (q (q (q (w 0x33c3f9813d0e82 0xbc2a185470b0a 0x1c4063824a8003 0x233c40d886311ae) (w 0x161c2c4800111b6 0xbc001803b0d1a 0xdc02080a7000a 0x628985b10696)) (q (w 0x2740508c771101 0x14c434680790116 0xbc001803b0a8e 0xdc02080a7000a) (w 0x276428985b10696 0x1f0c51b8aa50f9e 0x235a000c0010b7a 0x1a3400088cf18ee))) (q (q (w 0x1401780030a62 0xd2c01b8041014e 0x762000c5130b62 0x35a015c03f0386) (w 0x51c01988390516 0xc62d8834b0d1a 0xa2414d83ab1249 0x2ecc00b862d0c2a)) (q (w 0x4ac01889a3134a 0x15ac32c865d08d6 0x1d9c5558a6d0ad2 0x14c4346802b0e4a) (w 0x12bc09684ad0076 0x1400180010b6a 0x150c2a38513014e 0xd2c01b8041005e)))) (q (q (q (w 0xb8c18940178b62 0x8bc1c982910806 0xc9c41c402b8466 0x2af4765827d0bea) (w 0x8e415b8a1c8063 0x26dc3ba8cd3110e 0xfe0ee872514da 0xfc1cb804902a5)) (q (w 0x29b43868cd30226 0x1dd439387150e4a 0xaa01fc1dd136e 0xf641b38153003a) (w 0x7620183ff0566 0xae17a8cdb0131 0x93401884330059 0x100415682df004a))) (q (q (w 0xe5c0a882390056 0x1dd401f801d0726 0x1ca44db87150e9a 0x32405981dd0e4e) (w 0x6340c4817f0386 0x1a3434a8017031e 0x29c00280030076 0x144c2d8834b006e)) (q (w 0x151c2a180e30b6a 0x1dc43ab87470e7e 0x10400084af025a 0xcc46b4017805e) (w 0x42568017119e 0x29c002802f0006 0x1a3402080370a26 0x2432000c5b10696))))) (q (q (q (q (w 0x35b447d400398ee 0x100c17a8695190e 0x337200bc3ff077a 0xfe400b401d9906) (w 0x9400e89130d7e 0x133432284990602 0x19c42f485fd034e 0x29b435886b508be)) (q (w 0x1f243e2877f15b6 0xd41fe85bd0f9e 0x5e25b863b0d2a 0x21a46538bb30329) (w 0x16042c385891226 0xd40018041002e 0xd2c34a800107fa 0x11c47d40178b62))) (q (q (w 0xc0453680251902 0x16f423487c505ea 0xd41fe89130b0e 0x762f484b70d2a) (w 0xcf417a809701bd 0x16241d18469013e 0x6940c888690422 0x17f400e868319ba)) (q (w 0x1ac435a85e90bf6 0xfdc00184b7002e 0xff40a38041006e 0xd2c34a8001006a) (w 0x2d41d140038b62 0x1fac0c8802510d2 0x1ac43418cdd034a 0x101c1de86be802f)))) (q (q (q (w 0x11a43e282f514da 0x5c48985870b7a 0x19c42f485fb096e 0x31dc35886b5121a) (w 0x9200bc0351766 0x5c002402b86ee 0xdc00083fd0006 0x16c41a586950082)) (q (w 0x150c2a381108003 0x1fbc6e585bd1756 0x2d4180801f0f9e 0xb1c0864003896e) (w 0xa5c5238abf0c2a 0x1adc3168003004a 0x1dc46080370552 0xd2c34a8001120a))) (q (q (w 0x1c40e980410b62 0x44c08695120a 0xe2d8834b0d1a 0x18cc36881bf18ed) (w 0x25f401981d31e9a 0x1a344c080710006 0xd2c34a8001120a 0x10d44c040038b62)) (q (w 0x16c4001834b0d1a 0x1fbc32240038002 0x25f43658301003e 0x2d400185e90bea) (w 0x23040208037004a 0x241403b868d1302 0x16c41a586950002 0xc12f81328007))))))) (q (q (q (q (q (q (w 0x16c41a58695120a 0x9bc76640038002 0x162d8834b04be 0x260400180ad03a5) (w 0x1a3434a8001120a 0x1e3a000c5b10696 0x2b400a8013001e 0xcc25683a28007)) (q (w 0x30fc0c880c110f2 0x10401b85310372 0x8d420f85cb0b92 0x108420d82370462) (w 0x1a344cc800312f2 0xd2c00086951212 0x64443c40138b62 0x1a0c25b81a50746))) (q (q (w 0x1ad435889910bf6 0x9405a801318ee 0x25e40208037000a 0x242434689990006) (w 0x16c41a580010d2a 0x28a45cc80328007 0x1aec0eb880f0182 0x2664001899d0b0e)) (q (w 0x106c210890912f2 0x107c11a8231046e 0x42e685c90b96 0x16c41a586950d1a) (w 0x1400340018082 0x16c40bc834a8007 0x36dc00f87ce8027 0x161c00988590602)))) (q (q (q (w 0x16c442880770d6e 0x4001884110aa 0x1040028025016a 0x8144214013806e) (w 0x7c41e87cf0b7a 0x214425b83010746 0x442088550b62 0x7e01b8041016a)) (q (w 0xe0c1438f4d04a5 0x399c02f845f0c96 0x1c400f88590066 0x14012801310be) (w 0x4e000800300ee 0x4c1cc8281000d 0x4e00085b10696 0x337200fc695108d))) (q (q (w 0x16244898869194e 0x16f4016c5810b0e 0x2412017c9b70f86 0x1a5401a8bb3005a) (w 0xb62d8834b07fa 0xe8c04f83770679 0x63c04d88fa8063 0x329c031844100f2)) (q (w 0x1c66e803110d2 0x2ecc01789091156 0x1a541fe8905006a 0xb42de87c51556) (w 0xdc0208001003e 0xb600985b10696 0x5c78b801d11f9 0x241401a802d0d6a))))) (q (q (q (q (w 0x104009869507fa 0x5e2d8834b006e 0xc9c38d8b6b1219 0xd2c000801f000e) (w 0x12b425c88210b62 0x10400b84b7121a 0x16c41a586950026 0x1a34002898c8003)) (q (w 0xd2c34a8907000b 0x241a009c0010b62 0x1d3474c869501aa 0x4c01286cd0e52) (w 0x16c41a58041123e 0x17c4c440178002 0x263400b82f50602 0x24d400980250d1a))) (q (q (w 0xd2c34a8907014e 0x2622009c5b10002 0x3a0401283010052 0x24d400980ad0282) (w 0xd2c346898d014e 0x3a0200bc0010b62 0x1a344c680ad0162 0x401b8acd0696)) (q (w 0x7600981770b62 0x3b2c12382e10049 0x1d34346898d04de 0x5c00e81db0e52) (w 0x4c2d880370696 0x35c40b840178002 0x10401b8017016a 0x1a5448340178026)))) (q (q (q (w 0x16c41a58017003f 0x1d3404740178002 0x76c3468729131a 0x3a6434a8907003a) (w 0x401b834b004a 0x5c17a80130b62 0x16c4002834a8027 0x400f80010026)) (q (w 0xd72000c5b10696 0x1623280a70d2a 0x1a3448380031319 0xd2c00080050d2a) (w 0xc5c6a540038b62 0x25406e40058632 0x352c02981150916 0x2d7c204828d0d9e))) (q (q (w 0x1c00081e11a22 0x364028800e8027 0x1b3c6a5833701fe 0x102400bc00703c2) (w 0x4c001800103c2 0x1b3c00c81308027 0x7842d88013167e 0x7da009c0070002)) (q (w 0xc8c00284d7057a 0x160f085050816 0x1c00280ff1a95 0x37200cc0010006) (w 0x24c04a81fd00a6 0x646a586cf03c2 0xc0038005002e 0x4dc0b5401d8002)))))) (q (q (q (q (q (w 0x4c00e81a3022a 0x1b3c00b85b103c2 0x40018007000a 0xba434a80e0803f) (w 0x127c24c82d301be 0x4140298015003e 0x7431a81a301d2 0xd2c00b8137022a)) (q (w 0x352c36781e10b62 0x4c0018007000a 0x692009c0190002 0x17424c8055022e) (w 0x4a405c81d5038a 0x4c0088089016e 0x143678d4b0032 0x1c001800103c2))) (q (q (w 0x463468074800b 0x42009c5050309 0x14c14640118aaa 0x22405b81d505de) (w 0x2c4c07f86cf1a96 0xc0008d4b016e 0x4c200ac005000e 0x78400a8013017e)) (q (w 0x1600280070002 0x1c053869503d1 0x454008816e8027 0x140f08017026e) (w 0xd2c00180130d9e 0x1192002c0010b62 0x14001800100ae 0xe05981028003)))) (q (q (q (w 0xd5a002c0010b65 0x70442784eb0d26 0x14c435888530002 0x1fa008c00109d6) (w 0x1a4c427401380ae 0x4c42940158002 0xad43bf80e48027 0x13ac2de85b90f9e)) (q (w 0xc0ec4017878a 0x3943ba89b703ba 0x5c085852b056a 0x210442a85190272) (w 0x213442788530a6e 0x42758013107e 0x44053884b078a 0x44278deb1092))) (q (q (w 0x15f457283c68007 0x210a008c34f1af6 0x14298801100c2 0xc00a800109d6) (w 0xe000884f1bd6 0xa62008cf990901 0x2ac6284013833e 0x9d41a68013144a)) (q (w 0x1445f81c107c6 0x14ec032802300c2 0x14c400084eb0006 0x6740cf823c802f) (w 0x30c00cc0db1af6 0x1400b86b7003b 0x13ac2988061117e 0xc29d80650046))))) (q (q (q (q (w 0x46ff80178002 0x38a014c34b003f 0x8e42fd837d06f2 0xe5c1c986b50d62) (w 0x3ec04f802a805b 0x1dd44db81dd1eb2 0xb41ed801b190e 0x29c49a8e810552)) (q (w 0x231400f84eb0a62 0x256429a853d130a 0xc0148899024a 0x5c48f800112d2) (w 0xae0008d508007 0xac4838bb30005 0x400b84eb0a62 0x661d880188007))) (q (q (w 0x25a41ed8e81119a 0xa400f8003002e 0x2ecc298800109d6 0xe00084eb0a62) (w 0x51436280591d01 0x5c00181e108ca 0xe00084eb0a62 0x5e3e780670049)) (q (w 0x7e7ac80390049 0xd2c014c0010101 0x18b414e824e8057 0x4222809104a6) (w 0x894012400b8016 0xfcc4d187cd0402 0x258c12d800b0236 0x25cc45181251146)))) (q (q (q (w 0xa4001800b8002 0x1b84091402d8056 0xbec3ba87c319b2 0x3d6450e89b705ee) (w 0xbe1e28125016a 0x412d80bb06dd 0x6c017802504be 0xa40018929005a)) (q (w 0x29c49f88d71332 0x25cc01588a312c6 0x3d3c60e402d8002 0x941de80a3143a) (w 0x56c0cd82a1085e 0x12e41fd81091072 0x1f0c02785bb0966 0x266400f89b70eea))) (q (q (w 0x258c053893f11ae 0x44b988a3024a 0xc016800b0036 0x292005c02b0052) (w 0xd3c1b5825b04d6 0xac00080230886 0x2e005868f0052 0x1194005800114e9)) (q (w 0x924675400b814e 0x9200fc177004a 0x2c4ff40298402 0x1a3c42e400b8002) (w 0x2e0058001109e 0x22fa015c55f0009 0x19402580230022 0x7c40940118002)))))))) (q (q (q (q (q (w 0x444b784b70402 0x2c02580230006 0x44b4895500ca 0x4349802b12ce) (w 0x97c014896e8023 0x2c001826f02f2 0x4349802300ca 0x1a4c4aa89690022)) (q (w 0x90403240118002 0x9d40418538803f 0x1c41f180050026 0x47400f802300ca) (w 0x400586930022 0x4c00e80048027 0x8c008811d003e 0x2c000869300ca))) (q (q (w 0xfc410481428023 0xdb41f3837b1f12 0x8c1a7800b06ae 0x27ba009c00100ca) (w 0xa241508025016a 0xe0412381431c6a 0xd3c005820904de 0x44aa80650046)) (q (w 0x2c00280130032 0x4e00080650046 0x8c009811d07e1 0x4e008800100ca) (w 0x6600580010095 0x15e4106843f0711 0x96c037801d88ea 0x134c0df813a803f)))) (q (q (q (w 0x71c63b8021042a 0x2c00081550012 0x2464457812e8043 0x1c5c64381dd009a) (w 0x204c3e7877f13b2 0x8e2518125009e 0xa6008801f0015 0x62c1cb83930651)) (q (w 0x1f3c4098023007a 0xb0a011cdcb096e 0x6600280190052 0x64014c3e10015) (w 0xdc435a402b8022 0xb600585fd0002 0xf1401780231219 0x22ac00188fb0042))) (q (q (w 0xaa42af89071212 0xac00d802d19ba 0x2974092834b1202 0x4c34b80110002) (w 0x117c6e740218032 0x4004815518ee 0x39c0b840098016 0x27640bb829303ba)) (q (w 0x8043e78813004a 0x244868dcb096e 0x24040168cdd0042 0xc34b8019120e) (w 0x2600981250022 0x4600085fd0649 0x4412d801d020d 0x2400083ea8023))))) (q (q (q (w 0x4c0048b948027 0x40fc400988ca 0xa2009c009014e 0x354a00cc009014e) (w 0x9c4348e17002e 0x4032800b0006 0xe00480a71202 0x5e25c82570d45)) (q (w 0xb466e807d0005 0x1a5c48080171042 0x4093806514be 0x6400d8009014e) (w 0x19446680050026 0xe00480a70002 0x1cc02c80851d01 0xc0048057028a))) (q (q (w 0xd2c004c0150007 0x12c00f82c28027 0x4c004800b0002 0xc000884f1bd6) (w 0x412f81628007 0x40fc8003000e 0x2e19083388013 0x400782531af9)) (q (w 0xd4c08080d2801f 0x361c07e808d0442 0xdbc112857906ee 0x5a46d881750c46) (w 0x412d8107001e 0xc00680070012 0x13800a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,215),(1,152),(2,218),(3,1425561),(4,115),(5,16174669993),(6,986390583445758096),(7,15168012456),(8,16711901298),(9,136351925469340),(108,96218610016391),(131,15168258216),(179,124257364730029),(180,1017931175812260013),(186,1099002566376079474),(273,94018043199622),(275,124804368777350),(287,1080966727121363058),(301,1859698),(337,606662256222175263997708968090),(338,136900540416114),(344,986391134678147211),(360,1085487921283907698),(423,102816619585650),(439,9150666048729683189926),(447,1017928977057505394),(458,124257498947757),(504,102816619348082),(514,842273747041992818),(546,117658885341298),(837,138555110105300),(1595,16712081624),(1724,824256600088977543),(1731,139103388950701),(1801,15235121320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2081626 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x111200ace13001d 0x24000825501b2 0x340098003000e 0x2400880050006) (w 0xa8c345400d800a 0x361c309857d0ae2 0xa5c0b48175072a 0x24000825b020e)) (q (w 0x1400a8003000e 0x140048011001a 0x96c005836e801b 0x1c12a80090002) (w 0xa94006800b8006 0x1c004800d04aa 0x15ec202400d8006 0x24113822306fe))) (q (q (w 0x4409a83f08023 0x241a782b11af2 0x460028003000e 0x96c0058167001d) (w 0x3400180070012 0x8fc1688c768017 0xc00380090002 0x340058011000a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h90 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2081626 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,Z795,(R (R Z1630 u31 31) u64 64),Z2690⟩,⟨⟨(R u65 Z239 65),Z3959,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),(R u34 Z1906 34),Z2997⟩,⟨⟨(R u65 Z446 65),(R Z4038 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,(R u98 Z2148 98),Z3395⟩,⟨⟨Z624,Z4131,Z624,Z624⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2329,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3901,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1726 34),(R Z2776 u53 53)⟩,⟨⟨Z302,(R Z3978 u79 79),Z302,Z302⟩,(R u117 Z1064 117),(R u98 Z1950 98),(R u59 Z3079 59)⟩,⟨⟨Z517,Z4057,Z517,Z517⟩,Z1215,(R u111 Z2201 111),Z3458⟩,⟨⟨(R Z666 u79 79),Z4162,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1455,Z2365,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),Z1799,(R Z2882 u55 55)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3997,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u82 Z1107 82),Z2028,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1236,Z2235,Z3517⟩,⟨Z709,Z1502,(R (R Z2511 u51 51) u53 53),Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3940 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u115 Z962 115),(R u98 Z1837 98),Z2946⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),Z2093,Z3328⟩,⟨⟨Z596,(R Z4111 u103 103),Z596,Z596⟩,(R u18 Z1299 18),Z2281,Z3582⟩,⟨Z777,Z1534,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z815,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u117 Z2732 117)⟩,⟨⟨Z275,(R Z3963 u79 79),Z275,Z275⟩,Z1023,(R u34 Z1918 34),(R Z3016 u90 90)⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1198,(R u98 Z2157 98),Z3412⟩,⟨⟨Z631,(R Z4137 u112 112),Z631,Z631⟩,Z1397,Z2333,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3906 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z886 18),(R u98 Z1737 98),(R u117 Z2783 117)⟩,⟨⟨Z309,Z3982,Z309,Z309⟩,Z1076,(R (R Z1983 u47 47) u55 55),(R Z3097 u64 64)⟩,⟨⟨Z524,Z4063,Z524,Z524⟩,Z1222,(R u111 Z2209 111),Z3464⟩,⟨⟨Z679,Z4166,Z679,Z679⟩,(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3697⟩⟩,⟨⟨⟨Z149,Z3924,Z149,Z149⟩,Z922,(R u34 Z1803 34),Z2898⟩,⟨⟨Z369,Z4002,Z369,Z369⟩,(R u82 Z1114 82),Z2053,Z3223⟩,⟨⟨Z573,(R Z4085 u112 112),Z573,Z573⟩,Z1254,Z2242,Z3536⟩,⟨Z720,Z1507,(R u34 (R u18 Z2557 18) 34),Z3761⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4023,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1167,Z2109,Z3339⟩,⟨⟨Z609,(R Z4115 u112 112),Z609,Z609⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨Z781,Z1541,Z2647,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z282,(R Z3967 u79 79),Z282,Z282⟩,(R Z1048 u53 53),(R u98 Z1932 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z483 u2 2),Z4048,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1202,Z2166,Z3424⟩,⟨⟨Z643,Z4145,Z643,Z643⟩,Z1402,Z2343,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z893 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793⟩,⟨⟨Z317,Z3986,Z317,Z317⟩,(R u18 Z1083 18),Z2015,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,Z1226,Z2223,Z3489⟩,⟨Z692,Z1481,(R u127 (R u111 Z2420 111) 127),Z3729⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z948,(R u34 Z1814 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z378,Z4010,Z378,Z378⟩,(R u82 Z1121 82),(R (R Z2061 u103 103) u112 112),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z585,Z4099,Z585,Z585⟩,Z1277,Z2257,Z3543⟩,⟨Z726,Z1513,(R u98 (R u82 Z2583 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3949 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),(R Z1875 u53 53),Z2965⟩,⟨⟨(R u1 Z423 1),Z4027,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1180 u95 95) u119 119),Z2117,Z3352⟩,⟨⟨(R Z615 u92 92),Z4121,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u59 Z1350 59),(R u111 Z2304 111),Z3604⟩,⟨Z785,(R Z1548 u90 90),(R Z2670 u51 51),Z3835⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3897 u79 79),Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z293,(R (R Z3972 u79 79) u112 112),Z293,Z293⟩,Z1057,(R u98 Z1942 98),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4053 u103 103),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1211,(R u59 Z2180 59),Z3445⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,Z1412,Z2361,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),(R u115 Z1780 115),Z2805⟩,⟨⟨Z332,(R Z3993 u103 103),Z332,Z332⟩,(R u18 Z1093 18),Z2020,Z3197⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,Z1230,Z2229,Z3496⟩,⟨Z698,(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u115 Z952 115),(R u98 Z1827 98),(R u59 Z2915 59)⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,Z1141,Z2070,Z3321⟩,⟨⟨Z591,(R (R Z4105 u103 103) u112 112),Z591,Z591⟩,(R Z1286 u90 90),Z2269,Z3553⟩,⟨(R (R Z747 u31 31) u47 47),Z1525,(R u115 Z2624 115),Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3953,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z986 18),(R u117 Z1888 117),Z2989⟩,⟨⟨(R u65 Z437 65),Z4033,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1186,(R u34 Z2131 34),Z3373⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R u59 Z1361 59),(R u111 Z2313 111),Z3616⟩,⟨Z790,Z1617,(R u115 Z2680 115),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,Z796,(R (R Z1631 u31 31) u64 64),Z2691⟩,⟨⟨Z244,Z3960,Z244,Z244⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z3003⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,(R u98 Z2151 98),Z3397⟩,⟨⟨Z626,Z4132,Z626,Z626⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2330,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3902,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R Z2778 u53 53)⟩,⟨⟨Z304,(R Z3979 u79 79),Z304,Z304⟩,(R u117 Z1065 117),Z1955,(R u59 Z3080 59)⟩,⟨⟨Z518,Z4058,Z518,Z518⟩,Z1216,(R u111 Z2203 111),Z3460⟩,⟨⟨(R Z670 u79 79),Z4163,(R Z670 u79 79),(R Z670 u79 79)⟩,(R Z1468 u31 31),Z2374,Z3686⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R u82 Z912 82),(R u34 Z1800 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3998,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1108 82),Z2029,Z3220⟩,⟨⟨(R Z560 u79 79),(R Z4079 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1242,Z2236,Z3521⟩,⟨Z713,Z1503,(R u117 (R u115 Z2525 115) 117),Z3758⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u115 Z963 115),(R u98 Z1838 98),Z2947⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z3333⟩,⟨⟨Z598,(R Z4112 u103 103),Z598,Z598⟩,(R u18 Z1302 18),Z2285,Z3585⟩,⟨Z778,Z1535,(R (R u115 Z2643 115) u119 119),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,Z817,(R (R Z1656 u95 95) u128 128),(R u117 Z2733 117)⟩,⟨⟨Z276,(R Z3964 u79 79),Z276,Z276⟩,Z1025,(R u34 Z1922 34),(R Z3017 u90 90)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1199,(R u98 Z2158 98),Z3417⟩,⟨⟨Z632,(R Z4138 u112 112),Z632,Z632⟩,Z1399,Z2339,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3907,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z887 18),(R u98 Z1739 98),(R u117 Z2787 117)⟩,⟨⟨Z310,Z3983,Z310,Z310⟩,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),Z3111⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,Z1223,Z2211,Z3465⟩,⟨⟨Z680,Z4167,Z680,Z680⟩,(R (R Z1473 u31 31) u61 61),(R Z2378 u112 112),Z3703⟩⟩,⟨⟨⟨Z150,Z3925,Z150,Z150⟩,Z934,(R u34 Z1810 34),Z2901⟩,⟨⟨Z374,Z4003,Z374,Z374⟩,(R u82 Z1115 82),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,Z1259,Z2247,Z3538⟩,⟨Z721,Z1508,(R u34 (R u18 Z2560 18) 34),Z3762⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z972 18),Z1852,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z415 1),Z4024,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),Z3341⟩,⟨⟨(R Z612 u92 92),Z4116,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1341,(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z782,Z1542,Z2664,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z287,(R (R Z3969 u79 79) u103 103),Z287,Z287⟩,Z1051,(R u98 Z1936 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z484 u2 2),Z4049,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1205,Z2170,Z3427⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,Z1406,Z2344,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z894 18),Z1746,Z2794⟩,⟨⟨Z318,Z3987,Z318,Z318⟩,(R u18 Z1087 18),Z2016,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z536,Z4069,Z536,Z536⟩,Z1227,Z2224,Z3491⟩,⟨Z693,(R Z1494 u95 95),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3730⟩⟩,⟨⟨⟨Z184,(R Z3931 u112 112),Z184,Z184⟩,Z949,(R u34 Z1815 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z384,Z4011,Z384,Z384⟩,Z1126,(R (R Z2062 u103 103) u112 112),Z3317⟩,⟨⟨Z586,Z4101,Z586,Z586⟩,Z1280,Z2258,Z3545⟩,⟨Z735,Z1514,(R u98 (R u82 Z2586 82) 98),Z3793⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z982 18),(R Z1877 u53 53),Z2966⟩,⟨⟨(R u1 Z426 1),Z4030,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3353⟩,⟨⟨(R Z616 u92 92),Z4122,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u59 Z1351 59),(R u111 Z2306 111),Z3613⟩,⟨Z786,(R Z1551 u90 90),(R Z2671 u51 51),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3898,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1721 34),Z2753⟩,⟨⟨(R Z296 u66 66),(R Z3973 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 Z1058 117),(R u98 Z1943 98),Z3071⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4054,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1212,(R u59 Z2190 59),Z3451⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,Z1413,Z2362,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z901 82),(R u115 Z1782 115),Z2859⟩,⟨⟨(R Z347 u79 79),(R Z3994 u103 103),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1094 18),Z2021,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z547,Z4075,Z547,Z547⟩,Z1231,Z2230,Z3498⟩,⟨Z700,(R (R Z1499 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,(R u115 Z953 115),(R u98 Z1828 98),(R u59 Z2916 59)⟩,⟨⟨Z401,Z4015,Z401,Z401⟩,(R Z1150 u31 31),Z2076,Z3323⟩,⟨⟨Z592,(R Z4106 u103 103),Z592,Z592⟩,(R u18 Z1290 18),(R Z2271 u112 112),Z3572⟩,⟨(R (R Z748 u31 31) u47 47),Z1528,(R u115 Z2630 115),Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3954,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R u117 Z1898 117),Z2991⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,(R u34 Z2132 34),Z3375⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,(R Z1362 u31 31),(R u111 Z2315 111),Z3617⟩,⟨Z791,(R Z1627 u31 31),(R u115 Z2681 115),Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,Z797,Z1646,Z2693⟩,⟨⟨(R Z270 u2 2),(R Z3961 u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1012 82),(R u34 Z1911 34),(R Z3013 u90 90)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1196,(R u98 Z2152 98),Z3399⟩,⟨⟨Z628,(R Z4133 u112 112),Z628,Z628⟩,(R (R Z1393 u95 95) u123 123),Z2331,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3903,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R u117 Z2781 117)⟩,⟨⟨Z307,(R Z3980 u79 79),Z307,Z307⟩,(R u117 Z1069 117),(R (R Z1979 u47 47) u55 55),(R u59 Z3081 59)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1217,Z2205,Z3462⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3688⟩⟩,⟨⟨⟨Z146,Z3922,Z146,Z146⟩,(R (R u82 (R Z916 u66 66) 82) u90 90),(R u34 Z1801 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z353,(R Z3999 u112 112),Z353,Z353⟩,(R u82 Z1109 82),Z2031,Z3221⟩,⟨⟨(R Z564 u79 79),Z4081,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1247,Z2240,Z3524⟩,⟨Z718,Z1504,Z2541,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,Z964,(R u98 Z1839 98),Z2948⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1156,Z2102,Z3335⟩,⟨⟨Z604,(R Z4113 u103 103),Z604,Z604⟩,(R u18 Z1303 18),Z2294,Z3589⟩,⟨Z779,Z1536,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u117 Z2736 117)⟩,⟨⟨Z277,(R Z3965 u79 79),Z277,Z277⟩,Z1037,(R u34 Z1923 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z462,Z4046,Z462,Z462⟩,Z1200,(R u98 Z2160 98),Z3420⟩,⟨⟨Z633,(R Z4139 u112 112),Z633,Z633⟩,Z1400,Z2341,Z3641⟩⟩,⟨⟨⟨Z113,Z3908,Z113,Z113⟩,(R u18 Z890 18),(R u98 Z1740 98),(R u117 Z2788 117)⟩,⟨⟨Z314,Z3984,Z314,Z314⟩,(R u18 Z1081 18),Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,Z1224,(R u111 Z2214 111),Z3467⟩,⟨Z681,Z1478,(R Z2379 u112 112),Z3725⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3928 u103 103),(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z939 u51 51),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z375,Z4004,Z375,Z375⟩,(R u82 Z1119 82),(R (R Z2058 u103 103) u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z575,Z4095,Z575,Z575⟩,Z1273,Z2252,Z3540⟩,⟨Z722,Z1510,(R u34 (R u18 Z2561 18) 34),Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3946,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z973 18),Z1854,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),(R Z4025 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1178 u119 119),(R Z2114 u97 97),Z3345⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,(R u59 Z1345 59),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z783,Z1546,Z2665,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z288,(R Z3970 u79 79),Z288,Z288⟩,Z1052,(R u98 Z1937 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,Z1208,(R u59 Z2178 59),Z3434⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,Z1407,Z2345,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z896 18),Z1753,Z2795⟩,⟨⟨Z320,Z3988,Z320,Z320⟩,(R u18 Z1088 18),Z2018,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z541,(R Z4070 u112 112),Z541,Z541⟩,Z1228,Z2227,Z3493⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),Z2446,Z3733⟩⟩,⟨⟨⟨Z185,Z3932,Z185,Z185⟩,(R u115 Z950 115),Z1824,(R Z2911 u128 128)⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,Z1129,Z2064,Z3318⟩,⟨⟨Z588,(R Z4103 u103 103),Z588,Z588⟩,(R Z1282 u90 90),Z2259,Z3547⟩,⟨(R Z745 u31 31),Z1515,(R u98 (R u82 Z2587 82) 98),Z3794⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3951,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z984 18),(R u117 Z1886 117),Z2977⟩,⟨⟨Z429,Z4031,Z429,Z429⟩,Z1182,(R u34 Z2126 34),Z3355⟩,⟨⟨(R Z617 u92 92),Z4123,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u59 Z1356 59),Z2307,Z3614⟩,⟨Z787,(R Z1552 u90 90),(R u115 Z2678 115),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1723 34),Z2767⟩,⟨⟨(R Z298 u66 66),(R Z3974 u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1059 117),(R u98 Z1944 98),(R u59 Z3074 59)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1213,(R u111 Z2197 111),Z3452⟩,⟨⟨Z663,Z4151,Z663,Z663⟩,Z1418,Z2363,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z902 82),(R u115 Z1792 115),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3995,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1095 18),Z2025,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z548,Z4076,Z548,Z548⟩,Z1234,Z2232,Z3500⟩,⟨Z701,Z1500,(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3938,(R u1 Z195 1),(R u1 Z195 1)⟩,Z960,(R u98 Z1829 98),(R u59 Z2928 59)⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),Z2083,Z3325⟩,⟨⟨Z593,(R Z4107 u103 103),Z593,Z593⟩,(R u18 Z1296 18),(R Z2275 u112 112),Z3575⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,(R u115 Z2636 115),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3957,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R (R Z1900 u97 97) u103 103),Z2992⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1189,(R u34 Z2137 34),Z3378⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,Z1381,(R u111 Z2317 111),Z3618⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),(R u115 Z2682 115),Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,Z814,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2699⟩,⟨⟨(R Z272 u2 2),(R Z3962 u79 79),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1021 u92 92),(R u34 Z1917 34),(R Z3015 u90 90)⟩,⟨⟨(R u65 Z450 65),(R Z4041 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,(R u98 Z2154 98),Z3405⟩,⟨⟨Z630,(R Z4134 u112 112),Z630,Z630⟩,Z1395,Z2332,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3904,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R u117 Z2782 117)⟩,⟨⟨Z308,Z3981,Z308,Z308⟩,Z1070,(R (R Z1982 u47 47) u55 55),Z3091⟩,⟨⟨Z522,Z4062,Z522,Z522⟩,Z1218,(R u111 Z2207 111),Z3463⟩,⟨⟨Z677,Z4165,Z677,Z677⟩,(R (R Z1470 u31 31) u61 61),(R Z2376 u112 112),Z3690⟩⟩,⟨⟨⟨Z147,Z3923,Z147,Z147⟩,Z917,(R u34 Z1802 34),Z2897⟩,⟨⟨Z361,(R Z4000 u112 112),Z361,Z361⟩,(R u82 Z1113 82),Z2034,Z3222⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1248,Z2241,Z3525⟩,⟨Z719,Z1506,(R u34 (R u18 Z2551 18) 34),Z3760⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,Z970,(R u98 Z1840 98),Z2958⟩,⟨⟨(R u1 Z408 1),(R Z4022 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1161,Z2106,Z3337⟩,⟨⟨Z606,Z4114,Z606,Z606⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z780,Z1540,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z825 u79 79) u112 112),(R (R Z1658 u92 92) u128 128),(R u117 Z2745 117)⟩,⟨⟨Z281,(R Z3966 u79 79),Z281,Z281⟩,(R Z1046 u53 53),(R u34 Z1924 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,Z1201,(R u98 Z2163 98),Z3422⟩,⟨⟨Z634,(R Z4140 u112 112),Z634,Z634⟩,Z1401,Z2342,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3909 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z891 18),(R u98 Z1742 98),(R u117 Z2789 117)⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,(R u18 Z1082 18),Z2013,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z530,(R Z4067 u103 103),Z530,Z530⟩,Z1225,(R Z2220 u123 123),Z3488⟩,⟨Z691,Z1479,(R Z2381 u112 112),Z3726⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3929,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z941 u51 51),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z377,Z4009,Z377,Z377⟩,(R u82 Z1120 82),(R (R Z2059 u103 103) u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z581,Z4097,Z581,Z581⟩,Z1274,Z2253,Z3542⟩,⟨Z723,Z1512,(R u98 (R u82 Z2577 82) 98),Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3947,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z974 18),Z1867,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),Z3351⟩,⟨⟨(R Z614 u92 92),Z4120,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1349,(R u111 Z2303 111),Z3602⟩,⟨Z784,(R Z1547 u90 90),Z2666,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3896,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z830,(R u34 (R u1 Z1669 1) 34),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z289,(R Z3971 u79 79),Z289,Z289⟩,(R u117 Z1053 117),(R u98 Z1938 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1210,Z2179,Z3439⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1411,Z2354,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z898 18),(R Z1770 u51 51),Z2799⟩,⟨⟨Z329,Z3991,Z329,Z329⟩,(R u18 Z1089 18),Z2019,Z3177⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,Z1229,Z2228,Z3495⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),Z2450,Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3933,(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,(R u98 Z1826 98),Z2912⟩,⟨⟨Z397,Z4013,Z397,Z397⟩,Z1132,Z2065,Z3319⟩,⟨⟨Z590,(R Z4104 u103 103),Z590,Z590⟩,(R Z1285 u90 90),Z2265,Z3551⟩,⟨(R Z746 u47 47),Z1516,(R u115 Z2623 115),Z3799⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3952 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),Z1887,Z2978⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1184,(R u34 Z2128 34),Z3359⟩,⟨⟨Z618,(R Z4124 u112 112),Z618,Z618⟩,(R u59 Z1357 59),Z2311,Z3615⟩,⟨Z789,Z1606,(R u115 Z2679 115),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3900,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1724 34),Z2768⟩,⟨⟨Z300,(R Z3977 u79 79),Z300,Z300⟩,Z1063,(R u98 Z1948 98),(R u59 Z3075 59)⟩,⟨⟨Z513,(R Z4056 u112 112),Z513,Z513⟩,Z1214,Z2198,Z3456⟩,⟨⟨Z664,Z4152,Z664,Z664⟩,Z1447,Z2364,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3919 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3996,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u82 Z1103 82),Z2026,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z554,Z4077,Z554,Z554⟩,Z1235,Z2233,Z3506⟩,⟨Z702,Z1501,(R (R Z2460 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3939,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u115 Z961 115),(R u98 Z1836 98),(R Z2937 u61 61)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),Z2088,Z3327⟩,⟨⟨Z595,(R Z4110 u103 103),Z595,Z595⟩,(R u18 Z1297 18),Z2276,Z3581⟩,⟨(R (R Z750 u31 31) u47 47),Z1530,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3958,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),Z1905,Z2994⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u98 Z2145 98),Z3380⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3619⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R u115 Z2683 115),Z3857⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
