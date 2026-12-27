import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (lf 123708011454609) (lf 15638012103) (lf 132507057873069)) (node (node (lf 43431850270727) (lf 16912769148) (lf 43431850270727) (lf 43431850270727)) (lf 11879686315) (lf 62128917192721) (lf 13798705061769037660214)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 14430027926) (lf 3195173)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 1585320401054597152) (lf 3162467))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 129207314800843) (lf 1657386792259289136)) (node (node (lf 113810124955783) (lf 12482723894) (lf 113810124955783) (lf 113810124955783)) (lf 11745452199) (lf 132505178546321) (lf 1711436585663037532)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 1558296054712647706) (lf 3391803)) (node (lf 8117414155484147122316) (lf 1433759) (lf 893029) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 117658348077086) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 14027432139) (lf 134706483716307)) (node (node (lf 6493974569610265067656) (lf 113262180548666) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 133605361377491) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 133055940280416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 53332555816989) (lf 3260741)) (node (lf 53328528793629) (lf 680003) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 1504245711217672206) (lf 139104664576181)) (node (node (lf 10403094675) (lf 12885729344) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 16443416787) (lf 3424531)) (node (node (lf 85231410240267290920763402) (lf 136355548954736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738222026805) (lf 139103322218701) (lf 3342675)) (node (lf 53330676293649) (lf 127007083520135) (lf 129207851638955) (lf 119856431841296)))) (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 352291) (lf 15638012041) (lf 139104396091597)) (node (node (lf 9961593089371192508422) (lf 1425475) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879686285) (lf 114912858316945) (lf 8121131065)) (node (node (lf 47830836387863) (lf 13825253454) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 66526963769431) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 123709823778976) (lf 3211625))) (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 1053962173398221003) (lf 132506789224625)) (node (node (lf 1187857) (lf 14362001462) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 8855378520966094717072) (lf 139104664527069)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 121510733439131) (lf 3326269)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 14832771277) (lf 134156727894194)) (node (node (lf 7674638256168252850312) (lf 12483076154) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 981902380739747986) (lf 3350935)) (node (node (lf 828750302635262088) (lf 16107044965) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 68725987057693) (lf 3211591)) (node (lf 35736342749201) (lf 1679561) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 14630469667) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 936862535504150670) (lf 1135041812513849524)) (node (node (lf 12013723795) (lf 133053792796736) (lf 12013723795) (lf 12013723795)) (lf 133602810945683) (lf 1098999269653364884) (lf 3244315)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 139103053652125) (lf 3359067)) (node (lf 123705863954585) (lf 127008023044231) (lf 129758144315562) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 1400995) (lf 58829979639883) (lf 1135039063399416012)) (node (node (lf 87420906365063) (lf 15033811040) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 132506252353743) (lf 66527500640313)) (node (node (lf 30238650327047) (lf 133054732320846) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 66526963769417) (lf 3162419)) (node (lf 121508719763613) (lf 139100905906333) (lf 1859683) (lf 3391851))) (node (node (node (lf 9740205152083120300038) (lf 138548935098396) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127004935774343) (lf 1679437) (lf 132506722107568)) (node (node (lf 82209907429036952849072136) (lf 15435874358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416572945) (lf 63228026216531) (lf 139104597410012)) (node (node (lf 88520954929301) (lf 131956025983066) (lf 88520954929301) (lf 88520954929301)) (lf 35737953443865) (lf 990912328639266970) (lf 3440961)) (node (lf 10805829783) (lf 12953559225) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 14832738445) (lf 2007157)) (node (node (lf 1812111379) (lf 133053390143546) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 5973385299) (lf 3547567)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 123709890977949) (lf 3359055)) (node (lf 35736342732825) (lf 1630279) (lf 1925227) (lf 10939924496))) (node (node (node (lf 112711552868493) (lf 15435874339) (lf 112711552868493) (lf 112711552868493)) (lf 3288703019) (lf 1712209) (lf 991319)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 5973401623) (lf 3522845)) (node (lf 120409073885339) (lf 68723839311925) (lf 9298167940976811278492) (lf 3539291)) (node (lf 106113677893785) (lf 1646665) (lf 68726792478797) (lf 85772107743256)))) (node (node (node (node (lf 4764852231) (lf 102265050841116) (lf 4764852231) (lf 4764852231)) (lf 434211) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 113810124972175) (lf 16107552880) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510351) (lf 123709085556881) (lf 16712106168)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 3825655847) (lf 1794139) (lf 3359031)) (node (lf 6936696433977169445004) (lf 1581231) (lf 133056343859362) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583015338118) (lf 7315529805) (lf 7852679251)) (node (node (lf 114909770817679) (lf 16643981366) (lf 114909770817679) (lf 114909770817679)) (lf 97318524526737) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 101715094462601) (lf 15033213024) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184565) (lf 1810525) (lf 3547567)) (node (lf 1318945) (lf 106115557171361) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 10403045515) (lf 1335350) (lf 10403045515) (lf 10403045515)) (lf 10994520700901422022666) (lf 44535523139599) (lf 139104933028083)) (node (node (lf 5570256915) (lf 113262583201856) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 5973385237) (lf 3326217)) (node (node (lf 50029859659795) (lf 131957099724906) (lf 50029859659795) (lf 50029859659795)) (lf 12550824107) (lf 121510733389981) (lf 3211601)) (node (lf 53330676293661) (lf 118211393167559) (lf 1630362445917274154) (lf 105562780467216))) (node (node (node (lf 918828892453732493) (lf 16241279011) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288702989) (lf 53331750412305) (lf 942135)) (node (node (lf 99516339658901) (lf 15704342595) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 118211661586583) (lf 3473695)) (node (lf 120409073868939) (lf 106115557187741) (lf 53332287299617) (lf 3473761)) (node (lf 123708011454621) (lf 7047094345) (lf 110016382146554406048989228) (lf 10200989720))))) (node (node (node (node (node (lf 155659) (lf 119856968712216) (lf 155659) (lf 155659)) (lf 7084274890716363292816) (lf 13490512009) (lf 139104127639757)) (node (node (lf 43432789811215) (lf 1425462) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 17044108140563) (lf 117661569302606) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3227941)) (node (lf 1286173) (lf 139100906021021) (lf 12986944727638820388896) (lf 3195235))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 120410416439435) (lf 132507057856721)) (node (node (lf 113811198697607) (lf 12885426230) (lf 113811198697607) (lf 113811198697607)) (lf 11745452175) (lf 132506252353681) (lf 1711436585663037500)) (node (node (lf 118208171532423) (lf 133055269191766) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 1558296054712582170) (lf 3473723)) (node (lf 8117414157133615890572) (lf 105565599940766) (lf 958565) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 119857371365406) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 14832738507) (lf 134706483585203)) (node (node (lf 7674566190327676371080) (lf 117660227125306) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 120410953375891) (lf 3260675)) (node (node (lf 720660063086346376) (lf 136354475212896) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614182553) (lf 68725718605853) (lf 3293509)) (node (lf 18144022437905) (lf 811075) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 114912858300615) (lf 139104933028053)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 14295916693) (lf 3211543)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026797) (lf 123709890863261) (lf 3359063)) (node (lf 88521357631641) (lf 127008023109831) (lf 129758144512202) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1044949476249747592) (lf 139104396091565)) (node (node (lf 87420906365067) (lf 13825851470) (lf 87420906365067) (lf 87420906365067)) (lf 15906250925) (lf 123709085573321) (lf 8121032793)) (node (node (lf 47832447000599) (lf 126457662455886) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 53332287348761) (lf 3244331)) (node (lf 121506840682651) (lf 139101174472877) (lf 15101296800) (lf 3309929))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 98967590600866) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 26939175854093) (lf 14630469686) (lf 26939175854093) (lf 26939175854093)) (lf 35737416605713) (lf 8855446076609772716176) (lf 139104664527037)) (node (node (lf 48932092846103) (lf 14630559834) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 121510733373595) (lf 3350935)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 128108608643239) (lf 3539313))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 15906513101) (lf 134156727763122)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 1089988771796639890) (lf 3449251)) (node (node (lf 1269787) (lf 16241279077) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 123709890978005) (lf 3342663)) (node (lf 53328528793617) (lf 1745097) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (lf 6862972516324592599178) (lf 114363102478478) (lf 1135043461982617780)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 1761367) (lf 3375389)) (node (lf 120407060603027) (lf 68723570860085) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123705863954577) (lf 963883583378350214) (lf 129207784521898) (lf 133050571571216)))) (node (node (node (node (lf 89070240874630) (lf 86871887822876) (lf 89070240874630) (lf 89070240874630)) (lf 1466531) (lf 50033081278475) (lf 1135039063399415980)) (node (node (lf 96216999387271) (lf 1425509) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488486540) (lf 123709085573265) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 136353267253326) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 53332287234073) (lf 3309875)) (node (lf 103914386137229) (lf 7084401006900703232156) (lf 106994141352965631956762658) (lf 3457387))) (node (node (node (lf 9740205152083657170950) (lf 10940039198) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005338427527) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 114908697059469) (lf 15704342582) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446953) (lf 63228026183699) (lf 139104597409980)) (node (node (lf 84122774184073) (lf 133055537627226) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 120960977617050) (lf 3473729)) (node (lf 10671579287) (lf 12953559201) (lf 127558852591782) (lf 3211639))) (node (node (node (lf 9597722763) (lf 1425443) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 15906480269) (lf 68727597867123)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 7852433491) (lf 3383707)) (node (node (lf 50029859676187) (lf 133056342933606) (lf 50029859676187) (lf 50029859676187)) (lf 1414162721943142426) (lf 139103053766869) (lf 3408207)) (node (lf 53328528777241) (lf 47834058006599) (lf 59930564976683) (lf 11678122000))) (node (node (node (lf 112711552966797) (lf 15436374118) (lf 112711552966797) (lf 112711552966797)) (lf 3020251149) (lf 53331750412365) (lf 991287)) (node (node (lf 7748434236364146507923) (lf 14630469699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 5839151127) (lf 3359007)) (node (lf 120407194820755) (lf 68723839311917) (lf 9298154428528259072156) (lf 3318163)) (node (lf 123705863938201) (lf 5973286983) (lf 68726792478765) (lf 86871619387416)))) (node (node (node (node (lf 79187223900077411688054791) (lf 105563585773596) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 368681) (lf 113813212455051) (lf 1657386792527921232)) (node (node (lf 113811198713999) (lf 16241770610) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 87421443301511) (lf 14362124374) (lf 87421443301511) (lf 87421443301511)) (lf 3825655831) (lf 51133398278171) (lf 3424567)) (node (lf 8117288054694580748428) (lf 1581215) (lf 133056612294818) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 5436448781) (lf 7852679219)) (node (node (lf 114908697043081) (lf 16912449590) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 118211795902611) (lf 3162371)) (node (node (lf 101715631349909) (lf 126458870415456) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 53332555817045) (lf 3178821)) (node (lf 18144022470681) (lf 869298094524989600) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (lf 10994736873683535806474) (lf 1504246261309063238) (lf 136905641320661)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 7852499029) (lf 3293453)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 12550824091) (lf 139103053766813) (lf 3162451)) (node (lf 35736342700049) (lf 127007486189767) (lf 130307900334283) (lf 9664225296))) (node (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 62127843434513) (lf 843863)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 14430126278) (lf 3490079)) (node (lf 6862900449933387776138) (lf 103916399665309) (lf 1585320401323098192) (lf 3490145)) (node (lf 106113677861009) (lf 7047159881) (lf 110016824868412175078228012) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671624773784) (lf 15638077641) (lf 139104127639725)) (node (node (lf 43432789794827) (lf 12483674170) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 123709085573325) (lf 8121131113)) (node (node (lf 17044108140551) (lf 119860592590926) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 53332287348821) (lf 3260709)) (node (lf 85835946946058649289785356) (lf 106115557138589) (lf 123709890896033) (lf 3309923))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 129206509461643) (lf 132507057856689)) (node (node (lf 113811198828687) (lf 548918) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 8855446076609906966728) (lf 1711436585662906428)) (node (node (lf 711652314142883974) (lf 136353804124246) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953558569) (lf 1558295504352788506) (lf 3506491)) (node (lf 1302559) (lf 1581121) (lf 1892455) (lf 3457393))) (node (node (node (lf 1138699) (lf 123155906297886) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 15906480331) (lf 133605898215603)) (node (node (lf 7674638247921714299016) (lf 119859250413626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 133605092909203) (lf 3293443)) (node (node (lf 828750302635278484) (lf 138553498501216) (lf 828750302635278484) (lf 828750302635278484)) (lf 864792845361676440) (lf 68725987057749) (lf 3342661)) (node (lf 35736342749209) (lf 696393) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 7453250302387237781643) (lf 14362001443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 114912858300559) (lf 139104933028021)) (node (node (lf 14161191059) (lf 128655746220096) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3424537)) (node (node (lf 87421711769739) (lf 136355683172466) (lf 87421711769739) (lf 87421711769739)) (lf 35738222026781) (lf 139103322218653) (lf 3211609)) (node (lf 88521357631633) (lf 118211393151111) (lf 129758144512170) (lf 126453501706256)))) (node (node (node (node (lf 1204363) (lf 133051108442136) (lf 1204363) (lf 1204363)) (lf 811043) (lf 1663051) (lf 132507057627309)) (node (node (lf 96216999387275) (lf 14362722390) (lf 96216999387275) (lf 96216999387275)) (lf 12684992653) (lf 132505178595529) (lf 8120901689)) (node (node (lf 30238650327059) (lf 128656685744206) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 66526426882073) (lf 3309867)) (node (lf 86322065875085) (lf 139101174472861) (lf 15101198496) (lf 3342697))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1053955576194228362) (lf 132506990739632)) (node (node (lf 26940249612303) (lf 15033172022) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446957) (lf 1728595) (lf 139104664395965)) (node (node (lf 84626873552489231146975240) (lf 126458467762266) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953542169) (lf 120410684874907) (lf 3375425)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 14027432077) (lf 1099011914909499570)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 1089990970819895442) (lf 3482023)) (node (node (lf 17044376608787) (lf 16643981413) (lf 17044376608787) (lf 17044376608787)) (lf 1414163272303001642) (lf 123709890977997) (lf 3162443)) (node (lf 53330676293663) (lf 1745101) (lf 1080992019110232232) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 8633913990596238000266) (lf 114363102445710) (lf 991347)) (node (node (lf 12013756563) (lf 138551351017536) (lf 12013756563) (lf 12013756563)) (lf 837768498751226002) (lf 5973401683) (lf 3391773)) (node (lf 102814874558603) (lf 68723570860077) (lf 8265136760400524181660) (lf 3473755)) (node (lf 123708011454623) (lf 1035941177416278150) (lf 1941613) (lf 136349106503696)))) (node (node (node (node (lf 4764803079) (lf 11678220316) (lf 4764803079) (lf 4764803079)) (lf 1859747) (lf 99739700883462732043010058) (lf 1080994218401956012)) (node (node (lf 113809185431687) (lf 15436464230) (lf 113809185431687) (lf 113809185431687)) (lf 97318524510375) (lf 132505178595473) (lf 16712106216)) (node (node (lf 84023517546404981246148614) (lf 138552290541646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154581) (lf 66526963769369) (lf 3326259)) (node (lf 121506572181645) (lf 9298023808194401697964) (lf 133606435250403) (lf 3506539))) (node (node (node (lf 84122371432583) (lf 11678236702) (lf 84122371432583) (lf 84122371432583)) (lf 783718705347707014) (lf 6241755211) (lf 1990771)) (node (node (lf 88520417992841) (lf 16107044918) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 101715094462613) (lf 136354072559706) (lf 101715094462613) (lf 101715094462613)) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3506497)) (node (lf 10671546511) (lf 12953526433) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 10403029131) (lf 1425571) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 6241853525) (lf 3424519)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 12685107379) (lf 121510733455517) (lf 3457359)) (node (lf 35736342732817) (lf 47834057990151) (lf 1630362445917470794) (lf 9664118800))) (node (node (node (lf 918828891648401546) (lf 15704342563) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 53331750412361) (lf 942183)) (node (node (lf 29138736029715) (lf 15033172035) (lf 29138736029715) (lf 29138736029715)) (lf 3557187605) (lf 5839052823) (lf 3408159)) (node (lf 120407194820747) (lf 68723839311901) (lf 9298167940976408625308) (lf 3375457)) (node (lf 106113677893777) (lf 7047028807) (lf 68727060930637) (lf 10939990040)))) (node (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 129207314784459) (lf 1657386792527921200)) (node (node (lf 113810124955787) (lf 16644423800) (lf 113810124955787) (lf 113810124955787)) (lf 97318524477583) (lf 132506252353737) (lf 16712007864)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 3691405335) (lf 51133398212635) (lf 3211577)) (node (lf 8117414157133615939732) (lf 1532079) (lf 827491) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 10603749406) (lf 110512261243017) (lf 110512261243017)) (lf 3288670247) (lf 7315628109) (lf 64329148424243)) (node (node (lf 114910844559501) (lf 105565599039546) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 133605361361107) (lf 3187075)) (node (node (lf 101715094446217) (lf 128657893703776) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 53332555817037) (lf 3195205)) (node (lf 18144022470673) (lf 581699) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 1504246261309063182) (lf 136905641320629)) (node (node (lf 82814444134824463330082835) (lf 119859653066816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878454323) (lf 7852433429) (lf 3244303)) (node (node (lf 50029859659787) (lf 138554169589866) (lf 50029859659787) (lf 50029859659787)) (lf 102816351084699) (lf 139103322218709) (lf 3277139)) (node (lf 53328528744465) (lf 127008023060679) (lf 130307900334251) (lf 113259361976336))) (node (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 62128917192781) (lf 843831)) (node (node (lf 954862087250813074) (lf 16241279043) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852204085) (lf 118211594469526) (lf 3522847)) (node (lf 8043618172539944263826) (lf 139100906021045) (lf 1585320401323098144) (lf 3514795)) (node (lf 123705863905425) (lf 5973286921) (lf 139104396091627) (lf 105563317338136))))) (node (node (node (node (node (lf 1138823) (lf 126454038577176) (lf 1138823) (lf 1138823)) (lf 8265006124671624741008) (lf 14027399305) (lf 130307900154029)) (node (node (lf 43432789794823) (lf 12886327360) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 132505178595533) (lf 8121131097)) (node (node (lf 30238650343447) (lf 123159127523406) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 53332287348809) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 15101296848) (lf 3342691))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 129207314768011) (lf 132507057660081)) (node (node (lf 6420178585566483398790) (lf 13825065014) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 963857191810515078) (lf 138552827412566) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737953558553) (lf 121510733439179) (lf 3522875)) (node (lf 17044242358287) (lf 35738221944865) (lf 7047274567) (lf 3482023))) (node (node (node (lf 1006739467) (lf 126454441230366) (lf 1006739467) (lf 1006739467)) (lf 12416524455) (lf 13758980237) (lf 134156727894226)) (node (node (lf 7674638256168252850316) (lf 123157785346106) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 133605361344659) (lf 3326211)) (node (node (lf 828750302635278472) (lf 15435874405) (lf 828750302635278472) (lf 828750302635278472)) (lf 1116998273120764072) (lf 68725987057741) (lf 3162439)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 9887797121270329483274) (lf 14362632278) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361715851) (lf 114363102478534) (lf 136905641074869)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 16443416725) (lf 3522841)) (node (node (lf 120407194837147) (lf 138554706460786) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 139103053717661) (lf 3293529)) (node (lf 123705863954589) (lf 127007486173319) (lf 1062978719843958954) (lf 128652524994576)))) (node (node (node (node (lf 1335435) (lf 136349643374616) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 50033081294923) (lf 139104127393965)) (node (node (lf 113809185431691) (lf 14631157850) (lf 113809185431691) (lf 113809185431691)) (lf 15906349229) (lf 114912858284177) (lf 66528306077785)) (node (node (lf 47830836371475) (lf 131955220676686) (lf 47830836371475) (lf 47830836371475)) (lf 12416622741) (lf 53332287332377) (lf 3326251)) (node (lf 103914386186389) (lf 139100905971869) (lf 123709823778976) (lf 3359083))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 1053962173263995018) (lf 132506990543024)) (node (node (lf 44532435656719) (lf 827446) (lf 44532435656719) (lf 44532435656719)) (lf 62125695672337) (lf 63228026200147) (lf 139104127525053)) (node (node (lf 84628054252200188107210772) (lf 128657491050586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023605) (lf 120960977617098) (lf 3408193)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 15906611405) (lf 133605831098546)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 1089990970954113170) (lf 3514795)) (node (node (lf 17044376608779) (lf 128658296356966) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001626) (lf 139103322218715) (lf 3342667)) (node (lf 18143888220177) (lf 14228750536) (lf 1117024664621220008) (lf 86871082516496))) (node (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 113813011087502) (lf 991335)) (node (node (lf 14161240211) (lf 13825065027) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 5973401671) (lf 3490077)) (node (lf 120407060603019) (lf 68723570860061) (lf 9298167940976811344028) (lf 3490139)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 68727060930667) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 10469425180) (lf 1543626759) (lf 1543626759)) (lf 368675) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 96217938927759) (lf 15704899690) (lf 96217938927759) (lf 96217938927759)) (lf 11879702699) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (lf 3825655859) (lf 103972048106303450790821912) (lf 3473717)) (node (lf 121508719730837) (lf 1581243) (lf 128658297348258) (lf 3539307))) (node (node (node (lf 110511187370119) (lf 10603642910) (lf 110511187370119) (lf 110511187370119)) (lf 1035920284480454790) (lf 7315497035) (lf 7852679267)) (node (node (lf 97317584773263) (lf 16241279030) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783085) (lf 120410953392339) (lf 139104060407996)) (node (node (lf 101715631349911) (lf 138553095848026) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 120410617757850) (lf 3522881)) (node (lf 720663361889681550) (lf 12953460897) (lf 1908841) (lf 3449251))) (node (node (node (lf 13624254603) (lf 442403) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 1695823) (lf 112434528969722038816768052)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 8855301943827363070096) (lf 7852466261) (lf 3211529)) (node (node (lf 32437673615379) (lf 138553901154406) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 139103053766861) (lf 3539279)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 16107044899) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 62128917192783) (lf 942167)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 12617969311018801217558) (lf 3440927)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 1843297) (lf 3408225)) (node (lf 123705863938193) (lf 5973352521) (lf 68727060930605) (lf 11678187544)))) (node (node (node (node (lf 10134560903) (lf 113260167282716) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 120410282221707) (lf 1657386792527724592)) (node (node (lf 113811198697611) (lf 16912859260) (lf 113811198697611) (lf 113811198697611)) (lf 11879702671) (lf 123709085524113) (lf 2072701)) (node (node (lf 118207768879239) (lf 128657222615126) (lf 118207768879239) (lf 118207768879239)) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3359035)) (node (lf 8117414157133615939724) (lf 1532063) (lf 860261) (lf 3375473))) (node (node (node (lf 756688309946753158) (lf 113260301500446) (lf 756688309946753158) (lf 756688309946753158)) (lf 3825606697) (lf 6241755149) (lf 7718199347)) (node (node (lf 114910844559497) (lf 12482797626) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849705) (lf 133604958691475) (lf 3195139)) (node (node (lf 101715631349897) (lf 131956428636256) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184553) (lf 68725987057755) (lf 3227973)) (node (lf 35736342749213) (lf 614467) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 1504246261309030414) (lf 139104664576213)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 14832804051) (lf 3457297)) (node (node (lf 50031738740763) (lf 133057014022256) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 123709890928797) (lf 3293523)) (node (lf 53330676293657) (lf 118210990497927) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 7315234829) (lf 62128917192777) (lf 712759)) (node (node (lf 954862087519248530) (lf 16643981379) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074901) (lf 14430126230) (lf 3178789)) (node (lf 8043618172539944263818) (lf 103916399599773) (lf 1585320401323032608) (lf 3539297)) (node (lf 123708011454617) (lf 14027399367) (lf 132507057873101) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221a4b5c4c109f5 0x25be3e9896d856a 0x244c4b8c47708b5 0x11aa4b9c9611286) (w 0x13ea4bac46f07fe 0x1f24379497787a2 0x6a44bdc72d12f3 0x25fe3e4872c92fb)) (q (w 0x6a24c0c97b0759 0x16c053498382be 0x261e244846a930b 0x1b4439b49898136) (w 0x1cd24c5c3af0e6f 0x263637d83af0d9e 0x16ba4c7c15f118d 0x7342c049918b2a))) (q (q (w 0x26564bc87749327 0x1f924cbc7c90e3d 0x1c1a4ccc9510902 0x266e10e87430ee6) (w 0x1084297499d878e 0x268612485ce933f 0x1e7a4d1c02508d9 0x123c1e749a58f92)) (q (w 0x106c1e749a78912 0x1bf636886fc9353 0x17ec39f87b50f31 0x19042f145fb878e) (w 0x1e6608f85008e7f 0x7344d5c15f0355 0x26be338888c935b 0x19fc45c49b1913a)))) (q (q (q (w 0x19cc45449b38ce2 0x26de4d989b5924a 0x26e633786731161 0x26e445c867d12a9) (w 0x7340e487e292ab 0x160434886209373 0x1cb43ba879f075e 0x84c17580128d23)) (q (w 0x1c463dc87109377 0x26f610e82e50dfe 0x19aa4dfc3670751 0xffc28049c18622) (w 0x71c08381ac9387 0x271e18282ec938b 0xd344e4c9970e59 0x272e0e683670756))) (q (q (w 0x192a4e6c5fd0c55 0x25ec0d649cf8cb2 0xde446a49d1875a 0xe0c45e437991da) (w 0x1dda1bcc379071a 0x16321c6c7bf0f82 0xe6441a49d38922 0x219c00949d58736)) (q (w 0x276636987bc93af 0x1cd44edc77d0ef5 0x1d524efc57f13bb 0x12742c647558f4e) (w 0x1b2e365871a93c3 0x1cba38dc9950afd 0x4a4f1c7bf0f82 0x1da24f2c16b02de))))) (q (q (q (q (w 0x27a63ba89e78f92 0x1c824f5c6cf0e49 0x27b637a87218f82 0x23124f5c9eb0edd) (w 0x4a4f7c85d13ca 0x5a40b6886b90d6 0x1ef20b4c9ef02e2 0x220400949ef93ce)) (q (w 0x2186430801293e3 0x4a437c86f0025 0x122c1e7485d90ba 0x16342b0855d13e7) (w 0xf8c23349f58b16 0x27ce2a689f293ef 0x27e62b0855d079d 0x5f60bf800d02f9))) (q (q (w 0x1c620bfc485079d 0xb641a747198f92 0x1d8e3e4876293f7 0x229a379c9a50de5) (w 0x228a4fec9130ce6 0x21024ffc8db0cfe 0x4a500c8370cfe 0xca4492485990b2)) (q (w 0x22ea501c8db1152 0x155c1e74a058cfe 0x22a428488b8940f 0x1d8c3ba4a09915a) (w 0x282e3e087be8ec7 0x250a37dc6cf0df5 0x8aa506c9190ce2 0x1cec1e3486790ce)))) (q (q (q (w 0x2206440822a941f 0x28464208671109d 0x284e41b8673109d 0x1b2610e86c90e11) (w 0xbee1e382fb1335 0x1a62384c0eb0a65 0x27741d6499b8cb2 0x99613285e8942b)) (q (w 0x285e451867311d5 0x286645686731285 0x1b3e367877b0afe 0x1d4250dc6590c91) (w 0x16542f249d993b2 0x287e3e48750943b 0x1f043b54a218eea 0x289632c86949447))) (q (q (w 0x117c513c7550df1 0x24842de891c9453 0x28b6304862e9457 0x28be11785c10b65) (w 0x6b2518c3210d31 0x28ce41a888b1452 0x11b4233805d014d 0x28de211852e946b)) (q (w 0x28e61b383651061 0x28ee416836511a1 0x28f640a8375113d 0x4a51fc98d0359) (w 0x218c0094a4190aa 0x97c30385e690c7 0xe440d045e78832 0x12ec27f4a438ad2)))))) (q (q (q (q (q (w 0x9141248630948b 0x211c0a88826948f 0x1b343d24a499196 0x1842f4859a9497) (w 0x2234284889c949b 0x25142a18928949f 0xa3c2f44a51904a 0xf342554a538506)) (q (w 0x1f243c74a558796 0x11bc220842e8f1f 0x17b43164a5788da 0x14dc221842c94b3) (w 0x92c16a4a5b8a66 0x297e4f183aa94bb 0x4a530c2510815 0xd3a531c1230242))) (q (q (w 0x299e1d58a659392 0x1bfc534c7b90d75 0x18ba535c21d000a 0x1aec0024a6d8552) (w 0xffc1f746bb8d7a 0x29be50587a08d7b 0x1a8a538c02d08d9 0x1af42354a738ca2)) (q (w 0x137c2ba46bd88de 0xc9c194880e94eb 0x29e64e4835094ef 0x1c9a53dc48d079d) (w 0x17b435346d18da2 0x166610a85988e4f 0x17aa53ec9970f79 0x11ba53fc05f00c2)))) (q (q (q (w 0x1742f54a818842 0x17f42f24a8380b6 0x1d464d28750950b 0x1b363d286cd0e65) (w 0x281a3d2c5fd0d61 0x269629785538aa6 0x1ac23c9c7a70f25 0x1e42503c6b70626)) (q (w 0x189c30a47918f82 0x2a262df862a950f 0x1d6e39d87b90eb5 0x105439d87b90e99) (w 0x152c4f9474d878e 0x2a2e248858693e7 0x28605080a51481 0x1a9a546c4210a6d))) (q (q (w 0x16dc34a4a8f8bde 0xcae19588ea9523 0x1402549c3a1110d 0x118c2804a9587b2) (w 0x13fc1e784df0b0e 0x130429b4a97952a 0x2a6e2f7861e9533 0x11aa54ec3e308dd)) (q (w 0x15341e74a9f80b2 0x2a8e1b7881a9543 0x119a552c0a508d5 0x2a4c41d4aa787b2) (w 0x2aa622185329527 0xb5a555c4050b0d 0xffc1e74aad8452 0x29b62f68a6c955f))))) (q (q (q (q (w 0x19a2558c4df079d 0x2ace34a869d0622 0x2a8255ac3070725 0x6c42c54aa18a96) (w 0x16dc3288694956f 0x2aee18283449573 0x1a5434c82510b99 0x2afe11a85b0957b)) (q (w 0x29020bfc48b02fd 0x1fd40094ac182e6 0x1b4c3de86a68feb 0x14534873a8da7) (w 0xb7c5354a69878e 0xc4c3354ac385b6 0x137c2c54ac58d5a 0x87c0094ac789fe))) (q (q (w 0x2b2624e83ce843f 0x2b2e2c684490b15 0x15f2566c35f0d6d 0xf342b84a15942a) (w 0x1df43d4456f8ade 0x1ea626084fe8ae3 0x14cc567c4e50c8d 0x10842334ad1897a)) (q (w 0x172e2e5869495a7 0x94634a82510d31 0x2b5622484510189 0x6a2554caa90a6d) (w 0x1f0437a4ad78212 0xd3c4f681aa95b3 0x29a256dc3670392 0x16ca209c40f0826)))) (q (q (q (w 0x191a56ec40507fe 0x27b41a84adf8b2a 0x2b5e0a88ad715c3 0x10b2571c28f0d61) (w 0x2b96299852f00c2 0x12a2573c3750755 0xf2c2c3858b03ee 0x113c30b4ae9879a)) (q (w 0x147c369876895d7 0x2bb627c84e88da7 0x18c2577c5ef0ba9 0x2b643b54af18b7a) (w 0x57c29189830ed7 0x2b2624b8ac895b3 0x2bce20881530a45 0x18c4315828b15d5))) (q (q (w 0x2bd64ca858095d7 0x5440d44af78356 0x1f2c0de87f095f3 0x2bf61f1850295f7) (w 0x28d257fc53f0a45 0x2a7a580c46d004e 0x27a42be4a9f80c2 0x25bc1d74b038a42)) (q (w 0x2c1e30185e2960b 0x18722b8c5710ef5 0x223a2dcc5b90566 0x288422d4b098982) (w 0x6a2586c5811617 0x11dc30d4af595ea 0x2c4623a8580961f 0x1fda589c4a30fa5))))))) (q (q (q (q (q (q (w 0xe0c40a4b15838e 0x1d163a283c68707 0x220a58bc66f1129 0x2c6e44a8b198cfa) (w 0x221a58ec9e30d4d 0x188c34a4b1f93aa 0x221c1b388849643 0x275641a89d5073e)) (q (w 0x26ea591c67b1129 0x150c40a426984d2 0x2c9e0fe858c964b 0x2ca6176800d04d5) (w 0xdbc1a78a7d0d4d 0x3b40098179110a 0x279440a814b05b2 0x26540d449e590aa))) (q (q (w 0x2cae1cf8834932b 0x2cb627d802d09fd 0x119a597c47108cd 0xd3a598c46b0052) (w 0x2c8c4464b3386de 0x186c2b8857a9647 0x1d463a8861a966b 0x227459bc6731105)) (q (w 0x2cee323865b1673 0x13ea59ecb1b0b2a 0x1f4a59fcb2d07da 0x2b40dc82a9018e) (w 0x26441a40ad80f6 0x119c59883ee8133 0x112c22785869683 0x2ca25a2c3cf1687)))) (q (q (q (w 0x16bc2d8802f04d2 0xc2c115866b0b8a 0x1654323864f0bd6 0x111430186071636) (w 0x2ca642a8b3d079e 0x6a25a3c9e90afd 0x112c2c34b498226 0x2d3625c8b449697)) (q (w 0xf1c3c087b90e75 0x1e0620686d28e77 0x6e40e0819b1029 0x2d4633f8882969f) (w 0x91c34e4b53911a 0x271a5aac5c50b62 0x1974324869906b2 0x17ac42a8b550456))) (q (q (w 0x13141e784450c0e 0x1654594888d0972 0xfaa5abcb511636 0x11aa5acc42b000e) (w 0x222c3e98b4f0132 0x148423b84810296 0x1ddc3b4857b0afa 0x1efc3de87c10f92)) (q (w 0x194433583150d42 0x1a8204cc89f0a7e 0x1dec3be87c50d0a 0x222c23b8b350af6) (w 0x192407884c913ee 0x146444e84ad0132 0x26644f853f0b2a 0x13e42bf81b90289))))) (q (q (q (q (w 0x173c3e085af0eee 0xc5435082270f7e 0x1dee32889c10cd6 0x1efe30d8a6f0d41) (w 0x16bc2d883e90469 0xd6417649c18b9e 0x19244e0822710aa 0x1fdc44584770ef6)) (q (w 0x293c28a84c513ee 0x17ac44f853f0132 0x180c227844b08a6 0x17b442a83cf088a) (w 0x226458d85951652 0xfaa04ccb57113a 0x16bc3bdc5b1005e 0x293e1f385b49383))) (q (q (w 0x2ca404c84b91361 0x26842da409996ae 0x13044d849a18b5e 0x2d5c5948099111e) (w 0x26c45a68b288133 0x2665ab80991122 0x26c459ac5bd0d29 0x17fc1e784b909c2)) (q (w 0x26658d8b290132 0xd4c4eac15f13a9 0x19643584b29869a 0x2c5658a8834969b) (w 0x21540098a630232 0x72c0f08b1e94c7 0x2d3e01a80c2963f 0x221a5abc4191681)))) (q (q (q (w 0x158c5adc1ed147a 0x2d6a5aec5870b1a 0x2d74224858b03ce 0x2d7632886a496b7) (w 0x148a5afc1f70fa5 0x2d7c2c74b6182be 0xf1a5afc47108f6 0xc2c33547438e86)) (q (w 0x2b2a5b1c6470c9e 0x1b341d64b6583da 0x1174510857e96cf 0x22125b5c08316d3) (w 0xe0e0af81530706 0x22123adc75b078d 0xb6412983591652 0x2db63be876e9653))) (q (q (w 0x22125b7c1790a6d 0x25fc3b44b2b9656 0x55459547698756 0x3ec274497f82a6) (w 0x178c031842a9657 0x15743584b718bca 0x178a5bac65f16e7 0x173c4e04b77881a)) (q (w 0x4c1358b2d044a 0x10ac29980ed06ba 0x173c55f4b7980c6 0xf9c4dd826b044a) (w 0x139432d89a116f2 0x18c3278647079a 0xd5c141826a957f 0x3b41ae82ec86af)))))) (q (q (q (q (q (w 0x18c42a842b0a66 0xf342728abf1516 0x191c327830b10aa 0x110c220858686bb) (w 0x178c1ae83cf157f 0x26458d8a1d0b2a 0x4c59689b086bb 0x193c42a8ad101da)) (q (w 0x18c21586470cb6 0x275457f4b79879a 0x1df43de876f0d4a 0x221438f87250f92) (w 0x1c7e29f83591652 0x223a3b7c3e309f5 0x227c5bc84210e3e 0x193c3288a1d0cbe))) (q (q (w 0x16542f1840d0c8e 0xd744488b1b0132 0x1adc38f889e8f93 0xf3c20e8443111e) (w 0x19441ae88910f92 0x18c1ab840d0c8e 0x28742ca864f0bc6 0xd5e42a80991636)) (q (w 0x1f4a1aec5bd0c55 0x6aa38fc8870402 0x28a40d547c98106 0x8542cb48558106) (w 0xbbe10982ee8b2f 0x8e211ac20f0469 0x8542cd4239841e 0x9ae108826a8b37)))) (q (q (q (w 0x8da136c21104d9 0x84c1764237841e 0x221610989c685db 0x2b1204ec09d0141) (w 0x82412d40a189ca 0xf5e1de83d684b7 0x16ea20ac3bf0829 0x168c32b45bb8b3e)) (q (w 0xb9610582e48caf 0x12d22fcc5a10bf1 0x82412c44b58782 0x164e106859284b3) (w 0x290a4e3c1191489 0x82c4de49d580e6 0x28a62af8ae8937b 0x104a521c2151499))) (q (q (w 0x1b140024413877e 0x1b1e36380048d8b 0x1235fc6bf0009 0x1b0c00246c18d82) (w 0x6e36a801a800b 0x87206ec6e101b9 0x1c0410e46c38dfe 0x1b86381821c8dab)) (q (w 0x87237fc7050439 0x1c5c181421d8e0e 0x1c0639e83c68607 0x1a021e3c741078d) (w 0x1f0437646818f66 0x1b963db86e48ddb 0x37200dc7b70035 0x1e9c36f40dd8f6e))))) (q (q (q (q (w 0x1bbe3be86ee8dbf 0x1bc2373c7390dcd 0x1ee43a346f18e72 0x1c163dd87828e07) (w 0x1b5235fc7bb0d7d 0x1eec38046d58f76 0x1b063da86c08e03 0x12370c7b50dc1)) (q (w 0x1e7437f40058f3a 0xf1e3ce83c68dff 0x1d7a36dc7730db5 0x1dcc3b347078ee6) (w 0x1b163b986c48e2f 0x1b6239cc7730e85 0x1cac38746d98e56 0x1c5639587148e1f))) (q (q (w 0x1b1a394c72b0e51 0x83c00946c78e56 0x88e1118012841f 0x4a10ac2150025) (w 0x84c00942118422 0x88611080128427 0x4a395c8330025 0x21ec009473d90e6)) (q (w 0x1d0e43f80128e83 0x8aa009c7d10025 0x3c115400b8016 0x46008822a801f) (w 0x8ae2ce83c30b25 0x290a2c9c44b150d 0x6ec56b459d80be 0x1a641ac88848e8f)))) (q (q (q (w 0x192454583e71342 0x12fc270842b0422 0x18c1e784bd09be 0x178c1ab8a1d157e) (w 0x1d7e58d80990b2a 0xd3a3b3ca230ea5 0x55459947738e42 0x3c00582128efb)) (q (w 0x1e761b283aa8f07 0x1e9e26480f10c91 0xeb23d9c44f0c5d 0xd2c2ec47b58e6e) (w 0xeb4366861e8697 0x1ee61b3834e8f6f 0xd943ddc151069d 0x1f4620b8b408f83))) (q (q (w 0x2b3a3b9c7730de9 0x1384327483389be 0x289c0d548738c92 0x21fe02e842e90f7) (w 0x2ce2513c46d08ce 0x223427d85a90d2a 0x137c272883316a2 0x4c455b81249487)) (q (w 0x38c2c584ff165a 0x4c632584e916a6 0x2bbc0418b131131 0x2adc3c888351466) (w 0xf44080845b0ea6 0x19c444684fb09fe 0x227c44e84710372 0x197c32d85870b16)))))))) (q (q (q (q (q (q (q (w 0x2b9444784110262 0xf3c521889708ae 0x28ce2c8875f1636 0x18ac318828b0c2d) (w 0xf3c5218130948b 0x1dbc4d841319636 0x28cc44581310cb6 0xf3c59d8b1b079e)) (q (w 0x28ce3b585248263 0xf3c09884b916a5 0x1ad414786148263 0x148a526cb731487) (w 0x150c0aa86a713de 0x196c59a4a8786de 0xf541e98a68956f 0xf561b38b6687a7))) (q (q (w 0x2bca562c4b90edd 0x1e4c5774acf8a86 0x2ba6525861e95af 0x1f4c4b787c308f6) (w 0x2d945ad81eb0d4e 0x2c94589cacb0d3e 0x1c7a592cacb03ce 0x6ac353808306ea)) (q (w 0x1dc44f386fd0f7a 0x2c4c41a815315e6 0x14e456581b90bde 0x1dc238fc563102a) (w 0x221c2918a3d0f6a 0x18bc15483b712fe 0x112440a871f1132 0x1a7c29c844f0ac6)))) (q (q (q (w 0x1c7e56581b90822 0x187c40a81f912d9 0x287c511879f159e 0x20d4041845d0ea6) (w 0x1f4c44c85ef164a 0x161c2388499092e 0x1c7e2088acb0e3e 0x1ed63c785910ba9)) (q (w 0x1d7c44b871f0261 0x110c4fb8b528e3f 0x2bf2242c4850b0e 0x2c042d9475f895a) (w 0x25fe58e83ac92db 0x2c6c38f84851115 0x2d7c40a44858262 0x8ac36387868e3f))) (q (q (w 0x29be53786a295fb 0x103420889f71115 0x440058a409603 0x12b43254b13801e) (w 0x2d32592c2d9163b 0x21ec22e4b299696 0x21ea599c08310f7 0x2ce259dc08308f6)) (q (w 0x121444f85611652 0x16f457544858262 0x17b4154897e9653 0x25fe2de862b0c62) (w 0x161c26084410a5d 0x223c5a98b4b8a9a 0x1a92098c131090a 0x12cc20944859416))))) (q (q (q (q (w 0x2d6e1e8845a8827 0x14825afc7370755 0x276422d4b6593de 0x27662f784110d42) (w 0x2d9e1b784850de9 0x2dce2f784110da5 0x2de644d86791105 0x1dac2904b7b8262)) (q (w 0x2dfe2f6862e96fb 0x5545b2cb650d49 0xeaa5c1c36f1703 0x2d6c27d4b8592f6) (w 0x2e1e142861896b7 0x2e2e2f18b898bd6 0x2dc25c6c1010a01 0x1ce43cd4b8f8bfa))) (q (q (w 0x29022fcc27d0bf2 0x39c520479b80ba 0x14cc03084ff165a 0x2e4e25b8b918a5e) (w 0x14b454f8b311481 0x2e0e2a18b828a5b 0x186a560c1751581 0x29f43524b958bde)) (q (w 0x150c31f86390efa 0x18fe368877c8c73 0x290e3318a430d61 0x22325cbc6630d61) (w 0x10845c54b998cee 0x2e6e2de89c09717 0xc845cec6510d31 0x2e8632887be973f)))) (q (q (q (w 0x2e8e1d786cd0c41 0x2e960a985430a41 0x140a5d3c3130d6d 0x12b427d4ba98052) (w 0x25c428f8bab87a2 0x1dd45d6ca1f13ce 0x2ec622185e2975f 0xf5a3adc75b0969)) (q (w 0x276c2bd4bb38032 0x2ede08e84fe976b 0x2ee62b38569079d 0x54c1c188150d6e) (w 0x178c206851e8707 0x2eee1ab8595095a 0x2ef632f84b91655 0x13325dfc1df0755))) (q (q (w 0x2f0628084fb01d6 0x16fc2d74bc387ba 0xf2c5e14bc587ba 0x2f1e1ee85ae9787) (w 0x2f125e4c3dd0a01 0x36425a4bcb8b2a 0x10041ff862a979b 0x18bc202862c979f)) (q (w 0x2f4e08e850097a3 0x1e125eac4b909fd 0x36411584b50e0e 0x1e3c57f851f0baa) (w 0x1c1e35087bd13ce 0xaa416983af110d 0x2bfc5e6851e8f0b 0x11745d9845a979b)))))) (q (q (q (q (q (w 0x18bc3c287d29767 0x2ecc238857908f2 0x1dc43b687370eaa 0xf1c3a4875d179a) (w 0x224c38385f10e02 0xeba1e3c4111112 0xb4c31845798552 0x1e162ca8b6285a7)) (q (w 0x12400c80d915f9 0x1174291851f0baa 0x12d41e28bb295fb 0x1435f875d0e92) (w 0x147c024801901b2 0x279c22d845d0a46 0x162bd8775143e 0x191a00cc5950bc5))) (q (q (w 0x16ca3a4c65f0972 0x12f41ab4bcd87ba 0x10742f14bd7879e 0x5bc5204bd98bfe) (w 0x2f6e29785350986 0x2c525eec385001d 0x298e5318123023e 0x1e3258ac4c11721)) (q (w 0x10745eb4b918d92 0x2f7e015823497af 0x15f25f0c3dd09f5 0x15f25f1c6a5071a) (w 0x1e125f2c3ab13ba 0x2f841ab4b3d967a 0x2fa61ee855297cf 0x18625f5c16f1531)))) (q (q (q (w 0x17ac04c82850792 0x16c25f6c5950032 0x2dc25f7c5b50802 0x2fc62ca80190886) (w 0x13ea5f9c3e90a01 0x1c6c0d44bcf979e 0x2f3e2fe8bce97eb 0x132e29a80ef0995)) (q (w 0x14cc325814b13f5 0x10ac00684c897ef 0x17d62fa861a97f3 0x2fee2c3849d16f5) (w 0x2ff61e583ff1781 0x2ffe1e485bf1489 0x6a2600c40d0a69 0x1b243d84b7d96fa))) (q (q (w 0x29661548a589807 0x1564602c555079d 0x17ac2278b86980f 0x194434b4b878bc6) (w 0x282c1d586a50642 0x15fc3bf87770e6e 0x96a4bfc97f08e2 0x2fca370c6e10e16)) (q (w 0x19d444a470b8246 0x25fe2de897e9813 0xdbc2bf838d0d4d 0xbc11a4c0b8a92) (w 0x303e30486b0981b 0x30362d88c0d0b5d 0x11c423b8b291131 0x304e19083ae9823))))) (q (q (q (q (w 0x16f459a84e11565 0x305e5aa8c0c982b 0xf3a60cc5ff0bc5 0x17c1354c1b8b8e) (w 0x30762f185eb0c0e 0x2f1a60fc5c30b5d 0x1cdc6094bc78b86 0x2cd42728ab29827)) (q (w 0x171c5594c218b7a 0x2e7c1d54c238796 0x2d6a612c3670d4a 0x2c4a5adc40d0a4e) (w 0x132c2974c278496 0x181452986b68997 0x30ae1a0869c9853 0x16ea616c3670755))) (q (q (w 0x5ac2994c2f8f16 0x107c52084c31863 0xd9c1d64c3397b6 0x2c1e20e8b06986b) (w 0x30de1e584051565 0x16ba61cc083147d 0x2ae430d4c3b8b6e 0x282c3bc8a4b0d42)) (q (w 0xe4435b4c3d8eee 0x1a72620c605187f 0x17f42e4862d0496 0x31163328b129887) (w 0x2dea623c28105a9 0xf543104c498796 0x2c16582888687ab 0x312e1c783911625)))) (q (q (q (w 0x1c7e29c85430e3d 0x2852209c4af0825 0x312c35a4a1586ce 0x313629c8541102a) (w 0x117431080ad0afd 0x11043aa8a4b0eee 0x2dc43b68a23088e 0x2645dd8477081a)) (q (w 0x16f42e1889917da 0x14fc28c84570b2a 0x13ea056c5b7113e 0xd5e1ab8c4f8802) (w 0x2ce45bc80ad1635 0x297e52f86a4815b 0x314644a8595182d 0x2ce405688830cfa))) (q (q (w 0x13041ab40ad96f2 0x170c5eb8bec86af 0x223433d88950b7a 0x2f9c58d4bd786ae) (w 0x131c3274bed8982 0x223433d8c5098a7 0x223c5eb8bed18a3 0x2de44488b39015a)) (q (w 0x2645f88b4c815b 0x146434a8b1b0b86 0x2d325ebc65908ae 0x315604c8bed8aa6) (w 0x1a541ab85c31645 0x19645eb888f18aa 0x2b659c8b79015a 0x19743bf8c130d2d))))))) (q (q (q (q (q (q (w 0xb440ef8b130afa 0x18c444382a90596 0x11e444c87d305a6 0x2224002847108ee) (w 0x2ce45bc863510a6 0xd5e1b3876885a7 0x18ce30682cb0c65 0x1e7a3b4c36712fd)) (q (w 0x11dc2f7861b175a 0x2c6a591c53f0822 0x2c8c5ebc8990b7a 0x304e2db88971672) (w 0x1c1c4f384d10a3d 0x1a842d3857b0f7a 0x17bc59189d9187a 0x13ac29f841108ee))) (q (q (w 0xd0c3068b129647 0x11c43fb8a450c56 0x214c444800505a6 0x10445bc86351672) (w 0x1644f853f112e 0x143c38385ed078d 0x10445bc86350a26 0x29642ea42d38a7e)) (q (w 0x1dd439b878f075e 0x18cc3e943c78efe 0x15fc2388479148a 0x2edc41a81cd078e) (w 0x2c4c44385910c82 0x1fdc1a18341181a 0x104444a800505a6 0xc8432e84eb0a7e)))) (q (q (q (w 0x194459188990d3a 0x225c44f8c130d2a 0x2c6459c8b790c6a 0x764443400596a6) (w 0x312c58988150716 0x1ed441942d3861a 0x113c30d83cf0f3e 0xb4c35a86b30bda)) (q (w 0x22542e18baf0afe 0x104423b88830cfa 0x1a542db82510d32 0xb4e59c8b790cb2) (w 0x2f5a1e3c35f16bd 0x196434a889705a6 0x2d4c59c8b79000a 0x1432c8251189a))) (q (q (w 0x2b44488b3916f2 0x195c1e285ba800b 0x3b41ad82ec85a7 0x41c0d443c5860a) (w 0x113c222852e8c67 0x1cee39d822a8e0f 0x2e823dac16f0335 0x16a444c86470bde)) (q (w 0x100459f8c110b7a 0x227c44b84570b6e 0x20d252cc4fb0a72 0x5bc56088150382) (w 0x1ef450f8b5b1532 0x19442bf86a114c6 0x2c5429c8695187a 0x11dc26084ff165a))))) (q (q (q (q (w 0xf3a531c89f0bde 0xf745948ac18892 0x226434a865b1636 0x130427d8a5914c6) (w 0x2de45a98897162a 0x313c2a94a599672 0x1a545a98b150982 0x144478a590cb2)) (q (w 0x224459c8b79015a 0x2b623b8b94800b 0x30252cc4ad167d 0x18046134a6380da) (w 0x1aca58cc62b0c62 0x18245a64b238c16 0x1e9c3234ba1879e 0x2f5e2e18b1a8f4f))) (q (q (w 0x2ce45bc80050262 0x304e2ca8bc69823 0x2de4613c1311636 0x2de46288b39000a) (w 0x1e3c57e4c3d9672 0x169c3de8a1f13ce 0x10444ec87bf0d42 0x222461e88970bde)) (q (w 0x194444f863510a6 0x2ce45bc8c110d2a 0x28f452f45a7911e 0x309c5a94887910e) (w 0x165c4f2864e93b3 0x2d6c59683dd0a6e 0x27962608b1512d6 0x2d4a51ec1b914bd)))) (q (q (q (w 0x1a843de8a1f13ca 0x227c4ec88970bde 0x4c460886950ca2 0x142d38b3916f2) (w 0x7dc10088868b4f 0x11ec3e9858d0372 0x194444f85a708e2 0x304434e83210d2a)) (q (w 0x2c122d3cb39000a 0x2912443c1b903f2 0x1a5434e865d1632 0x169c44c8ac90b8e) (w 0x2de409883c91892 0x4c22d3cb39000a 0x27660028b791556 0x161c2c5849f110d))) (q (q (w 0x14e44ec8c3c910f 0x25bc57449e58b4e 0x221c24f81f90e66 0x225c2f785870b16) (w 0x276434e832113ca 0x205429c8b390e3e 0x2de400281310a86 0x1c7e2d3889f111e)) (q (w 0x226438f8b1516a5 0x2de42d3853917f6 0x2f5c34a45a7800a 0x2ce45bc81310cb2) (w 0x162d380050e3f 0x16ba2d3c9f71811 0x1443a6488787c6 0x132e20b84ca8e9b)))))) (q (q (q (q (q (w 0x9aa4b7c419079d 0x8f44ce49d9850a 0xf944d18500847b 0xf2c3318abc933b) (w 0x2796047846e9347 0x290604a808f1481 0x2bf627284e1133d 0x132a521ca43079d)) (q (w 0x101434a44cb879a 0x2bf657e8b20960b 0x2c662a98b97079d 0x27dc4ce879b08d9) (w 0x6b441a479b87c6 0x2e5e603853496b7 0xf8c3cd80eb0a01 0x6d45ad479b8ede))) (q (q (w 0x2f025adc07b0202 0x11aa5ebc3cb07b2 0x10942f58bfb80b6 0x30461ed84669813) (w 0x14b260cc4191831 0x10844cf853501de 0x309e32986a48a5b 0x1b2261ec3cb0ad9)) (q (w 0x2eea625c2ad0566 0x26f25ddcc130132 0x2eec5844c4f85e6 0x10342354bbb97ce) (w 0x314625f83ce97cf 0x1b243c687b105a5 0x186c30f824104ee 0x11c43cd42d38602)))) (q (q (q (w 0x214c44985a505a6 0x1a9c3bc8a4b0c6a 0x17bc3bb8a0b0d42 0x1ce43d7865685a7) (w 0xf3c20c80188f5f 0x165460987490132 0x144458b1b16a6 0x2d6c3af851e8133)) (q (w 0x1dfc37e846d1602 0x1d7e1f1877513ce 0x12ac41a844b0705 0x2d6c520809d1386) (w 0x147c290840d08de 0x279c3bf86fd0ebe 0x131458483e30eea 0xf3a04ec76f095a))) (q (q (w 0x1f4c244848f158a 0x2741c1cb1f0f36 0x2eec44b409d9122 0x1dd44f3889d05a6) (w 0x222c44f889916a6 0xe0c2bf42d3800a 0x2d4c1c1c79b08e2 0xb4e16980051116)) (q (w 0x1eba244cc030cad 0x2c6a180c30109ae 0xb4e4488b7905a6 0x191a247c40108cd) (w 0x1d7e25c84ab8cb6 0xc0635383010d41 0x22745bc809905a5 0x222c04e83828133))))) (q (q (q (q (w 0x2de41698891000a 0x223458d8099112e 0x10644c3409996a2 0x26659b8098813b) (w 0x29ea169c4450c55 0x19044434383890e 0x1f4e2de8b350ede 0xf3c24685c71489)) (q (w 0x2643e98b1a90a7 0x1f4e002888b16f2 0x13fa449c48d154d 0xf245ab4897898a) (w 0x22743e98b529133 0x261e4c5877e8fa7 0x11b24c5c24b0c61 0x21fe1f189f710fe))) (q (q (w 0x1dbc3cd84b90705 0x29ee002888b162e 0x2912553c30705d9 0x29ec4d742d385a6) (w 0x2663e9809916f2 0x2ac23e9c5fd17a1 0x170c34a49af8886 0x2c0616c864894f7)) (q (w 0x2c2630d85710b01 0x227444a85bd110d 0x2e2a44ec66d0cea 0x945f98599183a) (w 0x2f6c0b883e508de 0xf3a0b8c4210a6a 0x16d4202802b1866 0x221c5c9879b0a02)))) (q (q (q (w 0x166c33a889507c6 0x152440a853902e2 0x26444f853f111e 0x226c002888b1122) (w 0x2e620b8c89b1732 0x121c24683cf096e 0x223c29c852d133e 0x226c44880990a7e)) (q (w 0x2232296c0051116 0x19dc002888b113a 0x226c0b8852d0b36 0x14e458a4171913e) (w 0x14fc44781710a5b 0x2d4c4488099113e 0x1e6e2638c3082e3 0xf8c28080eb0edd))) (q (q (w 0x227612285b2902b 0x171458ac3430d39 0x2c6e1ed8c1e962f 0xf3a58fc2450469) (w 0x27ec3254b378896 0x19641288c4c96a3 0x223c5bc81711672 0x2620b8c8910132)) (q (w 0x2d4c0b88b790a5a 0x31240bf858c8133 0x7dc002888b02e3 0x131427d452d8132) (w 0x5fc2c3489187b2 0x222c0b880989673 0x267451a4171800a 0x170c4b64a3587b2))))))))) (q (q (q (q (q (q (q (q (w 0x19ec4d8889507b6 0x5c40f38a35111a 0x264624817f16f6 0x5c629680051116) (w 0x5c42b984430b4d 0x222c624817f0b0e 0xd42296c099000a 0x14b45cc45a793d6)) (q (w 0x225629384fa8a5b 0x31240bf83d908ce 0x2645bd80051116 0x5fc2c38b9912db) (w 0x14b4002888b1892 0x15cc2c3452d8132 0x144458c4902fe 0x226c09883c902e2))) (q (q (w 0x161c4b680990a5a 0x144458c4902fe 0x13ea002cb530132 0x120b8c4c107b2) (w 0x1a72002c0990e3e 0x198435a4099876a 0x1c7e19f869c8a5b 0x26824b6c1550a41)) (q (w 0x3ac10749a18b2a 0x25c44149b18056 0x285629f8a14812f 0x28d64db83e312a9) (w 0x9e421d84d905f5 0xbee0c48187047e 0x22ca0b1c16310b1 0xccc45c4b538bde)))) (q (q (q (w 0x2d5e08e87f88667 0x30d25adc3650759 0x2d5a5bcc53f13be 0x15dc45c8a090a2a) (w 0x2d5e2ca85ea9413 0x14025bdc36f0d4d 0x5940b14b9387ca 0x2e6621088aa82c7)) (q (w 0x1b1a5ddc6cd1535 0x1a925edc15702b6 0x300e1b883ab05fa 0x30761b38a791869) (w 0x307e0ac815d0d89 0x30c62b1855f079d 0xcb41d54c338b0e 0x126c5164c4d86c2))) (q (q (w 0x262620c8988945b 0x3156008800f10b1 0x9e013829d163d 0x30ea14ec00b18a9) (w 0xe844414b1f8b22 0x315604f846e9877 0x20da62bc44b0bd1 0x29b41d64c599876)) (q (w 0x3bc2974a6d8d4e 0xe3c35a4c5b8a6a 0x228c1cd883698bb 0x318611785b098bf) (w 0x220a631c9e90a3d 0xe1414e42c18582 0x3840d143858712 0xa2c35b40e1833e))))) (q (q (q (q (w 0x92411b4c65850e 0x642ca8b8898cf 0x21644dd8c529713 0xb9c32e864898a7) (w 0x1a3e34786a085cf 0x66c0ce828d00e9 0x39c54f885880eb 0xcdc19e829c98d3)) (q (w 0x31b60a981aa98d7 0x204a637c3db079d 0x25423641d783ae 0x154c299409587ca) (w 0x30262258c0898e3 0x8941438237054d 0x26c42804c738726 0x11042534c7589f6))) (q (q (w 0x29e653c83ac98ef 0x2b0263cc0e90425 0x2b0629b853509be 0x191c63dc30b05d9) (w 0x13043274c7d8c9e 0x191c185864e98ff 0xbb43274c818982 0x30d2641c4c11902)) (q (w 0x14c25ddc2b51776 0x92411a4c85885a 0xf74643c5af0b6a 0x17ac4ec85e29913) (w 0x322e1f185b493b3 0x11bc23583ff1581 0x323e1ee83ce991b 0x160a648c3e3190d)))) (q (q (q (w 0x15b22b8ca9b0ae2 0x160e35a86b3089e 0x16dc3288a6f0c39 0x1402537c69d0d32) (w 0x10042804c9387c6 0xc341dc8344992b 0x2f9a1dcc69904a2 0x16f42d84be788e2)) (q (w 0xb6c1b5834c992f 0x16342af817e9933 0x32762e3862a9937 0x1e0c30283810d65) (w 0x1a641288885060a 0x1964324864701e2 0x179422285ea993f 0x328e23d86209943))) (q (q (w 0x1f62584c4771611 0x329646f883b0396 0x245a653c6010bc9 0x12654c8ab0cfe) (w 0x3c44428cab873a 0x32b634c86490c8e 0x32be007800b0e81 0x14a629484df0999)) (q (w 0x44005800f0e55 0x3c00888609963 0x112c30b4cb38016 0xd1a30bc62d0c62) (w 0xfaa1a3c247060a 0x16542da4cb597de 0x32e62ca85b0996f 0x50a65dc4df0991)))))) (q (q (q (q (q (w 0x12044874037806e 0x15044184cbd88f2 0x14544014cbf8a7e 0x2b243184cc1926a) (w 0x1b243c3822a9987 0x3316208845a8d93 0x24da663c41108b9 0x32fe65f88230a92)) (q (w 0x33262c58acb0ae5 0x5fa665c6590d65 0x282c3934ccd8cb6 0x333e22786148e4f) (w 0x15ca58ec6511639 0x2942668c3c90796 0x17bc4244a51997e 0x1acc66786b4997f))) (q (q (w 0x13fc5968124999f 0x126424f83ce99a7 0x335e1428cb099ab 0x11244fc85530ad9) (w 0x329a66cc4e51772 0x5bc29a4cdb84be 0x337e1e684a699bb 0x15fa670c67f106d)) (q (w 0x20cc2c34ce388ee 0x339e01d814299cb 0x2ffe1e58ac917fd 0x117c1fe80150065) (w 0x5623c80b10b02 0xce2fe8ba70f49 0x2c63598cd90d6d 0x13ea5d3c5bd0c59)))) (q (q (q (w 0x1840bd4cd98b52 0x262e2e4898a99d3 0x20da675cac90b0d 0x33be4268ced8cf2) (w 0x1ac2678c66304a1 0x10442914cf38cca 0x33de25083ce99eb 0x20d267cc5bd108d)) (q (w 0x241f64cfb84be 0x32b267ec4cd1782 0x14fc4214cff8b2a 0xbb400689d89a03) (w 0x19741348cb1045e 0x340e2ca86470c9e 0x17142d8822f1069 0x165432e8d059962))) (q (q (w 0x642ca8c089a0f 0x327c5c44c09884a 0x3c439584251812 0x16546838649166a) (w 0x10646284c0987ce 0xa1413180190e56 0x98e1ed83e71812 0x10941e784bf0e55)) (q (w 0x165413185eb1942 0x16c2131c3db07ce 0x340c6588c098b8a 0x328420c80190c0e) (w 0x191c32d865d079e 0xf6c1f3859504c6 0x181e133883484c7 0x98e1f182631421))))) (q (q (q (q (w 0x1322508ccfb1961 0x1caa1f5c3eb0012 0xfaa628c3e9098a 0x1caa1f5c3cf083a) (w 0x2fe65fc84c7084e 0x341267dc39d1819 0x2fe400c85eb050a 0x98c2ca83c907c2)) (q (w 0xf86509865d0cb6 0x328400c85c519ad 0xf841e783eb1382 0x196c131859518a2) (w 0x340a1f0ca130cba 0x32c42e285b1005e 0x284c2ca8019050a 0x8bc134826a87d7))) (q (q (w 0x32c42e285b1005e 0x1d5a628ca130b2a 0x6844b888130c7e 0x161c07680e3108a) (w 0xb6441f83d10e56 0x68400482ec8343 0x314414182611072 0x111c421835d1096)) (q (w 0x10742208443088a 0xf3c65083eb081a 0x284c32e865b04c6 0x28020d0c5950c9e) (w 0x21441f081a107ba 0x98607882ec8343 0x284c2ca81a11959 0xf862ca8c9e8343)))) (q (q (q (w 0x170c1f5c39d182d 0xbb41348ca1079e 0x1c2ca865b0cba 0x284c1f081a1001a) (w 0x9a65098595195a 0x32841e783dd17f1 0x68400382630bd6 0x21cc3278a1307c2)) (q (w 0x684303859504d2 0xf3a0d0ca1307c2 0x321a131c5ff0b7e 0x6842ca800704ce) (w 0x3c4119872a84d3 0xb9c323864904d6 0x16d41148a130cba 0x284413481a10b2a))) (q (q (w 0x26442ca85b50492 0xf8450942698342 0x8a41ce82ec85cf 0x19ac3248447906a) (w 0x16d412485cf0796 0x186411481a11322 0x9a42f282e71942 0x111c43946078b2a)) (q (w 0x186430385c3079e 0x32842f281a11322 0xb9e173859504d2 0x264417385bd1425) (w 0xba443942e78342 0x92465382631962 0x17940d089910b6a 0x98e173859504d2))))))) (q (q (q (q (q (q (w 0x111e1e5865b1341 0x2d8c303c5c3079d 0x191c6588605088e 0x16d412480f105d2) (w 0x32842f281a11322 0x98c173859504d2 0x32c4302866a85cf 0x8a43308618888f)) (q (w 0x21cc1e785c3088e 0x328413182e70c92 0x16d412482690bca 0x6862ca81a11322) (w 0x11aa131c0610301 0x26c23542698842 0x10142e742e78926 0x14242868804888f))) (q (q (w 0x203c28589428a13 0x145440045098a12 0x3c4177450b9232 0x2492177c30b0c86) (w 0x2572284c5090a16 0x3bc27f450b8822 0x13ec2008b3e8a1b 0x157430a86b88c7f)) (q (w 0x19f467c4615879a 0x31ea335c8371426 0x12e427f864701d2 0x68442646b990e6) (w 0x172430b4835908e 0x18ce0dd86329423 0x2fe627d84010d39 0x26e43e781e11089)))) (q (q (q (w 0xb3c164829c9373 0x22d423b88a6982f 0xb1c166829c98a3 0x32c62a8858a98f7) (w 0x52262bc44118ad 0xe644414cd781f2 0xc340d9819899f3 0x340e07c8cd70286)) (q (w 0x341608b811b10b1 0x114c03783930d6d 0x164e14585929a0f 0x2902294c0ef0a51) (w 0x26e46524a418136 0x1e0e00887829373 0x1eba3adc3c10eb5 0x89450847af8b46))) (q (q (w 0x32960f18d029423 0x341a3e8c3c90fa1 0x159c5de407180e2 0x18e61b78638977b) (w 0x222038c45100e1 0x20c2044c6c10dba 0x2ea236ec9450382 0x240bd4ba9804a)) (q (w 0xb146614d03800e 0x34261ba8a5e9a0f 0x1dee4c885950ef5 0x319a685c4211919) (w 0x15f2633c02f0b5a 0x11e43f74d0d93b6 0x10445434d0f922a 0x344e220842a9a23))))) (q (q (q (q (w 0x1ddc68aca0b151d 0x3466256864e9a2f 0x16c62d88bef0b9d 0x241a5c8cb910b75) (w 0x1caa68dc7e308f6 0x309a68ec0a3013e 0x328430c4c2786de 0x443a14d1f8bca)) (q (w 0x16d2690c00b001e 0x10442924cb5996a 0x34964f786a49a47 0x114c03b4d27974a) (w 0x3c008821488a7 0x441074d298016 0x19a627086689a57 0x34b63f5847b1221))) (q (q (w 0x123e2e68405091d 0x2cb2697c4c10c8d 0x345c6714d318982 0x34ce08286c69a2f) (w 0x1a625b7c42716dd 0x101434e4d3596ba 0x347c14585e49a6f 0x148458e86a49a73)) (q (w 0x2d062108b40963b 0x34ee42681a11091 0x34f602f80631531 0x1ad269fc3a10fed) (w 0x2c1084ae395c6 0x2c4314d418022 0x18b2431c011001e 0x1a726a1c6970d56)))) (q (q (q (w 0x2c43174d458b92 0x1a6433183cf0c12 0x1a5a6a3c69d0b8e 0x208a6a4c6b30c4a) (w 0x35246a34d4b82a2 0x35362de8c0c9a93 0x35141cc8c451a91 0x2c4a622cd470592)) (q (w 0xe1c1c58b138732 0x10444944d45988a 0x57c6a54d47920e 0xb3c2e48d429a93) (w 0x162a622cc451a8a 0x104456c4d4393f2 0xce43058b129a8b 0x2c4a6a5cc45067e))) (q (q (w 0xcfe622833f0672 0x2c8a558cab11659 0xb24622862d0d26 0xcfe6a5833f0716) (w 0x20021c5c67d12a5 0x21ba4a9c113020e 0x2c4e00780110016 0x2c8e0aa815f1025)) (q (w 0x254c3fc81091151 0x70c0e387e28213 0x44005873c988b 0x446574d4b801e) (w 0x353e24a8630995f 0x25aa6a8c40112d5 0x108c31f4d5387fe 0x192c2d480e90426)))))) (q (q (q (q (q (w 0x13944198d3112d6 0x1ea454c8d51079e 0x354626085331552 0xeaa6aac1510c65) (w 0x1c7a6abc327038a 0xcec092471f8b8a 0x28726acc00d000e 0x1bc2b54d5b8bda)) (q (w 0x1ec26aec19d0332 0xbdc17286570e2a 0x19e433f89228e2b 0x357e00682ec8f63) (w 0x349e1ba85431a4d 0x148a6b0c0e909fd 0xa2c06345a78b4e 0x31c3ef4d638522))) (q (q (w 0x2be0dc8471015e 0x1eba23ec47d0be9 0xeac2a3854505fa 0x17d62f78a8f0d46) (w 0x35962a385450e89 0x17aa580c6511601 0x14445884d67884e 0x194c32a86c89623)) (q (w 0x1b261198a4e8cab 0x1cea527cc4b0f0d 0x151c2a2863708fe 0x292c54786a31536) (w 0xeb439787331416 0x186c1fd85808c6f 0x17bc31b447f88fe 0x1a3e347857a8c6f)))) (q (q (q (w 0x662057c07b015d 0x165448e473b80d2 0x17ea6b4c67d0f62 0x1e6c41045fb887a) (w 0x14e429f8549122e 0x35b62108c5a9ad7 0x2cc24ebcb3113ad 0x1a346864d6f8842)) (q (w 0x34363528a5f0f8a 0x3434344868717c9 0x56e0ad86ba97cb 0x1922686c5bd0d2d) (w 0x35c648f88a91ad2 0x1654604c22f1811 0x35d633e891c9ae7 0x26dc32e88671ae6))) (q (q (w 0x247c12f88a91ae2 0x185a12fc8a90f62 0x24845158ba7050a 0x2cd44904d718b4a) (w 0x1ef423f85f49aef 0x1e3c39b89db0f3e 0x17bc2eb87970f2a 0x23c40e68d770beb)) (q (w 0xa5c6b84d7784a6 0x35ee0f9858a9af3 0x20040a885391042 0x1ef46ab8351151e) (w 0x1e5c3c787370da2 0x24646bc85ef0bae 0x165c4db86731aee 0x1a7c45486490b22))))) (q (q (q (q (w 0x94c42088db06ce 0x18d4461825f0ba2 0xafc15d88668f2f 0x35c64908d711aef) (w 0xc5c1158a4f137d 0x1e3c1a68c990bae 0x1f1c3de87370da2 0x24746b885ef0d46)) (q (w 0x19444db867d0cba 0x22a4432891b0f2e 0x94c46d83670d3e 0x18d4461825f0ba2) (w 0x275a12fc8a90f62 0x14e46b5853502de 0x17a22ebc53f122e 0x11823cbc5ff0832))) (q (q (w 0xc841d5845b015e 0x1a7439b8a1f07a2 0xa4414589031322 0x2c6c2e187c70f7a) (w 0x10341e786a310ce 0x35cc328865d0bda 0x32842f285eb10e6 0x19f46b4891d195a)) (q (w 0x236c1b388a9136e 0x124c2c640af923e 0x293e3d888a893af 0x157c66a40af815e) (w 0x208464cc58d0b16 0x35d44544d718fbe 0xd742228a449aeb 0x20842de869f0bae)))) (q (q (q (w 0x2adc1c145d78a92 0x175e0e6897f0bae 0x151c2a2853f0e99 0x2a3c57785f508fe) (w 0x115c2eb89210bde 0x18d42e8891b11e2 0x35dc5d345f5839a 0x194432e86a30bda)) (q (w 0x2ae4351474d966a 0x1d3449085ef015a 0x17bc53986489573 0x175c2fa89210b22) (w 0x292c4ed8ab91206 0x1ccc39a878f1416 0x26dc339872d0e5e 0x22a448c81cd0756))) (q (q (w 0x6e42c64a738ba2 0x35e632e8b349aef 0x330c15f82bb10ce 0x161a6bec5bd156e) (w 0x1cbc5058a8f0a72 0x35fe1b38d770756 0x1ccc5258a910c35 0x11c42f783670756)) (q (w 0x7240df8d708c37 0x26dc6bf861b0372 0x158c01d83ce8c37 0x3354036858f0196) (w 0x2c5c3ef882110ce 0x6e40e481bf0552 0x355c1d589bf1002 0x197435187c70e6e)))))))) (q (q (q (q (q (q (q (w 0x17bc30d86510cb6 0x29cc4db8d7d1242 0x163e42083671152 0x2bba30dc5bd0d39) (w 0x2c3c23e822b082a 0x1245c887870e9e 0x6a423f82ad1896 0x276c1d68983035a)) (q (w 0x1cdc37e878f1496 0x1f1c3de87c30f8a 0x17bc34c86510d46 0x73418d861b1242) (w 0xd9c432891b1232 0xca419085a50c6a 0x2c9a20ac323064a 0x29bc15a87df19aa))) (q (q (w 0x1a7432d8a2b0bde 0xc9c40084150d32 0x16942c783211406 0x236c1b388a91aea) (w 0x97c3d880af1082 0x2462057c8c31152 0x7340e481bf1ae2 0xad4651425f8372)) (q (w 0x193c43984c8882b 0x2be1d080ae88fb 0x163e256865116c9 0x10cc26883f70f5d) (w 0x1a942bf857d05b6 0x1dd41a78aff0a42 0x25e43908a231416 0x2c723a7c53f0dea)))) (q (q (q (w 0x1eba4dfca0b1446 0x1a9421c83f709ba 0x15f4353857f030e 0x27b40d74a2b8a92) (w 0xce434c4a6f86a2 0xe640574a738cba 0x2a340c5899e815f 0x62e21085eb0c8a)) (q (w 0x51466b801f024d 0x7e1748309060a 0xc9419182ab14d5 0x6a41d583ad021a) (w 0x1fc03e86fb0e5a 0xd3c56d8725132e 0x32c448b430986ce 0x32643ef830902be))) (q (q (w 0x2a46432891b11e2 0x1d3448f8d691a71 0x19f448e869f1572 0x17d431b89208e9b) (w 0x240c0c5891f0bae 0x26dc33e891d0e9a 0x246c47889190ce6 0x282c396878f1152)) (q (w 0x276c3998a4b0e5e 0x6e415483ad0e6a 0x8a468682d68317 0x2214177891d044e) (w 0x14cc4db867d05da 0x62c2a881f70f36 0x54412989171042 0xd3c1a6814b02be))))) (q (q (q (q (w 0xaa41d6872d132e 0xd9c05782d91152 0x6e4461884111b6 0xb5e08886ba8317) (w 0x14cc44282ef1a19 0x230c3b485391ad6 0xbbc6b58c7c8baf 0x276c6b48cad0afe)) (q (w 0xeb45dd8735123e 0x175c49082b50902 0x245c4db867d123a 0x1f7c184814b02be) (w 0x23c40f981ef1232 0xb6445488651236 0x6e44618367015e 0x17d612982a68613))) (q (q (w 0xc7c1a6807b045a 0x25e438c8997035a 0x4241938d570e5a 0x8b61b388a91002) (w 0x2484352853919d5 0x1a6415a86510cb6 0x28ac48c81fd0fbe 0xc8450183290646)) (q (w 0x1cb43de83ab075a 0x1c944cb86ef13b6 0xc244108151069e 0x23c40dc818b045a) (w 0xd9c05782d91152 0x230c31a884111b6 0x247c31b8aee8317 0x2484646840d0842)))) (q (q (q (w 0x247448185d7053e 0x23c44db867d0e9a 0x282c3c788a91236 0x52c3998a4b0e5e) (w 0x57c48b834d04a6 0xeb43968997069e 0x2bc16c83670552 0x32c448c43099186)) (q (w 0x54448b88210612 0x1cb44cb834f02be 0x2bc16c82a9075a 0x247a184c8c306ce) (w 0x2ae430f82531ab6 0x265c5058a4b069a 0xeb4396872f0e66 0x1aea2ebc47706ce))) (q (q (w 0xc6c1d54637810e 0x265c38cc9830e5a 0xd9c0af834f0e9e 0x7c176474d8ce6) (w 0x230c3b48d6b0e9f 0x32b41778a8c9573 0x2eec481891f1ad2 0x26dc15a84810bae)) (q (w 0x1d3448b867d123a 0x22a405782d90c6a 0x301a177c8f11186 0x38c3cd81430076) (w 0x1f7c00f82ed01d2 0x18d43a6891705de 0x22a405782d91082 0x1d3a00fc8f11186)))))) (q (q (q (q (q (w 0x2482071c0af01da 0x2474071801f1572 0x2bc45489b70cfa 0x210200fc8db0316) (w 0x1bec38c40e39522 0x57c1a78725132e 0x28aa177c841122e 0x276c39687bd1806)) (q (w 0xd3c39289970dde 0x19cc41081510a92 0xb6445488f1003e 0x210446d8367015e) (w 0x2d7200fc8c30c6a 0x280c2c586990a72 0x1cb43de83ab0642 0x20840a8834f132e))) (q (q (w 0x22a400f891901c6 0x236c1b380af05b2 0x97c0c588c31082 0x8b200fc84111b6) (w 0x7c40081c50612 0x2bc16c88c30316 0x22a43d8884111b6 0x2be15483ac803f)) (q (w 0x29a200fc3a1003d 0x1374067801707ee 0x15fc352843b008e 0x61c0d581a90afa) (w 0x1bec4ed87bd0312 0xd3c39289970dde 0x38e1b781510a92 0x62e0af853f17e9)))) (q (q (q (w 0x219a00fc399003d 0x2492116c38f0722 0x2d344db43098ce6 0x1c6632c89b68baf) (w 0x332c4db474d8d6a 0x219e5e885528e9f 0x322184c6590611 0x175448f49038076)) (q (w 0x17b42c8840d0bb6 0x57c29a8916924b 0xc741a74a2b8296 0x249451581a9132e) (w 0xeac39689790f1e 0x1c6432486b106be 0x2a4642088db1152 0x2a44190899b1405))) (q (q (w 0x132407581429523 0x6440cb803d0c96 0x156c2b38bb90d5a 0x260a01ec22d1522) (w 0x6463b886fd063a 0x148425687190c95 0x57c45482ef0322 0x65e46d8841122e)) (q (w 0x19f434a85c31239 0x1d3a177c8a9136e 0x1d345dc82ef0d52 0x7c49388c3007a) (w 0x192449286b0807b 0x1e3c0d48a2b0612 0x1d32177c72d12f2 0x4241778d5706be))))) (q (q (q (q (w 0x210449388a91002 0x1422177c8c3003e 0x14842be84ad139e 0x1bd44bc8a230eea) (w 0x245c48c815f1306 0xbbc29c855b0aca 0x236c461803d0212 0xf600f89271082)) (q (w 0xe4c1868699136d 0x249c3a686b1051e 0x1aac2eb42ef803e 0x7c493874d05de) (w 0x10ec53442ef807a 0x434088804709b2 0x6240c3857f0afa 0x1bb44ed8af90356))) (q (q (w 0x1cb4397873512f2 0x1a64501430982a2 0xfc418483ab0642 0x23c448c81970aa6) (w 0x210445488651236 0x65e29c88db06ca 0x1dc43688191069d 0x65c2a7891712da)) (q (w 0xd94454864b095a 0x14e4420815111b6 0x7c49382ef0e32 0xf6461803d1042) (w 0xc2c35a4191949e 0x9441164197860e 0x293c4db86590d6a 0x2ad2116c01f124e)))) (q (q (q (w 0x19645a686b5051e 0x249c1168a4f136a 0x248a0c8c01f0322 0x230c16c82e1007a) (w 0x1dcc6aa403d9152 0x10cc534422d82a2 0x44402682ef89a2 0x14842be857f021a)) (q (w 0x276c4c189ab16c2 0xd3c39286fb16da 0x245c1f8891902be 0x23c42ad8bb90aca) (w 0x14e442088651236 0x10ee0a88a648613 0x43408880470d75 0x1b0c0a88af90356))) (q (q (w 0x1bbc37d818904f2 0xc94191834f0e4a 0x246c47883ad0756 0x14e446d88a910ca) (w 0x171c661404782a2 0x208421d804684f3 0x11e42088a90612 0x434088804b05dd)) (q (w 0x2d84290857d0afe 0x276c0d481ab06a6 0x1cd44bc899713ce 0x2d82177c15f0e5a) (w 0x12c026835313d6 0x6ac08681110d76 0x145a025c15f0352 0x1dd4290857d095e))))))) (q (q (q (q (q (q (w 0x12c37a89791446 0x87438b899b1246 0x280c19483250d86 0x219448d88f10642) (w 0x57c1f881291152 0x1284481404d91b6 0xacc3ef892103de 0x12c03d86c30562)) (q (w 0x219448d88f10356 0x120a025c2a902be 0x1d6412d82b10822 0x1c04386821d1896) (w 0x134421987390e8a 0x14842be857f00a2 0x288c3ba835316c2 0x12c37a89790e42))) (q (q (w 0x57c177804d075e 0x159448b83f11232 0xd84410855b1772 0x23c4023836306ca) (w 0x236c45488651236 0x8f2023c5391082 0xc7c2be836309a2 0x31341d784330a42)) (q (w 0x288c36587751aae 0x1bdc4bc82ef17ea 0x57c4c18ad90dea 0x159448b83f11232) (w 0x246c478855b1772 0x12e193853910ca 0x12c41083650459 0x64402388010212)))) (q (q (q (w 0x249c45488c3007a 0x97c42088db003e 0x1ad200fc8db1082 0xc5c1a7403d8cb2) (w 0x7a025c3ab008f 0x56a00fc3990742 0x43416b404d82ae 0x7e00f888c80a3)) (q (w 0x2a220adc6630705 0xfe42dd419195ba 0x9dc13e861f0c3a 0x8f62fe862e845b) (w 0x26fa12dc1091081 0x57c4fd853f02be 0xb5e2088b6084ef 0xbbe38087650a2d))) (q (q (w 0xc26140828b0bd1 0x18bc318860d1835 0xd4e24d8cf6863f 0x1b406343f9863e) (w 0x16fc25086308867 0x120e2e1869c8877 0x223224dc1fd0b15 0x24d2250c8410742)) (q (w 0xa72257c9690a7e 0x26521bdc37b06fe 0xdfe581857d09e6 0xdfc27684f116f9) (w 0x136629f86a486ff 0x142632186451959 0x145e1478287174d 0x32f43ee84770fd1))))) (q (q (q (q (w 0x18362e285b28baf 0x191633f867b1161 0x160429f84791209 0xccc3fc46ad8afa) (w 0xcac3fe433394ee 0x42c3f9432b94ee 0x3502085c4eb0212 0xcec34c46cb801e)) (q (w 0x2c4a38bc6650e1b 0x1e0a1bec38106fa 0x1f5238cc2cb05a2 0x17a23a6c7ed0652) (w 0x104457f474f884e 0x1fbc29f87e08eb3 0x1dce68088508ecb 0xcd21bfc15f06fd))) (q (q (w 0x55440f47dd8e3a 0x19cc41747df920a 0x1b5c00a4801902e 0x1a9421c85f8802b) (w 0xb2c21944398d42 0xc2e18587828867 0x17e600380090301 0x228236bc35f0525)) (q (w 0x1bc0cd482182be 0x219633186989083 0x98e22a80e104c5 0x22362aa80fb0335) (w 0x18c2454c0f90281 0x1b8c08a48c38b82 0x1c84396804a9207 0x332a025c6f512f2)))) (q (q (q (w 0x15e248bc6050722 0x98c0cf45798e5a 0x24666a3893c84c7 0x36436086e902c1) (w 0x58667188b481b3 0x1b0633e86791069 0x104e29184130a41 0x1ba619d865d0d31)) (q (w 0x20d648685ef121d 0x244a486c9dd19c5 0x52248dc8a70652 0x2814493491d81f6) (w 0x24963228d749247 0x249e427866f108d 0x26561ca828d0335 0x191c32480f11109))) (q (q (w 0x273e3e386a4936b 0x206a4eecc7706b9 0x197434b437986f2 0x280e0e0881a8d2f) (w 0x2bca502c60906b9 0xa043654a2b8a82 0x1d02527c24d0503 0x2c00780110cf2)) (q (w 0x19d44584a69853a 0xe2c45b4a778cf2 0x4423e438b94ee 0x1c6c6364a918f06) (w 0x19cc4554ab58a82 0x72c3e64ab9926a 0x1e0c23e4af38382 0x1b7636e885088fb)))))) (q (q (q (q (q (w 0x2c0e45d867312d1 0x75e57981d70f9d 0x18ba579c1c115f1 0x1b0441b47278e4e) (w 0x2c7633988d28d83 0x6f44124b5d9142 0x7340e387fc96cb 0x7340ef87f296db)) (q (w 0x22d4339896096fb 0x1fe433e880697a3 0x44694847c98db 0x1ffc28a891288fb) (w 0x1fb428a87ca9947 0x15f42bf8ca308f2 0x204428a89689947 0x15f429f8d0e9963))) (q (q (w 0x14fc6584cbd8b02 0x1fca658ccbd1946 0x1f2a65ec1cb03ba 0x32f665e87cf038e) (w 0x33de48a88350d4d 0x7d60fa82c70775 0x1ab2680c7831435 0x32c43b289371982)) (q (w 0xe240fa46ad9946 0x23540af893683eb 0x32c6224856a9947 0x3306465866f11a5) (w 0x1faa1c4c38917b9 0x27925eec91108f2 0x13845e049e5884a 0x34aa686c3e30ede)))) (q (q (q (w 0x2e32695c00f0016 0xe241dd4d3987ba 0x260c411438983e2 0x8442f54d4195f2) (w 0x35a654789309ab7 0x184c308844b1ac5 0x24b433789348c23 0x358e337895a8c27)) (q (w 0x3472229c29108a5 0x157452640a5814a 0x167e2cf8b90949b 0x9e2106c20d0ca9) (w 0x16842fd42798796 0x17ee0f78c988b43 0x8b2071c1c101c5 0x82c561422d8436))) (q (q (w 0x195632f8a4c8417 0xfe2106c5a30419 0x70455a43f98596 0x2ad61e58cde949b) (w 0x24f2365c2850d95 0x5544184ac38bde 0x23142a188189723 0x34760e187cc99bf)) (q (w 0x20c257dcafb0fe5 0x20aa6b5c8510376 0x34726b8c84b0376 0x24b268ecafb0376) (w 0x21126bac82702aa 0x75e0eb87e316ca 0x2e325b2cd711015 0x13042994d7187a2))))) (q (q (q (q (w 0x17a414c846a9afb 0xd3c592896c9aff 0x14ba592c99713ce 0xdbc3dd4d818982) (w 0x20340dd882c8f77 0x2b1e5638cd49b07 0x323a5f0cbe1079d 0x309a6c2c5011596)) (q (w 0x20cc5b14c278a86 0x204c0e787ce9b0f 0x33d20e7cd1d15f6 0x5542a08ce313d2) (w 0x2c8c6a4884295f7 0x36260aa8cf49a3b 0x362e4238af9104d 0x11b26c6c0e70421))) (q (q (w 0x84468f4a419482 0x2db45be883a9a3f 0x363e23b8cc496fb 0x20ea39dc1ef0e75) (w 0x99c6b34a039406 0x364625c864a9acf 0x204a6c9c1ef0331 0x280e50181d9039a)) (q (w 0x365646c81cd107d 0x211a6cbc55b0a65 0x1caa6ccc8e3039a 0x30a430c861039a) (w 0x1d9c6624d9b8076 0x36760f780c68ecf 0x2cba031c06317f5 0x1abc4334b2f881a)))) (q (q (q (w 0x219e1548c348d5f 0x125fdc38308cd 0xc341c94d9f8742 0x3b4077864e9b43) (w 0x3696419856a9b47 0x369e390836704ed 0x2b8e57183930d69 0x11b26c8c65f1b21)) (q (w 0x196c55e4da980ba 0x36b65ea817e9b57 0x50a6d7c41f0a5d 0x10041f64db189c6) (w 0x31d410a8c8a9b67 0x2b926dac3e3102a 0x1eec4604daf9b5e 0x14ba6dbc83f103e))) (q (q (w 0x5fa6dccae5084e 0x39c6424dbb896e 0xe640024c85801a 0x42e085825a9b7b) (w 0x26744fb84251b69 0xa6c010823484b7 0x18c42d9840b148e 0x149c5c340218b7e)) (q (w 0x36fe1ec89f88a4f 0x20cc5b189af170d 0x4dc4cd8cd09b83 0x11ec5dd4dc383e6) (w 0x229c45987d51142 0x225a6e2c8b51176 0x88468f4dc78242 0x37261ef84fc9a3f)))))))))) (q (q (q (q (w 0x1da68fc2151a3d 0x1de06180c90512 0x25aa144c375151d 0x194452f4dcb991e) (w 0x373634e86950642 0x1a641288abb0c91 0x1f5420a88b49b9f 0xa2446a4dd1914e)) (q (w 0xa2640c88cd119e 0x2adc6e9c4b9167d 0x199c1a2869c9bab 0x375e59a8b550b7a) (w 0xea26ecc3ff09f5 0x2eec45043a98d9a 0x52c1a746cd8faa 0x22d41ea88a09bb7))) (q (q (w 0xc3c07f4ddd9176 0x178a07fc143028e 0x19cc4594ddf8896 0x1d9e3b38cf49bc3) (w 0x24da195c32b1145 0x378e4ae891519ea 0x10a25c8cb91126d 0x35a449744298886)) (q (w 0x288c6f185211ad3 0x8fc37f4de59416 0x300c13885a30eba 0x1a9426984b5186a) (w 0x94280475d8756 0x17bc68840298052 0x239446c88ed1a23 0x379e473881b11ba)))) (q (q (q (w 0x21244098d111095 0x1d726f4c843107e 0x28e4536475d81b6 0x25e439686f51416) (w 0x7240df87cc94db 0x1ffc68888028f9b 0x37a40dd8b651012 0x34460af85209013)) (q (w 0xad408383271871 0x7dc45e87fb0fae 0x30e60dc81f903e6 0x37ae489866f1215) (w 0x37b64c1876b1a21 0x40425689270c26 0x32542e385bf09f6 0x16145758c310802))) (q (w 0x2b242c685390372 0x171c66045bf8abe 0x157c5648bff15d6 0x1ab450c46139862) (w 0x1ab661a873513b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,4371425231985412696714233838344356115507191822),(12,1094504467595583690),(13,127242025229758921382625287),(15,14362820694),(16,1085494517749588166),(19,11879637135),(20,14429577351),(25,1139543212648267957),(27,7416311777694326096007),(30,1139547611231649980),(35,11584825526706659319834),(37,86742825904327642453377050),(38,117570471193471488694116358),(40,117570471175457090184601610),(49,114363102224523),(56,76472122120488911333630093),(58,544755278406032920444406988938),(59,515044717463179285298995609736),(68,193138594659002634868287946758),(74,968388282986668167),(75,87420906364982),(76,136904768495777),(78,1058459725644046478),(80,136355885326525),(82,932341339932188702),(86,111225787599529900205940815),(87,1441249191900184608),(88,1139540462124204220),(108,1683603422718953213516427619811334),(110,127242468005662085500534803),(112,8117414157133615882380),(113,2535548817783202240660741470543901),(127,64078972100324597892792456),(132,117657944973335),(133,963857191876878359),(152,133605763907758),(173,9335174032310597722319),(176,106394327000142494650777632),(177,716158662817660982),(180,707150362641645626),(184,1094495120404373705),(190,981886983952629915),(191,123709286916303),(197,309514329630138465305336471574),(200,1085497268072161446),(203,139102986346675),(208,1094503917570736158),(231,711654513233231905),(235,1008893188419747873),(250,869295894763380881),(261,2028404386284037923462673126735878),(262,37783396502000237560561704),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194621209362531),(278,111234457600773039487164461),(282,95668787273862),(283,126455112851590),(284,126455515504774),(286,1139543212648169648),(296,16712106153),(300,1342104577746755594),(301,1058472920455184591),(303,963817603619627039),(304,116010960453811),(305,321263112565330333312722423503567937839244),(306,1062978718233223343),(308,1058466322915647630),(309,837765199746654346),(310,1053944578930204810),(315,8458542304514273450104985848602655),(316,1121528813467541680),(320,98967926169768),(324,7707939643711617683618049972248634),(334,98967590600758),(352,106114751537206),(361,9298244509318241714379),(363,104576031414278396255363103),(370,11289920813158069854226),(371,1013423729169260689),(374,102266662445202),(375,2434136767347830231678982132613144),(381,212523165492200682788326650029407069528578917757329434),(384,517249969341432039186687935647780430217282),(385,128150416794022560659816468),(388,129206173704365),(389,134702188298408),(399,9187564032779745624237),(405,1116998270905221177),(409,136349642924089),(415,139104932995265),(419,1116998273120755879),(421,109411771653769707727052827),(425,132505379938449),(427,12802603372845937917984),(430,1121528814205984976),(444,7084400972808057208860),(445,851283145185796150),(446,9335061411529963667552),(447,29319845736439718850330655),(449,132505379938511),(450,869298643206905910),(452,58337459990950886725853323),(453,1982694),(454,3121505),(468,1661864000654606384),(476,1121530460318736536),(482,12416606363),(483,1950162546862784544),(489,16617114724944771795730637837180223498),(490,309519165813032273038830600224),(491,12027736550504451858438),(496,1139547611231772903),(501,1121523866068074683),(508,1121528812594897041),(521,57491443542417847953778846112267059206),(522,13577312602188029632529),(532,1053963823470985419),(537,72845455256526777952116878),(540,517249969260297448407461202620828797698114),(541,1085494517279621265),(547,1117024664621293736),(553,130302598029450),(574,8966099522201434030248),(575,111234162421339913628229664),(577,136904701452472),(578,1878069771875614780),(580,2434178864865468816020628893401122),(583,8855486620551492485288),(589,123709823328401),(592,14362001438),(597,1121529913046376658),(599,9298276025712023183453),(602,12470512451469814947858),(613,8929215044004330725581),(620,14020088509750865256508),(644,136905506840755),(645,9298212923638247186507),(646,118207903088787),(651,1121528813870096557),(659,76171182131347190670123219),(660,133055739748507),(662,1139544311153000629),(681,139103053766856),(695,1135030266232520860),(696,2535581007247682056356713288040480),(700,1855580357618237472),(705,76473561110659443088392348),(711,74054491540395679445123098),(713,130307833077937),(715,15705358563),(716,16242229475),(717,16242262243),(718,1090000867430719627),(719,297137347494716228791800496162),(720,307042076882487431396084695084),(723,27808651491857247890653210),(728,9150666051479267508390),(732,13577348635934797078569),(733,13282196222757367775272),(735,41875570507363278666396168736751198267),(741,136905573867689),(747,1080977169931051089),(755,8670987641972487217325),(762,792729752825872427),(764,981886983952621703),(765,123705595469969),(771,1121524415823773900),(774,1121523314097201318),(776,76171182140358783877128334),(777,623994626214553097877681578042),(778,626471413208890032881357258924),(779,9298244509318241452204),(781,136905372786872),(793,10551785325185745502233),(795,963141229284086599958348816394),(796,4612203982417885093917),(799,1049465171444646094),(802,1884247),(810,76473524289237686672859340),(811,13724918087124272185396),(820,1135041812513841332),(821,132506788806686),(832,14462787848422581518390),(839,7708187196958688130282974519984208),(840,1020099166546597742856454406176),(843,1121529913448792245),(854,2810231492345650044137737355370592139387207712),(855,9335137990317962666160),(860,1094498968695120058),(861,14351864145614343323654),(862,8486466158039661658246),(863,14499438098204019736582),(864,15771877406),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,1040455772629491847),(869,130304208887976),(870,3772884750793626197420324711481376),(871,15828423431101860151328),(872,3547451),(873,37782916774058281973399612),(874,14499591230488700059682),(875,8707655931444491026493),(876,3350793),(877,3318029),(878,9298167906338033598497),(879,3481873),(880,262473513392650549699564290058),(882,3449113),(883,3547417),(884,136905506594969),(886,3416349),(887,3514653),(888,3547421),(889,3023135),(893,3514655),(894,3547423),(895,14794739135668052885538),(896,14499591248083033849922),(897,3187015),(898,3219811),(899,130306826453197),(900,990912324880752787),(901,127008022716551),(902,136905573703833),(903,3350827),(904,3186995),(906,36272091640008663909163026),(907,139104932503705),(908,1085466478256726161),(909,1292586425543950368),(911,136904701386921),(912,3416379),(915,126039408962314107372666940),(916,3350845),(917,711649014735487006),(923,3547457),(924,14942313105852063088706),(925,56825306493165181198278795),(926,1035908187906162790),(927,9039999100585275711690),(928,1089951383434608754),(929,1116972981198831736),(930,15052993570294320398402),(931,26296350451642499535708185),(932,1139544311555875029),(934,1116971876787626000),(935,1062978719373934731),(936,1508768004824694864),(938,3481935),(940,104576695564622343550132250),(941,282280555275775397087943393298),(942,284378989985798848779419333305396402693296112412147744),(943,1121529913046393045),(945,2892119),(946,9298140877039728304144),(947,32342160285472444838887450),(948,5050916748228279694518374927654944),(949,2842911),(951,127008023134415),(953,9298140884736309698590),(957,73450914556265487358607560),(958,11585118278274758623261),(960,61357597517900201402712124),(961,98968060395688),(962,76171477315286115515269330),(967,3383659),(968,3416427),(969,3481963),(971,1085496716705767594),(972,118210788794503),(973,1094495670428213395),(974,11806208973589243494429),(978,1139544862318485724),(979,9003105606939157643476),(980,133605361377430),(983,297140974714950986839901093940),(984,16242098231),(985,1085489020191482032),(986,66499000473371151367766155),(987,34156139261156903793066016),(988,11585118263981107462170),(989,11585118260681968443421),(991,37783212016548400826384464),(992,11584848044704326213661),(996,10551893412126692425745),(998,702640711069343775),(1000,8486488679886492393677),(1001,1139543212648112304),(1006,118479157797546218477649944),(1007,8043708243427744768027),(1018,684627416971264024),(1024,16644276252),(1028,326709956585053006364697732129486480351261),(1034,127008023109779),(1040,837719562094108699),(1049,133605831188693),(1050,8855491110951476633678),(1056,66498483964537087903039633),(1065,76171514199766512648708300),(1066,24181431293125797785845777),(1068,80273610948662),(1070,837749804301860922),(1072,58034269170230913495998497),(1073,927840490828922958),(1074,139104932765880),(1075,11806713413031996907552),(1077,981864992377716826),(1079,1008886590141939808),(1081,133605831123122),(1085,24181431311140196295327758),(1087,70730683825120790760251596),(1088,1135006073687965820),(1090,102266997989522),(1091,1044962122311327951),(1094,66196547657538609962229900),(1096,1094492920844198035),(1097,1085485721589465289),(1098,995415928602190022),(1099,133605092409491),(1100,8671005660219488985293),(1102,1044962120431968425),(1108,55617266144289887205113992),(1121,1085494517749383337),(1153,118477903405421912725274630),(1158,11843318655411913613344),(1163,9335174031210683146397),(1164,8634085152673193787467),(1165,1117005962520567865),(1166,7859141725703172726920),(1169,16913186940),(1170,1884374),(1171,136354878177310),(1193,963853886832238615),(1194,2031846),(1205,133605361377478),(1206,12765561280206010277917),(1207,1058462474557808840),(1208,12322934001327489499206),(1209,827018908498896205596313862214),(1210,113813011112078),(1211,14430126151),(1212,3383583),(1213,2629919),(1214,1445673074652561430),(1215,5050916748228279694518374927663136),(1216,1292568831210160160),(1217,10551947470165694996502),(1218,6420237140058287759494),(1219,1589806406348177440),(1220,1058459725644292241),(1221,1121528812326559913),(1222,1292568830941724704),(1223,8264979067335235330075),(1224,1094503917638443206),(1225,12986944725439260139551),(1226,41875144472763757057525538908229812372),(1227,3383611),(1228,8855473062466563088465),(1229,139104933011640),(1230,118211460325511),(1231,1058466873409683663),(1232,74962367014719950362837190),(1233,1139547611030405333),(1234,1139531116342493384),(1235,116562259992721),(1236,954876934080757899),(1237,10551947470165694996494),(1238,86441775180659589822799886),(1239,121510196502728),(1240,116009685147786),(1241,2031703),(1242,1099011914909302969),(1243,2031830),(1244,1008911880251637793),(1245,1094477525801844870),(1246,282280554095039643588122443794),(1247,1032515441575152628765896966170),(1248,8560329705974331457736),(1249,118211527385238),(1250,10551974489564368805902),(1251,118211795427475),(1252,2629947),(1253,309514328670813196232205615135),(1254,1139543212648366288),(1255,1945623766286172220),(1256,19647258394216945615552526),(1257,132506252337312),(1258,9334975834338937225364),(1259,123708950970513),(1260,8670987639222433071242),(1261,3514721),(1262,5050916749743348250800121921994896),(1263,1445708812874547232),(1264,132506252288160),(1265,3121473),(1266,1058459725174284427),(1267,3383643),(1268,2892123),(1269,2842939),(1270,2580767),(1271,3121499),(1272,1134987379708313724),(1273,1013431426891784399),(1274,139103322103968),(1275,1040449725382910154),(1276,139103322218696),(1277,1414228693312036890),(1278,16644685902),(1279,14362869824),(1280,14362591262),(1281,864778000343506977),(1282,9335174030110903369933),(1283,139104060407989),(1284,9150301215920327696438),(1285,3416445),(1286,136354475982944),(1287,14315123807345938333762),(1288,9298280541963685331113),(1289,16644292638),(1290,309514329630174497402702397472),(1291,16644571200),(1292,16644833376),(1293,1139547611231699122),(1294,1094504467595583658),(1295,3383631),(1296,2892111),(1297,3416411),(1298,139104933011688),(1299,8634058125577939419334),(1300,1080987619922919581),(1301,104576031436796394391986205),(1302,1139543210634641553),(1303,1085494517078286505),(1304,16712106041),(1305,1292583126337929242),(1306,16644694215),(1307,990912328639307915),(1308,1134992872366907451),(1309,8929061886975671803965),(1310,48663876447975390342250552),(1311,19647110820264355939139598),(1312,936862535235289233),(1313,76473745650166570851860680),(1314,9298244509318241714380),(1315,132505111175335),(1316,8486340030308973068315),(1317,3481969),(1318,3579078221848289452046),(1319,128105185681579),(1320,1135030266030686301),(1321,129206173802669),(1322,1080987070167130256),(1323,8634058125027579117706),(1324,1035946125621264467),(1325,8634062630277010899082),(1326,7084382987553988771984),(1327,37783211921949166198521888),(1328,7674750867052342616200),(1329,53199119357155448965939336),(1330,1445688469694595098),(1331,19647258443769736931311642),(1332,133052987965608),(1333,2028404384168011861222355525255174),(1334,47691166112753945995491317746042888224),(1335,18136064199188363872485390),(1336,936862532081139847),(1337,136905506693301),(1338,9298167940976341516444),(1339,1884275),(1340,19647258443765338347929626),(1341,136905574113481),(1342,3121467),(1343,129207784136843),(1344,1058466322848465038),(1345,129207784038539),(1346,1139543212648317098),(1347,4612172457219889520669),(1348,1085497268072218825),(1349,132506252443855),(1350,1058466323049865370),(1351,14020088508102268911676),(1352,73450582451812417672675496),(1353,12885426206),(1354,118211393167510),(1355,8302003220902328230038),(1356,1094495120404332698),(1357,13577366650333239574576),(1358,1040449725315760270),(1359,114363102093451),(1360,123709890977992),(1361,7084252354570109820987),(1362,936862535503962271),(1363,103916332540050),(1364,120410617782426),(1365,128108205932745),(1366,8855301946026721869968),(1367,116562259968199),(1368,995413728840712327),(1369,1135044011537268948),(1370,1008923428546789520),(1371,1121529914053157077),(1372,16644784218),(1373,864792845294567576),(1374,1121530463741853896),(1375,15101173963),(1376,986403230916870298),(1377,8634085101539662078048),(1378,1094501717474189519),(1379,8302003221998886633617),(1380,132506252378321),(1381,15101173920),(1382,139104060407869),(1383,104576695564619044209549341),(1384,1094498968963555482),(1385,1058466322915647686),(1386,8154384215269987958920),(1387,15680295474736128606282),(1388,27808651491856696322809878),(1389,309504657042854804172140847118),(1390,127007620407462),(1391,1099011915513651410),(1392,1292566082363932698),(1393,76473561092630749182853276),(1394,8634067138824709456076),(1395,11806479192865420607517),(1396,1914091971287842864),(1397,9298244509318241820880),(1398,73752592532275843088703636),(1399,13356005721448725102666),(1400,1121528813870252208),(1401,10551974491763392094230),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1405,279806791223248854758038175773),(1406,616566986089566315569118585039),(1407,12765709902292852490266),(1408,133605830336563),(1409,16913465468),(1410,136905573933257),(1411,1139539913509396685),(1412,34156139369260888915304480),(1413,1589814654229102662),(1414,29319698112943136233275424),(1415,13577312604388730871887),(1416,12987052816778052313120),(1417,1008905284121591904),(1418,136904768299161),(1419,136904701190297),(1420,9335174027361318961352),(1421,1121523315976560841),(1422,136351924568119),(1423,127006881423459),(1424,1121530463809020113),(1425,711654509138894875),(1426,8377239354492949303023205873852442),(1427,123709018022033),(1428,76171514199766513923891408),(1429,9003002017000365203609),(1430,14430126215),(1431,113812741693515),(1432,114363102478471),(1433,24181431311140196295327761),(1434,136905574195431),(1435,130306356682952),(1436,123709823811791),(1437,34155069322960886986653713),(1438,76171477315286115515252910),(1439,1035946125889749192),(1440,71032878391039350506381512),(1441,15906644173),(1442,130307229122760),(1443,1562802403186180128),(1444,10551929453568162258970),(1445,1094498419207758029),(1446,1139547611231781084),(1447,62870046267194771252543623),(1448,94909679945346522674585626),(1449,1053911039865626678),(1450,136904701657257),(1451,1094503917571096746),(1452,65894353303314524758671559),(1453,11806208973588706623517),(1454,16644522042),(1455,1950094376806318112),(1456,12765561280205473407007),(1457,9298276039463033012434),(1458,8855148809893817745441),(1459,10588994112040552849437),(1460,29319845686895725909377038),(1461,240188175867049786649616834577),(1462,864774697848676383),(1463,1058466323049701515),(1464,8707921672962785788108),(1465,309519165923766794971811274812),(1466,1139544312227045589),(1467,129758144512075),(1468,309514329630138468605683433504),(1469,14020088505352482938909),(1470,864778000075071521),(1471,132505111232621),(1472,309520072064724675183499501597),(1473,4612208486017445355549),(1474,1292568831210225696),(1475,9298240006267967611082),(1476,76171292834334579537576138),(1477,76171182131347190535807180),(1478,14430027799),(1479,76473450479738995181469900),(1480,9298140883638609731611),(1481,118211392749703),(1482,13577366650333239771216),(1483,986399382491603098),(1484,1058459725509378102),(1485,75264524642109967228846280),(1486,16711614581),(1487,16711065657),(1488,76473745663681218024734920),(1489,34155991687204313848217632),(1490,12765709898993713274909),(1491,1121528814205984944),(1492,118211594018951),(1493,14429085767),(1494,1022603456381929453790673100874),(1495,874050651667683820802778193994),(1496,1062978719844114637),(1497,827042477460455760500823244872),(1498,1932097572630626384),(1499,118211594150041),(1500,139103053611165),(1501,309519165923712737481087778833),(1502,9335146994218279608473),(1503,11806353092076122865689),(1504,1089990971021230278),(1505,1089998118048161993),(1506,1085494518957662409),(1507,1121523315976626377),(1508,127008023060630),(1509,8966203116541158547657),(1510,1044962121573015718),(1511,9335137998014275797193),(1512,16644964464),(1513,118210788843673),(1514,133605092925590),(1515,1089990971021189321),(1516,1085496717980950733),(1517,123615100291544634567647238),(1518,8929151952371149709393),(1519,95668787273879),(1520,1040449725651370188),(1521,37783211944482009621430304),(1522,37783396411922745173442592),(1523,113808983597131),(1524,9335092954321689174215),(1525,8966104026352293486731),(1526,9335174031210750632136),(1527,127008761258150),(1528,73450951463264434129682638),(1529,127008022642823),(1530,29319845686869884500394006),(1531,777500098112323837167787278395),(1532,1121514518809747640),(1533,1085484072322023622),(1534,1089990971021205705),(1535,9298244509318174744777),(1536,120960977158219),(1537,114859759342597481028821024),(1538,995415927863967901),(1539,121510733349021),(1540,1121523315976298665),(1541,37782916796570231252451357),(1542,1044962122310992040),(1543,1139544862318362829),(1544,1040445877025063113),(1545,9187573052624927908041),(1546,9298280542513911357651),(1547,1085473625149415478),(1548,1085496717980852429),(1549,1121528814004502732),(1550,37781330205425513064038426),(1551,122407096840658888262115334),(1552,9298280542513911357661),(1553,1135044011537342665),(1554,940931153109499728499986358304),(1555,114852565094406981922807837),(1556,1139539913106604205),(1557,136904768495769),(1558,11806479192865622130720),(1559,14905509701243808317480),(1560,123709890822301),(1561,123709018407069),(1562,11806479192865622065184),(1563,1135044011537080521),(1564,4564002723181297032928555589623839),(1565,1302582),(1566,8265136760399987286172),(1567,1139540462862180509),(1568,1139539913106366621),(1569,1139547611097555113),(1570,1008885483583037465),(1571,7084346957107501006992),(1572,15101239470),(1573,123616834470152191827386402),(1574,11806208973589042167833),(1575,282280554205729115229634494482),(1576,1080977166776803382),(1577,73450582456301171074187318),(1578,932356186829086859),(1579,129206643695786),(1580,442398),(1581,120960977551507),(1582,1139544860908757149),(1583,4295409694),(1584,1044962122311000233),(1585,1589821252104241226),(1586,139102986313901),(1587,15637995687),(1588,7674777865008324853814),(1589,869296444452053046),(1590,15436283928),(1591,1040448076048335047),(1592,1139531116342476954),(1593,38219199569457789008807764962986541190),(1594,118210788909194),(1595,8265082710607321956496),(1596,98416425255046),(1597,869293696008462390),(1598,1094498968359354514),(1599,1094498968963571890),(1600,1094498968963571893),(1601,8966135553749580988562),(1602,579422437386256546727319494803),(1603,1040455772025503878),(1604,8523413693780588871814),(1605,1040455773166624934),(1606,986402131404865678),(1607,1040449725651321031),(1608,8523413693780991524998),(1609,127008023109782),(1610,128107534688406),(1611,1121528813870399654),(1612,123705796829329),(1613,1013431426086076573),(1614,1121528814205796553),(1615,1139547611231772898),(1616,129207784546474),(1617,9298140900131283918875),(1618,6678437513345541177480),(1619,1085496717980573866),(1620,14631485530),(1621,187),(1622,136905574211810),(1623,1089970077414260850),(1624,9298167940976811344081),(1625,864790096045736000),(1626,8523413693231168536710),(1627,1094503917571063974),(1628,1094503917638443174),(1629,995415378779332754),(1630,711652313672720417),(1631,8633787863964255625246),(1633,1085495068646342832),(1634,12322906976431257542726),(1635,12322906976431257542670),(1636,9298172442926768193692),(1637,1139547611231781052),(1638,9187582064221826457807),(1639,9335151511563211866284),(1640,1135028616763613340),(1641,968389379210018962),(1642,123709286916241),(1643,6789217058629136621704),(1644,1049465722005807314),(1645,1085496717980590253),(1646,990912328102027403),(1647,8043618171438351753274),(1648,10603913246),(1649,12987016787981905813536),(1650,1094498969366208720),(1651,7416311777694326096017),(1652,7490215850328657715346),(1653,132506252443860),(1654,10604142622),(1655,16241639454),(1656,139104932765865),(1657,1139547610761887925),(1658,12765628834750780792858),(1659,940910601039015841510602686524),(1660,1581110),(1661,1044962122311098536),(1662,599232500292500700848365093064),(1663,1121530463943221479),(1664,76473745663672969002844328),(1665,837756402579759239),(1666,716156463526002742),(1667,8892375602350840471697),(1668,37783211921949165929889821),(1669,1058466322848104590),(1670,9039994594235728453839),(1671,9298086833846011830353),(1672,12765561280206010277919),(1673,981899631557959818),(1674,15385147569556775731260),(1675,309519165923789313519502458912),(1676,133605830836307),(1677,8265069165717538734161),(1678,981871590654828571),(1679,9298240006262598221958),(1680,1116991675178483832),(1681,12765628834200420999194),(1682,1562817797959680060),(1683,37783211917454912755327005),(1684,124806650757288),(1685,98967590600871),(1686,8929151952371149840465),(1687,1099011914909573335),(1688,133605361377415),(1689,1012654900665982928595003260938),(1690,14020646993489933598780),(1691,136903225057464),(1692,127008023060503),(1693,1040418382992457758),(1694,1094495120404078731),(1695,10671554584),(1696,86446239585456102966550550),(1697,139103322046624),(1698,264946977058585753522872246294),(1699,8265123242997524987979),(1700,981870484633411611),(1701,1035926881885814886),(1702,9187564043226314031272),(1703,1085495067438088337),(1704,1094502817254269082),(1705,1094495120404390089),(1706,10551803352778528759833),(1707,11806208974138932191257),(1708,9187311814154826997899),(1709,8670987639219748421766),(1710,41875225666782005104206695762565955729),(1711,102266662445195),(1712,118211594313875),(1713,136355146186855),(1714,123315045737123898500644930),(1715,1058470171944280203),(1716,940906974040123966614305194044),(1717,9297870667660967288857),(1718,1058466873409659027),(1719,1058466322915647623),(1720,14428987415),(1721,9187573052624927580329),(1722,8486484144393913065499),(1723,15101198369),(1724,1121529914053157045),(1725,123709823361177),(1726,1094495670428688538),(1727,71335294263840300300902575),(1728,1094495670428688586),(1729,8928926776787827171359),(1730,8523409190181699584150),(1731,9298276039463033086162),(1732,104576031414278396255363101),(1733,708171221535739103332985470998),(1734,770200758566076550),(1735,100949475383920686996774982),(1736,1139544310817661106),(1737,56825306493165181198278796),(1738,7600923336364719194145),(1739,1139531116342124698),(1740,8486367051903113371681),(1741,62871558931738411075223692),(1742,62870636581023926715531404),(1743,159),(1744,7084401006901038776476),(1745,133605830647955),(1746,76171292771278136769462476),(1747,1032515439619671655611617468447),(1748,936862535571259531),(1749,9187573055373639852232),(1750,8966131047950527881366),(1751,8634067138824709456011),(1752,7859263322892843270280),(1753,1049465170840576134),(1754,1040449725315235974),(1755,777488611213829415970521333810),(1756,8117553796213143863435),(1757,8302021239699354034383),(1758,193),(1759,9335065932723656450247),(1760,623996742166846378499186073800),(1761,5050921698178590426475167734767767),(1762,5111761502068839273129533849911328),(1763,133605092483219),(1764,968389382095683719),(1765,8966158071747718054092),(1766,75264192123261402676166688),(1767,9187577560622266056856),(1768,111230030769521959713120310),(1769,8966153565948933161160),(1770,75264598474116210959696072),(1771,75264524642109967161622680),(1772,118211594559689),(1773,1414215499172503602),(1774,5111761487557965824537955056091168),(1775,1058470171273437386),(1776,15704465514),(1777,856730678146176996341057290266),(1778,69291121041790809157195973726378098714),(1779,5111761502069282085085689812615227),(1780,4868357726708844398926162876129310),(1781,136354878570574),(1782,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac15487270e5d 0x285c1b383330d5a 0x228c33e88e28d5b 0x1dc439b8c351983) (w 0x2de26f7c4110a3e 0x24f447287e708f2 0x2ad46584df19bde 0x37d60dc857e9be7)) (q (w 0x251447681e10afd 0x24b633e892c9bef 0x31144224df99156 0x241a622ccbd100a) (w 0x7344724cbd9b2a 0x73446e4d95927a 0x37f616280049bf7 0x1d9a6ffc44f0c5e))) (q (q (w 0x3544de476782be 0xab4179831b1c03 0xeac4c1834f047e 0x1cdc37e86d1186a) (w 0x57c1b38cf70f8e 0x2424487890511b2 0x27bc547490f907e 0x351c422836716c2)) (q (w 0x237c49f8929127a 0x37ee6fd88429c07 0x33d2702cd951091 0xb143ec4e0793ce) (w 0x30d441d87c9000a 0x1f82704cb230552 0x29b43e48005058a 0x210c49b88dd1a92)))) (q (q (q (w 0x38366188de69c17 0x169e2088b230b4d 0x206c3fe81bb1075 0x38460e287f09c1f) (w 0x3302404c8091bd2 0x15c2709cc6d03be 0x15c650a88e708ee 0x252426985f30911)) (q (w 0x1364353823f10ee 0xd9c6018c2d151e 0x2a3c2f7834a89a7 0x147c2b884d311ce) (w 0x1dfc39b8cf50822 0x282c3ba878f13ce 0x35a2269c57d0eee 0x1f122b8c8dd06ce))) (q (q (w 0x24c42b88477176a 0x245465e890e942b 0x2ed66f0895a921f 0xb5e49882d71095) (w 0x279c208834b19e9 0x27bc567434b8f1e 0x235446688190512 0x113c41985728513)) (q (w 0x2c926b4cbf10b2a 0x30b452f872d0ca2 0x29646934de186de 0x1a6434e86510b7a) (w 0x6fc6f083211236 0x29646de88d894b3 0x241441f881f0fbe 0x128c3a647df922a))))) (q (q (q (q (w 0x1f246f085ed0c5e 0x1bf40df8a871c12 0x1dc450988010e6e 0x2966591841119ea) (w 0x22cc0df83291bc1 0x2964424882912b6 0x1f243f343299646 0xaa4162866b1bde)) (q (w 0x2cfc536862f095a 0x2ca457581b91686 0x37545648cc90ae6 0x33443ef80050652) (w 0xca66cf8b230a72 0x6e45a18e090c5d 0x37545648cc90ae6 0x1dc439b86fd142e))) (q (q (w 0x2c8c19488e519ea 0x14e46cf8cd10fbe 0x382c5a1862e8653 0x2ae46ea8ac90ae6) (w 0x210c46e8823037e 0x367c66887df0652 0xa9a194cdbd0a72 0x128c1628aeb18ce)) (q (w 0x1ec08087ef0a02 0x35143e48253000a 0x28e40df85a71356 0x1dc437e883110a2) (w 0x169e29c895d19ea 0x169c3f3cdbd11d9 0x1f7c19489371722 0xca66688d9f0a72)))) (q (q (q (w 0x18bc1db82970745 0x16145a184430bd2 0x2cfc26f8cc90ae6 0xd2466883291ad2) (w 0x41c4be43299b3e 0x19741a243b79aae 0x9e434a869d057e 0x30c45e589550b8e)) (q (w 0x169e61889e103e6 0x123efc9fb137d 0xca46cf85bf0b4e 0xca461889e103f2) (w 0xf241e5856a8653 0x343c6fb87ee8b4f 0x46463e45bf928a 0x20a627d84ff0b52))) (q (q (w 0x1cdc3178867142d 0x34442b58771089e 0x219e29c84ad09be 0x1ab44338829167d) (w 0x169c1a485391426 0x367c19489b91be6 0x37c461a88d88d5b 0x18bc3b882a90e6e)) (q (w 0x15ac335844f1a22 0x165c59f8833095a 0x2bac2d386ad1652 0x37cc29c8d9f1372) (w 0x1da449646ad8652 0x24a446e8ab91156 0xca44dc85390d5a 0x24645b046ad9b3e)))))) (q (q (q (q (q (w 0x1cbc33589e71b4e 0x33d2433cc350e5a 0x1cbc616476b8ed6 0x2466483891b1b4e) (w 0x2f943de8e0712b5 0x57c2f686a71432 0x284c48c82a90c5e 0x14e45758b2910ce)) (q (w 0x1b3c392491986ce 0x284c16c815f069e 0x137c2728ab70c96 0x246423884490ad6) (w 0x219a367c3670a72 0x113c575862f0552 0x165c419856b0892 0x37fa367c5390d9e))) (q (q (w 0x165c419856b0892 0xca46cf86ce90cf 0x24d43b488668d9f 0xd9c367892917ca) (w 0x1b3e35683290a72 0x17b435086870601 0x11cc23a82c50c5e 0x15fc2be800508e2)) (q (w 0x33d44f387750f7a 0x237c41d88e502be 0x238446e88d911ae 0x367c31a85390d9e) (w 0x2baa180c6ad0652 0x2adc509466b8cd6 0xca433584490ad6 0x137c2b5466b9b3e)))) (q (q (q (w 0x17b4317864b0892 0x1a9c16282d90ca2 0x1ef4002834f0d4a 0x33d43b889e70da2) (w 0x1b3e29c8d9502be 0x113c31782c50745 0x165c419856b0892 0x1ab41a486cf0cd6)) (q (w 0xca46cf8301197a 0xfe430b466b86ce 0x285c1fcc5bd156e 0x19ac6608005058a) (w 0x37ec49446178d5a 0xca418086170cd7 0x113c6d243019b3e 0x1dda30bcbf10b2a))) (q (q (w 0x2de42bf82a90e4e 0x211441f87cf08f2 0x1b445a846ad86ce 0x15ac3e384df09ca) (w 0x14e42f6844f0d4e 0x1cbc4cb87de8d9f 0xaa461a87278e5a 0x1ab40af86cf0c5e)) (q (w 0x1ab61b385391be6 0x2cfa3b4c3211859 0x11242b587df89be 0xca42d38dfd0c5e) (w 0x1ab4360815f0d9e 0xca418086171b3e 0x1b0418046ad86ce 0x19f445646cf9b3e))))) (q (q (q (q (w 0x1b3c0e688679276 0xca418086170d5a 0x11e438d87c88d5b 0xc0430b8cc08d9f) (w 0x37e2356c6ad0652 0x1ab419483010c2e 0x1ab622487b28603 0x32c23d9c5911b0d)) (q (w 0xc02470cb29156e 0x137c41443019b7a 0x1ab42cb8da49053 0x141628b0311c2) (w 0x23b40e686cf0fde 0x2454428893702be 0x22ea48cc539128a 0x185c48dc9570cfa))) (q (q (w 0xc046cf83291232 0xd9c67b43019b7a 0x158c647432991b2 0x200448cc4fb0abe) (w 0x17bc5b98a87095a 0x2f441b38bb50822 0xc044fe8539142e 0xd3c58086a4925b)) (q (w 0x23ac33788e293f7 0x2ae4496895494b3 0x287c1e88cc4925b 0x2a3c25687bd09f6) (w 0x2ed4536c47716e6 0xd9c29c8a1917a2 0x2b2580ca1713fa 0x28543e18a4b0d16)))) (q (q (q (w 0x24c42b88935125e 0x24b45808929120a 0x24b66de83010a72 0x16323c0c4ad0f01) (w 0x35a44aa4a15893e 0x17b43c04b01925a 0x14e45f88be11712 0x2c042af856312aa)) (q (w 0x285a3c0c301125a 0x38023c0c78106ce 0x30b461a8983047e 0x2d463bb8ce29603) (w 0x1e045e5c61712a9 0x8945ef4781925a 0x37045f783991b0a 0x157c5f885950c32))) (q (q (w 0x25546b481f90ac6 0x2f2c3c0892d0602 0x1a523c0cab9125a 0x24b62af85630c0e) (w 0x2af40f38b050b19 0x10146bb8c2c960b 0x19045c34bcb8642 0xbd41398b0097bf)) (q (w 0x6246db83510636 0x1b446a08ae7030e 0x1f1c0df86fd0de2 0xd244848329103e) (w 0x9ce1b38b231bd2 0x6e440488291991 0x1a6434a8321185a 0xc6c45942f58692))))))) (q (q (q (q (q (q (w 0x279c6a08a5f19ea 0x1f1c3de81b90dfa 0x194427286a51992 0xd9c393827305ea) (w 0x35a46f48b231c1a 0xc0431a853919a2 0x16ba139cd9f0f02 0xbd62e183dd0c82)) (q (w 0x158c4968c3117c2 0x9cc404c55f0de3 0xfec2cf42738f02 0xd443ae834e9053) (w 0x1dfc3bb86d11bca 0x1d76671838d19c6 0x15fc23ac4750eb5 0x1cd44f389db0a3e))) (q (q (w 0x8fc24449098e5a 0x24246168c351806 0x17cc20884d309ae 0x122635386a50be2) (w 0x15fc268847308e9 0x1f144f389db0a3e 0x104426984890f7a 0x2b4120882888eb)) (q (w 0x1dd43cf8a9b0af6 0x237c2f7834b08ee 0x217c46c88e711ca 0xd2e1b3836b06da) (w 0x11d436880d5069d 0x7343b886f51306 0x212c16b815f1b4e 0x239c31a88771292)))) (q (q (q (w 0x1d721b6c4eb14da 0x21240af81cd0e4e 0x18d443a895911ca 0x2b41e88b1e88eb) (w 0x1e3c5258cc50baa 0x11dc3de87c3143e 0x12262088a8f0bde 0x380c487836d08e9)) (q (w 0x9cc30b834b1b3e 0x18d429c84eb0b4a 0x9ce3c086830602 0xd2e485867d114d) (w 0x31b46e2832714bd 0x6e40f481eb0ca2 0x33446f38cc9157a 0x22ca0f4c3490a72))) (q (q (w 0x10441b6c94f0cfa 0x1a943de89e70a3e 0x12b40f48b050ca2 0x14e42cb883318fa) (w 0x1e046e3834b0602 0x2f7a0f4c2730692 0x334459f8abd135e 0x7a43c082730602)) (q (w 0x147c2068bde88eb 0x1ef425689e709a7 0x19441ff86a509f6 0x30c40f38b050b1a) (w 0xc0429c81e908ea 0x33020f4c2730f02 0x9cc0f4847586ce 0x19446928d1083d3))))) (q (q (q (q (w 0x37a459f8abd095a 0x346226bc53919a2 0x279c1a78d1105b2 0x1f1c3de815f0da2) (w 0x27ea194c329107e 0x1dc44f386d10f7a 0x212c16b815f0af7 0x17c6074888485af)) (q (w 0x17ce27f8bf90c9e 0x344216bcb7305ad 0xb5c424815f0af6 0x30c419485f3095a) (w 0xd2429c859709ae 0x7a43c082730602 0x12b43288d2685af 0x334440f8b3f157a))) (q (q (w 0x1a645e586948653 0xffc6bb898289af 0x12b427f84fb0202 0x1ef437e89e71a22) (w 0x15ee32886a50f8e 0x1c9c1948c3109ae 0x14e446c883f02be 0x7a43c082730602)) (q (w 0x2cfc2c78abc8653 0x163e29c8cd11646 0x7dc42584150f9d 0x1c9c2c68a4b02be) (w 0x135c2db84050e66 0x28f42c644d78d2a 0x13ec5fc83ff0642 0x17cc25684d28be7)))) (q (q (q (w 0x194435287bd13ce 0x134e618853909ae 0x12b42c681b91bd9 0x325431f84050202) (w 0x135c2bd869489af 0x163c61884d31076 0xc0429c82d70652 0x11d40f4878104e6)) (q (w 0x2e1c1b641e984e6 0x1ef44f3851f0822 0x14e432886410d4a 0x1e041808abd095a) (w 0x2cfc26f856b0886 0x9cc0f485a70696 0x33d20f4c27308ea 0x7a2139ca8f13de))) (q (q (w 0x1c8413b41e99b7a 0x191a16bc6f504ef 0x212a194c6950b52 0x19f445a4475997e) (w 0x19f43ea44d392a2 0x22ac6aa880289af 0x1f841d081fd1086 0x6e461a82b5000a)) (q (w 0x163e19484fa8af7 0x15ea2f9c4df09ca 0x15c43e387370dfa 0x14e44118d691992) (w 0x17cc37888dd1262 0x15ee0f487810602 0x1467183a11bf5 0x185c2b887c513b6)))))) (q (q (q (q (q (w 0x241429c857b1252 0x37e40f483011262 0xa45a741e983d2 0x7a66de81e88af7) (w 0x17cc1d581b91991 0xd3c45d8b03062e 0x378c3b887370da2 0x14e46b48b911472)) (q (w 0xbd449645f383d2 0x158c6188be11606 0xbd60f485f30abe 0x17ce0e68b4716c1) (w 0x1cdc1d783271175 0x20443f7877f056a 0x6e40f181e51bea 0x257420885f310a2))) (q (q (w 0x24dc4a2891508ee 0x6dc08e88108de3 0x16fc671808b03be 0x5943788bad0eea) (w 0x21446e3870b13e2 0x11dc4ae84110be6 0xbd42b789450c2e 0x23b449b89150a72)) (q (w 0x246c18081e912c6 0x38420f4cdbd03d2 0x2b0c49f42f5837e 0x16fe13585e88603) (w 0x1bc648284771261 0x82393c41115dd 0x37b441f475d87ba 0x35145094781920a)))) (q (q (q (w 0x1e043e1cab9176a 0xf7425685010202 0x358c4a7481f97c2 0x207e40f89549053) (w 0x207c0dc8a15039d 0x127e24f8b26839f 0x1e4148828d0d65 0xa84152864100ca)) (q (w 0x101456e85af1362 0x144aa89c307fe 0x6e42c683ff09f6 0x5f40e7849f103e) (w 0x158421485391b3e 0xd242b289f90aba 0xf7c3cc407983d2 0x20046c48bb4839f))) (q (q (w 0x2002146c9e71572 0x2862148ca1716b6 0x2f444008bb515f6 0x10445d78ce28853) (w 0x15865e88bb51432 0xaa43a68a2d0ad9 0x13fc14883ab09be 0x1b3c1b281010e5a)) (q (w 0x200450b87c3051a 0x286459185391426 0x2ae450c8a0313fa 0xa366cf807903d2) (w 0x237c41281bf1089 0x10a44fe42919406 0x1e41468ab90522 0x1d745dc428d9b3e))))) (q (q (q (q (w 0x31f4074864e8853 0x11c42f9474d89fe 0x285c5da84290822 0x286429c8a1312aa) (w 0x1e46cf828d13fa 0x2ee2214cab903d2 0x1d7629c87811a72 0x1d723cccbc9079d)) (q (w 0x159c5f084ad0ac2 0x158629c81e90ad2 0x19bc49d897112a1 0x14043aa83d112e6) (w 0x351467a81010eda 0x249c414815f0822 0x158629c85611bd6 0x286450981cd142d))) (q (q (w 0x367c03c85610acf 0x1e655c8429051a 0x50a146c2c50875 0xf3a214c0f70232) (w 0x113c3a483a11912 0x15865f885950e16 0x12b428081011bd9 0x15a60d08be107ba)) (q (w 0x1e40f4856112a9 0x1d242b483ce8e17 0x14e45f88595089e 0x1e4385895503d2) (w 0x113c3a4856c8ad3 0x2ae2385cbf10b2a 0xf2461e45698ad2 0xcbe19786c28ebb)))) (q (q (q (w 0x27e420283ff1321 0x7a44aa870b0b1a 0x1c2e2b481b900f2 0x7a438585651431) (w 0x1e0c01d8cd68f87 0x2df44c88249068e 0x181435486491372 0x16542b083dd0b6a)) (q (w 0xd1e2bb81b917e2 0x367c52c81cd124d 0x1f0c3858bb9068e 0x1e60f480790ad2) (w 0x1cb41d082910755 0x5541b28005164a 0x196449488df104a 0x16346e18dce868f))) (q (q (w 0x170c2028c950b2e 0x158632c869513f2 0x1404186811d0689 0x286c6c885a90b06) (w 0x94434a899b110a 0x19222b4cdc70cb2 0x371c2b48597110a 0x212a2b4c99b0cb2)) (q (w 0x37b4409884915f6 0x210c6a48bf48e17 0x1e0406585d70e16 0x14040808139026e) (w 0xd144428a1b0b52 0x11441868393050e 0x137c2b685830892 0x16f42c784ad098a)))))))) (q (q (q (q (q (q (q (w 0x266c190834704a2 0x15a429c86590d2a 0xd240f480790ac2 0x192426288848273) (w 0x4e42cb8b3f068f 0x15843ae86591336 0xa441a481e900f2 0x1e42b083490ad2)) (q (w 0xd1c31f413983d2 0x4e45dc85c30b2e 0x196434a899b0692 0x2d7a09cc1e900f2) (w 0x204c41d877106ca 0xd1e5918ded0a42 0x210c1b28b8515f1 0x6c41a388dd1046))) (q (q (w 0x32542c681010372 0x1a5429c89f9080a 0xd1e4cd83210cb2 0x26bc1868a530725) (w 0xd241a3875d0b06 0x137c256899b0cb2 0x4046f686c0868f 0x245c69444519bf2)) (q (w 0x219c5be833b193e 0x2ee464a8d9f08a2 0x18fc25683470aca 0x266c29c813907c2) (w 0x1e432c869504a2 0xeba03ccdbd03d2 0x55459241398666 0xd1e1ce813083d3)))) (q (q (q (w 0x1e4668856f16ba 0x1fcc0e8881288a3 0x23b217ace0f05ea 0x4c22b4c831037e) (w 0xc84573456d8732 0x1ef435286510d32 0x147c3b889e70e6e 0x206445e841106ea)) (q (w 0x231446088cd11aa 0x6e403c8539068e 0x2ca459f84ad1992 0x15bc6688dd51592) (w 0x15bc668856d08a2 0x22f414488388b1f 0x4c41ce83a11182 0x163c66880790a72))) (q (q (w 0xd1c46242898ade 0x15bc66880790512 0xa262b78cd10ada 0x17a435682970261) (w 0x15cc2278b3f135e 0x33441448d690fbe 0x1cfc55e41318ade 0x26bc2b9844f0262)) (q (w 0xa246b48b3f0fbe 0x2daa098ccd108a2 0x3584669428988f2 0x23541ce889e868f) (w 0x158c5ff83ce88a3 0x20406c45638abe 0x117428f8cf50092 0x15fc3ba8a1f13ce))))) (q (q (q (q (w 0x234a024c41108f2 0x158c450867311c2 0x141ce80790262 0x3663b581aa8103) (w 0x1f5c0f082890091 0x15ac46386ad058a 0x22fc45e84110c26 0x14e442d88c1119a)) (q (w 0x20cc098818300f2 0x141ce80810b2e 0x23141ce888e8093 0x36f403c80490103) (w 0x1a842dc820c8093 0x292c3c987bd0e4e 0x147c1b9876d13ce 0x60e2f7841116e6))) (q (q (w 0x1e7c3de868f0159 0x17bc3ca878f13b6 0x1ecc393420d88ee 0x12b448c88c7041a) (w 0x22f446788d30306 0x14e446088cd11aa 0x1e4c39341838b4a 0xe740c1420d8eda)) (q (w 0x1e40988049000a 0x338c1d38a9a8307 0x1e543c789db0f3e 0x381c3cf428988ee) (w 0x312c12c8a9b009e 0x176411587870e1e 0xdcc1b8828915de 0x104424485ef08ee)))) (q (q (q (w 0x235445e88cf118e 0x216c46088cd1192 0x8bc30642598b4a 0xfa411985b48513) (w 0x14e41ce825886e3 0x202402480790c6a 0x12600281310306 0x338a0c1c3011289)) (q (w 0x124040425993b6 0x2282024cdbd00f2 0x32ac040c8cb0cfa 0x2d72024c04900f2) (w 0x110c132430180f2 0xe741804265889e 0x1e404043a7800a 0x32ac09888090887))) (q (q (w 0x185c2214131874e 0x121d3c1310092 0x1f7c2b583a704ca 0x4c42d380490c2e) (w 0x22842b08b1c8093 0x25e42bc41319b7a 0x54c3198453018a 0x20e46658d590052)) (q (w 0xee41a281250406 0x6e46e187fb0362 0x101431f858d098a 0x1a541908c950812) (w 0x1964609899b0b96 0x228446288bd16ba 0x4c42b2881913f2 0x4c66de80790092)))))) (q (q (q (q (q (w 0x1dd46718b35119d 0xe8441c8a2b13ce 0xe9e33e88ca84cb 0x20640ec82650009) (w 0x22f446388c50a72 0x29ec5dc42658cb2 0x2d7432c83a704ca 0x4c445088c10092)) (q (w 0x4c66de8079119a 0x4c418083e1074d 0x32ac02480791142 0x20c15a8a3e8093) (w 0x4c61ce888280f3 0x75640981d50f9d 0x9964a181cd109d 0xc0645681cd106d))) (q (q (w 0x18aa1d3cd291a01 0x5b40cc44098b92 0x7563e681d482db 0x12459f87df19f9) (w 0x19cc33c89648887 0x22dc33688b888a7 0x29f43be448988a6 0x2f0c6184561984e)) (q (w 0x110e55084428ac7 0x226a2b6cb210d61 0x20da2b7c8e90732 0xc7a085c1090216) (w 0x1974548431f8592 0xaec00245798f4e 0x1804184862e8b1f 0x1a6455d864a8b4f)))) (q (q (q (w 0x232a2dcc65b09be 0x122e5c82706de 0x2a842c345d9854e 0x125c3118b708c1b) (w 0x185e4f5896c8c27 0x1a3e67586ad0ae5 0x2fd2360c0830359 0x57c4a08d8314a2)) (q (w 0x23442fc858b033a 0x1ac41cb83b50762 0x343455884e30d32 0x166c2ed83cf0ede) (w 0x11b42da84710882 0x47c012802b19de 0x2f5c5c981010246 0xe2c3d883e31266))) (q (q (w 0x31d464543b188a6 0x17e61f184210b36 0x257c5d182a90bb1 0x166c2f085b70b7a) (w 0x16cc0e2832708e2 0x33bc406846d0b6a 0x47c012802b11d2 0x17e45c983b10246)) (q (w 0x1ec41f18453000e 0x14fc4b343b18716 0x124c5218ad91282 0xad41ce87eb11a2) (w 0x28c45d145d992be 0x1404080840d0bb2 0x166c44385b7190e 0x2f5c3b789af1266))))) (q (q (q (q (w 0x114c6868b3512be 0x36d42128a2708e2 0xf8c5e083cd0762 0x20b22ecc38b0f62) (w 0x17640dc81bf0336 0xec46da805700c2 0x2f042718bd7135e 0x1ec41c5876f07c6)) (q (w 0x17e61d0884c8bb3 0x166c1f18c870bb2 0xe2c1d88db5084a 0xe2c6da84230f62) (w 0x321a2ecc3b10f62 0x36d4212859b0732 0xf8c1d885d911d2 0x226a1d8c38b0f62))) (q (q (w 0xe2c1d883e318aa 0xa46da45d98f62 0xec454e85d90e17 0x1a921d8c38b0f62) (w 0x53431b45d986ea 0x6a40d686c3029e 0x299a0a6c31b0646 0x2be40a7c31d0636)) (q (w 0x20b451d81510096 0x1bf4360463791a2 0x10545d187ab0636 0x7bc3f58d2d056a) (w 0xe841ce8cef0c6e 0x186c34e895f0b6e 0x114c1d889110716 0x1c3e0dc8dbd11d2)))) (q (q (q (w 0x275439b8c2d12cd 0x12dc22f83cf0eae 0x140427f83d107ba 0x24441c589ab1266) (w 0x36f447487b10762 0x1cfe1ce88d08e4f 0x20c3e4814b0e4e 0xbba393c3b11222)) (q (w 0x15fc1f9843509aa 0x1dd422f845d1326 0x1c9c37c89790eaa 0x1fac5ee8cef0106) (w 0x7cc0f781e31282 0x19fc33988fd1296 0x23a409483b11222 0x18da26ac1b91b7a))) (q (q (w 0x36f44748727873a 0x13542fcc5f90ed7 0xcec09b813b14d2 0x2c5c0dc870f0642) (w 0x4ee44d84530716 0x53226acd7108bd 0x53619285490e36 0x1d543ba86d50029)) (q (w 0x1be44bc83730dbe 0x20c15a86c113a2 0x1d0402c82a6802b 0x66c0d180ef0506) (w 0x1d0404680c086e7 0x1dfa09ec0e5027a 0x14a42bf8199078e 0x1b409e83730a72))))))) (q (q (q (q (q (q (w 0x2e8c15482b50fd6 0x1dac34a85b718ce 0x23a400284770276 0xc841d889111b7a) (w 0x257c229834314d2 0x33bc229838b182a 0x1a6434f86691b3e 0x13fc2808bf30cd2)) (q (w 0x114c1c587b10d3e 0x51418a8698827b 0x4ec229813d0676 0xeac486895e827b) (w 0x24441c5845312fe 0x1ac3da43158762 0x152429f882d1266 0x1ac0b643738a72))) (q (q (w 0xdd41b3882d11a2 0x29a41b9831506be 0xc8419d8343026a 0x4ec6de88e908a6) (w 0x4f408f81190e82 0xd9c39f406b8f62 0x1fac192801482db 0x66429c8069062a)) (q (w 0x4a443c894b033a 0x140b681010276 0x33bc1c5861b12be 0x1ac1d889111b3e) (w 0x4f408f81190e82 0x114c3d88dbd11d2 0xdce034819a802b 0x1a6c2e18041180e)))) (q (q (q (w 0x62c49980150626 0x1d04080839d11a2 0x11dc09e811f0232 0xe2c30d895f000a) (w 0xec44888d9f19de 0x335c07c82f1044e 0x114c3d8806b0276 0x2fd429f8932802b)) (q (w 0x33bc00a814b02de 0x4643a081011b3e 0x257c23b813d023e 0xe2c3d8806b0c36) (w 0x561d8891108a6 0x1de42fb82ad15d1 0x152418a8ce3029a 0x11dc43c88fd1296))) (q (q (w 0x34d20a6c3b11222 0x5b467187771416 0xe2c30d895f000a 0x23a403583b11222) (w 0x29a218ac4531b7a 0x4cc06082b9057a 0xf1e034808d0336 0x1fac04182b513a1)) (q (w 0x14fc499816f078e 0x20b400a83150a72 0x257c002816d029a 0x47c3a0806b0c36) (w 0xe2c09e81010232 0x114c3d883b11222 0x33bc09d8dbd11d2 0x32ac31b40159b3e))))) (q (q (q (q (w 0x162c2c68c371862 0x367c67780151282 0x36f447484530d3e 0x1c9c11a40158276) (w 0x23a45e181cf0ab6 0x544b38b171b7a 0x33bc22985c30b66 0x1ec41c583dd17a6)) (q (w 0x1ac5dc85f880d7 0x1ae44d801512ce 0xf3c30785170d6d 0x2cd4332866314d2) (w 0x18da09dc38b08a6 0xc4c53483910702 0x23a409ec6b70d62 0xe2c58b806b1b7a))) (q (q (w 0x536229801512ce 0x53430786051485 0x1c5c534806b0276 0xe2c00a8967162e) (w 0x181409e413b88a6 0x23a409d8bc70b36 0x1c5c534806b1b7a 0xe2c00a8967162e)) (q (w 0x226a00ac4530f62 0x54426806b8742 0x1fac2fd882c802b 0x7340e481bf1282) (w 0x23a400a806b19de 0x15442b140159b7a 0x13844bb845e8277 0x1be459a8ceb0eaa)))) (q (q (q (w 0x20c03c86c112be 0x161c0fb84710fd6 0x24441c5813b0b16 0x71419381070762) (w 0x1ec42298015101a 0x5440681c50e4e 0x384669413d9136 0x18dc1ca80b90166)) (q (w 0x1774117839d054e 0x13842cd83450c02 0x13946eb86630cce 0x112c1e78b350c36) (w 0xa341628ba70c62 0xe943d884530b7a 0x1400a880d038a 0x4b2059c38b19de))) (q (q (w 0x312c363803101ea 0x143c28987450db2 0x27144c98085010e 0x1cd44bc86e513b6) (w 0xc9c083872d0e62 0x2e61598477038a 0x38628785130e89 0x21c17f80d114d5)) (q (w 0x1b9c4e2812f010a 0x2bd42c0877f0dfa 0xd8439f412f820e 0x30ba0b6cc4b029b) (w 0x144c1a287390476 0x264c188843d0a1e 0x1a7434a861f19c6 0x1cd42db8a4b13b6)))))) (q (q (q (q (q (w 0xe941d78ba30e66 0x355a117c477038a 0x21e405c80e102da 0x4f44a0822f000a) (w 0x244400a880d064e 0x19f422986730762 0x2c3a05cc94b11fa 0x287c5258bb3086e)) (q (w 0x5b623b87750ef2 0x10d421e87511765 0x1e342dd816d19c6 0x355a0b6c4770e96) (w 0x5b46258005029a 0x21e433f81c50566 0x4f44a0895f045e 0x244400a880d064e))) (q (q (w 0x19f422986730762 0x4b20a6c94b11fa 0x21c363803101a2 0x1b944e281a9010a) (w 0x534396873112f2 0x144c05c816d0db2 0x714083867f10f2 0x4f44a0822f0566)) (q (w 0x244400a880d064e 0x19f422986730762 0xc64af894b11fa 0x4bc3bf87371aad) (w 0xab415980310b02 0x2cc4af8477045e 0x21e447e894b0152 0x244433984530cfa)))) (q (q (q (w 0x20340e283270762 0x33bc09e8941002a 0x2ce18883448063 0xf4459a861b0512) (w 0x257c37c875508be 0x2f7404180790d82 0x250400280310fd6 0xe9419381c5027a)) (q (w 0xec4488838b08a6 0x544068cef020e 0x30b200ac06b0ade 0x22da018c9ab12f6) (w 0x13b43ad4015802a 0x14f42bf406b89a2 0x32542e640b988e6 0x4b60a881aa81a3))) (q (q (w 0x2cd2097c1030d8d 0xa2c578413d8cc6 0x90c2cf414d86ba 0x8be2b2858a82db) (w 0x8ee03481650335 0x117a121c3270755 0x70c3fe42ff9442 0x8361068ace862b)) (q (w 0x14921d8ca230a3d 0x54c1bc43c7881a 0xc3435a437982be 0x311a21ac6650d32) (w 0x9a42f580b70532 0x8a430a42998842 0x121dcc3450772 0x27c002429f853e))))) (q (q (q (q (w 0x17a414b8ba6886f 0xcaa14bc59b0b32 0x7dc2c5432b8666 0x18fc34a43338aca) (w 0x27846a1443d966a 0x13463318b2088a7 0x30fa276c5c70c61 0x172458a45178c16)) (q (w 0x2d54621859a8a53 0x26aa2a4c5c9144a 0x11722b1c15f1466 0x14e43aa858708e2) (w 0x10440d580d90df2 0x2e9c15d888a81b3 0x19942a488630c16 0x2c6c1e7456f966a))) (q (q (w 0x5341ae8d290c12 0x1524332856f0706 0x352a1aecb35027a 0x262c3328caf0cea) (w 0x18ac34e86950c16 0x19d4657456f944a 0x34a43c18d4b1436 0x15bc2e4860b0b3f)) (q (w 0x15bc2e4859e8bbb 0x167e2ee862f0b1e 0x14822eec58f0c5d 0x154c35a45f78962) (w 0x2ee44fc85828bf3 0x17e41c5803d0b72 0x199438b8699061a 0x15bc2e385c90b3e)))) (q (q (q (w 0x19d4474456f86ba 0x15fc45e8775164a 0x206c46f838106f2 0x20ec65988e311ba) (w 0xde61af89b90d3e 0x231c0f486751281 0xdf4494893b104a 0x1cb439a89db0afe)) (q (w 0xd7c4dc83790756 0x11c41c18b190cc6 0x12542488487091a 0x1a521bcc35d0ade) (w 0xeaa1bec6230d56 0xe446598b1313be 0xdf41af847106f2 0x15bc24884951372))) (q (q (w 0xc84432838286f3 0xe0a1bcc56f06f2 0xdf624680b109a2 0x134651286231995) (w 0xde62b7837906f9 0x15bc1bc8cf10705 0x1994186869886f3 0xdf4268838a86fb)) (q (w 0xde62b7835d06f2 0xde429c815b0ad9 0x17f4058415b8ade 0xde66cf815a8163) (w 0xdf62f1844116e1 0xd761ae83790695 0xeda1bcc5390afd 0xffc2d743b7838a))))))))) (q (q (q (q (q (q (q (q (w 0x13cc0d444d19382 0x15b624a862e89e7 0x7a12fc25f0941 0x97e12f88db072e) (w 0x2784250cc310b15 0x63401281428adf 0x160e01a80cb0192 0x22ca2cfc0f70335)) (q (w 0x1a522d7c91f0cfe 0x32ac00f45b98b52 0xce619c86968c2b 0x2ce34a80b30d39) (w 0x11ac236841718dd 0x12042bf4417934e 0x126c24f89f88c47 0x19a623b85808c6f))) (q (q (w 0x1a5e1148665199d 0x11b22b7c1f30add 0xd6c2994027804e 0x3744451435b8c86) (w 0x1aae550858a8c87 0x141628285070e89 0x2a82283cbbb1145 0xac419746d9893a)) (q (w 0xcbe1d683ab0556 0x1b7e2978ce90a65 0x287c3608d7108c1 0x4fc01f46e592f2) (w 0x11b412380b5003a 0x163434e840b0b66 0x1e7200ec5c307b6 0x2db446f403f837e)))) (q (q (q (w 0x4fe4f687ba816b 0x312a123c6750029 0x177c136440b86c2 0x9b61538063050a) (w 0xa1635b82830bc9 0x57c56c8b2f17e9 0x11b4633826c8dcf 0x26c6a7856d08d6)) (q (w 0x17aa136c495058a 0x1c222b6c42504ce 0x7bc673470981ce 0x1c9e21089748e1f) (w 0x14da398c1e70b15 0x1f2239cc53514ea 0x201a39fc2b51302 0x1d06423893b038e))) (q (q (w 0x201442281c50169 0x19dc00a40b596fa 0x1d464d1817e8e97 0x21123adc4e10999) (w 0x346c49f476b8ee6 0x3044dc45d78bae 0x26645fa47818372 0x13bc22f4787908e)) (q (w 0x54c2798ba489df 0x11d2279c9e712f2 0x282c35384f30342 0x150c3a5872d0e5e) (w 0x17641ba8651166a 0x282c427883b108e 0x19ec396872f09e6 0x1bfa0d0c5430ce2))))) (q (q (q (q (w 0x168c32b87ad10ae 0x300c353827f09ba 0x1ef40c481870bb2 0x33840a984f30dd6) (w 0x150c33886770cfe 0x2b9c1ba83ad047e 0x62633f81a11146 0x22820d0c53f06fd)) (q (w 0x30ca13fccab0cfe 0x216226ec695199a 0x11b2279c025013e 0x2be22d1c46f0882) (w 0x18f426c413f827e 0x288c505834f1a22 0x26ac0af86f50e42 0x26fc39745d98a7e))) (q (q (w 0x132e2ab84ca8c7b 0x17e22abc23317dd 0x31c22fcc3cb0cc6 0x18c232bc3cb096e) (w 0x365c148467b8b92 0xb3419e83ba8dd7 0x20ec0de87d88dff 0x191a0eac1d51036)) (q (w 0xcfc1ae474b8cb2 0x76245801c867f 0x19520fdc1fb0dfd 0x79411d435d879a) (w 0x8ee51b8dae83cb 0x36aa32aca371b71 0x3ac64246ff8796 0x1b3e0e586ce8f1b)))) (q (q (q (w 0x1b823c7c3cb0fbd 0x3c427f42098412 0x160e0f7858281e3 0x1e2370c0830dc9) (w 0x3a407840798392 0x184e248861281e3 0x1b9619e83370015 0x1e564ba8b3708d5)) (q (w 0x162a3cec64109f5 0xe1c29647ad83f2 0x14b62f78c0a870f 0x57c59947b188ee) (w 0x1f8c22b89291a8e 0x1ed62f8864a8f67 0x1e0a194c65b0651 0x18f41d64783832e))) (q (q (w 0x1f0e25685208c7b 0xb5e1b382d71359 0xdf43178a4f0c55 0x68a315cca10bfe) (w 0x1560c0817d00aa 0x23020bec9950339 0x68e41f890502be 0x1f923e6c15f1a45)) (q (w 0x3c432744d789ae 0x357c13540f1898a 0x1fae53f81808fbf 0x201626282eb0c9d) (w 0x231a404c0590301 0x2114483893d0f66 0x211c33e88368f67 0x142e2858936901b)))))) (q (q (q (q (q (w 0x204e0dc819f0521 0x2e3a132c26511d5 0xffc253481b8c56 0x18b4318860906a6) (w 0xf41478b4c903f 0x209618d8c2c9047 0x27f45da84110ba9 0x14fc48a45d59572)) (q (w 0x3ce08c80f29053 0x28e440c837511a9 0x21363308c5c905b 0x241202ac0550339) (w 0x36fc27d48299052 0x197c1aa86b490bf 0x161c27d83ff079e 0x178c36585ea90c7))) (q (q (w 0x1c5c1a183a68d97 0x149e293864690eb 0x21de473847711b1 0xbb243cc42717d5) (w 0x192c2e680ed044e 0x1ce425e84e50d36 0x2e1c6038595079e 0x363427f40ed8842)) (q (w 0x2cc403184c11532 0x113c22488990bd2 0x10845c3859501da 0x266c48b887481db) (w 0x11dc46747398eba 0x19ee15f867a8ebb 0x32b2204c5ff0811 0x85432748758cba)))) (q (q (q (w 0x13fc2998c7901ce 0x36042608b2d084e 0x222e43a86ca910b 0x1a9c601827b0d85) (w 0x9ee1d683ab047e 0x31fc447c8850b2d 0x14cc0a5834f05b2 0x34c410948998982)) (q (w 0x2a643d4842701d2 0x165c16c834f0296 0x1a9432886470c96 0x1c8426088990a72) (w 0xd9c6e642139416 0x13c13882089133 0x822027c34f069a 0xbea001c9bd0006))) (q (q (w 0x36a444942fb87ee 0x298a1a6c3d90706 0xd421fbc093006a 0x12353c6a714fa) (w 0xb842b0489b814a 0x51c18781428ac3 0x461258010861f 0x23140a98b231031)) (q (w 0x182c544489f9a92 0x23462e189f8916f 0x115246dc65904a1 0x72439f48e180ba) (w 0x228c0e487d48e7f 0x208641088aa91d3 0x23f642581bf1055 0x36d21d4c3a90c3d))))) (q (q (q (q (w 0x26744fb846d00ba 0x268c1ec896e9213 0xcfc12d846d08d6 0xbec2be425b88ae) (w 0x1dd41d683ab0afe 0x1bd44bc86ed0e5a 0x2a6402442fb86ca 0x243e31a8c22921b)) (q (w 0x2bc2142c6050509 0x13b2488cba70896 0x1a62276c3cf0706 0x196c25e864b078a) (w 0x108424683831582 0x236c18683a6878b 0x368a246c03d1336 0x10fc03349178b2a))) (q (q (w 0x10fe0af83b680cf 0x18aa43fc87f0091 0x26d434c462b97b2 0xa8e15180049233) (w 0x1248fc49f1541 0x208c24649278136 0x17f45d88b8e891b 0x24ce1258d4a925b)) (q (w 0x32746618a450c02 0x1a741e58ac90792 0x308c2e386950cba 0x23a64748836927b) (w 0xc563ec856f0629 0x7140e4856f0f95 0x19cc3f64315862a 0x250650b88e90392)))) (q (q (q (w 0xf8c4a4c42518a9 0x1124297494b9b6a 0x354c26084a718ee 0x24408d81b6894f) (w 0x340c603899e8237 0x253e1e58d0b097a 0xf3a4a8c15f0a49 0x139e69b869909ce)) (q (w 0x2566616897b1305 0x7a4afc02514e1 0xaa436b49658c8a 0x67a36bc3af0756) (w 0x1ce0398293089e 0x12149cc550009 0x18c2f4456d8ada 0x39c5464063884a))) (q (q (w 0x2b1c2c6496781d6 0x25b614881d50372 0x205a24fc49f0d55 0x89c55646ab8cfe) (w 0x25de5328c2c92e7 0x1c7433681050669 0x87436a89bd0d8a 0x191219ac0d505e6)) (q (w 0x1a8c08a85ed174e 0x1b8c17e8c4d1172 0x1aec35f86c3065e 0x229442b88af06ce) (w 0xbf615582b10552 0x324c11b8a1112a9 0xbf4087801f1726 0xa9c453872d0f7a))))))) (q (q (q (q (q (q (w 0x1ec041807f132e 0x95c19a8adb069e 0x1a7c2e8834904a6 0x215c4578367000a) (w 0xac41548101114a 0x194426c42ab8556 0x320c34c88ad1bf2 0x165c1c589550ade)) (q (w 0x1fe40c28c93102e 0x43c08180cf003e 0x1fc05582fd019a 0x1f240d588a700fa) (w 0x1bbc37d872d0f7a 0xaac1a88725132e 0x4041b385d10692 0x19dc08a40ab8642))) (q (q (w 0xcc438986e305ca 0xbcc19a86c50d7e 0x6ac1a7807f01aa 0x95c12a8979132e) (w 0x2ac1d68c1d0e5a 0x229442b88af06ce 0xaec15f829c8157 0xbdc35185ed0c5a)) (q (w 0x191417285bd05e2 0x11aa08ac6771366 0xe0c2568df9078e 0xe2c35c864f18fe) (w 0x45400f8c930b2e 0x1a1438a411585b2 0x18ec26d82b50c3a 0x22d42f78a8f0d46)))) (q (q (q (w 0x3543628713022a 0x229c03d807d00fe 0x292c3e481ab069e 0x25e44cb89e71416) (w 0xd24396872f0e66 0x215c1b380050ba2 0x22d203ec101114a 0x30d41d582b50156)) (q (w 0x122203ec36700fa 0x2ae31a8a770c36 0x149432885d30d45 0x24946418df90c92) (w 0x2ac00a861b0b2e 0xa9a08ac5d10642 0x8ec42c82331752 0x14e429288ab0982))) (q (q (w 0x1a2435186a50ba6 0x45445c89b712aa 0x5417280cd01b6 0x1b0c45a87110156) (w 0xaa415882b50642 0x94c12a82d905e6 0xd441a78c350756 0x1c845118a0b0e5a)) (q (w 0x1f40d486f512f2 0x17441a488af10ae 0x6a203ec367000a 0xd9c03e804b029e) (w 0x2a9c050864a80fb 0x59404581b68143 0x321c27c8c7c8157 0x19cc6cf884e822b))))) (q (q (q (q (w 0x10f432d8dca829f 0x13043d481b31552 0xffc3ce8bc48367 0xf3c6098a45079e) (w 0x244455b8b35144a 0x34a464b42ab8b7a 0xb241d142b19a56 0x35e412582b10576)) (q (w 0x19fc30a82ab0c36 0x367c1a48679002a 0x18945e683ce8593 0x36443308a07181e) (w 0xafc14d87831a42 0xe1c69042e598ca 0x319417283a3059e 0x16cc5f4887e859f))) (q (q (w 0xbde22786250b26 0x200455c81e90e59 0xd7c1c78553075a 0x198417b86b30322) (w 0xaec14d89411a42 0x23ac1d182c5057e 0x185416785391b7a 0x367c42783490cfe)) (q (w 0x19e400a85950552 0x30120c8c6730592 0x25ac554853307ba 0x57c4178ab90982) (w 0x72403e814b02a2 0xb1416187ed11d6 0x367c427867f0c2a 0x19e400a859512b6)))) (q (q (q (w 0xb240c88b030ce6 0x162c50c4191800a 0x9a0f4c1b90396 0xf8c4438c8b0c52) (w 0x12c1b38b02804f 0x244c02487c905ca 0x72455c815f004e 0x1fb469088eb1902)) (q (w 0xb1415f82bb0586 0x19fc30a8191000a 0xb244278679002a 0x12a013cd9f0ce6) (w 0xc6c4bb419186ce 0xd9c0c88983063a 0x57c1cc88eb059f 0x367c339884f1572))) (q (q (w 0x992172c2c91606 0x19cc0dc858b0732 0xd7c02587c885ef 0x182451686b70fda) (w 0x1d241cc83cf11d6 0x19e400a82f705ca 0x19fc30a8bc5004e 0xb244278ab902be)) (q (w 0x244c0028d9f0ce6 0x2e4a025c6730592 0xb966458c910056 0x1244080818b1431) (w 0x213c2368c9308e2 0xf8c33982c91b3e 0x2ae4152867f0c2a 0xbf66cf82c905ee)))))) (q (q (q (q (q (w 0xa94197c5a3079d 0xb9417e8b030e92 0x5402583e31916 0x18545e282c90cf2) (w 0x368c299404b8cfe 0x185402584c11906 0xd2433c80150cfe 0x14cc07387a88097)) (q (w 0x34c43a142e58982 0x1854260823b05ca 0x542ca86730cfe 0x1dbc30a42e58cf2) (w 0x7a459942fd8cfe 0x1ad40748aa683d3 0x1d9c257865f1b22 0x286427d84ff07a2))) (q (q (w 0x7a43f683530946 0xd2433f861508e2 0x244c208884f02be 0x542ca895b05fa) (w 0xb9455c86730cf2 0x7a61648d9f0096 0x1219ac0270c61 0x2ae44c182f785ee)) (q (w 0xb24427804b05ca 0x17521c3cd9f0ce6 0xe1c37a879116fe 0xcd42d485030202) (w 0x19fc30a82fd03d2 0x19e400a85950b22 0xb24013804b05ca 0xb246cf82f683d3)))) (q (q (q (w 0x17541a98b7e85ef 0x1db404187930fda 0x115c20887cd0ac6 0x16544ad8591109e) (w 0x12c1728ab90ce6 0x12b41648d9f004e 0x19fc30a81e90972 0xbf617b8679002a)) (q (w 0x11b4206807b0ac5 0x244c1f1838317f6 0x12b425c82f705fa 0x12c1728ab903d2) (w 0x19e400a867f0c2a 0x19cc1648d9f109e 0x7a61f189088097 0x2b141c142e58092))) (q (q (w 0x18c217bc04905ca 0xd244b5874d0b52 0x12c17b84c1004e 0x19e400a867f0c2a) (w 0x20040a88bf485fb 0x13fc6038a190202 0xbf42388d530db2 0x130429c8d9f109e)) (q (w 0x19cc164804b05ee 0x19e400a867f0c2a 0x28640e0880085fb 0x18546a986d9180e) (w 0xcd633c80150cfe 0x20bc3f6843b180d 0x163450c81c10396 0xbdc17e81b9066a))))) (q (q (q (q (w 0xb2442780270096 0x19fc30a86731b3e 0x31b2013c679002a 0x7040e98847176e) (w 0x12e33f86150cfa 0x18c439e828b0021 0x1d342cb8879193a 0x2fe434a83111a62)) (q (w 0x462608c070b8e 0x74e550854f1279 0xf241e58bcf0ae9 0x6d402c817a8593) (w 0x2cfc1348a8d12ce 0x1d342cb81d30592 0xd2400884c10f52 0x185401389550cfa))) (q (q (w 0x4633c80150cfe 0x1d3459f83c50b2d 0x185426080111aa6 0xd2433c80150cfe) (w 0x1a62008c02712aa 0xe0c32d81d38f6a 0x1024140426989fe 0x19741e786ad0f2e)) (q (w 0x1932140c1d30cb6 0x1ab2164c6990be2 0x19741e78d4b0b1e 0x2bac2e482c90cb6) (w 0xcfc1ec82810b2e 0x9a422b84fb09fe 0x255433e80110092 0x19e400a8349004e)))) (q (q (q (w 0x11aa134c67f0c2a 0xd344d78281886e 0x12e41c1899d0e7a 0x440248269098a) (w 0x19e400a867f0c2a 0xa02008c0270cfa 0x13fa134c4870836 0xa0625c865b03a6)) (q (w 0x109444982fd879e 0x196c16484fe866b 0x165c42982c98972 0x1854134833f066a) (w 0xd2433c80150cfe 0x9a622b802712aa 0xf3c4ce88910e79 0x9aa19ac2810706))) (q (q (w 0x17fc2d3862f1afe 0x9ae24387970832 0x121c59880f10e79 0x19f419a826b0b2e) (w 0x19fc30a834904d2 0x9c4aa8679002a 0x352c32e891881e3 0x11142e4862f0b1e)) (q (w 0xf345d080f105a6 0x165c00884870792 0x9a433e833504d6 0x19fc30a834912aa) (w 0x3c60138679002a 0x24ca134c67b0009 0x10f434e86310cba 0x144c3d742d38c7e)))))))) (q (q (q (q (q (q (w 0x1cd44ed857d0a1e 0x384c5df843114be 0xcec1b383cf18da 0x1a6447185c70642) (w 0xbc432e8a730d2a 0x37e429f82691a96 0x19cc16984c10972 0x161c49d80f111ee)) (q (w 0x12344ab867f0c2a 0x25540088679002a 0x384a169c0270cfa 0xa439e42f18736) (w 0x1f9441384330156 0xe6c47181e103b2 0x19f46e382f1023a 0x19e400a867f0c2a))) (q (q (w 0x7d43f241d98372 0x7040e58341104e 0x76442387411b32 0x255400885871276) (w 0x766169867d004e 0x30ac31f84b9063d 0x18544aa8679002a 0xc746c5431f8cfe)) (q (w 0x209c52480e30322 0x21c44a388f70692 0x367219ac67d108e 0x1f9403d82cb00da) (w 0x242c0c887c90356 0xc7c4718335108e 0x208c4ab81d901e2 0x24ec33c801505a6)))) (q (q (q (w 0x19f44aa80110b0e 0x35f46fc42cb804e 0x211c165814b02be 0x5433f86150cfa) (w 0xb2e00880270cf2 0x22640db80291b65 0x14040a58d7503c6 0x11c61641e3823a)) (q (w 0x14843b887370da2 0x12b46fc853f03c6 0xb2c08e8bb70f52 0x3c418f88e306ce) (w 0x19fc30a85871276 0x44169882312ae 0x19f433c801512aa 0x297a023c1d9004e))) (q (q (w 0xd9c1938345173a 0x255c1128229074a 0x255400882d31046 0x76433e8679002a) (w 0x78e013804718da 0x78c165c39b11c5 0x255c2c3893b0a7e 0x255400882d31046)) (q (w 0x9c33e8679002a 0x1304447874c83c7 0x19e400a867f0c2a 0xc7e00880270692) (w 0x9c18f81e31bf1 0xdb420685a683c7 0x211c0838d4515b2 0xc7c6fc853f03c6))))) (q (q (q (q (w 0x255c0ec804718da 0x161c49d82d31046 0x444aa8679002a 0x19f401380f11216) (w 0x2b2424e8dd2808f 0x78e1e58dd283b3 0x1b3c29f848d1235 0x24ec485801102be)) (q (w 0x78c1a984d703b2 0x19e400a895501e2 0x19f4023867f0c2a 0x376459f4011804e) (w 0xc7e0f082ca85a7 0x19f40088d9f108d 0xd9c1214011804e 0x90e3bf87370596))) (q (q (w 0xd4c00884a71bf1 0x3c402381d903c6 0x5433f8615004e 0x103458540118cf2) (w 0x5ac3a0890d19c6 0x21e439e8dc70232 0x14e41e48a250aea 0x221459f863f07a2)) (q (w 0x165c3d4896b1a62 0xd24485874d08ee 0x13044aa801109a6 0x19e400a867f0c2a) (w 0x1cf2013c67d1276 0x2a344b38449153e 0x5c42cb83cf133e 0x13043d48d310e9a)))) (q (q (q (w 0x18541a48027008f 0x19f433c80150cfe 0x17c4076899e804f 0x1d7c3d4864b0b2e) (w 0xf2c32d89a303c6 0x25540088349004e 0x5433f86150982 0x7b46c540278cf2)) (q (w 0x342410988e30dea 0x15440dc88270b96 0x22142c683210a72 0x165c1698bf912ae) (w 0xf3c08086510cb2 0x13fc0e9874d008e 0x13040138b4b0dfe 0x19e400a867f0c2a))) (q (q (w 0x19f44aa80110692 0x172c2a18b80804f 0x211a023c349104e 0x1eb439888e300f2) (w 0x40434a8651008e 0x34dc4e184050642 0x242c6fc801109a6 0xb4c256848d12ae)) (q (w 0x1242c38cd509ae 0x544aa81e3004e 0x19f433f86150cf2 0x31b41b3843e80f3) (w 0x79c0f988e3108e 0x2af432880470f5a 0x162c16984ad00f2 0x255c6fc80110b0e)))))) (w 0x18540138049091a 0x255433c80150cfe 0x798cfa 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312457168329756901889176383086632),(2,174),(5,98967590600839),(7,98967590600843),(8,16173719607),(9,657604719695413264),(10,1982578),(12,1094504467595583690),(13,127242025229758921382625287),(14,1121523315909451977),(15,14362820694),(16,1085494517749588166),(19,126458534518839),(20,14429577351),(24,309512515282083774287235506190),(25,1139543212648267957),(27,7416311777694326096007),(30,1139547611231649980),(31,11806208973589243486237),(35,569499570790448389056774160443),(36,1094496220117393614),(37,8486448083158146752541),(38,117570471193471488694116358),(39,6368939089060312379133258705018920),(40,117570471175457090184601610),(42,4462669911486872350414054800654482),(49,1062978718636040331),(51,9887873682463994781706),(53,34458075608697675058839570),(56,76472122120488911333630093),(57,507612242114560930430376452250),(58,544755278406032920444406988938),(59,515044717463179285298995609736),(60,1035951623178248247),(62,309517350985362219609727647761),(64,15436562490),(68,193138594659002634868287946758),(74,968388282986668167),(75,87420906364982),(76,136904768495777),(78,1058459725644046478),(80,74962366929137810728763538),(82,932341339932188702),(85,5903674262249538723979),(86,111225787599529900205940815),(87,1441249191900184608),(88,9335137998013873062076),(89,1121523863450353816),(90,1008911880251703329),(92,12986944727088460570656),(104,8855486620552029077654),(108,557105359801759038414996586510),(110,127242468005662085500534803),(112,123314123386405014953541657),(113,2535548817783202240660741470543901),(121,64987511238522682488291475),(127,64078972100324597892792456),(132,117657944973335),(133,117658348617751),(138,4929197530297747504649627273150598),(141,5903674260600472608903),(150,10551803340134145040398),(151,1012654900665982928595003195398),(152,1531958),(156,11807033183448947097632),(157,8929264586899236511901),(158,1139547611097522389),(159,37781108803955435071840278),(166,1121528813870252205),(167,16643448862),(173,76473745654655325192831054),(176,106394327000142494650777632),(177,716158662817660982),(180,707150362641645626),(182,297137347494716231541116469282),(184,1094495120404373705),(190,5111711971772808855189187672096916),(191,123709286916303),(193,9298240005718076661856),(196,58034269075629479643316253),(197,309514329630138465305336471574),(200,86745039536134485736423450),(203,139102986346675),(208,37782510941182860168790047),(209,8043708259925788049435),(217,616567590700032061075007062175),(231,118210990121095),(234,864778000343892001),(235,1008893188419747873),(241,1094501167718375630),(242,8117283551094550700171),(244,127008023118031),(250,869295894763380881),(253,869298093518168209),(260,32040223802813787805122570),(261,2028404386284037923462673126735878),(262,309519165923793816569373777949),(263,91819019944070),(264,94018043199622),(266,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194621209362531),(278,111234457600773039487164461),(279,139103321718941),(282,95668787273862),(283,126455112851590),(284,126455515504774),(285,1053963273782313099),(286,1139543212648169648),(289,7160260090566524409679371659640857),(291,1982567),(296,16712106153),(300,15827815375333176762400),(301,76473745627638126549262478),(303,14362001441),(304,116010960453811),(305,321263112565330333312722423503567937839244),(306,9150593972440189042721),(308,136905372598441),(309,8892389103253648261258),(310,1085481322133446801),(313,309519165923766794971609792538),(315,1032515439619671655611281924127),(316,1121528813467541680),(317,64475265903537215234865257122017591328),(319,712762),(320,1121529912308179130),(322,1139539913509404845),(324,1121523314097250473),(326,1085494517279613073),(328,1008911880251736097),(329,113813011087499),(331,75264561580639609352175791),(332,4766925871952262943298156806602913),(334,98967590600758),(335,1450127),(337,1400975),(341,9187573055923462791344),(344,9187564043223227007144),(352,106114751537206),(356,9187573047676051824826),(357,126454508339264),(359,309512515282083773737479692314),(361,1035946125889773774),(363,601676641603635984366515249166),(370,8966158072847431033040),(371,1013423729169260689),(374,102266662445202),(375,2434136767347830231678982132613144),(376,1035915335670964257),(378,864778000343957537),(379,8966203114341464228055),(381,390660774542806199975480254115423709274138),(382,9187573041627999568058),(383,1589814654229069838),(384,1008893182312103969),(385,128150416794022560659816468),(388,129206173704365),(389,134702188298408),(391,815239503753166984),(394,72846082531392026856136735),(399,8486218402328748498961),(404,9187573050424696651975),(405,136352327991353),(407,954876933879414926),(409,139103321694353),(412,1121529913448865973),(415,139104932995150),(419,968389380619354264),(421,15436726350),(422,8892299034010014261387),(425,132505379938449),(427,12802603372845937917984),(429,9039999091788108751027),(430,9335147007963584798933),(438,15705358442),(440,1040455773166362759),(441,66496823744058005491163275),(444,1585388571379499040),(445,851283145185796150),(446,8707921672962785812686),(447,29319845736439718850330655),(449,132505379938511),(450,869298643206905910),(452,58337459990950886725853323),(454,3121505),(467,9335174031206992150696),(468,34156139261156903793131568),(472,1878051628255952970),(475,2398346975798534291481),(476,2821383229397899311282636729155942239196946584),(482,75264598474127206478651599),(489,16617114724944771795730637837180223498),(490,309519165813032273038830600224),(491,12027736550504451858438),(496,1139547611231772903),(501,1121523866068074683),(507,435807790716356108556700885127),(508,623997044398305785206686482577),(517,1012669107979486760398422941730),(521,57491443542417847953778846112267059206),(522,13577312602188029632529),(523,8523382166934332252302),(532,7932820613957418115208),(538,139104932823221),(539,13892706443),(540,517249969260297448407461202620828797698114),(545,8486515705333017067720),(547,1117024664621293736),(552,16912449594),(553,139104395993248),(570,8855491084563197567006),(574,8966099522201434030248),(575,111234162421339913628229664),(577,136904701452472),(578,1878069771875614780),(580,2031858),(582,139104933011676),(583,8855486620551492485288),(589,123709823328401),(591,1013430323420274833),(592,123708481208477),(597,1121529913046376658),(602,12470512451469814947858),(613,9335142492817743012045),(616,8560329705974331482318),(617,16108011632),(618,12323393359143632035854),(619,15436218384),(620,14020088509750865256508),(622,75264598433589311468798109),(627,1121511219872071829),(630,9187564032779678744752),(631,12322825909438941618190),(633,7637740259473471168566),(642,123314123386405015691821122),(643,3894532163067044434132054464266257),(644,136905506840755),(645,9298212975317508284491),(646,118207903088787),(651,1139543211641249949),(659,623995533241026763870011367643),(660,136905372278937),(662,309519165923789306921090285597),(676,1139547611097522345),(681,139103053766856),(683,1040455772226838663),(688,37783396492986988307603485),(689,27506087995559712257204238),(691,1117015865776390177),(692,9298023790048297885727),(694,129207784562827),(695,132506251927705),(696,7707909931336695836263705259753531),(700,616567590146571189319584022696),(701,64987437370481044064665735),(705,62870636581025026764054663),(711,16174686381),(715,15705358563),(716,16242229475),(717,16242262243),(718,1090000867430719627),(719,66496823744058005826723980),(720,307042076882487431396084695084),(721,113813212414094),(727,15705227370),(728,9150666051479267508390),(732,1121530463137849543),(733,13282196222757367775272),(735,71335294236807155785498762),(741,8486340029207381065789),(747,1080987069696835665),(748,2535585955985303143781221217329166),(750,132506990543021),(755,8670987641972487217325),(761,240188176272882659873069162527),(762,792729752825872427),(763,12765664863547799822362),(764,1139547609620979900),(765,123705595469969),(771,1121524415823773900),(774,123709756670152),(776,76171182140358783877128334),(777,72846451650959024357851345),(778,1753174),(779,11621863147636018077725),(781,136905372786872),(785,12987016787981905428497),(789,8892389113699075989684),(793,10551785325185745502233),(795,139103321661585),(796,4612203982417885093917),(798,40378910950389088109584995642031472666),(799,1049465171444646094),(801,111230030769548350676860982),(810,990912328639283339),(811,1139531116678127770),(820,12987016787981637378080),(821,8265123235304366096417),(832,14462787848422581518390),(839,76171218979794943164678300),(840,1020099166546597742856454406176),(843,9335174029561348718773),(851,37782916774041237999403034),(853,10469695516),(855,9335137990317962666160),(860,1094498968695120058),(861,14351864145614343323654),(862,8486466158039661658246),(863,14499438098204019736582),(864,10551893412126692392977),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,1040455772629491847),(869,1058470170803470504),(870,3772884750793626197420324711481376),(871,3579082724898160984081),(872,3547451),(873,37782916774058281973399612),(874,14499591230488700059682),(875,792352958149339777467081490464),(877,3318029),(878,9298167906338033598497),(879,66499000698567076326113426),(880,124829523330987212035842065),(882,869296444452053127),(883,4198949041531298524770264944992278),(884,136905506594969),(885,626465367804920604102992543777),(886,3416349),(888,8855419053355559501905),(889,3023135),(893,3514655),(894,3547423),(895,1121529913986040021),(896,14499591248083033849922),(897,3187015),(898,3219811),(899,130306826453197),(900,120960977133715),(901,1040449725315276938),(902,136905573703833),(903,7416298266895443984529),(907,139104932503705),(908,1085466478256726161),(909,1292586425543950368),(911,136904701386921),(912,3416379),(915,1058466322848489614),(916,3350845),(917,711649014735487006),(923,3547457),(924,5132066197314351256866747389124761),(925,56825306493165181198278795),(926,1035908187906162790),(927,34155069282443883503108113),(928,8486511167094544711713),(929,1116972981198831736),(930,15052993570294320398402),(931,26296350451642499535708185),(933,1139547611231699154),(934,1094498968695095482),(935,1062978719373934731),(936,76473745650164372164190415),(938,3481935),(940,104576695564622343550132250),(941,1103514964244193426),(942,8855274878243026100282),(943,1121529913046393045),(945,2892119),(946,9298140877039728304144),(947,264946977058590268120166260767),(948,11806749441829015871520),(949,9298167939323516395550),(951,127008023134415),(953,9298140884736309698590),(957,73450914556265487358607560),(958,11585118278274758623261),(960,554655172533157426116802183201),(962,76171477315286115515269330),(963,39881505218988893578570703974904840214),(966,70730278001249820706267283),(967,1035949424760234190),(968,3416427),(970,1067469673812541582),(972,1040449725651320982),(973,1094495670428213395),(978,1139544862318485724),(979,9003105606939157643476),(980,133605361377430),(982,123709823656093),(984,309519165923789306371334471709),(985,38884462676264130927647717288361721888),(986,9003105598140916899991),(987,34156139261156903793066016),(988,11585118263981107462170),(989,11585118260681968443421),(991,37783212016548400826384464),(992,11584848044704326213661),(993,1558361475721682970),(996,10551893412126692425745),(998,104576031409769848825667615),(1000,8486488679886492393677),(1001,1139543212648112304),(1006,118479157797546218477649944),(1007,6862999541770848927915),(1011,16912449600),(1013,71032730812567764683939986),(1018,684627416971264024),(1024,16644276252),(1026,1094498968694907027),(1028,8043618172539877081231),(1030,15436333086),(1033,554663635604325655665584472097),(1034,127008023109779),(1037,76473450479738995181469876),(1039,626470506219332373586554446000),(1040,981886976972283931),(1041,1139547611231649965),(1042,96718677547955176427749399),(1044,9298140911124588765262),(1046,1135009371148263485),(1049,133605831188693),(1050,8855491110951476633678),(1056,66498483964537087903039633),(1062,1139544311152943261),(1065,76171514199766512648708300),(1066,24181431293125797785845777),(1068,80273610948662),(1070,837749804301860922),(1071,9335065932723656474831),(1072,58034269170230913495998497),(1073,5132051336593160201176961126981811),(1074,139104932765880),(1075,15436873824),(1077,981864992377716826),(1079,1008886590141939808),(1081,133605831123122),(1082,136905506963637),(1083,8855365002463449587776),(1084,8966176086146227085451),(1085,24181431311140196295327758),(1088,1135006073687965820),(1090,1094503916833038551),(1091,1044962122311327951),(1093,9187573052624592257192),(1094,66196547657538609962229900),(1096,1094492920844198035),(1098,995415928602190022),(1099,133605092409491),(1100,75264192123261402676158496),(1101,113809252540446),(1102,1044962120431968425),(1103,8043618172539943247899),(1108,55617266144289887205113992),(1115,9335137995814782705837),(1121,1085494517749383337),(1128,9335174025712856998109),(1133,139104933011625),(1136,71334740861516985543000203),(1140,864777999537848353),(1150,8855148809891133005857),(1153,118477903405421912725274630),(1156,1040449725382910150),(1158,8966113033551817031834),(1159,1135044011469906035),(1160,1121528813870227632),(1163,1094503917570711699),(1164,1121530463943147706),(1165,16913318012),(1166,7859141725703172726920),(1167,1013431426891325585),(1169,16913186940),(1170,1884374),(1171,13892722831),(1174,76473450479738995382894798),(1188,1058459725174530187),(1189,8671010164368804798598),(1191,4929207431702367910972120286478471),(1192,12765556771658043711519),(1193,963853886832238615),(1194,2031846),(1196,309512515282083774287235506198),(1199,114363102060679),(1202,15436791994),(1203,1058466322848080019),(1205,133605361377478),(1206,7932964729695451136033),(1207,1058462474557808840),(1208,12322934001327489499206),(1209,1080969475833340048),(1210,113813011112078),(1212,3383583),(1214,1445673074652561430),(1217,10551947470165694996502),(1218,6420237140058287759494),(1219,1589806406348177440),(1220,1058459725644292241),(1222,1292568830941724704),(1223,8264979067335235330075),(1224,1094503917638443206),(1225,12986944725439260139551),(1227,3383611),(1228,8855473062466563088465),(1229,139104933011640),(1230,118211460325511),(1232,74962367014719950362837190),(1233,1139547611030405333),(1234,1139531116342493384),(1235,116562259992721),(1236,954876934080757899),(1237,10551947470165694996494),(1238,86441775180659589822799886),(1239,121510196502728),(1240,116009685147786),(1241,2031703),(1243,2031830),(1244,1008911880251637793),(1245,1094477525801844870),(1246,282280554095039643588122443794),(1248,8560329705974331457736),(1249,118211527385238),(1251,118211795427475),(1252,2629947),(1253,309514328670813196232205615135),(1254,1139543212648366288),(1255,1945623766286172220),(1257,132506252337312),(1259,123708950970513),(1260,8670987639222433071242),(1261,3514721),(1262,5050916749743348250800121921994896),(1263,1445708812874547232),(1264,132506252288160),(1265,3121473),(1266,1058459725174284427),(1267,3383643),(1268,2892123),(1269,2842939),(1270,2580767),(1272,1134987379708313724),(1273,1013431426891784399),(1274,139103322103968),(1276,139103322218696),(1278,16644685902),(1279,14362869824),(1280,14362591262),(1282,9335174030110903369933),(1283,139104060407989),(1284,9150301215920327696438),(1285,3416445),(1286,136354475982944),(1287,14315123807345938333762),(1291,16644571200),(1292,16644833376),(1293,1139547611231699122),(1294,1094504467595583658),(1295,3383631),(1297,3416411),(1298,139104933011688),(1299,8634058125577939419334),(1300,1080987619922919581),(1302,1139543210634641553),(1303,1085494517078286505),(1305,1292583126337929242),(1306,16644694215),(1312,936862535235289233),(1313,76473745650166570851860680),(1315,132505111175335),(1317,3481969),(1318,3579078221848289452046),(1320,1135030266030686301),(1322,1080987070167130256),(1323,8634058125027579117706),(1325,8634062630277010899082),(1326,7084382987553988771984),(1327,37783211921949166198521888),(1328,7674750867052342616200),(1332,133052987965608),(1335,18136064199188363872485390),(1337,136905506693301),(1339,1884275),(1340,19647258443765338347929626),(1342,3121467),(1344,1058466322848465038),(1345,129207784038539),(1346,1139543212648317098),(1347,4612172457219889520669),(1349,132506252443855),(1350,1058466323049865370),(1351,14020088508102268911676),(1353,12885426206),(1354,118211393167510),(1355,8302003220902328230038),(1356,1094495120404332698),(1357,13577366650333239574576),(1358,1040449725315760270),(1360,123709890977992),(1361,7084252354570109820987),(1362,936862535503962271),(1363,103916332540050),(1364,120410617782426),(1365,128108205932745),(1367,116562259968199),(1369,1135044011537268948),(1370,1008923428546789520),(1371,1121529914053157077),(1372,16644784218),(1374,1121530463741853896),(1375,15101173963),(1379,8302003221998886633617),(1380,132506252378321),(1381,15101173920),(1382,139104060407869),(1384,1094498968963555482),(1385,1058466322915647686),(1386,8154384215269987958920),(1387,15680295474736128606282),(1388,27808651491856696322809878),(1390,127007620407462),(1391,1099011915513651410),(1392,1292566082363932698),(1393,76473561092630749182853276),(1394,8634067138824709456076),(1395,11806479192865420607517),(1397,9298244509318241820880),(1398,73752592532275843088703636),(1399,13356005721448725102666),(1400,1121528813870252208),(1401,10551974491763392094230),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1406,616566986089566315569118585039),(1407,12765709902292852490266),(1409,16913465468),(1411,1139539913509396685),(1412,34156139369260888915304480),(1413,1589814654229102662),(1414,29319698112943136233275424),(1415,13577312604388730871887),(1416,12987052816778052313120),(1419,136904701190297),(1420,9335174027361318961352),(1421,1121523315976560841),(1428,76171514199766513923891408),(1429,9003002017000365203609),(1430,14430126215),(1433,24181431311140196295327761),(1434,136905574195431),(1436,123709823811791),(1437,34155069322960886986653713),(1438,76171477315286115515252910),(1440,71032878391039350506381512),(1441,15906644173),(1442,130307229122760),(1443,1562802403186180128),(1444,10551929453568162258970),(1445,1094498419207758029),(1446,1139547611231781084),(1448,15348200029416728420384),(1449,1053911039865626678),(1450,136904701657257),(1451,1094503917571096746),(1452,65894353303314524758671559),(1454,16644522042),(1457,9298276039463033012434),(1458,8855148809893817745441),(1459,10588994112040552849437),(1460,29319845686895725909377038),(1463,1058466323049701515),(1464,8707921672962785788108),(1465,309519165923766794971811274812),(1466,1139544312227045589),(1467,129758144512075),(1468,309514329630138468605683433504),(1469,14020088505352482938909),(1473,4612208486017445355549),(1474,1292568831210225696),(1475,9298240006267967611082),(1476,76171292834334579537576138),(1477,76171182131347190535807180),(1478,14430027799),(1481,118211392749703),(1482,13577366650333239771216),(1483,986399382491603098),(1484,1058459725509378102),(1485,75264524642109967228846280),(1487,16711065657),(1489,34155991687204313848217632),(1491,1121528814205984944),(1493,14429085767),(1498,16644915306),(1499,118211594150041),(1500,139103053611165),(1501,309519165923712737481087778833),(1502,9335146994218279608473),(1504,1089990971021230278),(1505,1089998118048161993),(1507,1121523315976626377),(1508,127008023060630),(1512,16644964464),(1514,133605092925590),(1517,123615100291544634567647238),(1521,37783211944482009621430304),(1522,37783396411922745173442592),(1523,113808983597131),(1526,9335174031210750632136),(1527,127008761258150),(1528,73450951463264434129682638),(1529,127008022642823),(1530,29319845686869884500394006),(1531,777500098112323837167787278395),(1532,1121514518809747640),(1533,1085484072322023622),(1534,1089990971021205705),(1536,120960977158219),(1537,114859759342597481028821024),(1539,121510733349021),(1540,1121523315976298665),(1542,1044962122310992040),(1544,1040445877025063113),(1545,9187573052624927908041),(1546,9298280542513911357651),(1547,1085473625149415478),(1548,1085496717980852429),(1549,1121528814004502732),(1551,122407096840658888262115334),(1552,9298280542513911357661),(1553,1135044011537342665),(1554,940931153109499728499986358304),(1556,1139539913106604205),(1557,136904768495769),(1558,11806479192865622130720),(1560,123709890822301),(1561,123709018407069),(1562,11806479192865622065184),(1564,4564002723181297032928555589623839),(1565,1302582),(1568,1139539913106366621),(1570,1008893188151312417),(1572,15101239470),(1573,123616834470152191827386402),(1575,282280554205729115229634494482),(1576,1080977166776803382),(1577,73450582456301171074187318),(1578,932356186829086859),(1579,129206643695786),(1580,442398),(1581,120960977551507),(1583,4295409694),(1584,1044962122311000233),(1585,1589821252104241226),(1588,7674777865008324853814),(1589,869296444452053046),(1590,15436283928),(1593,38219199569457789008807764962986541190),(1594,118210788909194),(1595,8265082710607321956496),(1596,98416425255046),(1597,869293696008462390),(1598,1094498968359354514),(1599,1094498968963571890),(1600,1094498968963571893),(1601,8966135553749580988562),(1603,1040455772025503878),(1605,1040455773166624934),(1606,986402131404865678),(1607,1040449725651321031),(1608,8523413693780991524998),(1609,127008023109782),(1610,128107534688406),(1611,1121528813870399654),(1612,123705796829329),(1613,1013431426086076573),(1614,1121528814205796553),(1616,129207784546474),(1617,9298140900131283918875),(1618,6678437513345541177480),(1619,1085496717980573866),(1620,14631485530),(1621,187),(1622,136905574211810),(1626,8523413693231168536710),(1627,1094503917571063974),(1628,1094503917638443174),(1629,995415378779332754),(1630,8265069192108837552161),(1633,1085495068646342832),(1634,12322906976431257542726),(1635,12322906976431257542670),(1637,1139547611231781052),(1641,968389379210018962),(1642,123709286916241),(1643,6789217058629136621704),(1644,1049465722005807314),(1645,1085496717980590253),(1646,990912328102027403),(1647,8043618171438351753274),(1649,12987016787981905813536),(1650,1094498969366208720),(1653,132506252443860),(1654,10604142622),(1657,1139547610761887925),(1658,12765628834750780792858),(1659,940910601039015841510602686524),(1660,1581110),(1661,1044962122311098536),(1663,1121530463943221479),(1666,716156463526002742),(1667,8892375602350840471697),(1668,37783211921949165929889821),(1672,12765561280206010277919),(1673,981899631557959818),(1674,15385147569556775731260),(1675,309519165923789313519502458912),(1678,981871590654828571),(1679,9298240006262598221958),(1684,124806650757288),(1685,98967590600871),(1687,1099011914909573335),(1688,133605361377415),(1689,1012654900665982928595003260938),(1693,1040418382992457758),(1694,1094495120404078731),(1695,10671554584),(1701,1035926881885814886),(1702,9187564043226314031272),(1703,1085495067438088337),(1704,1094502817254269082),(1705,1094495120404390089),(1707,11806208974138932191257),(1708,9187311814154826997899),(1709,8670987639219748421766),(1710,41875225666782005104206695762565955729),(1714,123315045737123898500644930),(1715,1058470171944280203),(1717,9297870667660967288857),(1718,1058466873409659027),(1719,1058466322915647623),(1720,14428987415),(1721,9187573052624927580329),(1722,8486484144393913065499),(1723,15101198369),(1724,1121529914053157045),(1725,123709823361177),(1727,71335294263840300300902575),(1728,1094495670428688586),(1735,100949475383920686996774982),(1736,1139544310817661106),(1737,56825306493165181198278796),(1740,8486367051903113371681),(1741,62871558931738411075223692),(1743,159),(1744,7084401006901038776476),(1750,8966131047950527881366),(1752,7859263322892843270280),(1757,8302021239699354034383),(1758,193),(1763,133605092483219),(1764,968389382095683719),(1765,8966158071747718054092),(1773,1414215499172503602),(1774,5111761487557965824537955056091168),(1775,1058470171273437386),(1779,5111761502069282085085689812615227),(1782,27808651527885493341773846),(1788,15436824666),(1790,16174686353),(1794,8634085138376321482785),(1801,1035933477612822561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4741d080ab13b1 0x6e40f08e130fca 0x276c28f8ce3081a 0x1ef43e2836d13ce) (w 0x238c1b386a516e6 0xd2433f86150cfa 0x37e429f801109a6 0x7d46a540ed804e)) (q (w 0x36641af834103f6 0x1ef467184d90e82 0x1b3c4f387e50eea 0x14fc423815f1a22) (w 0x19045db40f19276 0x276c67180ed1c26 0x238c1b386a50f8a 0x5433f86150cfa))) (q (q (w 0x14fc00884d30cf2 0xe6c32880271bf2 0x37e400884d301e2 0x12424689571216) (w 0x24ec33f8615004e 0x1974328867d00f2 0x3b64aa8679002a 0x135c0ee824319c5)) (q (w 0x1cf463680fd03ca 0x442698dc7176e 0x24ec29f81e31216 0x12344ab8df900f2) (w 0x197433e80270092 0x3b42568b2d12aa 0x19e400a867f0c2a 0x1d046158d9881e3)))) (q (q (q (w 0x40407888470316 0x3b425684ff0c7e 0x12424689571bf2 0x5433f8615004e) (w 0x24ec23b89550cf2 0x242c00884d300f2 0x12c12c40ed8cfa 0x11c35284ad0f8a)) (q (w 0x194407688270b96 0x242c00884d30692 0x37e403c893b0a7e 0x9c024848d12ae) (w 0x19e400a867f0c2a 0x1d02025c67d12aa 0x3b634c83410736 0x12c0768d9f1b31))) (q (q (w 0x19f44aa80791276 0xacc18b804e81db 0x2de41d58c03151e 0x251c00884d306ce) (w 0x9c6fc853f0cfa 0x3c61cd8846809f 0x1a5431f84ad1a22 0x279c505804f11c6)) (q (w 0x1dd43bb87370da2 0x12c0768ce30efe 0x1e449d84770a7e 0x44269848d12ae) (w 0x12433e890b1bf2 0x19e400a8955004e 0x2a9a025c67f0c2a 0x19643a58649098a))))) (q (q (q (q (w 0x37b40da884680f3 0x3b6080825b095a 0x3254202859709f6 0x2af448c85390802) (w 0x19fc30a848d144a 0x37e433e80110692 0x5432c804b004e 0x1d0207ec9550cf2)) (q (w 0x165c12d8739036a 0x2af448c8c95080a 0x15dc07e848d144a 0x441a4867f0c2a) (w 0x196402580270cfa 0x3f64aa8679002a 0x14e442f80ed0b2d 0x123448c81b9152a))) (q (q (w 0x1bfc0bf89f5157a 0x185432c80fd1276 0xd2433c80150cfe 0x37e433e89550022) (w 0x260a076c04b004e 0x9dc0c8872f104a 0x544238d9902be 0xd9c0138df90cf2)) (q (w 0x19f4076895711c6 0x26742128d1e81fb 0x22442028597091e 0x2af448c82510d2a) (w 0x19e400a867f0c2a 0x12c4aa80110692 0x41c4c141b581da 0x211a078c0f103a7)))) (q (q (q (w 0x209c6ba8c6d0c66 0x238c0fc834103da 0x1f1c39b86fd185a 0x14e40dc83210d42) (w 0x9c59c858d0d3a 0x19f407689570096 0x25540da865b0ca2 0x31b20ecc679002a)) (q (w 0x30b4471834101e2 0x255c0138df912aa 0x3c6190867d01da 0x11c3f280ab0e79) (w 0x140425681e107ca 0xd0408e8bb711c6 0x19fc30a8dc705e2 0x37e44aa8679002a))) (q (q (w 0x3b44ab804b004e 0x6e40da86510cfa 0x3f41a08740808f 0x255434e80f1008e) (w 0x1a843e386fd0e6e 0x37e40ec893b0a7e 0x255c0da8651004e 0x2612023c67d01da)) (q (w 0x13741cc80991aba 0xd7c1b385cb11c6 0x17a403d825314de 0x37c20c815f08d6) (w 0xf3c423810101ce 0x13144488dc709fe 0xdb4031899d0e7a 0x185402385ed0bde)))))) (q (q (q (q (q (w 0x4426983490cfe 0x255c02580271bf2 0x6d432d867d01da 0x11e33c801512aa) (w 0x173420c82250b7d 0x267439e8891079e 0x17bc1b680630732 0xd2433f86150bda)) (q (w 0x255c025801109a6 0x5432d867d01da 0x6d44aa80470cf2 0x6bc03d809c81e3) (w 0x2fe40808597079e 0x344425684ff0e9a 0x1ef44cc86fd13ce 0x3c435087bf0f8e))) (q (q (w 0x185442380fd02be 0x4426983490cfe 0x5432d86510096 0x11c34985b70cf2) (w 0x37e429f81b512aa 0x19f40768957004e 0xad431e40479b3e 0x238c26b85cb1aea)) (q (w 0x7b40f581e705da 0x4426983491b8e 0x3b44ab80271bf2 0x196c59c85390cba) (w 0x24ec2c681b90096 0x6d44aa867d008e 0x19e400a867f0c2a 0x297c18d8982813b)))) (q (q (q (w 0x3b44ab83670322 0x57c0da86510cfa 0x74a07ec0271bf2 0x1a8463687c70dfa) (w 0x3f447180f103fe 0x14e40dc809d108e 0x11c49d8b390b1a 0x255c02580271bf2)) (q (w 0x196c328867d01da 0x19e400a8955036a 0x279c2568d10808f 0x15fc080877509fe) (w 0x211c0af81cb0f0e 0x11c4008867f0c2a 0x24ec29f89a709ae 0x6d432d804702fe))) (q (q (w 0x12c33c801512aa 0x3b44ab80271bf2 0x13c165409d8cfa 0x1ddc39b86d11416) (w 0x14fc238857f0efe 0x196c023817f1276 0x19e400a8955036a 0x255c0138df90096)) (q (w 0xc7c04e867d01da 0x269c49d84d7013a 0x12c33e804702fe 0x544aa81b50cb6) (w 0x5d410a40278cf2 0x1ea455481230242 0xad43f740478982 0x12e61683af12c6))))) (q (q (q (q (w 0xcba01ec0790079 0x16e427d404f87c6 0x2763da869a80f3 0x3b625c8cd90591) (w 0x130464180470dbd 0xf3c19484fa808f 0x13ec2d4874c81e3 0x3f42d4880481fb)) (q (w 0x1fc02640fd89f6 0x326203fc1ad0352 0x182c35b41b583ee 0x6540a441d98702) (w 0x103429c8b6883bb 0x14ba0f5c5370a66 0x25e4206877506f2 0x7ac0a581ab10f6))) (q (q (w 0x1eec4f6812c83d7 0x2c63e980b0825b 0x7d60a685bd09a1 0x8f2097c12f01c1) (w 0x28c23740b18162 0xc2051c42107ca 0x93444e40318106 0x7ee0ff858c83ef)) (q (w 0x1fea0ffc1c30d81 0x19bc4074213873a 0x19cc3fc423d900e 0xe5c3fd4243901e) (w 0x9361ba836f0ffa 0x2ba128c1b50f95 0x17b43b8862f0e6e 0x150c54381550a46)))) (q (q (q (w 0x12e416940af86ce 0x556545858719d6 0x966448834d0fe9 0x91a164c3cb0699) (w 0x1fca165c80702aa 0x2b9c36087fd03da 0xbc60dc87370dfa 0x80a18fc1b10fe5)) (q (w 0x1242a880a90132 0x341c3fb4099834a 0x1ea418f80990f96 0x171c61189e10092) (w 0x8f416584430f1e 0xf2c12c8c228133 0x139426f864a8153 0x2b9c0a9897c8597))) (q (q (w 0xed40d887fd0fe6 0x1a6419081010372 0x2a2c26f84e509fe 0x2a94101415393a6) (w 0x11ac05b87f70586 0x54c1e7868f157e 0x183461888030fe2 0x274c248899d0152)) (q (w 0x204411e80991516 0x2a624881e88133 0x2a8205bc96b05ed 0x137c05b8bc10042) (w 0x203a010c58709f6 0x5461080b78cda 0x841ee8aa105ca 0x3422010c0990b0e))))))) (q (q (q (q (q (q (w 0x194c1cc87fd0656 0x203c00a85430372 0xc20a9c7f71022 0x141ce87fb0656) (w 0x1eb40f387fd0fe6 0x6e42c281530fe2 0x1f2c04c80a90ffe 0x54e40880210946)) (q (w 0x1410985610ff1 0x54c2c5855f0fe2 0x540108ac9101e 0x9344e741539022) (w 0x1fea0d8c54305e2 0x1ff43f980311956 0x6c43f887ad03ce 0x1f2c04c80a90ffe))) (q (q (w 0x6e440880210946 0x194427f81010b16 0x2cd46108c150642 0x54e04c81530c36) (w 0x2cb432a87090fe9 0x200c55084b709fe 0x125c24e8ac902a6 0x2adc12141538042)) (q (w 0x2640108ac902a6 0x2662a782f68043 0x13fc43180e905d9 0x125c6c884b9032e) (w 0x26604c858719d6 0x1614024899d04b1 0x5544fc854f0aba 0x54e01084530132)))) (q (q (q (w 0x6c60a98247100d 0x13fc59680e70fe9 0x125c25b86570caa 0x842a7858719d6) (w 0x33ac09e80b683cf 0x6c40108bc313f2 0x860a981e7002a 0x2de24688d11449)) (q (w 0x54e00a86790ff1 0x1ff417a81c904a1 0xb920d8cd3f0fe6 0x170c1e78aa10892) (w 0x79e29c889901da 0x10340a58a991005 0x1cb4370873f0062 0x33541d587ff0f96))) (q (q (w 0x1a7432d83211672 0x6c469f87f30d2a 0xd9c010880b02a6 0xc62c387fd0ff6) (w 0xf5466a82b50f95 0x11c401885b701da 0x2dc40881e70b0e 0x54c0d887fb0ffa)) (q (w 0x31b412180211016 0x135436040219956 0x36f401040318106 0x3b61628d4e8043) (w 0x283a0a9ccb70029 0x372a0d8c53b0a7a 0x520f3c5590aaa 0x9dc00a421398fe))))) (q (q (q (q (w 0x1f5404188a6847b 0x1fb404189128487 0x41e0838020848f 0x52126c54f0a65) (w 0xb741a742518c9e 0x2fc400a425986d2 0xb0e0248b4c84ef 0x52083c10712a5)) (q (w 0x19e445142e5912e 0x127c024849a85e3 0xcbe4ff831f93ae 0xcd60dc831f1401) (w 0xbd418f86ab04bd 0x6e414881d5037e 0xa4417a81d5066a 0x5346bc82b0863f))) (q (q (w 0x6e418f832e866b 0xc7e14882f503aa 0x7163e781c50f95 0x7140ed81c90fe5) (w 0x1654309877a838b 0xd260af87b8865f 0x521a6c1c10a59 0x165443a4369943a)) (q (w 0xde6260801486eb 0x52174c2e90029 0x191c00a43878c92 0xe5e32580148717) (w 0x521dac5950029 0x18d42cd43c79376 0xf8e320801487ab 0x521f2c6350999)))) (q (q (q (w 0x197c00a44098cb2 0x10ee25c80148867 0x5221ec4bd0029 0x18d4267443f897e) (w 0x113e26380148887 0x52229c4c50029 0xbac00a448f8cb6 0x125e31a859c85d7)) (q (w 0x166224eca990029 0x18d4559449f8c6a 0x12be5688014894f 0x5225ccb630029) (w 0xd7400a44bd96ea 0x12fe5a5801486bb 0x2f02260c7850029 0x2adc00a44c58c6a))) (q (q (w 0x13364c88014898f 0x52267cbbd0029 0x20cc00a44d5967a 0x1366439801489af) (w 0x5226dc75f0029 0x6400a44dd9826 0x148631a8bc28033 0x52291c96b0029)) (q (w 0x18d45fe453797ee 0x15663d380148aab 0x522aec9a10029 0x1e6c00a417182e2) (w 0x15de64180148ac3 0x522c2cc810029 0x2e2400a4593995a 0x166662980148b2b)))))) (q (q (q (q (q (w 0x522cdccff0029 0x286c00a459d99ca 0x16e63bd80148b4f 0x522dfcd310029) (w 0x332c00a45c99a5e 0x173635c80148b97 0x522eacc7d0029 0x2fb400a45f19a7a)) (q (w 0x18966a880148c3b 0x52314cd530029 0x266c00a462d8f52 0xf861f080148c67) (w 0x5231ecb570029 0x18d453446419ae6 0x191e56f80148c8b 0x52324c6ff0029))) (q (q (w 0x36b400a464b9b22 0x122631a84888c9b 0x52024c0490029 0x360400a464f8e9a) (w 0x19666e580148ca7 0xa5a284c5090029 0x18d460a42978c6a 0x11f623e80148cb7)) (q (w 0x522bcc5790029 0x289400a465d8e96 0x198653980148cbf 0x52336ccb90029) (w 0xd6c00a43398672 0xfe61fc801486b7 0x1d6a265c6350995 0xca400a466f8c6a)))) (q (q (q (w 0x12ae25580148653 0x5233dc8230029 0x221400a43a7874e 0x1a2648680148d0b) (w 0x52347c84d0029 0x21e400a469391b6 0xf161e280148d43 0x52355c8050029)) (q (w 0xb5c00a45278a4e 0x1ab6445801485af 0x5217bc2f70029 0x11c00a403d807a) (w 0x1ace31a8c20808f 0x5235cc9170029 0x28400a41b38366 0x3c607880148143))) (q (q (w 0x5208ac1150029 0x123400a409d813a 0xa061408014891b 0x5236ccbd50029) (w 0x78c00a42ab8556 0x1b864a7801483c7 0x4ea07ec0fd0029 0x55400a413b8c6a)) (q (w 0xb2e165801482ab 0x5204cc0990029 0xbf400a40b7816e 0x79e0f3801485fb) (w 0x52161c2c30029 0x1ba400a4335866a 0xc7e18f80148c6b 0x52197c32f0029))))) (q (q (q (q (w 0x247c24d401586ea 0x60c1b383a886eb 0x296a371c93f128a 0xae400746e986f2) (w 0x185c3be46ef857a 0x1bfe53e86a28c2f 0x2c32388c4ad0f99 0x19e4450471388ee)) (q (w 0x22d46c788a68e2b 0x21c0d7471d9166 0x1cd61cd88a28e63 0x8c61f482310b65) (w 0x22821f4ccf91145 0x185239cc36f073e 0x7341f447418cee 0x11043428ae48e93))) (q (q (w 0xfa2342c65306f2 0x77c1f4474b8602 0x7440dd8c5e8e9b 0x1a468241bb902e) (w 0x1d2a0e8c1b70186 0x1fe23adcc3b0c6e 0x22b20ddc75b0376 0xe6c45181df0666)) (q (w 0x77e0dd875b0ff2 0x20dc0e3822f1159 0x1d6c3fc81bb03be 0x33e447441bb8372) (w 0x31620ddcc3b0376 0x205c67c88a3037e 0x7760ee858883bf 0x341418082c11145)))) (q (q (q (w 0x228a0a0c1b90282 0x63463d81d10602 0x1a40ee814101f2 0x77c0dc80c30192) (w 0x228c08d83008283 0x63407b83bb10b2 0x77c03481b90326 0x185433888b88327)) (q (w 0x6e40c9814883a3 0x247466a40bd817a 0x2f60ef81b9017a 0xe520c9c1b90291) (w 0x7420eec287073e 0x6dc224811d09ce 0x7460ef81b9033e 0x7440b28d05028d))) (q (q (w 0x31ec451830103ba 0x3042fd819301f2 0x6ec0dc8141017a 0x24442c40bd83be) (w 0x3dc3a580918116 0x2f60ef85fb017a 0x164073802510b1 0x6e405e81488283)) (q (w 0x5262fd8300817b 0x3dc0c6811b10b1 0x1a40dc8d050286 0x31ac451814903be) (w 0x46e05e81df00da 0x5260ef81b91931 0x364c0c6c2870729 0x594060839f194a)))))))) (q (q (q (q (q (q (q (w 0x5241808d050116 0x77c0dd81b9074a 0x22e05e81350236 0xe1406081410331) (w 0x6e419b833d18f6 0xc0209ac13503be 0x22c45141419932 0x22e08d80bd026a)) (q (w 0x344c1d4830916a5 0x6dc450816706ce 0x22d4180839f0156 0x269c1a98cd5053a) (w 0x30c154824b08e2 0xc840dd88bb0182 0x3ec187811b017a 0x77c0dc808b0286))) (q (q (w 0x2ac04881408157 0x6e4045814301ee 0xfdc441409183be 0x228c63d80bd18d6) (w 0x6e4045830f0122 0x19c430a40ab83be 0x16403983cf1386 0x304055885900b6)) (q (w 0x31ec45c83850196 0x228c1a0833d18d6 0xc3c07d80f70122 0x2f408d808b0286) (w 0xc02039c1df0372 0x17ec67c88a3012e 0x17ec0ef408b83be 0xa1c22480c68123)))) (q (q (q (w 0xc4c247829d079e 0x19dc55383970142 0x7940348c071976 0x47468281170c2a) (w 0xc040b181b70266 0x6e41c2837b1146 0xe401a803b03be 0x25e048808b00e6)) (q (w 0x6dc099873b1a09 0xd40ef81b902c6 0x1ce04b808b00e6 0x22b40398749106d) (w 0x30ec47440738122 0x1cd2039ccf900e6 0x1f540e1883703b6 0x22e0a480730ff2))) (q (q (w 0x1fe4045874d1159 0xcac616407380e6 0x1eb2045c0731146 0x5fa048c1f91936) (w 0x28d427d89090876 0x25e4db89550912 0x2864db84890091 0x1f52055cc9b0b15)) (q (w 0x16dc5d140bd836a 0x1a6434a82b50642 0x2a459c84e1116a 0x161c23880730ede) (w 0x25e450f80308153 0x16dc2de86428063 0xe7461688a0822f 0x220c45a85491176))))) (q (q (q (q (w 0x2cc19083af056a 0x1cb43cf81170d3a 0x7cc05488a70062 0x1eb42c584711146) (w 0x6d409d85870faa 0x1cc24486770c2a 0x2a653b8c3b106e 0xed42c9848f1671)) (q (w 0x1cbc50586a28237 0x22ec2388506823b 0x22cc05b8c330f5a 0x1cc00e8c310236) (w 0x6d43ea80a91142 0x2e344c1411b916a 0x30c42a883d91156 0x1cb432489791672))) (q (q (w 0x1cc15a8c35124a 0x1f540548c3b106e 0x161a09ac8b5036a 0x4d445d85650ea2) (w 0x228408d80911146 0x11742a88c008237 0x52c0af8a1f1156 0xd9c61a873f0e5a)) (q (w 0x11ec61d883700e6 0x15942464135856a 0x1f5405481351176 0x6d412183e9036a) (w 0x46c4538c3b106e 0x2ca08dc8a1116a 0x16f430d8cc30496 0x2a42b78925098e)))) (q (q (q (w 0xce460b41358236 0x259426385bd1986 0x4d608d80a9026a 0x55209dc5510091) (w 0x4d409d8ceb098e 0x2ca09ac11b0152 0x15bc61982690b8e 0x46c09a80910922)) (q (w 0x46e0f980aa8123 0x90a04bc091012d 0x20dc03989ab036a 0x4d604b88a11876) (w 0x14cc0a587c90179 0x20dc039861506f2 0x26cc05485511876 0x229c04881351156))) (q (q (w 0x2444d940bd812e 0x185409d858a826b 0x1cb404581f3026a 0x24405480bd12f2) (w 0x1eb2045c8a1012e 0x26dc04b80a90276 0x8ba045c0910116 0x2c445a40bd83f2)) (q (w 0x4e41af82a9056a 0x25e4459872d0756 0x22ac0af89ab01b2 0x1cc19585870d0a) (w 0x90c3ea88a71142 0x30ec41b8097036a 0x2a42b280bd1146 0x1854048808b1176)))))) (q (q (q (q (q (w 0x22ec2b28d7b026a 0x26da045c1310116 0x2d72048c95503d2 0xbdc0ec40978022) (w 0x185433c8955012e 0xe0446540b18cfe 0x2c433d85cb05ee 0x4433e86790c16)) (q (w 0x1aba058c67f0c2a 0x182c33d85cb050e 0x154c31488b6817b 0x2f44aa809703b2) (w 0x19e433f86150162 0x2f66cf89b88163 0x4e43781cb0025 0x18b206cc24d0dd5))) (q (q (w 0x3a62bb821301d2 0x22d43ea87190189 0x15fa062c47708f2 0x31603980c51616) (w 0x7b439c8a5f1145 0x1634190813719a6 0x205c45d84b90d3a 0x314456808b0a9e)) (q (w 0x100c453805d00ae 0x148c0b8885907a2 0x14e420686290b7e 0x14cc24e8aa9079e) (w 0xde40398625095e 0xbac2e486510b0a 0x3162cb80e90426 0x3a4109835b0b91)))) (q (q (q (w 0x21645b780c4826b 0x18b455485bf0cb2 0x3a410982eb06f2 0x5e42df8598818b) (w 0x135c062413981d2 0x18b2062c1350272 0x1842df885901ce 0x4d61bc86530a66)) (q (w 0x5d42388bf5106d 0x259c0a5885918d2 0x2a842cb88ad151a 0xde403981710ede) (w 0x16fc09a8539018a 0x22b209cc62d0202 0x22ec2a789cd02c2 0x25e4505877516f6))) (q (q (w 0x17a457c85ed0dea 0x17c44508837102e 0x21645b781750d42 0x14e4039852b01ce) (w 0x18b408085bf026a 0xed4169863f114e 0x5061bc8139018a 0x21c04286c701c1)) (q (w 0x116c230857d08e6 0x1be44bc87550eea 0x338c28784388293 0x1dd43de857f0afa) (w 0x255464e88b482c3 0x22ec0b08a1f12e2 0x228457c88170ab6 0x22bc0a48883073a))))) (q (q (q (q (w 0x14e403988a510ae 0x174408083d1026a 0xfb41f888a705a6 0x103409c8523076a) (w 0x4643fc80cd0bb6 0x31410a8121106e 0x109c63c83970ca2 0x16fc3168141093a)) (q (w 0x2d9c57c414986f2 0x22ec441839d1142 0x22b4045854f102e 0xe5c41b86510292) (w 0x109c10a8c790242 0xde40398141093a 0x16fc09a8539018a 0x2822090c62d0202))) (q (q (w 0x338c41b88b50366 0x1f1437e89db15f2 0x1cc3528be30f8e 0x229c31681010a72) (w 0xdbc55088ad0272 0x154c45d8c07102e 0x148c062859707ba 0x2f944514139826a)) (q (w 0x22e407188370736 0x19441cb809d05b2 0x22bc450836f0272 0xde403988a510ae) (w 0x205c2d4862d0a72 0x22ec55088ad180e 0x3142cb83dd0aa6 0x4c409081350a46)))) (q (q (q (w 0x4861628910818b 0x4c60b5816f10b1 0x186c59a83110561 0x4e615f82bb026b) (w 0x2e6a0a0c5490165 0x2a8c4764149921e 0x1ef46124161905a 0x218443741638e6e)) (q (w 0x59e631857e82cb 0x5c616489a917f5 0x64e04789a708d1 0x6664c1815f1465) (w 0xf5456e843d079d 0x16d4540895f0b46 0x1840cd41b3804a 0x66446341b780ae))) (q (q (w 0x7bc1b941bb9252 0x58441688bc83a3 0xac0d9892482c3 0x6ce0758127005a) (w 0x11bc21781531249 0x1c26483cd004a 0xb40d984430056 0x59a093c0eb024e)) (q (w 0x257c2378471081a 0x29020b3c025005a 0x10ec27c80eb134e 0xed464341b3824e) (w 0x47c4aa81d99296 0xec20edc12709f2 0x27c420686f50a7e 0x4c1d385eb035a))))))) (q (q (q (q (q (q (w 0x854110886f10d6 0x29404f8211043e 0x12b408081db000a 0x49c08f81b301d6) (w 0x10dc11140a580f6 0x49c08f80eb014a 0x76e33e873c814b 0x11bc21281dd90b2)) (q (w 0x3ac08f81d9014a 0x59a052c12709f2 0x197c4aa41d98a7e 0x37e40ec891a83bf) (w 0x3114256886703be 0x101401581530366 0x13e401285a3079e 0x494093899d0876))) (q (q (w 0x2fd2052c0eb014a 0x294467681bb113e 0x6041cc820700ea 0x31142568101073a) (w 0x1e942068125000e 0x59a03ac0eb0cde 0x59e42288430ee6 0x11c452a80750009)) (q (w 0x494012899d08de 0x137c27183cd01d6 0x49c27c80a5098a 0x6060f8819a80eb) (w 0x6ce2bf8ded118d 0x27c442e853f0dcd 0x32ac002894910de 0x7964a4800483bf)))) (q (q (q (w 0x1caa0efc1df10d6 0x6020efc1df03ca 0x1094237805900a6 0x14c009872a80a7) (w 0x29da009c9b903ae 0x77c3d28a5503d2 0x40403a811f0026 0x137c27180eb0cde)) (q (w 0x49c27c80a5098a 0x88411186448027 0x3ac08f8053843e 0x114202cc127014a) (w 0x1d6080819903b2 0x40403a8cab0375 0x60633c88aa80eb 0x294256816700ea))) (q (q (w 0x494012846f081a 0x49c27c80eb00b2 0x322c2ed86b080eb 0x11bc03a84891346) (w 0x49404a8025092a 0x137c075866f00b2 0x49c27c80a5098a 0x1ca02cc9b10026)) (q (w 0x29402c80758cf2 0x49c27c801313ca 0x84410a85ea8027 0x2a04210802503ca) (w 0x49c27c80eb0026 0x1666458a768027 0xde41ea80959362 0x13e414981270026))))) (q (q (q (q (w 0x108c04a40a5824e 0x49c1bc83d5014a 0x9452b40958026 0x1c2c56e804e814b) (w 0x59e27c89091362 0x221c1f18695029d 0x226c21d804f080a 0x13e4484883701d6)) (q (w 0x13e6768127101a 0x6ee49b819911a9 0x19e445581991141 0x10341cc89b903af) (w 0xf546488c55073a 0x289c63a8a77092a 0x8e20ecc4c5079a 0xac1ce81df9922))) (q (q (w 0x75c1cc829083cb 0x1840e881df03ca 0x2954047846f081a 0xac0928a2703b2) (w 0x13c256810118ea 0xf3400983d501d6 0x13e426284df09c6 0xa42030c095024e)) (q (w 0x1620ebc1b9036e 0x4c1ea812700c2 0x1862048abc80b3 0x7660408ded1bf1) (w 0x2ae20efc539095a 0x101432f8b5d1bda 0x242422483cf0ad6 0x10ec256853903be)))) (q (q (q (w 0x142068c5483bf 0x1dd44f3851f03cb 0xdac36141b38366 0x2a3c03f8241055e) (w 0x292c5058b951536 0x1de43bb8ca30dfa 0x15fc5fa848d0efe 0x1f8446289311572)) (q (w 0x21a4495892f1252 0x11c44d381b311e6 0x5c425681d91212 0xadc08a407f8876) (w 0x198434c800f07c6 0x237438f83410712 0x294449b87651776 0x2ae4484848d134e))) (q (q (w 0x24a44628df91262 0x1fc21d8171125e 0x3ac003812503be 0x25402780591956) (w 0x40409384f90026 0x5c60f28198822b 0x2d7429f848d11a9 0x12b408a8171118e)) (q (w 0x16465581df00fe 0x13e40098095009e 0x246a08ac101024e 0x9c24688ad0a7e) (w 0x7a404880811bf2 0x77c03f811508e2 0x25402780591956 0x40409384f90026)))))) (q (q (q (q (q (w 0x1fe6de89b8809f 0x49c02c843b134e 0x366c1e74091809e 0x23c0c9841b00ae) (w 0x16421d809100fe 0x1c092812709f2 0x13e02781b901d6 0x77202bc0270101)) (q (w 0x25427c80eb014a 0x10ec02781670026 0x13ca009c12700b2 0x3ac012870b03b6) (w 0x36ec236404f824e 0x49c27c804f14ae 0x2172027c0050026 0x7f42b180a7073a))) (q (q (w 0x21ac206858d0372 0x13e42568ad308ce 0x1cac092807b024e 0x3ac009804f004a) (w 0x16423285ea80b3 0x3ac0128211042a 0x3ac0294059809e 0x4c236817f0876)) (q (w 0x14e09384f900b2 0x1fe0bf8a770875 0x7dc1a28699088d 0x17841cc82a712e6) (w 0x11bc03f85b31916 0x5fc27084910926 0x14c08f800508da 0x13e44d8804f00b2)))) (q (q (q (w 0x1222027c013024e 0x13842c581370d32 0x122c0bf89af0876 0x1404f8c5508da) (w 0x4c0278007024a 0x367c075812709f2 0x16043b184f68027 0x22840c588ba809f)) (q (w 0x20dc03988ad1156 0x1661f2804880a7 0x2baa03fcc190c55 0x19fc456408f8892) (w 0x1dbc0098c928123 0xe7400888be812b 0xefc4a840a5800a 0x4045fa40a78782))) (q (q (w 0x326447a411589fe 0xc7c0e481cd0fb6 0x49e0dc88d7107a 0x1d54649897111dd) (w 0x29c0cc876d0202 0xe8445f883d024e 0xefc1de839d0732 0x222405288fb0782)) (q (w 0x23c433e88f70cf2 0x197c48040a78cfe 0x1e442918aef0b52 0x25447789710ea6) (w 0xe7407483b511f2 0x23ec1e183bf077a 0x19f447b8889014a 0x29c479867311fe))))) (q (q (q (q (w 0x29e33c867f11e2 0x49e1da839d01d1 0x28a43568445079d 0xed432084dd06fa) (w 0x2bbc2a188f9103a 0x1d4c51187910a3e 0x1242c3847108b6 0xf0c1df83bd11e6)) (q (w 0x222405288fb0782 0x2dc480809511de 0x23fc33c867f11e2 0x23d433e88f70ce6) (w 0xf7417e40a5814e 0x29425f8523073a 0x23fc47880a711ea 0x19e4339867f11ee))) (q (q (w 0x29645288890cfa 0x452053c43d0955 0x157208ac53908e2 0x13642ce85090c26) (w 0x4de26683b50796 0x59e0a982330009 0x2541e780491555 0xe7415085cd1942)) (q (w 0xed464384cd02a6 0x10fc255417182ce 0x5fc30984470327 0x924107842b08da) (w 0x175409b84c88367 0x18f465081b3001a 0x54c1ce82a1054a 0x59c1da8c87099a)))) (q (q (q (w 0x1aa42c3413782e2 0x54c1f584c082a7 0x156400684c90baa 0xffc20083dd0856) (w 0x18f41b483cf07b6 0x59e09b83b51942 0x5c60b3848f0b35 0xbc10784250b71)) (q (w 0x186411285b10b9e 0x2a2c5ac402f876a 0xda421f843b005e 0xf2c09b8ca10c7a) (w 0x5c41da816709ae 0x170463084d4805f 0x59c26c8ca70616 0x5c401783b50716))) (q (q (w 0x173c67d85d48367 0xda40d98619044a 0xed40b383cb1942 0x1672017c02f02e2) (w 0xbc006842b08c6 0x59c09b8ca10c7a 0x28a41c9402f876a 0x162c1d9835508c6)) (q (w 0x10cc35a81970b0e 0x135c0178a850c0a 0xda431e816709b2 0x2b8a017c137076a) (w 0xf3c19982010866 0x162c0cb83ff0952 0x1242ac41678b0e 0x59e0b384d70d52))))))))) (q (q (q (q (q (q (q (q (w 0x10fc10882671891 0xf6c1e784330c8e 0xed41ac816707ce 0x4dc30185fd005e) (w 0x1364557815282cf 0xed43018167070e 0x5fc1be4153826e 0x5c613b858682cf)) (q (w 0x59c0b883db12dd 0x54c25e801902cf 0x59a0a9c137076a 0x59e00c8137076a) (w 0x135c5b884630b0d 0xed400c8167079a 0xed42ce4167826e 0xcbc1ac85cc82e3))) (q (q (w 0x135c2ca8a8b02e2 0xed41e583cd09b2 0xbc0b385df02a6 0x5c45a2816682e3) (w 0x91414a8c0c832f 0x2fbc20085951986 0x54c09b83b50792 0x5c401781670bbe)) (q (w 0x5740d5402f832e 0x40c6994137810a 0x33542c34103814a 0x576024848c82a7) (w 0x59e4ff82c3142d 0x6a20b8c67d00e5 0x26340d54197970a 0x10846ef8d6e8367)))) (q (q (q (w 0x33542c441d99716 0x77625b83ce83b7 0x5ee29a8c5b02f5 0x6a203bc20500ed) (w 0x70c41d41df95c2 0x7160e287fd0fb2 0x7860f089870c45 0x1fba0f2c67f0c29)) (q (w 0x71c0e18945036a 0x120e1c8511ad6 0x7a61da81c786e2 0x120f6c6d90f31) (w 0xed40f68ca104ce 0x8d411287de83df 0x94433682e90542 0x84422986ab01fa))) (q (q (w 0x7b465081e903de 0x24b401940fd876a 0x1d5c27785808067 0x7be55a84a683db) (w 0xcc40d41f195e2 0x7de05283d28067 0x7cc214824f0289 0x171411841f981ee)) (q (w 0x2d2427f89208403 0x23f43e087250df6 0x39c0a5839911ce 0x20ac0b9884b01de) (w 0x5dc46782e102d6 0xdd43f44173916a 0x2d940e081bd127e 0x24820bbc82b1096))))) (q (q (q (q (w 0x5cc45a867f0c5a 0x10b20b9c0e7000a 0x127455483b5102a 0x19e4490844f01d2) (w 0x5cc00688b50cfe 0x81633c88b48383 0x1ba20e0c1c109a5 0x22d433f8921102a)) (q (w 0xf1c2278251076a 0x5cc0068009040a 0x4fa0b9c1c109a6 0x5de425882b02ee) (w 0x70657989ed0f81 0x81e29f89df1859 0x7e402084070b19 0x4dc08140418852))) (q (q (w 0x29436241f98352 0x84e05286c6841f 0x1d1210fc0a5141d 0x2943804221814a) (w 0x89605286ba8447 0x307a117c0a50d7d 0x2945ed4231814a 0x8d60528d648467)) (q (w 0x142071c0a501c5 0x2941054051814a 0x136052804c8417 0x38211cc0a50b41) (w 0x29417740e1814a 0x92605285048483 0xbea044c0a50111 0x2940d8424d814a)))) (q (q (q (w 0x296052812e8363 0x227a097c39d04d9 0x16465d426d834a 0x26e418a81d480b3) (w 0x281c63986b684ef 0x26942a984b70f2a 0xe640b7839d12ea 0x1c2118a9d00be)) (q (w 0x275c0ea4293813e 0x29da14ac1b90522 0xa8604f8423153a 0x8dc30c8627054d) (w 0xb2c17682270452 0x11242cb85750bd2 0xa8432980e91542 0x1c02f816f0526))) (q (q (w 0xe742358975001a 0x323404f8423153a 0xca2113c09f0846 0x185433b8229887a) (w 0xa865dd87d48527 0x16bc49186cd1169 0xa9630a867f13fe 0x228c45082a11175)) (q (w 0xa92150c8b51166 0x11c462a8293134e 0x27c11386bd08d6 0x5d414a8423000e) (w 0x5e61cc817902de 0x8a4359865b0a5d 0x11ac62a81790706 0x1c04f82270d7a)))))) (q (q (q (q (q (w 0x115c0ad41798846 0x112c265861c82b7 0x5e42a9815b1486 0x108c04f846b12ea) (w 0x56e1cc8175044e 0x205c45d834d1159 0x26ca0bac8b31142 0x56e113861502b6)) (q (w 0x18540ad86770c79 0x17c211809f0d7a 0x27c6468227000e 0x188c3ea40078846) (w 0x249204fc8b5115a 0x120adca7701d2 0x35b46ad4007800e 0x316c0038215000e))) (q (q (w 0x89e1bc853282f3 0x22a2114c1cd0fcd 0xb3416388810dca 0x23b401a806f0182) (w 0x1b740e581cd0fde 0x2b2c42881b9128a 0x6e44f881cf079e 0xb940e188110db2)) (q (w 0xb9401489f08527 0x6e456542938526 0x21441148944852b 0xf7c4f84229852a) (w 0x39607d80e5079e 0xf3c01189c713e1 0x13fc072870f0286 0x8a40dc86dd0a02)))) (q (q (q (w 0x8c56381fa8047 0x6d44a240238372 0x8c4768569039a 0x8e0e1881110a2) (w 0xffc21483e509f9 0x1544618855f080e 0x23b44a287ad03f6 0x6f40e481cb1062)) (q (w 0x70c40880230fde 0x8e42881b90526 0x6ea072cbf31235 0x13ec25683790a16) (w 0x170c17e85a3122a 0x246c58181c30b66 0xb401588511022 0x404091811f004a))) (q (q (w 0x7a448d402581ca 0x18c1354025804a 0x7c2015c4870bfe 0x313a016c5bd0272) (w 0x342031c23f04e2 0x1752068c65f0d26 0x73441c40e5876a 0x7344764123917a)) (q (w 0x199c15841bd90a2 0x17da0e1cb350a52 0x7aa0e5c35113d6 0x1c6c4d541eb88ee) (w 0x99c3a741f18a7e 0x8a608f8bf283f7 0x19a417c83fb02d9 0x1cb43ba83ad075e))))) (q (q (q (q (w 0x9ae16888c2847f 0x294394821906ed 0x41429f853d01c2 0x103c381821e8433) (w 0x287c22f845d07ae 0xab410c857f0eea 0x41409583af0756 0x1bf409b89ab035a)) (q (w 0x2934289850f0e6e 0x8e4587410588ee 0x86615982ad0b76 0x188430f827d047d) (w 0x43968219075a 0x1e240d583d712f2 0x88c29f851d0e06 0x331c05c857f043e))) (q (q (w 0x1dfc3d5845f08ba 0x144c28781050eae 0x8e430f400188ee 0x2e63ab87ab198a) (w 0xcb4095898306ed 0x1cdc37e83ad075e 0x1bcc0d440b98172 0x84c2dd81590c42)) (q (w 0x2e410b821b0206 0x1c0c394878907ae 0x14f40d880e10446 0x144c287853f0a82) (w 0x4043808508ee 0x15fc4f484128173 0x3d406e86f68207 0x3d609c800481bb)))) (q (q (q (w 0x41646e815f1179 0x21c095c22f1205 0x85e09b89ab1306 0x26e210ccc411165) (w 0xc3a10dc2b9056e 0x4ea10fc11f006a 0x13fa09dcc310aaa 0x1b7a07fc0ff1b62)) (q (w 0x18b41ee81190aa6 0xda111c3790a46 0x86c0024037823e 0x8be20f8b968437) (w 0x326064844d0181 0xf3c00583df14c1 0x15ea036c06f00da 0x16344dc406f8372))) (q (q (w 0x367c6de81b900de 0x8e62c680b480df 0x367c6de81b900de 0x36f40dc823880df) (w 0x65401b42399b3e 0x1b201bc5891862 0x87c0a3814301f6 0x47c01b89b9006a)) (q (w 0x36f40dc806f0472 0x163414840379b3e 0x367c6de81b9006e 0x1b66cc893a806f) (w 0x712037c123118d 0x2d4091c2f5036a 0x26e425081d4832b 0x101c6cf8dbd0372))))))) (q (q (q (q (q (q (w 0x6d417a4239806e 0x36f411c8035016a 0x36f409140359b3e 0x1646e441239b3e) (w 0x5fc2c585511862 0x50c01b800901f6 0xd40dc8123023e 0x6e4091811f01fe)) (q (w 0x2a004c0350012 0x87c0a3824b0436 0xa40e783cf0192 0xd408f814301f6) (w 0x36f44dc8291016a 0x266cf80090372 0x14c2014c67300e5 0x59201ac4c302d6))) (q (q (w 0xa44004803519ba 0x1d434440359b7a 0x240b2800702de 0xde01a8dbd0522) (w 0x46407b870f180d 0xa4405a8035006e 0x8a01acdbd1372 0x464261816b01b2)) (q (w 0x36f414880b5001a 0x8e0de8944801b 0x30401bc6ef0009 0x3e407d83cf0076) (w 0x1a40eb805d083e 0x3401181650ab6 0xa4405a80090372 0x3601a8dbd1372)))) (q (q (q (w 0x7440cf80f90319 0xffc44a80c980d2 0xf3c01d80c30182 0x1a402e841f111a) (w 0x26e414880b50372 0x10a202ec69f1b7a 0x5f206ccc070076 0x3cc06c819d060e)) (q (w 0x1740b280f70986 0xa4405a80090372 0x17634f8dbd1372 0x1740b7816b02c9) (w 0x36f41488035001a 0x6e42c5400d8012 0x75201ac00d0aa2 0xd46de82f506ea))) (q (q (w 0x162a006cd9f001a 0x20e201ac0ab0276 0xc7a02ec819037e 0x367c6de81b500ea) (w 0x340dc80348157 0x36f46cf80ab03aa 0x1f343b5851e806b 0x331420887531446)) (q (w 0x11342cf83e48157 0x3a06cc3cd0892 0x70a079c391071e 0x112c1e784a50c02) (w 0x47e07d81d081ff 0x1e02091c3530d66 0x744064805b0266 0x48c252844918ae))))) (q (q (q (q (w 0x2d40dc837d092e 0x3944dc829100d2 0x3fc08c84f902ca 0xfb4006802904ca) (w 0x36f405a83ff0012 0xf9202dcd9f006a 0x12941e680d901de 0x16c27f80fd0cb6)) (q (w 0x2d40dc802904ca 0xffc00483ed0522 0x367c01a8dbd001a 0xea4159820a8053) (w 0x24fc18b82550e62 0xd4449c88450306 0x10441b38aff069e 0x2a3c425405b8022))) (q (q (w 0x11402d815f0a36 0x13fc080811902ca 0x1bf43688a231416 0x1d5c3a98011095a) (w 0xa47028cc50156 0x2d4238802306ce 0x32f4006866b00de 0xf446cf8dbd006a)) (q (w 0x992014c0730012 0x36f43398679091a 0x1cc0148bb900b7 0x36f401a829107fe) (w 0x10ec27d40299b3e 0xd4c06cc6790193 0x3fe6de89b900e6 0x1bbc05f8d5919ad)))) (q (q (q (w 0x8dc1b48e04817f 0x17c29282a70822 0x12940cd844b0296 0x30401c803b0266) (w 0x2d40dc808d017e 0x26e41488069197a 0x1dac5b98d3a8247 0xacc361413b9096)) (q (w 0x3814371822504aa 0x18f418b82db05be 0x1cc41a4835100be 0x1bf4368819b036e) (w 0x48c06087710266 0x24fc002808d017e 0x7340af886d1272 0x99401183670276))) (q (q (w 0x164339805700b6 0x19ac23881b9098a 0x2d40398cbd001a 0x26e41488069008a) (w 0x1bc004816501fe 0x13ec25685010202 0xa46de8d9f006a 0x166014807301b2)) (q (w 0xa402c81190a01 0x36f46cf8035016a 0x1124286819a8053 0x10a438780bb079e) (w 0x2d407b81190372 0x36f401a89b90522 0x36f417840599b3e 0x14fc0b380228177)))))) (q (q (q (q (q (w 0x2ec00c8e050ece 0xfb41e784410896 0x1bc23883d107fe 0x3446f8cbd0cd6) (w 0x367c01a80291076 0x381206ccdbd0012 0x112c1af801916e6 0x4cc1e781b700aa)) (q (w 0x1ec05f80c10076 0x1dc437e81af000a 0x16c011853f1a22 0x19ac03781b9142e) (w 0x20ec08288df197a 0x1a4014835311ce 0xa44004805902ca 0xd405a80731372))) (q (q (w 0x340248dbd1b3e 0x13ec25685010202 0x1cc037802701b2 0x13146de8d9f006a) (w 0x285a00cc00d01b2 0x12421d8b2b091e 0xa4401480190176 0x346de8035016a)) (q (w 0x9c03940199b3e 0x646cf809500de 0x46c0ea40239b7a 0x640118493038a) (w 0x13ea00ccd9f1b7a 0x2a541ec80238026 0xd600c8d768053 0x32a02cc12f0009)))) (q (q (q (w 0x1b201bc133006e 0x36f40dc858d02e2 0x1b6333870c80b7 0x13fc1e780ef1081) (w 0x2d608c80f7138e 0x16e6cf801900b5 0x3404a80750091 0x1c3c05a80bb80b6)) (q (w 0x2d607b81190372 0x6e405a80411371 0x4646cf80091b7a 0x367c6de811912da) (w 0x2d657680c88083 0xf3c22a8dfd0c21 0xc4c1868145016a 0xec14380f3001e))) (q (q (w 0x30c063863d0072 0x75c02a880900be 0x3400c81b90336 0x1040b2806900b6) (w 0xd44dc82910012 0x1d405d8dbd1b3e 0x640dc803680ab 0x24020816500d2)) (q (w 0xa4402a80f91372 0xde6cf8dbd006a 0xe4065824b028d 0xa3c47080c680bf) (w 0x17c079800f031a 0xdc28083dd079e 0x1a402d80190372 0x26e4004804102ca))))) (q (q (q (q (w 0x15407d80f90176 0x367c6de80350522 0xf3c1458262806f 0x31c01c803b001e) (w 0xdc40988090186 0x2ec02a80f901f6 0xa444dc816500d2 0x246de81b9006a)) (q (w 0x10400c8d9f001a 0x32ac6de8d9f032a 0x3629c823a8013 0x3c4007c3cb0cb1) (w 0x197c2e185528033 0xd8c1d64035891a 0xe60d0827e806f 0x3b201dc98f1251))) (q (q (w 0x2c65a40418b7a 0x20bc2a0837e8017 0x19c450688d3126a 0x1ec445a4055803e) (w 0x229c45088171166 0x1bf43ba81ec80b7 0x1b04041805f92f2 0xbfc2c0407588f2)) (q (w 0x19fc03a87d48107 0x13c427a808280eb 0x1f5412184790107 0x20c03a40b58226) (w 0x2ee33f88a70486 0xa3451686d9079d 0x2bcc3ea8101058a 0x215c2a0824d0d9e)))) (q (q (q (w 0x285c4008b5d115e 0x25c0d282911432 0x22ec5f288b8817f 0x29440b08a19142e) (w 0x30604b81a50522 0x9b406080bf1155 0x69414880550912 0x13fa02ac005012e)) (q (w 0x192a05fc8b30e22 0x207c21d84cf068e 0xa7415f85c1145e 0x26dc050868f0a2e) (w 0x14fc5f240c188ae 0x22e458183671432 0x6940608b5d142e 0x15604b848900aa))) (q (q (w 0x30646387591199 0x6942b380550009 0x2644db40559572 0x200425180ae8133) (w 0x1f404584110faa 0x26450b8b03176a 0x25c5ae815f005e 0x163204cc0550912)) (q (w 0x2640dc82770946 0x15655c8055034a 0x40408980fd003d 0x15602a89fc8133) (w 0x154057c095136d 0x10541fa816c80ab 0x6cc1b183611496 0x11ec42a873f0df2)))))))) (q (q (q (q (q (q (w 0x91c3f689ab056a 0x7a061c87d02be 0x1545e840c7812a 0x11dc11f86208193) (w 0x99c54180648197 0x1d0c3f5840d00d2 0x193c25684530332 0x1960d283b503d2)) (q (w 0x256c3e68bab1989 0x288c3aa880100ca 0x2fd437a86f90a82 0x57c4db8a191306) (w 0xfcc334406596ba 0x279c3aa8775198a 0x1d8425a87cd0eda 0x21402882130362))) (q (q (w 0x10442f9887b0a76 0x264088810d12b6 0x22e4061800500ca 0x26cc2d2894d10fa) (w 0x57c4fe8a1908ee 0x102c110405196ba 0x1a342888691032e 0x2bd44bc853b0a7a)) (q (w 0x1960af898317ea 0x19a458880d700d5 0x25e451187750f9a 0x1d5418140698dea) (w 0x33c625897106c2 0x85c11083d101aa 0x145428885011746 0x19cc34586870d1a)))) (q (q (q (w 0x14f429d80650202 0x140a035c4770be6 0x1dd41e889e70e22 0x1a403586690e26) (w 0x22cc20885f30a7a 0x215c032810101fa 0x11dc0288673115e 0x27f44db89b316ba)) (q (w 0x3242448ab91432 0xcac01f882e80a3 0x1cb45818637036a 0xfe45c89790322) (w 0x4040fe86d903b5 0xfc0e98983101e 0x26dc4fe88b90186 0xd740a9406582be))) (q (q (w 0x22ec2f78a8680d3 0x22c3ea881700d2 0x57c59d80650ce6 0x27f40508b5d0822) (w 0x1440178bb51572 0x122402a85a50192 0x15656683aa80a3 0x14650b80af00a1)) (q (w 0x144032c009136d 0x1a63cf80ca80a3 0x1440028127136d 0xdc034406b8912) (w 0x19e445640378e5a 0x28633f801e80d3 0x392061c679114d 0xed4257843d0d72))))) (q (q (q (q (w 0x2a844f98c108193 0x14cc11781dc8197 0x25c45c40cf82de 0x2c0c111880e81af) (w 0x5441b2852d076e 0x22e446981a5105e 0x1d0a06cc9b708ee 0xde42b0823b165a)) (q (w 0x1ddc1b38d1481cb 0x14e42ad8ce312d2 0x234c4db80d901ca 0x2584489895b1286) (w 0x994244805101ae 0x6a206bc06b034a 0x2bc06b40d98322 0x39633980c481af))) (q (q (w 0x26da076c1110359 0x14424480e581ca 0x3144db40d781ae 0x35c50b4097812e) (w 0x152c2a6865881af 0x144244809681df 0x6a4080862c812f 0x52c59d87ed007e)) (q (w 0x3bc3298227081a 0x26dc5ae80e517a2 0x14424480d713fa 0x105a01fca17012e) (w 0x2bc01f40518136 0x24ac361403f80ca 0x782026c15f009a 0x106454b4065856a)))) (q (q (q (w 0x26e08e83aa812f 0xfc4aa40af8bda 0xab41598002807f 0x1cb41a48c3505e6) (w 0x77c37a89790e42 0x57c1b389591306 0x30d406a80628007 0x1cb41a48351185a)) (q (w 0xd9c37a89790e42 0x25c235406382be 0x2a541e740978c9a 0x2b6206bc6d901ab) (w 0x39629f818b17ce 0x2bc40168a5d0c35 0xa5c002402d829a 0xcc4e6855518ee))) (q (q (w 0x7bc01640338bfa 0x16f433b801f0066 0x198c1a9402d807e 0x4d2019c9cd0d2a) (w 0x14a077c14d04d6 0x3ce32d84ff0202 0x19dc00f80ef08e2 0x16f401981a50cf2)) (q (w 0xf3a016c02d007e 0x163c6954033827a 0x1824224824519e6 0x2f1c0198911140a) (w 0x2972019c03f192e 0x7d4578861b0272 0xb5207bc5bd09a2 0x5345788a470536)))))) (q (q (q (q (w 0x16f407b803303de 0xfc01683d5192e 0x9ac1628d4c8067 0x4f41a940f795e2) (w 0x3bc01940f781ee 0x19e407940f9807e 0x3dc0a480f908e2 0x69401683d50066)) (q (w 0x1804695402d807e 0x19b403f8b7116aa 0xce2de8015076a 0xcd2079c5bd0cbd) (w 0x3e601f80f784d2 0x7a07ac0f50555 0x11c43d980f50176 0xb401981a501f2))) (q (q (w 0x3bc01f4033807e 0x131c1a940bb8066 0xfc01680330176 0xce33b801e805b) (w 0x1f5445380310f3d 0x7c01f8679022e 0x208442a40bb8cee 0xf4433c87d5114e)) (q (w 0x1a543318033098a 0xfc01685d70176 0x24fc1b3873e8177 0x241c01d87e3128a) (w 0x7c445040ef918e 0x19e445d82431156 0xb42eb80bb01de 0x3be33c8c508177)))) (q (w 0x208207ac069005a 0xb8c06e40f98cf2 0x8940fc8c4b0966 0x14f40d88221014a) (w 0x21404381030172 0x628980010a1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,404446513938407883401695074654666185659606563849063035535047423901721),(1,1393951762444975517780758790507484058292051990),(2,174),(3,14698537099),(4,1761313),(5,571996610354788217590283305126),(6,1053962723421937757),(7,8523382168583398826098),(8,16173719607),(9,14161666199),(10,1121525515335147634),(12,75264155653179249926963314),(13,127242025229758921382625287),(14,1121523315909451977),(15,14362820694),(16,123709487775768),(17,118211393142935),(18,9298127389333140766834),(19,15435522103),(20,14430101705),(21,1085496716705767610),(22,4888632710486092024540750940471327),(23,1058472921126355058),(24,124829523335493560442282001),(25,14362820723),(26,1139547610426335346),(27,560805281397808215825753889620395223695392),(28,4612122917624860639263),(29,8265123232001669980187),(30,76473745587108479151587442),(31,136352328269855),(32,9187564043225038971025),(35,544759813907214513786699530354),(36,995415378846400626),(37,792357796324364807038459904032),(38,4421711386238358975924283461820422),(39,240186967199498103152342990870),(40,8523382166934332498065),(41,623989487689348250317785317398),(42,96723400684642093710639136),(43,15436562487),(44,16174932113),(45,4868357723081329061295083405885472),(46,6862900449927347257377),(47,86744006617557096286388238),(48,9335174029561080381554),(49,390664928725113805696076414406416201408535),(50,4169401060404111015953),(51,9887873682463994781706),(52,15033327712),(53,9150643533478849101855),(54,136903493329049),(55,8265006138415519318049),(56,76472122120488911333630093),(57,442401),(58,43524908566333550380703766),(59,304927564827138246954231443308949397389448),(60,9187577554025263587538),(62,309517350985362219609727647761),(63,1085496717980836020),(64,15436562490),(65,29319661219454985995214862),(68,23575307942155871548686342),(69,15100780598),(71,9298244509318241820877),(72,15033172055),(74,15503909071),(75,71032693905580362717839474),(76,71032915135853724371771415),(77,37783211994006760236449824),(78,75264635327069211141005426),(79,106394327572128235501568032),(80,14362820663),(81,8670956121173276352647),(83,1121520566727778418),(84,123705595158582),(85,343041848662144463806124594928179883851835),(86,111225787599529900205940815),(87,71633467020638500919115808),(88,139104395567159),(89,1121523863450353816),(90,510074821094143006808819884055),(91,1139547610426384498),(93,314458129840904500812151351837593857949727),(94,123158188392481),(95,7018293143787160762033833500917791),(96,7018293146508572174869041974296602),(97,13825368142),(98,120410952581174),(99,127007486066774),(100,8671010166568230797426),(101,8523409193480704614602),(103,8117553798961519894667),(104,76473745650164371492618354),(106,968390482010407062),(107,968387733029568626),(108,309504657042877322720369131542),(112,15052993577442018426905),(113,309515236545769524621889232925),(114,4198810400709563766922617561538582),(116,1017933926738903154),(118,10551785325735635435527),(119,1080977167984894033),(120,75264155635162102235725938),(121,1139547611097522290),(122,38386002177844787696795803370911957023),(123,1121528813870252146),(124,981886981065924635),(126,1058472920454709362),(130,8043645209524696244251),(131,1013393482733314071),(132,117657944973335),(133,117658348617751),(138,547234484875516184432147161114),(143,66498779098929819039178891),(144,9187564043224904753297),(147,8671010166568364925042),(149,212942008510136900825406062598),(150,37781108803955435071840270),(152,986374640459890742),(155,10551947481160811274251),(156,1121528813869998255),(159,37781108803955435071840278),(160,76473745654669071705702552),(167,16643448862),(169,123709823811729),(170,8892366595152122929266),(173,126459005591738),(174,9335174017465445892210),(176,1135012671697158205),(177,1072180602567601174110311768096),(180,707150362641645626),(185,131956093378672),(186,5111746643765315294641683496878111),(187,4868320570371933720248125938352150),(188,8670960626971927199878),(189,66499000662538279307149450),(192,14630674522),(193,9298240005718076661856),(196,58034269075629479643316253),(197,309514329630138465305336471574),(200,86745039536134485736423450),(201,1121520566324584562),(203,19647258430245742634549270),(208,37782510941182860168790047),(209,8043708259925788049435),(218,15100780689),(221,5111707018196975146580953457221654),(224,29318849468124207614500886),(227,127008761372807),(229,284754017687187867269845041178),(233,86441553675610017862246425),(236,76171182131347190535807111),(239,18136064199188913963876374),(241,1035946126091075698),(242,1753143),(243,8523391177982414659698),(244,1058472920454586482),(245,542281209981927381692559122446),(251,2028456387322359838346022978994186),(253,1062978719373975691),(255,10551893411576533925905),(256,1121523315238051975),(258,16107069552),(259,309514329630138468605683499040),(260,32040223802813787805122570),(262,309519165923793816569373777949),(263,1823976541990764550),(264,94018043199622),(265,1841990940500246534),(266,124804368777350),(268,9335043388333347389494),(270,14905419600110310195234),(272,1837523629186318408),(274,1751918947952836614),(276,127008022667399),(277,194621209362531),(278,111234457600773039487164461),(280,14942272545964605792262),(281,15089702383366206349318),(282,15053106169082507141192),(285,1053963273782313099),(286,1032479775902164654429017956383),(288,297135835857889432578000748568),(289,927820691699654671),(292,15052993577442018517068),(296,124258908258418),(300,11585073224685896048666),(301,76473745627638126549262478),(303,14362001441),(304,116010960453811),(308,136905372598441),(310,981886983817388059),(313,309519165923766794971609792538),(316,1121528813467541680),(317,64475265903537215234865257122017591328),(320,1121514519010951282),(322,1139539913509404845),(324,1121523314097250473),(326,1085494517279613073),(332,4766925871952262943298156806602913),(334,98967590600758),(335,1450127),(336,5111761502068322764295470989099040),(337,1400975),(344,9187564043223227007144),(359,309512515282083773737479692314),(363,309519467786282299260091490318),(371,1013423729169260689),(382,9187446934790850691186),(415,139104932995150),(420,94905288935630121780789279),(421,15436726350),(425,132505379938449),(427,12802603372845937917984),(438,15705358442),(440,1040455773166362759),(442,123709756219537),(444,120410953375858),(447,29319845736439718850330655),(449,132505379938511),(453,134155586912370),(454,3121505),(459,134154512908402),(474,129208120270962),(475,2398346975798534291481),(476,2821383229397899311282636729155942239196946584),(482,75264524660120517112094834),(490,15705333875),(496,1139547610694869106),(497,134705409843314),(500,524342),(508,623997044324487282061497999474),(538,139104932823221),(541,118211795902578),(542,120410819158130),(551,120410684416114),(553,118211661160562),(570,8855491084563197567006),(574,8043744285425212391538),(575,111234162421339913628229664),(577,136904701452472),(578,1878069771875614780),(582,139104932823154),(583,136905641074802),(589,123709823328401),(591,15436898419),(595,1135044010866016371),(599,1017933926604423282),(607,1013430327111688306),(611,1121528813870293106),(614,1058473471284658290),(617,16108011632),(621,1121520566459342962),(622,9187537021627811831922),(630,9187564032779678744752),(645,9298212975317508284491),(656,1040451375120064627),(657,120410953269362),(659,623995533130323776481479319666),(667,777500097263769101223275757627),(676,1139547611097522345),(681,139103053766856),(683,1040455772226838663),(694,129207784562827),(696,7707909931336695836263705259753531),(700,616562451916671906465533198450),(705,62870636581025026764054663),(713,136905574072434),(715,15705358563),(723,1139547610090455154),(727,15705227370),(732,71032952232058840738758770),(735,120410952753266),(746,1017928976990093426),(748,2535585955985303143781221217329166),(750,132506990543021),(755,8670987641972487217325),(762,792729752825872427),(764,1139547609620979900),(771,1121524415823773900),(774,123709756670152),(778,1753174),(779,37782326473739374294351901),(781,136905372786872),(790,120410952876146),(793,139104932528242),(794,136901345615986),(795,139103321661585),(796,4612203982417885093917),(800,9187537021625127215218),(802,98967590600819),(804,1121528264047370354),(807,1017931727380103282),(809,990912328974811250),(810,990912328639283339),(811,1139531116678127770),(812,8523382168583935721586),(814,1139547610090717298),(820,12987016787981637378080),(823,1103501769634365555),(832,14462787848422581518390),(843,9335174029561348718773),(851,37782916774041237999403034),(854,9187537018878160076914),(860,1058472916428152946),(868,1040455772629491847),(869,1058470170803470504),(872,3547451),(873,37782916774058281973399612),(874,14499591230488700059682),(875,792352958149339777467081490464),(877,3318029),(880,4766908538978287230469930816168050),(886,3416349),(888,8855419053355559501905),(894,3547423),(895,1418702609883955260),(898,3219811),(899,130306826453197),(900,120960977133715),(906,12483190842),(907,139104932503705),(910,827016490425814922734827257910),(912,3416379),(915,1058466322848489614),(923,3547457),(927,34155069282443883503108113),(928,1753203),(931,26296350451642499535708185),(938,3481935),(942,8855274878243026100282),(948,11806749441829015871520),(949,9298167939323516395550),(966,70730278001249820706267283),(987,34156139261156903793066016),(992,11584848044704326213661),(993,1558361475721682970),(1000,8486488679886492393677),(1006,118479157797546218477649944),(1040,981886976972283931),(1044,9298140911124588765262),(1050,8855491110951476633678),(1065,76171514199766512648708300),(1068,80273610948662),(1074,139104932765880),(1075,15436873824),(1077,981864992377716826),(1083,8855365002463449587776),(1085,24181431311140196295327758),(1159,1135044011469906035),(1165,16913318012),(1169,16913186940),(1170,1884374),(1171,13892722831),(1203,1058466322848080019),(1208,12322934001327489499206),(1212,3383583),(1217,10551947470165694996502),(1220,1058459725644292241),(1225,12986944725439260139551),(1227,3383611),(1237,10551947470165694996494),(1238,86441775180659589822799886),(1246,282280554095039643588122443794),(1248,8560329705974331457736),(1252,2629947),(1253,309514328670813196232205615135),(1262,5050916749743348250800121921994896),(1265,3121473),(1267,3383643),(1272,1134987379708313724),(1276,139103322218696),(1279,14362869824),(1280,14362591262),(1283,139104060407989),(1285,3416445),(1295,3383631),(1313,76473745650166570851860680),(1317,3481969),(1318,3579078221848289452046),(1327,37783211921949166198521888),(1339,1884275),(1340,19647258443765338347929626),(1344,1058466322848465038),(1347,4612172457219889520669),(1351,14020088508102268911676),(1353,12885426206),(1360,123709890977992),(1364,120410617782426),(1380,132506252378321),(1386,8154384215269987958920),(1387,15680295474736128606282),(1393,76473561092630749182853276),(1394,8634067138824709456076),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1406,616566986089566315569118585039),(1407,12765709902292852490266),(1411,1139539913509396685),(1412,34156139369260888915304480),(1419,136904701190297),(1420,9335174027361318961352),(1421,1121523315976560841),(1428,76171514199766513923891408),(1430,14430126215),(1433,24181431311140196295327761),(1434,136905574195431),(1437,34155069322960886986653713),(1440,71032878391039350506381512),(1441,15906644173),(1443,1562802403186180128),(1448,15348200029416728420384),(1450,136904701657257),(1454,16644522042),(1467,129758144512075),(1468,309514329630138468605683433504),(1473,4612208486017445355549),(1475,9298240006267967611082),(1481,118211392749703),(1483,986399382491603098),(1484,1058459725509378102),(1487,16711065657),(1491,1121528814205984944),(1493,14429085767),(1500,139103053611165),(1501,309519165923712737481087778833),(1507,1121523315976626377),(1508,127008023060630),(1529,127008022642823),(1530,29319845686869884500394006),(1537,114859759342597481028821024),(1539,121510733349021),(1540,1121523315976298665),(1549,1121528814004502732),(1556,1139539913106604205),(1558,11806479192865622130720),(1564,4564002723181297032928555589623839),(1568,1139539913106366621),(1573,123616834470152191827386402),(1576,1080977166776803382),(1580,442398),(1581,120960977551507),(1594,118210788909194),(1596,98416425255046),(1607,1040449725651321031),(1612,123705796829329),(1616,129207784546474),(1617,9298140900131283918875),(1620,14631485530),(1621,187),(1641,968389379210018962),(1642,123709286916241),(1645,1085496717980590253),(1647,8043618171438351753274),(1649,12987016787981905813536),(1658,12765628834750780792858),(1659,940910601039015841510602686524),(1672,12765561280206010277919),(1675,309519165923789313519502458912),(1678,981871590654828571),(1679,9298240006262598221958),(1684,124806650757288),(1685,98967590600871),(1693,1040418382992457758),(1707,11806208974138932191257),(1715,1058470171944280203),(1720,14428987415),(1727,71335294263840300300902575),(1743,159),(1744,7084401006901038776476),(1758,193),(1773,1414215499172503602),(1774,5111761487557965824537955056091168),(1779,5111761502069282085085689812615227),(1788,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x205c2088bb90431 0x1c72052ca4d10f6 0x90440b83f31882 0x14ec29e85410eaa) (w 0x260c5fa86f90a72 0x216412e82a68173 0x4ac28080cd0b5a 0x21404380b90202)) (q (w 0x191415c80a500f6 0x43fc87170452 0x1694341867910ae 0x22ba06ec5c509d6) (w 0x2ddc29240fb8cf2 0x140405f84ad0b52 0x4042f689e709fe 0x2bd458486790eea))) (q (q (w 0x3ec2db80dd1326 0x148438a80f90302 0x13fc066866e817f 0x33627581010256) (w 0x21c06680b915e9 0x191409480a5010a 0x199427586830166 0x19e442b88ab0d2a)) (q (w 0x1cdc56a8054814b 0x264c57b877f00f6 0x1fe41ea80010c06 0xd0c60482bd049e) (w 0x19e44558857014a 0xc8427585a50d06 0x1a5433183cf0d3a 0x1c5407c80fb0a42)))) (q (q (q (w 0x2ec07a8205017e 0x14061802d007e 0xeba000c03300d2 0x19e445d40558566) (w 0x13fc4f387c2814b 0x7c2bf81010eea 0x57c0d0853f0316 0x2ee191804c8173)) (q (w 0x1c5405280b90301 0xb4000806901de 0x1a63ae88c08003 0x22b4050c15d0141) (w 0x28605088a0814b 0xdfc05cc5390919 0x2840ae801f017f 0x2840ae8ca88143))) (q (q (w 0xd5c57f40a1814a 0x26b44c184590636 0x57c23b89630322 0x33dc4f18c2c814b) (w 0x6444c180990636 0x20a448a836702be 0x31443788069014a 0x1561928054814b)) (q (w 0x1e2c10e822d04f5 0x5646018231044a 0x33604380ec8187 0x30c060809917e9) (w 0x282c09b8055019a 0x1cdc37e89e71496 0x1dfc3ba87790eee 0x233c450853f0afe))))) (q (q (q (q (w 0x232442d88d51182 0x3f445940558b4a 0x68429f8273003e 0x229c45a810106ce) (w 0x57c0d280531176 0x81c18d818a80a7 0x328413389f08183 0x136c32783cf08a6)) (q (w 0x116a061c3b509ba 0x30c28581bb1756 0x1be43aa8005004a 0x2aa012c0c11306) (w 0x13fc28084ad07a2 0x94080809912ba 0x30449180c1034a 0x15402980c1122a))) (q (q (w 0x9605080a50d06 0x21ac63c845304a1 0x136c1e78ca104ce 0xed426e80fd03d2) (w 0x15fc1c6857080a7 0x21c00d87a280ab 0x1341f983fd08fe 0x355c19183190482)) (q (w 0x88200dc367185a 0x292c066847f0466 0x6c396873312f2 0x33405d401b9326) (w 0x1dfc39b86fd185a 0x151c2a280d90036 0x1edc15982ad00aa 0x14029892f0bde)))) (q (q (q (w 0x24ac434803f0d06 0x13ac46283671262 0xa9c2d686948037 0x21ac3288253011a) (w 0x114c154809b1396 0x143f0831b063a 0x2fcc27f85010f6e 0x26449785ef1776)) (q (w 0x22ac01f801b0202 0x32a446283671262 0x2940128905126e 0xfc01680010142) (w 0x251416788ac8037 0x6c46389290076 0x601f80010142 0x18c42ff85c705f9))) (q (q (w 0x29da00dc3530c5e 0xb1400d40258002 0x246c12182d68037 0x57400d8df9004e) (w 0xe8c040892503c6 0x9401f8001034a 0x14fc11e8b508037 0xd2c269891b06ce)) (q (w 0x2044928049091a 0xfc012801b1bf2 0x279c0b1401b8002 0x104429f8aff0ee2) (w 0x57c1b6834b1236 0x165c024803d0102 0x6c0128df9124a 0x44338001007e)))))) (q (q (q (q (q (w 0x3e1e4800e8037 0x96041805f0359 0x19440a586ff069d 0x9441c5853305b2) (w 0x7dc124804e805b 0x21c0ab81a70466 0xbcc1a7403b810a 0x92437a8c4b0e42)) (q (w 0xf657a81a9032e 0xcec5d3860b0539 0x152430d81390166 0xe8c33c804d8b7a) (w 0x19440578ba6809f 0x2cd409c83670642 0x19e4029c8bb0c36 0xfc0d2804f0746))) (q (q (w 0x127c0ad404f8e2a 0x13e00d804f00ab 0xc615a8031006d 0x181434c818f1b41) (w 0x17e432b84b709d2 0x154c1e78b190cc6 0x854100864480bf 0x7ec5038c5b1852)) (q (w 0x154c02f8603083a 0x18140fd408387aa 0xa243328c751a56 0x170c1ee86950b66) (w 0x20e1ea83a30106 0x17e5838bc700bd 0x174c0d48d7112e1 0x1edc53c8979143e)))) (q (q (q (w 0x3843ee4037806e 0x2bd416e8c4b0daa 0xacc0a881c1032e 0x874171820e8143) (w 0x6ac12c87c1010e 0x1b5c3968979132e 0xa9c2d6869d0642 0x130c42c8045011a)) (q (w 0x28408084ff0a02 0x205c0a880370566 0x1adc1af83910506 0x1c413782b90c1e) (w 0x290c21884350c8a 0x30241b88bc70aa6 0x22d401887d5115e 0x22cc34185a510ae))) (q (q (w 0xfc0d2808300be 0x229c62880050cf2 0x6c02787150cf2 0xde00d80550066) (w 0x139438486550429 0x12dc03c84ff165a 0x11430384a6808b 0x24c2fa81de808b)) (q (w 0x33c5cb82150296 0x3ac0508817180e 0x13ec15482ad0202 0x16ac2d48ddd0a02) (w 0x10c420e84a70b6e 0x1a0c02283c9079a 0xd9c45a8857115e 0x1f541ea88a11176))))) (q (q (q (q (w 0x215c45a8c510062 0x1a0c2d288a1114e 0x301c2528076808b 0x4642998aa90086) (w 0x7ac27f807b01ce 0x6946b38d1f0986 0x49408f842c8087 0x12dc27f85310f1a)) (q (w 0x1a8a038cc07079e 0x1cdc5058c2d173e 0x16dc05687ab0f42 0xf342f78367094e) (w 0x22cc0ba813100e2 0x2f1c60483710086 0xc43ea8005008a 0x215c45d88b518a2))) (q (q (w 0x6c34188a71142 0xfc2d28037009e 0x1540198679034a 0x4844ee40318036) (w 0x23c1d187070ca6 0xd41bc85bd01e2 0x3e07483b5001e 0x39c5fa8539008d)) (q (w 0x1964554814b02d2 0x4042d4809d091e 0x146431685bf0a46 0xce03480e906f2) (w 0x194452f831702ed 0x8ec04e853903ce 0x148c08082150b52 0xed41bc862d0b7e)))) (q (q (q (w 0xd44b1836702e6 0x3410a4037834a 0x2aa40a580e717ea 0x16a404e848f0cb2) (w 0xde431685230202 0x11dc006c5bf076a 0x1b446ed4037806e 0x19643e383171552)) (q (w 0x194424786a30136 0x18b429185a9013a 0x20d4021c36706f2 0x3c0198037122a) (w 0x3140748035076a 0xfc018801b034a 0xce05a8074801f 0xb1414685b907f1))) (q (q (w 0xcc45340378b7a 0x3cc01b867f0067 0xfc01881a50746 0x42a022c00f003e) (w 0x4c4220803d0b06 0x14cc2978ae50296 0xaa442b88af034a 0x1cdc3b4869a808f)) (q (w 0x19a4584877f0b6e 0xf8c01d803d09e2 0x15142a38047095a 0x17bc68b87b70a72) (w 0x22bc1da85af00b6 0x22ec1b3803310ae 0x9445088b5006a 0xce4538c51003e))))))) (q (q (q (q (q (q (w 0x338c32884850eed 0x14ca023c5390a4e 0x1ab2027c5d50d72 0x347c2ab83cf083a) (w 0x324023804f089e 0x22ec1b388b51ace 0x2702023cc091142 0x2c2411a85b707e2)) (q (w 0xf408784f10426 0x151c01684ad0076 0x345c3db85390a8a 0x22bc02385af0bde) (w 0xd445d836710ae 0x21404388a1116a 0x314400f8025000a 0x11433f8033114e))) (q (q (w 0xc400d800f003e 0x314492400f807e 0xb664c87d6804b 0x2e0c2a1863b0c2d) (w 0xde425f80188067 0x174c2f488b28033 0x161c238887b081a 0x1a8c12985390bda)) (q (w 0xdbc31d81df0d4a 0x2a440b8151025a 0x140425b8c8e8077 0x123c34c403d89fe) (w 0x4c63c8250808b 0xf3c37083ee808f 0x352027c7271502 0x8e1e783d90046)))) (q (q (q (w 0x31a02ac59702b5 0x98432e405b8cee 0x1c0bd40698b4e 0x1c621080cb0842) (w 0x1203ac5e70009 0x336c00240779312 0x21e173800480f3 0x12046c6410009)) (q (w 0x28c002408f9afe 0x26e36480048127 0x1204ec1270009 0xdc00240418082) (w 0x1360268004806f 0x12029c0530009 0x2412f400580a2 0x2e694800a80a3))) (q (q (w 0x33d2028c67f00a1 0x18e401940a1968e 0x28e6cf88388067 0x10840ec8b8702f1) (w 0x1740e4802c814b 0x36f445e81b91072 0x17622b833e805b 0x18ba011c2810045)) (q (w 0x17fc2438419011e 0xf3c57e8b40811f 0x17421085e3121e 0x18042ee405d893e) (w 0x8444b384fe8153 0x108404984b70bd6 0x17b43694007800e 0x94c2f585e5081a))))) (q (q (q (q (w 0xa7c1e584ec8127 0xac1e2804f1682 0x306c34e402b9b3e 0x11c40544045808a) (w 0xc841a1820708fa 0x392022c635008a 0x9e2027c2d700f6 0x1634134860d0532)) (q (w 0x1ac0a740ab8922 0x2a035cdbd00ae 0x10d469586cb0842 0x153c02f828516aa) (w 0x367c037400b9b7a 0x2c5c19d82b080bf 0x36f402f406f8c36 0x15e403a83ce80bf))) (q (q (w 0x347c02380fd0326 0x294046809b0ada 0x11e1f083b51636 0x1d602b867900d6) (w 0x36f445e800f118d 0x237404e89fe8137 0x237c47688770316 0x19e404e81e4814b)) (q (w 0x36f4052800100ae 0x26c04c806b07c2 0x19e42e88d3b00ea 0x792000cd9f00ae) (w 0x1ac000802f0032 0x6028867900ae 0x123c1e783ff01ed 0x542c984cd00fe)))) (q (q (q (w 0x19e41da80010b7a 0x17a000c05700d6 0xc1c34b402d805a 0x19e400085a700d2) (w 0x17c05b859680bf 0x433c8b5d00d7 0x20e404a809a80eb 0x19fc04086151b3e)) (q (w 0x9ca03ac07500ff 0x30e40b0826d19be 0x235400088cd1b7a 0x1242c580a3118a) (w 0x1fc04a80191182 0x19fc0408b5d0c2a 0x1d6467867900ea 0xb603a8d9f0059))) (q (q (w 0x1d66de803f029d 0x2066de803f1525 0x26601a809502b9 0x165c33c8dbd13fe) (w 0x26e03a800100be 0x6a032c0b900c9 0x19fc30a8035012a 0x165c33c8dbd0136)) (q (w 0x27603a800100be 0x367c04e80991401 0x19e4000805f0b2e 0x3a202fc05100ea) (w 0x14fc050400d801a 0x21dc00688dd020a 0x27fc41d809511b2 0x1d433c80571b3e)))))) (q (q (q (q (q (w 0x17c476800111ca 0x27fa006cdbd11be 0x366de800d0012 0x214404cc095001d) (w 0x36f404c409d9b7a 0x19fc30a8057001a 0x185404a80568143 0x10c07440a38cfe)) (q (w 0x20fc68b876b0087 0x28469d84750146 0x19e4000809d06ce 0x15c006807500be) (w 0x19fc30a802d1b3e 0x27404c884a813b 0x15c6cf867f0c2a 0x6a04cc00d1b7a))) (q (q (w 0x9c42280950086 0x251404886151b3e 0x19e46de80990306 0x1d4000805f005a) (w 0x1f62006c051001a 0x23640da84111676 0x25446e81051bce 0x27fc013883b0032)) (q (w 0x239404d80811b3e 0x19e40008dbd11ce 0x1d2021c00d005a 0x3433c800100d6) (w 0x1fbc2858b3280bf 0x12a035c851122a 0xc7418d834f1392 0x1f3c5dd884a8103)))) (q (q (q (w 0x2040d480919092 0x58468e806b0322 0x10c6de849b03e6 0x162c6cf800100be) (w 0x254024858708e2 0x185401680270032 0x1d433c800d0cfe 0x2144651806a8103)) (q (w 0x68c0ff87e080d7 0x25e408383b703a6 0x84193804b0e5a 0x11c403583670102) (w 0x6404a80490b0e 0x3433f8615004e 0x17c6cf80750cf2 0x244021802d0002))) (q (q (w 0x17c021800100d6 0x1242c384711b3e 0xb40138019012a 0x19e4006867f0c2a) (w 0x37c669402180ea 0x123c21d84e909fe 0x161c040802119aa 0x185400c80950092)) (q (w 0x1d46cf867f004e 0x144006802d0cf2 0x1a41828632801b 0x4403f40198b4e) (w 0x1bc0a04011801a 0x2c46de80570b7a 0x214a010c075001a 0xda013c3830fa2))))) (q (q (q (q (w 0x4400480bd0082 0x15c0108dbd0cf2 0x161a004c075001a 0x19e42638ac91652) (w 0x15c03a80010042 0x20dc000c009001a 0x366de803f0013 0x4c06840119b3e)) (q (w 0x1234410825b022a 0x20dc4568925018a 0x453b80190b2e 0xc8431940138022) (w 0x4c49387d500ca 0x36f4451801114ee 0x4e00088ad116a 0x1ddc04f807701ad))) (q (q (w 0x13c29f823d0202 0x29dc49280c51156 0x22ec1b38837115a 0x36f445188a10026) (w 0x36c68840218002 0x1b444f380890692 0x1f1c3de8257002e 0x18c54786a71356)) (q (w 0x2084072853f00fa 0x22cc0ad85ef1156 0x29dc22b80210b2e 0x22b445a88af10ae) (w 0x4c45d8367106e 0x46de88a31142 0x2de406288aa802f 0x1f5415a8481124a)))) (q (q (q (w 0x4c45d8017124e 0x228c45088b5115a 0x367c53b80011b7a 0x22aa00bc05b0027) (w 0x25400f8035017e 0x5c00088ad1142 0x1c8a010c0110026 0x14bc29b840d15ae)) (q (w 0xb640718817180e 0x10f405383970b22 0x22bc42b83cb091e 0x1f5424082a0805b) (w 0xd600088b51b7a 0xe4455802d0009 0xd9c01a8095003e 0x36f445180211176))) (q (q (w 0x22cc45688b51142 0x440098017008e 0x160008c590002 0x12009c00100e5) (w 0x22ea002c00100e6 0x22ac03081010006 0x17440628029012e 0x17a2001c8b5115e)) (q (w 0xc20c8b430546 0x19d4492802905fa 0x22846de88a3007e 0x316400080051162) (w 0xe00080730002 0x2a1c3ea840d010d 0x17bc03e80551bf2 0xfc0a880191176)))))))) (q (q (q (q (q (q (w 0x29dc04588170b2e 0x228c45088b51166 0x400280031b7a 0x4039800118b2) (w 0x1c43a0802e8007 0x1400180950116 0x183200bcd9f0002 0x6243ea88ab0926)) (q (w 0x16c05b88bb00fa 0x54404a801d003e 0x205c0018837007e 0x36f445180050116) (w 0x400b88b31142 0xe00080731b3e 0x2162002c08f00b9 0x4045c984ff0976))) (q (q (w 0x1e00388ab01ca 0x12c429f80930395 0x7c00288ab1042 0x228445d8367000e) (w 0xf3c24f856d1146 0x422b833f121e 0xc6de803f011e 0x17645cc85ea800b)) (q (w 0x127c002807b0546 0x115c19f88bb06ce 0x22840018837007e 0x44568dbd1146) (w 0x114085804e800b 0x14011802b1156 0x22ec45088a3115a 0xfc22b808f067e)))) (q (q (q (w 0x40018dbd106e 0xa740368572800b 0x115c19f80790156 0x1634101858704d2) (w 0xfc02c808f0922 0x22c0018dbd106e 0xa72003c001000a 0x1c24f86350152)) (q (w 0x22c134858d0406 0xfc02c80050922 0x40018dbd106e 0xcfc02940059b3e) (w 0x228c0018457000f 0x1400088a11b7a 0x5e01f8c58800b 0x160008dbd000a))) (q (q (w 0x208425780c5004d 0x6445d807d0296 0xfc02c87d514ee 0x22846de88a30006) (w 0x1400085971166 0x5a002c00118b2 0x228c0018457000e 0x1400088a11b7a)) (q (w 0x22b2001c00100e6 0x36f445188370062 0x92002c0030002 0x20dc456801b001e) (w 0xc0008dbd1146 0x92002cd9f000a 0x3e53b80078002 0x2494324804902a5))))) (q (q (q (q (w 0x205c1b2873f0faa 0x22c453803f1042 0x228c4508837116a 0xc00280011b7a) (w 0x3e6cf800f14ee 0x7c6de80830015 0x12642c3400b8cee 0x5e5e4803d1542)) (q (w 0xcc413a80850411 0x18ec50586a30076 0x77c09f86f5065a 0x5c0808af9032e) (w 0xdd43fc800b1176 0xd9400188a7115e 0x205c0a88dbd1146 0x445088370116))) (q (q (w 0x2e2e88677003e 0x10d466a866315c5 0xcc45d89f90b0e 0x36f400588ab0a42) (w 0x404588171142 0x1e32005c677003e 0x2a8409285870932 0xee200bc375002e)) (q (w 0x162c66a88650cc6 0x22ec31b89f90b0e 0x2f1c00b88ab0066 0x2c1ea8b55038e) (w 0xc6de8677003e 0x205c450800f0022 0x2e00080050116 0xd1420e8483079d)))) (q (q (q (w 0x5405386cb06ea 0x561da808d005e 0x34c0c28067030d 0x8741a786db137a) (w 0xcc419686ed0e42 0x65c12a82570dea 0x4243fc874715f2 0x215c0628375003e)) (q (w 0x36f44518365115e 0x2284045881702a2 0x83200bc0010faa 0x2dc38288bb0456) (w 0x1a0c2d284eb0d02 0x22ea00cc08b102e 0x6400f8189016e 0x5445980171156))) (q (q (w 0x54439f87d50016 0x229c41b881706ca 0x36f445188a10116 0x1400880030002) (w 0x445a4005801e 0x160098d9f000a 0x92005c00107d1 0x36f400d88ad0062)) (q (w 0x3e00580030002 0x2494003804902a9 0xc00088b10cea 0xe004800f000a) (w 0x132003c0011141 0x14c00280011b7a 0x1400080070016 0x367c0098003001a)))))) (w 0x1956 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h91 h95 h97 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,Z823,(R u98 Z1828 98),Z2783⟩,⟨⟨Z307,Z4016,Z307,Z307⟩,(R u82 Z1103 82),Z2031,(R u59 Z3042 59)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R u18 Z1306 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3489⟩,⟨Z670,Z1535,(R (R Z2460 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),Z1892,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z344,(R Z4034 u91 91),Z344,Z344⟩,(R u95 Z1166 95),Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,Z1394,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z722,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2560 18) 34),Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3970,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z2946⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,Z1216,Z2102,Z3321⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,Z1439,Z2333,Z3637⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,(R (R Z1984 u47 47) u55 55),Z2998⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,(R u98 Z2151 98),Z3405⟩,⟨⟨Z639,Z4163,Z639,Z639⟩,Z1501,Z2369,Z3706⟩,⟨Z797,Z1782,Z2745,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z2793⟩,⟨⟨(R Z323 u23 23),(R Z4020 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1114 82),Z2041,(R u59 Z3075 59)⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R u82 Z1322 82),Z2229,Z3496⟩,⟨Z695,Z1540,(R (R Z2483 u108 108) u111 111),Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R Z1899 u97 97),Z2904⟩,⟨⟨Z353,(R Z4039 u91 91),Z353,Z353⟩,Z1182,Z2060,Z3220⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,Z1401,Z2309,Z3604⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2623,Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,Z1223,(R Z2112 u97 97),Z3328⟩,⟨⟨(R Z617 u108 108),Z4145,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1447,Z2345,Z3644⟩,⟨Z785,(R u98 Z1735 98),Z2691,Z3881⟩⟩,⟨⟨⟨Z275,Z3997,Z275,Z275⟩,Z1069,(R Z2006 u111 111),(R Z3016 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1271,(R Z2166 u108 108),Z3445⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,Z1506,Z2375,Z3733⟩,⟨Z810,Z1792,(R (R Z2750 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z862 65) 82),Z1866,(R Z2800 u114 114)⟩,⟨⟨Z331,(R Z4025 u23 23),Z331,Z331⟩,(R u82 Z1121 82),Z2045,Z3091⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,(R u82 Z1329 82),Z2240,Z3553⟩,⟨Z713,Z1546,Z2488,Z3803⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3960,(R Z164 u2 2),(R Z164 u2 2)⟩,Z953,Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z378,(R Z4044 u91 91),Z378,Z378⟩,Z1199,Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z592,Z4129,Z592,Z592⟩,Z1411,(R Z2324 u111 111),Z3616⟩,⟨(R u95 Z756 95),(R u95 Z1633 95),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u98 Z1949 98),Z2965⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R u34 Z2119 34),Z3339⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3680⟩,⟨Z789,Z1746,Z2700,Z3899⟩⟩,⟨⟨⟨Z289,Z4005,Z289,Z289⟩,(R u18 Z1077 18),Z2011,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R u59 Z2180 59),Z3458⟩,⟨Z654,Z1513,Z2379,Z3741⟩,⟨Z815,Z1799,Z2761,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3945,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z887 18),Z1881,(R Z2805 u114 114)⟩,⟨⟨Z335,(R Z4030 u23 23),Z335,Z335⟩,Z1158,Z2052,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z542,Z4115,Z542,Z542⟩,(R u59 Z1350 59),Z2276,Z3572⟩,⟨Z718,(R u127 (R u95 Z1588 95) 127),(R (R Z2538 u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R Z969 u91 91),(R u34 Z1917 34),(R u59 Z2915 59)⟩,⟨⟨Z388,(R Z4048 u91 91),Z388,Z388⟩,Z1211,Z2093,(R Z3229 u128 128)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1433,Z2329,Z3620⟩,⟨Z777,Z1644,Z2665,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3984 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1044 u23 23),Z1962,Z2992⟩,⟨⟨(R u1 Z424 1),Z4067,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,(R u34 Z2132 34),Z3359⟩,⟨⟨Z631,Z4158,Z631,Z631⟩,(R u95 Z1484 95),Z2364,Z3690⟩,⟨Z793,Z1777,(R (R Z2724 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4011,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1088 18),Z2020,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R u18 Z1299 18),Z2211,Z3464⟩,⟨Z664,Z1529,Z2453,Z3761⟩,⟨Z819,(R u34 Z1811 34),Z2776,(R Z3923 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3930,(R u1 Z12 1),(R u1 Z12 1)⟩,Z824,(R u98 Z1829 98),Z2787⟩,⟨⟨Z309,(R (R Z4017 u23 23) u91 91),Z309,Z309⟩,(R u82 Z1107 82),Z2034,Z3071⟩,⟨⟨Z513,Z4103,Z513,Z513⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z671,Z1536,(R Z2461 u64 64),Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),Z1893,Z2897⟩,⟨⟨Z345,(R Z4035 u91 91),Z345,Z345⟩,(R u95 Z1169 95),Z2057,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z556,Z4121,Z556,Z556⟩,Z1395,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z723,(R u95 (R Z1600 u91 91) 95),(R u34 (R u18 Z2561 18) 34),Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3971,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R u98 Z1936 98),Z2948⟩,⟨⟨Z401,Z4054,Z401,Z401⟩,Z1217,Z2103,Z3323⟩,⟨⟨(R Z613 u108 108),Z4139,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1440,Z2339,Z3639⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z2681,Z3877⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z1985,Z3003⟩,⟨⟨(R u65 Z440 65),Z4073,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,(R u98 Z2152 98),Z3424⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,Z1502,Z2370,Z3716⟩,⟨Z804,Z1789,(R (R Z2747 u119 119) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1850 u108 108),Z2794⟩,⟨⟨Z328,(R Z4022 u23 23),Z328,Z328⟩,(R u82 Z1115 82),Z2042,(R u59 Z3079 59)⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,(R u82 Z1323 82),Z2230,Z3521⟩,⟨Z701,Z1541,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z356,(R Z4040 u91 91),Z356,Z356⟩,Z1196,Z2063,Z3221⟩,⟨⟨Z575,Z4125,Z575,Z575⟩,Z1404,Z2311,Z3613⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2624,Z3832⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,Z1224,(R Z2114 u97 97),Z3333⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1455,Z2356,Z3651⟩,⟨Z786,(R u98 Z1736 98),Z2693,Z3895⟩⟩,⟨⟨⟨Z281,Z3998,Z281,Z281⟩,Z1070,(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,Z2170,Z3451⟩,⟨Z651,Z1507,Z2376,Z3735⟩,⟨Z812,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3940,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z864 65) 82),Z1867,(R Z2801 u114 114)⟩,⟨⟨Z332,(R Z4026 u23 23),Z332,Z332⟩,Z1126,Z2046,Z3112⟩,⟨⟨Z531,Z4112,Z531,Z531⟩,(R u82 Z1332 82),Z2241,Z3560⟩,⟨Z714,Z1547,Z2512,Z3806⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3962,(R Z165 u2 2),(R Z165 u2 2)⟩,Z962,(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨Z383,(R Z4045 u91 91),Z383,Z383⟩,Z1200,Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R u95 Z762 95),(R u95 Z1635 95),(R (R Z2645 u119 119) u123 123),Z3852⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3981 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u98 Z1950 98),Z2966⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,(R u34 Z2125 34),Z3341⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3682⟩,⟨Z790,Z1751,Z2710,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,(R u18 Z1082 18),Z2013,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,(R u18 Z1290 18),(R u59 Z2186 59),Z3460⟩,⟨Z657,Z1515,Z2380,Z3756⟩,⟨Z816,(R u34 Z1801 34),Z2762,Z3919⟩⟩⟩,⟨⟨⟨⟨Z113,Z3946,Z113,Z113⟩,(R u18 Z890 18),Z1882,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z336,(R Z4031 u23 23),Z336,Z336⟩,(R u95 Z1160 95),Z2053,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z543,Z4116,Z543,Z543⟩,(R u59 Z1351 59),Z2283,Z3575⟩,⟨Z719,(R u127 (R u95 Z1589 95) 127),(R (R Z2539 u97 97) u114 114),Z3816⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,Z970,(R u34 Z1918 34),(R u59 Z2916 59)⟩,⟨⟨Z392,(R Z4049 u91 91),Z392,Z392⟩,Z1212,Z2094,Z3317⟩,⟨⟨Z603,Z4135,Z603,Z603⟩,Z1436,Z2330,Z3632⟩,⟨Z778,(R Z1658 u128 128),Z2671,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3985,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1046 u23 23),(R (R Z1979 u47 47) u55 55),Z2994⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,(R u34 Z2134 34),Z3378⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,(R u95 Z1485 95),Z2365,Z3697⟩,⟨Z794,Z1778,Z2732,Z3904⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,(R u18 Z1089 18),Z2021,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z498,Z4095,Z498,Z498⟩,(R u18 Z1302 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3465⟩,⟨Z665,Z1532,(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨Z820,(R u34 Z1813 34),Z2778,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z826,(R u98 Z1837 98),Z2788⟩,⟨⟨Z315,(R Z4018 u23 23),Z315,Z315⟩,(R u82 Z1109 82),Z2039,(R u59 Z3073 59)⟩,⟨⟨Z517,Z4104,Z517,Z517⟩,(R u82 Z1316 82),Z2224,Z3493⟩,⟨Z692,Z1538,Z2476,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),Z1894,Z2898⟩,⟨⟨Z346,(R Z4036 u91 91),Z346,Z346⟩,(R u95 Z1172 95),Z2058,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4122,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1399,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z724,Z1606,Z2594,Z3829⟩⟩,⟨⟨⟨Z194,Z3972,Z194,Z194⟩,(R u82 Z997 82),(R u98 Z1937 98),Z2958⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,Z1218,Z2106,Z3325⟩,⟨⟨(R Z614 u108 108),Z4140,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1441 u91 91),Z2341,Z3641⟩,⟨Z783,(R u34 Z1720 34),Z2682,Z3878⟩⟩,⟨⟨⟨Z244,Z3995,Z244,Z244⟩,Z1064,Z1988,Z3004⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,(R u98 Z2160 98),Z3434⟩,⟨⟨Z646,Z4165,Z646,Z646⟩,Z1503,Z2371,Z3726⟩,⟨Z805,Z1790,(R (R Z2748 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3937,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),Z1852,Z2795⟩,⟨⟨Z329,(R Z4023 u23 23),Z329,Z329⟩,(R u82 Z1119 82),Z2043,(R u59 Z3081 59)⟩,⟨⟨Z524,Z4109,Z524,Z524⟩,(R u82 Z1325 82),Z2233,Z3524⟩,⟨Z702,Z1542,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z361,(R Z4041 u91 91),Z361,Z361⟩,Z1197,Z2064,Z3222⟩,⟨⟨Z586,Z4127,Z586,Z586⟩,Z1406,Z2320,Z3614⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2630,Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),(R u98 Z1944 98),(R Z2962 u123 123)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,Z1225,(R Z2115 u97 97),Z3335⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3661⟩,⟨Z787,(R u98 Z1739 98),(R Z2696 u114 114),Z3896⟩⟩,⟨⟨⟨Z287,Z3999,Z287,Z287⟩,Z1074,(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4078,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1282 u91 91),(R u59 Z2173 59),Z3452⟩,⟨Z652,Z1509,Z2377,Z3738⟩,⟨Z813,(R Z1795 u97 97),Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3943 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z866 65) 82),Z1874,(R Z2802 u114 114)⟩,⟨⟨Z333,(R Z4028 u23 23),Z333,Z333⟩,Z1156,Z2047,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z536,Z4113,Z536,Z536⟩,(R u82 Z1334 82),Z2242,Z3561⟩,⟨Z715,Z1548,Z2525,Z3808⟩⟩,⟨⟨⟨Z172,(R Z3963 u23 23),Z172,Z172⟩,(R Z964 u91 91),(R u34 Z1910 34),Z2912⟩,⟨⟨Z384,(R Z4046 u91 91),Z384,Z384⟩,Z1202,Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,Z1418,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R u95 Z767 95),(R u95 Z1638 95),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3982 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,Z1955,Z2978⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1229,(R u34 Z2128 34),Z3343⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R u95 Z1474 95),Z2362,Z3684⟩,⟨Z791,Z1764,(R (R Z2721 u55 55) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4007,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),Z2016,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z462,Z4085,Z462,Z462⟩,(R u18 Z1296 18),(R u59 Z2190 59),Z3462⟩,⟨Z659,Z1516,Z2381,Z3758⟩,⟨Z817,(R u34 Z1802 34),Z2767,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z341,(R Z4032 u23 23),Z341,Z341⟩,Z1161,Z2054,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,(R u59 Z1357 59),Z2285,Z3582⟩,⟨Z720,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2551 18) 34),Z3823⟩⟩,⟨⟨⟨Z187,Z3967,Z187,Z187⟩,(R u18 Z971 18),(R u34 Z1922 34),Z2922⟩,⟨⟨Z395,Z4050,Z395,Z395⟩,Z1214,Z2096,Z3318⟩,⟨⟨Z605,Z4136,Z605,Z605⟩,Z1437,Z2331,Z3633⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2678,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,(R (R Z1982 u47 47) u55 55),Z2995⟩,⟨⟨Z429,Z4069,Z429,Z429⟩,Z1242,(R u34 Z2137 34),Z3385⟩,⟨⟨Z633,Z4161,Z633,Z633⟩,Z1490,Z2367,Z3703⟩,⟨Z795,Z1780,Z2733,Z3906⟩⟩,⟨⟨⟨Z302,Z4013,Z302,Z302⟩,(R u18 Z1094 18),Z2025,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4097,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1303 18),(R (R Z2218 u108 108) u111 111),Z3467⟩,⟨Z667,Z1533,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z821,(R u34 Z1814 34),Z2781,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,Z828,(R u98 Z1838 98),Z2789⟩,⟨⟨Z318,(R Z4019 u23 23),Z318,Z318⟩,(R u82 Z1113 82),Z2040,(R u59 Z3074 59)⟩,⟨⟨Z518,Z4105,Z518,Z518⟩,(R u82 Z1319 82),Z2228,Z3495⟩,⟨Z694,Z1539,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),Z1898,Z2901⟩,⟨⟨Z347,(R Z4038 u91 91),Z347,Z347⟩,(R Z1178 u119 119),Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4123,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1400,Z2307,Z3596⟩,⟨Z735,Z1620,(R u59 Z2602 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3975,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z998 82),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,Z1222,Z2109,Z3327⟩,⟨⟨(R Z616 u108 108),Z4141,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1442 u91 91),Z2343,Z3642⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),Z2690,Z3879⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3996,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1065,(R (R Z2005 u111 111) u119 119),Z3007⟩,⟨⟨(R u65 Z443 65),Z4075,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,(R u98 Z2163 98),Z3439⟩,⟨⟨Z648,Z4166,Z648,Z648⟩,Z1504,Z2374,Z3730⟩,⟨Z807,Z1791,(R Z2749 u119 119),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3938,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),Z1854,Z2799⟩,⟨⟨Z330,(R Z4024 u23 23),Z330,Z330⟩,(R u82 Z1120 82),Z2044,Z3085⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,(R u82 Z1328 82),Z2236,Z3525⟩,⟨Z703,Z1545,(R (R Z2487 u108 108) u128 128),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z950,(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z362,(R Z4042 u91 91),Z362,Z362⟩,Z1198,Z2070,Z3223⟩,⟨⟨Z588,Z4128,Z588,Z588⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R Z2116 u97 97),Z3337⟩,⟨⟨Z620,Z4153,Z620,Z620⟩,(R (R Z1470 u31 31) u61 61),Z2358,Z3670⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3897⟩⟩,⟨⟨⟨Z288,Z4000,Z288,Z288⟩,Z1076,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R u59 Z2178 59),Z3456⟩,⟨Z653,Z1510,Z2378,Z3739⟩,⟨Z814,(R Z1796 u97 97),Z2755,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3944 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z886 18),Z1880,(R Z2804 u114 114)⟩,⟨⟨Z334,(R Z4029 u23 23),Z334,Z334⟩,(R u95 Z1157 95),Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z539,Z4114,Z539,Z539⟩,(R u59 Z1345 59),Z2247,Z3568⟩,⟨Z716,(R u127 (R u95 Z1583 95) 127),(R (R Z2537 u97 97) u114 114),Z3809⟩⟩,⟨⟨⟨Z176,(R Z3964 u91 91),Z176,Z176⟩,(R Z967 u91 91),(R u34 Z1911 34),(R u59 Z2914 59)⟩,⟨⟨Z387,(R Z4047 u91 91),Z387,Z387⟩,Z1210,Z2091,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z597,Z4132,Z597,Z597⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R Z772 u111 111),(R u95 Z1640 95),Z2647,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3983 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,Z1958,Z2989⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1234,(R u34 Z2131 34),Z3352⟩,⟨⟨Z630,Z4157,Z630,Z630⟩,Z1478,Z2363,Z3688⟩,⟨Z792,Z1770,(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4009,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),Z2019,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,(R u18 Z1297 18),(R Z2192 u47 47),Z3463⟩,⟨Z663,Z1525,Z2435,Z3759⟩,⟨Z818,(R u34 Z1810 34),Z2768,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),Z1887,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z342,(R Z4033 u23 23),Z342,Z342⟩,(R u95 Z1163 95),Z2055,Z3177⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z721,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2557 18) 34),Z3826⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3969,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z981 18),(R u34 Z1923 34),(R u59 Z2928 59)⟩,⟨⟨Z398,Z4051,Z398,Z398⟩,Z1215,Z2100,Z3319⟩,⟨⟨Z608,Z4137,Z608,Z608⟩,Z1438,Z2332,Z3635⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),Z2679,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3987,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,(R (R Z1983 u47 47) u55 55),Z2997⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,(R u98 Z2148 98),Z3395⟩,⟨⟨Z634,Z4162,Z634,Z634⟩,Z1500,Z2368,Z3704⟩,⟨Z796,Z1781,Z2736,Z3907⟩⟩,⟨⟨⟨Z305,Z4014,Z305,Z305⟩,(R u18 Z1095 18),Z2028,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z510 u66 66),Z4099,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1305 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3488⟩,⟨Z668,Z1534,(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨Z822,(R u98 Z1826 98),Z2782,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
