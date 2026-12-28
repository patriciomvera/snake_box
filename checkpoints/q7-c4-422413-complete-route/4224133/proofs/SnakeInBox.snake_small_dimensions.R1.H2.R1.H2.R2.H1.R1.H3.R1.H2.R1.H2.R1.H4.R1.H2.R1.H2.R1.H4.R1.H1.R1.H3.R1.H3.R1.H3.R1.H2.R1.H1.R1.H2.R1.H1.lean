import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2404526 : Store4 := (node (node (node (node (node (lf 548871) (lf 106114751783057) (lf 139103322218701) (lf 100066027552796)) (node (lf 114908697059465) (lf 1414163272302936090) (lf 8855504637150434525356) (lf 12483084346)) (node (lf 6936696433977169445004) (lf 7047159881) (lf 136905641238745) (lf 16644874360)) (node (lf 100616656707719) (lf 16443449557) (lf 3359055) (lf 100616656707719))) (node (node (lf 10134610055) (lf 133603213631667) (lf 123709823844560) (lf 12483584058)) (node (lf 954862087250813074) (lf 106115557187765) (lf 132507192074417) (lf 136352327729216)) (node (lf 18143888220177) (lf 14832771277) (lf 16846315707) (lf 138555109113976)) (node (lf 1400875) (lf 53332287348761) (lf 3457393) (lf 1400875))) (node (node (lf 9597722763) (lf 16443220149) (lf 6912794663) (lf 102266258800686)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 137455262777522) (lf 16644595832)) (node (lf 15100813465) (lf 130855776862350) (lf 2056431) (lf 15100813465)) (node (lf 12685025453) (lf 136903762026649) (lf 95667175669776) (lf 12685025453))) (node (node (lf 96216999387271) (lf 106115288719529) (lf 131407546245347) (lf 13087719478)) (node (lf 1286299) (lf 1745091) (lf 991335) (lf 131955757547606)) (node (lf 1400995) (lf 132505178595473) (lf 3522863) (lf 1400995)) (node (lf 1071953480082866342) (lf 1810525) (lf 95667712540696) (lf 1071953480082866342)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 139103053652125) (lf 13087506460)) (node (lf 7674638256168252850312) (lf 1126003273486450842) (lf 16175194319) (lf 136351925076026)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 136905574121688) (lf 16241279078)) (node (lf 3825606697) (lf 1761367) (lf 3408225) (lf 3825606697))) (node (node (lf 13355901063) (lf 3825639475) (lf 1053967672365564066) (lf 13825761358)) (node (lf 100615582834835) (lf 139100906021037) (lf 1085498367919587536) (lf 14362894422)) (node (lf 53328528777233) (lf 14832738445) (lf 1711436585663037532) (lf 53328528777233)) (node (lf 129204361732267) (lf 66526963769369) (lf 3187075) (lf 129204361732267))) (node (node (lf 765696608578928779) (lf 101717107859607) (lf 66528037642313) (lf 117659421818926)) (node (lf 119307280507029) (lf 869298094524989600) (lf 139104933028083) (lf 123159127523406)) (node (lf 106113677893785) (lf 62128917192783) (lf 3482023) (lf 106113677893785)) (node (lf 15906349229) (lf 136903761928345) (lf 13087408144) (lf 15906349229))) (node (node (lf 11745222795) (lf 136901614297257) (lf 1126029664987136170) (lf 15369420854)) (node (lf 12550627475) (lf 1745101) (lf 942167) (lf 15369764960)) (node (lf 1384611) (lf 132506252353737) (lf 3506491) (lf 1384611)) (node (lf 1450033) (lf 68725718556701) (lf 13087473688) (lf 1450033)))) (node (node (node (lf 1597579) (lf 132504104607889) (lf 1585320401323098192) (lf 10469818396)) (node (lf 10403094675) (lf 35738222026797) (lf 16040714415) (lf 113262583201856)) (node (lf 10805764239) (lf 15638143177) (lf 136904768684216) (lf 133056611369066)) (node (lf 11342766217) (lf 118761685827734) (lf 3539297) (lf 11342766217))) (node (node (lf 92919001325703) (lf 12416622771) (lf 1876195) (lf 835619)) (node (lf 100615582834823) (lf 106115557073053) (lf 1085497268139327664) (lf 1876163)) (node (lf 53330676293657) (lf 1504246261309063238) (lf 139105067245757) (lf 53330676293657)) (node (lf 129205167022219) (lf 123709622509769) (lf 3416479) (lf 129205167022219))) (node (node (lf 918820095555379338) (lf 101167352135830) (lf 136905372803241) (lf 128654538260526)) (node (lf 7969714099905612644488) (lf 106115221553312) (lf 139104664576181) (lf 133054732320846)) (node (lf 106113677861009) (lf 62128917192777) (lf 3178789) (lf 106113677861009)) (node (lf 1360113478899417126) (lf 9150562459341049888920) (lf 9664512016) (lf 1360113478899417126))) (node (node (lf 13892706439) (lf 106115288604825) (lf 68726792478765) (lf 133053121708086)) (node (lf 1532059) (lf 56630687948871) (lf 712759) (lf 133055940280416)) (node (lf 1482921) (lf 8855446076609906966728) (lf 3473729) (lf 1482921)) (node (lf 35737416622097) (lf 15101304989) (lf 15369175064) (lf 35737416622097)))) (node (node (node (lf 4765048839) (lf 102816619602099) (lf 12986944727638820388896) (lf 136349911810076)) (node (lf 12013756563) (lf 68723570860077) (lf 1657386792527921200) (lf 12885737536)) (node (lf 10738679950) (lf 12175202411205714526218) (lf 2072827) (lf 136355548954736)) (node (lf 15637815465) (lf 1777753) (lf 3359083) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 7047274595) (lf 16241680498)) (node (lf 118209782145171) (lf 139100905906333) (lf 137455330025698) (lf 16107724912)) (node (lf 12953329821) (lf 130855844044998) (lf 1139548161054703804) (lf 12953329821)) (node (lf 8633913991695749628042) (lf 119311441666201) (lf 3383707) (lf 8633913991695749628042))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 59930564976683) (lf 138550143057966)) (node (lf 1269787) (lf 1859779) (lf 9150688575524852891828) (lf 14362124374)) (node (lf 8265006124671490523280) (lf 123709085573321) (lf 3359023) (lf 8265006124671490523280)) (node (lf 97318524477583) (lf 1802394) (lf 136349106503696) (lf 97318524477583))) (node (node (lf 1187857) (lf 9150449853405299277976) (lf 139104127639725) (lf 13087752250)) (node (lf 85837127663781805736280084) (lf 963880284776317062) (lf 8121131065) (lf 1876070)) (node (lf 1026919682631073954) (lf 8855446076609906933904) (lf 3178821) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 14832738461) (lf 136349643374616) (lf 106114751783085))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607919) (lf 123709890863261) (lf 102265050841116)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 9298226494919463764140) (lf 128655343566906)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 136905641238713) (lf 16913309820)) (node (lf 100617059360903) (lf 14564368533) (lf 3490127) (lf 100617059360903))) (node (node (lf 11208351879) (lf 133602945163411) (lf 123709823844512) (lf 12886237248)) (node (lf 954862087519248530) (lf 106115557187757) (lf 132507057856721) (lf 138551351017536)) (node (lf 35736342732825) (lf 15906513101) (lf 2056427) (lf 35736342732825)) (node (lf 58827831894059) (lf 66526426882073) (lf 3506545) (lf 58827831894059))) (node (node (lf 10403045515) (lf 1499191) (lf 1908841) (lf 105564793733166)) (node (lf 7896026202252887867526) (lf 1441187618913452064) (lf 2007157) (lf 16912449603)) (node (lf 12953329809) (lf 1712209) (lf 2048238) (lf 12953329809)) (node (lf 11879686285) (lf 136904298930377) (lf 100065222246416) (lf 11879686285))) (node (node (lf 113809185431687) (lf 106115288719513) (lf 138004616011947) (lf 113261912113206)) (node (lf 102814874558611) (lf 1679561) (lf 991319) (lf 133055269191766)) (node (lf 1466531) (lf 132506252353741) (lf 3162419) (lf 1466531)) (node (lf 1071953480082866318) (lf 68725987057749) (lf 100065759117336) (lf 1071953480082866318)))) (node (node (node (lf 1597575) (lf 106114751733905) (lf 9298167940976408625308) (lf 113260167282716)) (node (lf 7674638256168252833928) (lf 1126003273486385306) (lf 16175194287) (lf 138550948364346)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 136905574121656) (lf 16643981414)) (node (lf 7046897705) (lf 5973401671) (lf 3473761) (lf 7046897705))) (node (node (lf 13356032135) (lf 7852171315) (lf 1089996469384528034) (lf 14362632278)) (node (lf 10268893319) (lf 139100906021021) (lf 1085498367919587504) (lf 15033172035)) (node (lf 53330676293661) (lf 15906480269) (lf 1711436585663037500) (lf 53330676293661)) (node (lf 129205167038635) (lf 123709622509781) (lf 3219847) (lf 129205167038635))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 66528037642281) (lf 123156980039726)) (node (lf 119307817394327) (lf 106115490054320) (lf 136905641320661) (lf 15369617486)) (node (lf 106113677893777) (lf 53331750412305) (lf 3547567) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 9150593986187843240136) (lf 113259361976336) (lf 8707709976289488486540))) (node (node (lf 13892706443) (lf 136901614297241) (lf 1126030764498763946) (lf 12214648886)) (node (lf 1269907) (lf 1876181) (lf 942135) (lf 15033221216)) (node (lf 1417379) (lf 123709085524113) (lf 3522875) (lf 1417379)) (node (lf 35737416622125) (lf 15101305045) (lf 113259898847256) (lf 35737416622125)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 1585320401323098144) (lf 128653330300956)) (node (lf 12013707411) (lf 35738222026781) (lf 1080995317913600174) (lf 117660629778496)) (node (lf 87971266216078) (lf 14564270217) (lf 1121530463204868280) (lf 136355146301546)) (node (lf 15637749927) (lf 14497276054) (lf 3178857) (lf 15637749927))) (node (node (lf 92919001391241) (lf 12685058227) (lf 1908965) (lf 1335398)) (node (lf 118209782161559) (lf 139101174472877) (lf 1990771) (lf 835651)) (node (lf 53330676293649) (lf 1504246261309030414) (lf 139104664527037) (lf 53330676293649)) (node (lf 6862972516324592599178) (lf 136904298930391) (lf 3473789) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 101167352037526) (lf 136904835670185) (lf 131953073193006)) (node (lf 7969822190145161576596) (lf 1597507) (lf 139104933028053) (lf 136353267253326)) (node (lf 123705863905425) (lf 62128917192721) (lf 3309861) (lf 123705863905425)) (node (lf 1360113478899417102) (lf 9150593986187843141784) (lf 128652524994576) (lf 1360113478899417102))) (node (node (lf 113811198697607) (lf 136902151184553) (lf 68727060930637) (lf 136351656640566)) (node (lf 12550627475) (lf 118211393167559) (lf 2039929) (lf 136354475212896)) (node (lf 1876137) (lf 8265082710607389065360) (lf 3506497) (lf 1876137)) (node (lf 62126769446959) (lf 16980353237) (lf 10201382936) (lf 62126769446959)))) (node (node (node (lf 9597689991) (lf 100617462112403) (lf 123709890961617) (lf 138548935098396)) (node (lf 15944596496403) (lf 68723570860061) (lf 1657386792527724592) (lf 128655746220096)) (node (lf 10738647182) (lf 12175328511995280900106) (lf 16980598971) (lf 138554572243056)) (node (lf 12416524425) (lf 53332287348821) (lf 3391851) (lf 12416524425))) (node (node (lf 1138699) (lf 12416622741) (lf 7047274567) (lf 16644333688)) (node (lf 12282159239) (lf 7084401006900703232156) (lf 1126034063570518194) (lf 16241279043)) (node (lf 15100813469) (lf 114363102445710) (lf 1139548161054572732) (lf 15100813469)) (node (lf 11879686315) (lf 136903762043033) (lf 83572547584016) (lf 11879686315))) (node (node (lf 9731956875) (lf 106115288719541) (lf 1630362445917470762) (lf 102266795671606)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 9298262528114529304756) (lf 15369683030)) (node (lf 319523) (lf 132505178595529) (lf 3408175) (lf 319523)) (node (lf 131403519221927) (lf 16779018394) (lf 138548129792016) (lf 131403519221927))) (node (node (lf 97316511015053) (lf 1531963) (lf 139104396091597) (lf 113262180548666)) (node (lf 103914386186389) (lf 963883583311200390) (lf 8121032793) (lf 15705350250)) (node (lf 1368103) (lf 8855446076609772716176) (lf 3195205) (lf 1368103)) (node (lf 97318524526737) (lf 16980353181) (lf 138548666662936) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 139103322218653) (lf 105563585773596)) (node (lf 7674638247921714299016) (lf 846779546229620890) (lf 9298240007367613317292) (lf 131953878499386)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 136905641107641) (lf 15704342630)) (node (lf 783718705347707014) (lf 16443482325) (lf 3318163) (lf 783718705347707014))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 123709823778976) (lf 1335363)) (node (lf 1237015) (lf 139101174472891) (lf 132507057856689) (lf 13826023502)) (node (lf 53328528777241) (lf 14027432077) (lf 2056379) (lf 53328528777241)) (node (lf 102816082665643) (lf 53332287332377) (lf 3539313) (lf 102816082665643))) (node (node (lf 11476787339) (lf 101717107957927) (lf 66528037642343) (lf 13087653934)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 68727597867061) (lf 16913031292)) (node (lf 15100813457) (lf 53331750412365) (lf 3162371) (lf 15100813457)) (node (lf 15906250925) (lf 123709622395033) (lf 102264245534736) (lf 15906250925))) (node (node (lf 11745239183) (lf 136902151184567) (lf 1126030764565946594) (lf 117659958689846)) (node (lf 102814874558603) (lf 1745097) (lf 991287) (lf 136353804124246)) (node (lf 1859747) (lf 123709085556881) (lf 3359035) (lf 1859747)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 102264782405656) (lf 1071953480082833550)))) (node (node (node (lf 1204363) (lf 132504104607913) (lf 1843297) (lf 117658213859356)) (node (lf 3422773267) (lf 1126002723126591642) (lf 16040943823) (lf 12885450816)) (node (lf 10805797015) (lf 15638077641) (lf 136905573990584) (lf 16912449638)) (node (lf 11879653543) (lf 119311441649815) (lf 3490145) (lf 11879653543))) (node (node (lf 13745036271623) (lf 4094107701) (lf 860261) (lf 15033720928)) (node (lf 12282175639) (lf 106115557138589) (lf 1085498367919390896) (lf 15033983072)) (node (lf 35736342700049) (lf 1695823) (lf 1711436585662906428) (lf 35736342700049)) (node (lf 102816082649227) (lf 136903762043093) (lf 3375485) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 828762948696850582) (lf 108807751456828358694338600) (lf 15369355310)) (node (lf 119309428072601) (lf 106115490054304) (lf 136905641320629) (lf 13825261646)) (node (lf 123705863938193) (lf 62127843434513) (lf 3522841) (lf 123705863938193)) (node (lf 1433647) (lf 8265118743802991411352) (lf 117657408552976) (lf 1433647))) (node (node (lf 113811198697611) (lf 106115288703129) (lf 1941613) (lf 128655075131446)) (node (lf 12550627467) (lf 1026937276964864194) (lf 843863) (lf 128657893703776)) (node (lf 1482915) (lf 132505178546321) (lf 3375425) (lf 1482915)) (node (lf 35737416622121) (lf 15101305037) (lf 117657945423896) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 1466419) (lf 1585320401323032608) (lf 131951865233436)) (node (lf 10403111059) (lf 68723839311931) (lf 1974385) (lf 123158187999296)) (node (lf 87971266216078) (lf 15638012041) (lf 16980599027) (lf 138554169589866)) (node (lf 12416589993) (lf 118761685827734) (lf 3211625) (lf 12416589993))) (node (node (lf 110512261177481) (lf 12148170901) (lf 1941733) (lf 15704809578)) (node (lf 12282159251) (lf 139101174472861) (lf 138005152948403) (lf 1597542)) (node (lf 10805813401) (lf 114912858267791) (lf 139104664395965) (lf 10805813401)) (node (lf 8633913991695816810658) (lf 123709622509721) (lf 3506557) (lf 8633913991695816810658))) (node (node (lf 918828892453707914) (lf 100617260679318) (lf 1080992018976014504) (lf 133052584837166)) (node (lf 7969822190145161576584) (lf 614467) (lf 139104933028021) (lf 138552290541646)) (node (lf 123708011454617) (lf 123709085573325) (lf 3326245) (lf 123708011454617)) (node (lf 1360113478899384334) (lf 9150593986187708924056) (lf 131951059927056) (lf 1360113478899384334))) (node (node (lf 13892968591) (lf 136902151184537) (lf 139104396091627) (lf 138550679928886)) (node (lf 12550627467) (lf 118211393151111) (lf 8121131113) (lf 138553498501216)) (node (lf 1482925) (lf 8855378520966094717072) (lf 3522881) (lf 1482925)) (node (lf 62125695688721) (lf 14832803997) (lf 131951596797976) (lf 62125695688721)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 123709890961569) (lf 11678277678)) (node (lf 29139004497941) (lf 68723839311925) (lf 1657386792259289136) (lf 131954281152576)) (node (lf 10335993998) (lf 6241787981) (lf 16846315755) (lf 136355683172466)) (node (lf 15637881001) (lf 53332287348809) (lf 3539307) (lf 15637881001))) (node (node (lf 1812062219) (lf 16443187381) (lf 7047274535) (lf 16912769148)) (node (lf 14429642887) (lf 9298010295745849426076) (lf 137455330025650) (lf 16241942642)) (node (lf 10805780625) (lf 130855844044942) (lf 1139548160517701820) (lf 10805780625)) (node (lf 12684992683) (lf 136904298930389) (lf 85771570872336) (lf 12684992683))) (node (node (lf 96216999387275) (lf 101717107974297) (lf 1630362445917274154) (lf 105565330604086)) (node (lf 10537361547) (lf 1646787) (lf 9298276040562678857908) (lf 14362132566)) (node (lf 417827) (lf 132506252353743) (lf 3457327) (lf 417827)) (node (lf 131403384938639) (lf 16779018394) (lf 85772107743256) (lf 131403384938639))) (node (node (lf 114908697059469) (lf 1414163272303001642) (lf 139104396091565) (lf 117660227125306)) (node (lf 121506572230805) (lf 7047028807) (lf 8121032761) (lf 16108003440)) (node (lf 88859811120682653817520134) (lf 7852466261) (lf 3293509) (lf 88859811120682653817520134)) (node (lf 132503030849709) (lf 139103322218709) (lf 10940022812) (lf 132503030849709))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 139103053717661) (lf 10469531676)) (node (lf 7674638256168252850316) (lf 1126003273486450858) (lf 16175194347) (lf 133053390143546)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 136904835801273) (lf 16107044966)) (node (lf 7046766631) (lf 14832803989) (lf 3375457) (lf 7046766631))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 123709555343520) (lf 1597603)) (node (lf 10268893331) (lf 139100906021045) (lf 132506789224625) (lf 14362001475)) (node (lf 35736342732817) (lf 15906611405) (lf 2072701) (lf 35736342732817)) (node (lf 96218878664843) (lf 53332287234073) (lf 3309941) (lf 96218878664843))) (node (node (lf 11476885643) (lf 101717107957911) (lf 62129454243913) (lf 113261375242286)) (node (lf 84628054252200188107210760) (lf 1441187618644951072) (lf 112434528969722038816768052) (lf 117661569302606)) (node (lf 15101075617) (lf 53331750412361) (lf 3350935) (lf 15101075617)) (node (lf 12684992653) (lf 136904298930329) (lf 105562780467216) (lf 12684992653))) (node (node (lf 13892722831) (lf 101717107875993) (lf 1126030764565946538) (lf 123157516910646)) (node (lf 10537361547) (lf 1876169) (lf 942183) (lf 138552827412566)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3391803) (lf 10773348927599370633250)) (node (lf 1071952929991475342) (lf 68725987057693) (lf 105563317338136) (lf 1071952929991475342)))) (node (node (node (lf 1335435) (lf 132503030800529) (lf 53332555800657) (lf 123155772080156)) (node (lf 10134659219) (lf 1548349) (lf 16040943791) (lf 13087801408)) (node (lf 10805797007) (lf 14027399305) (lf 1121530463204868280) (lf 131957099724906)) (node (lf 12416524455) (lf 14497276102) (lf 3514795) (lf 12416524455))) (node (node (lf 40133852274697) (lf 7852204085) (lf 958565) (lf 1335397)) (node (lf 14429659287) (lf 139101174472885) (lf 1085498367650955440) (lf 1597541)) (node (lf 53328528744465) (lf 44535523139599) (lf 1711436585126035516) (lf 53328528744465)) (node (lf 129205167055019) (lf 119311441764505) (lf 3391869) (lf 129205167055019))) (node (node (lf 112711552966797) (lf 101167352135846) (lf 136905372803273) (lf 11677777966)) (node (lf 6789122479188201341064) (lf 106115489988768) (lf 139104664576213) (lf 131955220676686)) (node (lf 123708011454621) (lf 62127843418129) (lf 3391773) (lf 123708011454621)) (node (lf 26941189349391) (lf 9150593986187843240088) (lf 123154966773776) (lf 26941189349391))) (node (node (lf 11745222791) (lf 136902151184565) (lf 68727060930667) (lf 131953610063926)) (node (lf 1269899) (lf 1630279) (lf 843831) (lf 131956428636256)) (node (lf 1417385) (lf 132506252353681) (lf 3408193) (lf 1417385)) (node (lf 26941189333009) (lf 16980386013) (lf 123155503644696) (lf 26941189333009)))) (node (node (node (lf 873787397950750854) (lf 92487031301390908245950482) (lf 1585320401054597152) (lf 133051376877596)) (node (lf 12013723795) (lf 68723570860085) (lf 1657386792527921232) (lf 15369502784)) (node (lf 10738679958) (lf 8560262142083443769480) (lf 16980599019) (lf 133057014022256)) (node (lf 11879653513) (lf 14430027926) (lf 3342697) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 2007269) (lf 16107462768)) (node (lf 14429642899) (lf 139100905971869) (lf 134706483716275) (lf 15705071722)) (node (lf 10805813393) (lf 131405532684431) (lf 1139548161054703836) (lf 10805813393)) (node (lf 8633913990596238000266) (lf 136903762043081) (lf 3539325) (lf 8633913990596238000266))) (node (node (lf 1171471) (lf 1515577) (lf 1117020815994978472) (lf 136351119769646)) (node (lf 7969822190145161560200) (lf 1630403) (lf 136905641074869) (lf 123159664394326)) (node (lf 123708011454609) (lf 132505178595533) (lf 3162407) (lf 123708011454609)) (node (lf 1360112928808026126) (lf 2048220) (lf 133050571571216) (lf 1360112928808026126))) (node (node (lf 7600842263877932630150) (lf 9150418326558640242840) (lf 132507057873069) (lf 105565599039546)) (node (lf 1286173) (lf 927851487757353094) (lf 8121131097) (lf 835685)) (node (lf 1876141) (lf 8855446076609906966672) (lf 3547567) (lf 1876141)) (node (lf 62126769446929) (lf 16980353229) (lf 133051108442136) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 102816619585683) (lf 123709622460577) (lf 12215148598)) (node (lf 46731190542357) (lf 68723839311901) (lf 132507192107241) (lf 133053792796736)) (node (lf 1318945) (lf 7315529805) (lf 2056435) (lf 138554706460786)) (node (lf 15637749897) (lf 66526963769431) (lf 3375473) (lf 15637749897))) (node (node (lf 5033287691) (lf 12685058197) (lf 6913024039) (lf 100067235512366)) (node (lf 14429905047) (lf 1581121) (lf 134156727894194) (lf 16643981379)) (node (lf 12953329817) (lf 1071971074416623758) (lf 1139544861982818492) (lf 12953329817)) (node (lf 15906218155) (lf 123709622493337) (lf 10939924496) (lf 15906218155))) (node (node (lf 9731956871) (lf 136901614297269) (lf 1630361895557480490) (lf 12214362166)) (node (lf 12550643867) (lf 1679555) (lf 991347) (lf 128657222615126)) (node (lf 1368227) (lf 123709085573265) (lf 3506479) (lf 1368227)) (node (lf 792729753094504590) (lf 2048154) (lf 10939990040) (lf 792729753094504590))) (node (node (lf 97316511015049) (lf 1414163272303001626) (lf 132507057627309) (lf 123157785346106)) (node (lf 121508719730837) (lf 7047094345) (lf 8120901689) (lf 16242221170)) (node (lf 100617059377319) (lf 14832836821) (lf 3162443) (lf 100617059377319)) (node (lf 106114751783081) (lf 123709890928797) (lf 95667980976156) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8e2e781f50c95 0x1c960fa81f70c85 0x1c942e081f30b8d 0x1c9e18582ec8e4b) (w 0x1ca61a083030679 0x15b2395c3a90be5 0xea42fa472d8b72 0x15d2397c7190dde)) (q (w 0x1cc616385758a96 0x1cae385872b0dd5 0x1562399c3b905d9 0x16e42b247358b72) (w 0x1c1c1a985d08acb 0x156639685588e6f 0x167a0d7c1af03cd 0x7cc163472d8e6a))) (q (q (w 0x1cee055811a8e73 0x1b7239ec0af0725 0x1b9239fc4e109c6 0x1d0639f870b09da) (w 0x1d0e27184f10ce5 0x1d0c37284e50cc9 0x1384272866a8e87 0x19cc277870a89cb)) (q (w 0x68c0e944e589ca 0x1d1e0a2811a8e8b 0x85c2a885a90ac5 0x2fc08e421782ce) (w 0x158e1c084b88aa3 0x14aa3a4c23d09b9 0x12aa14bc4c5052e 0x13162a084af0646)))) (q (q (q (w 0x1d2e181830b0729 0x15b23a6c2310449 0x51c08d474f8aca 0x1d4e13681788ea3) (w 0x16223aac3c5084d 0x46a3abc5af0b62 0x2bc08b4759815e 0x19923aec6490eb7)) (q (w 0x1d7e08b80ad015e 0x1d86354862b002d 0x15cc3b1c58f0b19 0x144a3b3c4150ecb) (w 0x10dc3808275078e 0x83416845138866 0x1dae1b484268ed3 0x157e2af858f0b05))) (q (q (w 0x160e2d785b10add 0xb123b6c5b10acd 0x1b1400b47678ece 0x188c00b476f8c7a) (w 0x1ab400b46238d1e 0x188400b462d8c5a 0x70415e46218cf2 0x1dce16682d10ee3)) (q (w 0xff620083fd05d9 0xacc29e81c5059d 0x1d4e13887528803 0x1572399c3af0e65) (w 0x15762b881d50a92 0x5a3bac35505d9 0x5a3bbc0eb01de 0x33a30fc6610c3e))))) (q (q (q (q (w 0x15823bcc263015a 0x69c0f145618a96 0xacc0fc82ce8ef7 0x1dfe1fb82ec8efb) (w 0x4622d7c5b10b5d 0x18f43a9478180d6 0x1e0e15182a50e06 0x5e23c2c07503c5)) (q (w 0xb6a315c6db0c56 0x58c14347878af2 0x10dc29c478982c2 0x146c3c48753086a) (w 0x1c0c31e81788ea7 0x18f613682710ea6 0x1c0e1da83c70e85 0x151e0b385470aa9))) (q (q (w 0x45a2aac0690231 0x1e260748753814e 0x1de23c5c4c90a19 0x1d94162478d827e) (w 0x1e46078811c8f1f 0x9523c9c06b0c45 0x1a423cac15f02c6 0xb5c1cb47938f26)) (q (w 0x1e6603a811c8f2f 0xb2a3cdc4910a85 0x1d5c20c479d8406 0x1e8626484ba8f3f) (w 0xb123d1c5190a85 0x3ac08b455d8aba 0x1e9e07580168f4b 0x14222c0c5b90b01)))) (q (q (q (w 0x6640bc47a98992 0x70428685110482 0xacc10382ce8f57 0x57c0b1824e8f5b) (w 0x13cc1e385130f56 0x98c0aa82cd05a2 0xe1c07f80a28a27 0xb5c17c40ff847e)) (q (w 0x3fe04780fe8f57 0x1ebe06b80d50846 0x8fc04880fb0145 0x1de43d781170706) (w 0x98c0aa82cd015a 0x1ebe248833c8ef3 0x186e14a82930c35 0x1ec634082930c21))) (q (q (w 0x1ece30b82930d0d 0x1ed630e8645002d 0x1e563cb8795002d 0x2441c380fd0145) (w 0x1a94314801681fb 0x10c421b84b8870f 0x102415c81088c53 0xebe1d783928213)) (q (w 0x115a0c2c15f0309 0x1ede25684ab061a 0x1ee611b84b5044d 0x1eee27684e70dc5) (w 0x1ef621984370a15 0x1efe054821f04a1 0x16623e0c5490b41 0x5d413b45998b72)))))) (q (q (q (q (q (w 0x7c416345b982de 0x1f1609a81168f87 0xd023e3c5830585 0x3ac1ef47c985ea) (w 0x1f3607883de8f97 0x1f3e05e80b7002d 0x1d62241c4350905 0x16a42a247d1827e)) (q (w 0x1f4e1f083dc8a8b 0xda051c3830145 0x156416247d58626 0xc0c3d547d783a6) (w 0x38409c81188fb3 0x1f76075862c8fb7 0x1f661a087d90679 0x156a3efc1bb036d))) (q (q (w 0xa022b3c5670b62 0xaf416547e18e9e 0x5c43f2c20d0fc7 0xd6c17647e782de) (w 0x152e2a5856a8fd3 0x10ae0b284310855 0x46a2b5c5650b59 0xf841eb47eb80e2)) (q (w 0x1fbe022846a8fdb 0x15262d085490ae1 0xf5c2d0c3f30efd 0x1fc61c084d88eff) (w 0x1fce0de81c103c5 0x166a3fac18d03c5 0x1cb40e9459b8b62 0x15fe2d4857e8e5b)))) (q (q (q (w 0xc6616d83190af2 0x1e9a3fbc147022d 0xd7421047a78d82 0x1cee038873a8843) (w 0x1fe632981f10ba9 0x1fe23fdc1cd03e6 0x11bc29747f98e4a 0x9c01583968ffb)) (q (w 0x200628f83de8fff 0xbb2401c46f0935 0xa6c302480587da 0x20261bf82ec900f) (w 0xcea3d7c0750f5d 0x1e4a405c0230056 0x78a3c9c69100e2 0xec4176480d808e))) (q (q (w 0xbd41cb480f8756 0x204e1e182ec9023 0x136a40ac16f04f1 0x205e2848511047a) (w 0x201240cc2330575 0xc141c9481b87d6 0x207e2928542903b 0xf5a410c2f3071d)) (q (w 0x67422a48238a3e 0x14420cec5090a1a 0xd643ba48258332 0x124403a834086b3) (w 0x209e0c781848eeb 0x20ae12a882984a2 0x20b605a81170132 0x177e2f485df002d))))) (q (q (q (q (w 0x20be1688239059d 0xb6c00185450af1 0x27c04d802f005a 0xe09080c5018e) (w 0x1d3411282330599 0xbe2478428805b 0xbb204dc169002d 0x16c08c409f86d2)) (q (w 0x31e1108254818b 0x108a0b4c025072d 0xa321b4c4270642 0xa8c14545458442) (w 0xc2c21145798a82 0xe0429b4831884a 0x20d62a083d69067 0x20de02d81450231))) (q (q (w 0xbb2214c4310851 0x104a01ac173006a 0xd4c20b478f8f1e 0x168e2c785a29073) (w 0xf6a41dc1410f11 0x20741cb483d87e2 0xc841948084903b 0x148411084c0907f)) (q (w 0x210e10d82509083 0x21160ab83650849 0xb0a423c3b30725 0xc2401c4849853e) (w 0xb320cdc19b003e 0xefc17643098292 0xef440943c5878a 0x27e1b1809e9027)))) (q (q (q (w 0x14da1b1c5210a85 0x6c01c484b8a2a 0x79a043c08b010e 0xcf23fac4910fea) (w 0x4f408d484d8086 0x168e2d1858c909f 0x44a428c2210975 0x125a429c05b027a)) (q (w 0x3742ff48558692 0x6c42a24857824a 0x6340c241b18a3a 0x160e2c1852e8a8b) (w 0x1dda42cc1410845 0x212242dc61d0c8a 0xe4a42ec5910aea 0xce242fc38f0052))) (q (q (w 0xd02430c33d004a 0x218e40882f50042 0xe1425c84610a85 0xf5a432c51d07ae) (w 0x5541664867870a 0x217c17b838e90d3 0xce443082f890d7 0x21b61a4849a85f3)) (q (w 0x612437c3b30339 0x21c61278251004e 0xbb4193851d07ad 0x2196326864510ca) (w 0x93a439c48d05f1 0x87425d487584c2 0x13244254877899a 0x191430e87ce9097))))))) (q (q (q (q (q (q (w 0x123443187768f9f 0x190a30ec6450c3a 0x94c12b82651092 0x18fc42d87ff0182) (w 0x1784092864f09de 0x15cc322886b0776 0xe64208858d0b1e 0x1874323886b0692)) (q (w 0xfe42d085ff0cb2 0x14741ef83d707c2 0x194c326864505da 0x163e24685428b1b) (w 0x163432583b310d6 0x19222c6c6450a3a 0xf5a30ec64f09da 0x163430e464387da))) (q (q (w 0x1dde2d0884a8b1b 0x14b2431c19308a9 0x15f416d48798986 0x21ee270864e8afb) (w 0x16362c6887d8cae 0x12e4260823709b9 0x22060a3836890ff 0x121c441c51d0a85)) (q (w 0xf5a2c6c58d110b 0x121c0ce888786fe 0x3d607a83de9113 0x132c32688890a85) (w 0x163643e851d0b1a 0xdea444c3eb07ad 0x2174209437b80ce 0x222e10a827c90bb)))) (q (q (q (w 0x46a446c32107ad 0xcca447c1170086 0x994286489185de 0x10ae16c842a9127) (w 0x89a214c1650851 0x10dc26c422782c6 0x136e21b84da89b3 0x6ca17dc2d705f5)) (q (w 0x5840da41b382c2 0x6de0b081b6836b 0x89217bc2d705ed 0x10dc3a4422582c6) (w 0x137621b84dc8e93 0x12020dcc1610371 0x10cc22a4481886a 0x121621a848488ab))) (q (q (w 0x1d3222bc43308ad 0x58c3dc474d82c6 0x1fe615f87f88f73 0x1f7a3f8c4370fe1) (w 0x59401747df82c2 0xb5616a831a805f 0x131a18dc42d0899 0x56c0be444d885e)) (q (w 0x13e027810882b7 0x1e9a084c7830c79 0x58c016417d8c76 0x5760ae8216805b) (w 0xb6a0b3c55302cd 0x16c42a742178af6 0x131e2bb854c85b7 0x85a2a6c5a90aad))))) (q (q (q (q (w 0x16142be42178b56 0x57e0af80168a9f 0x5a0b6c16d002d 0x58400b416582ca) (w 0x58e0b1801682c3 0x5a0b5c16b002d 0x18bc00b45538c4a 0x15de31980168aaf)) (q (w 0x5a2bdc639002d 0x17f400b457d8c6e 0x16a631d80168b0b 0x5a2d5c635002d) (w 0x240bc40178b7e 0x3e00781788013 0x5e2009c01302f1 0xb6421441798c4e))) (q (q (w 0xbe218802e8b63 0x154a0b2c2d902c9 0x1abc2ab455385a6 0x5e635881788aaf) (w 0x15da2dfc52307ad 0x1af42bd45778d6a 0x15f635c857c8af7 0x16a22c2c6090b09)) (q (w 0x1adc2d545a98d82 0x5e2e480168b57 0x14aa2fec2470e99 0x147c444456b8ad6) (w 0x1896322864d05da 0x189e007800902c5 0x1512317c3270959 0x18ce128824f0176)))) (q (q (q (w 0x208a31ac5490935 0x1896312863787da 0x12a425781c50905 0x14ec0e484808c73) (w 0x46402081028c77 0x1524162463d81ba 0x8fc05046af852a 0x45c0818107011e)) (q (w 0xd940a68424811f 0x18d416241078806 0x4c00487b48c6b 0x2d412846b1801e) (w 0x3043da474d8446 0x6fc24247838172 0x1ed6011815e8f4f 0x46a444c05f0235))) (q (q (w 0x70410948958176 0x1da44bc2d1059a 0x16bc295489981de 0x134c31d85369137) (w 0x1954273864e8c77 0x136612084d8913b 0x14f244fc2630611 0x1ac226cc53709b2)) (q (w 0x4ac3c746b18c9a 0x228e21484b89143 0x101e203840905d9 0x136626c837f1065) (w 0xb3a419c1310585 0xc3425542118422 0x2bc1ca48a5895a 0x145426784b8914f)))))) (q (q (q (q (q (w 0x134626884ba899f 0xb32454c51907ad 0x3841ee48ab8272 0x1fb629187ec915b) (w 0xb52455c2b51155 0xfe1998331007e 0x165a16ac3e11045 0x148c2a145478a8e)) (q (w 0x2004073840a8b2f 0x14b43ab8412915f 0xb0c3b284129163 0xb8c17288ae9167) (w 0x39c40048af8b1a 0x22de0598392916b 0x94245cc24109b9 0x22f604a88bb8132))) (q (q (w 0x150a45fc09f0849 0x3fc06b48c18a3e 0x190a06bc2cd01aa 0xc0c1c740ff8a46) (w 0x230e1d884270c87 0x1052462c221049d 0xfd417648c787ce 0xc9c3d343f587f2)) (q (w 0x142a3d3c46508d6 0x4bc2e048c98986 0x4643e785e100b6 0x47c32481170eba) (w 0xfc2bf87868ebb 0x15fe13282ca807f 0xa6c20a87570a5d 0x3841ec475787ce)))) (q (q (q (w 0x89a3c3c3e70bfe 0x232e12a82530462 0x4741ca80571121 0xedc1d682ec9123) (w 0xf8c1cd8410919b 0xf241e082ec8737 0xf2613a82d08783 0x1c9e1bf83210e4d)) (q (w 0xb12467c2950585 0x97c28548d1852a 0x87c12a48d389aa 0x135c12f850c91ab) (w 0x1abe357849c91af 0x236622a817109b5 0x13b432483b70b19 0x236e43e889d0c9e))) (q (q (w 0x16362c68307071d 0x18fa3e3c7c70a59 0x1f3c1c948dd89de 0x236c30e8823115e) (w 0x21943bb48af913a 0x1872432c64d0c8a 0x163430e48db876e 0x132443288db0a12)) (q (w 0x21f444e88af0b1b 0x11fc10484b090cb 0x191428088a2915f 0x14a426188a291b7) (w 0x11bc20885890b5e 0x39c3c148df8692 0xa6c17785ff072e 0x152c2c0827f0662))))) (q (q (q (q (w 0x36420885910b0e 0xcc619383d685df 0x170410788af0d61 0x17fe1a1834b0962) (w 0x16bc14184590a51 0xbbc2c885890a96 0x88432085ff0822 0x13bc260863f042a)) (q (w 0x130c266864f0852 0x236c46f86531146 0xf7c06c83990ca2 0x193443e88cd0662) (w 0xa0e44e851f0c8a 0x1964177c3f71095 0x191446683310506 0x227428f887d0c9a))) (q (q (w 0xb54432864b0c3a 0xcc44664283913a 0x216c40042d58a3e 0x10a630e885f0663) (w 0xbba141c283113a 0x14e216ac8cd05aa 0xa8c16542ef88fa 0x18941e1842888b3)) (q (w 0xa0c214c87d113a 0x19c09b81188507 0x189624685968bff 0x115231fc2830c8e) (w 0x1f3c08d46418332 0x1d742e0885700ce 0xbe2326c11f025e 0x193217cc339060a)))) (q (q (q (w 0x1c9c1eb464d8712 0x6ce0df81b28d63 0x1d7617284d30339 0xbb23c1c4510309) (w 0x168c24d463b8c76 0x215e1fa83dc8f9f 0xcf242dc3fb1159 0x8a40ae4865808a)) (q (w 0x163e28e858e8453 0x130c322851f1145 0x11bc2c485af0a52 0xb32328c6590ca2) (w 0x169c226487d84ca 0xcc0c2444d8a9e 0xe5412980d505ea 0xeec08f826b0166))) (q (q (w 0x193c46e864d0bc2 0x170430e82830c8e 0x1944209841106a6 0x194c44e864b0c7e) (w 0x191445140338cae 0xcc2c685150992 0xce43d889d0cae 0x4222c6c5150a85)) (q (w 0xa9416682cf040a 0x169e05c83928213 0xcc22e0c4cb0971 0x13b4324838f05ea) (w 0xa0c323864f0732 0x2302019c033113a 0xa0c32383318912 0x1fa2019c033113a)))))))) (q (q (q (q (q (q (q (w 0x113c31c428386ae 0xd6e24482ed06b6 0x150a2f0c2e310e5 0x724167461d8912) (w 0x18fe2d184168c73 0x1fc01b4645892e 0xcc1f087868c8f 0xf84454864b0cb2)) (q (w 0xc8c17640338066 0x20e42d1849c8c97 0x1ccc453464d86a6 0x45606d81148c9f) (w 0x93a328c0b5022d 0x10a40194653842a 0x10a61c282ec8067 0x109c21283c307f9))) (q (q (w 0x1cce1aa88128cb3 0x14423c3c1470845 0x3bc08c47e984e6 0xe0426d487380b6) (w 0x20e244ec50b10f7 0x89a3e7c3530f9e 0x228e1278253016a 0x229e1f381291161)) (q (w 0x46a454c0ad0235 0xbd41ca48ad80ce 0x236e07783de915f 0x187a46ec0ef0c3d) (w 0xf9c42e48df81b6 0x23861cc839290bb 0x237a0b4c02102d1 0x160c46848df81ba)))) (q (q (q (w 0x238e2a488028b07 0x23961d482591165 0xa74161822f0a59 0xa543f088d0845f) (w 0x100c1ff82ec853b 0x4c007861e91cf 0xa02474c0090cd2 0xa2a1edc3db01b2)) (q (w 0x7f40f148eb8556 0x20161bf880491db 0x1f7e0f287df03cd 0x23be25684630a85) (w 0x462478c5170a85 0xb941e948f38276 0x19a447443cf879e 0x23a613882d087a7))) (q (q (w 0xab447ac26d0599 0x23e615682cc91ef 0x23ee15882ad07a5 0x22c0cf8315010d) (w 0x67e0a182d0810f 0xc561458099050d 0x14a47ec1c10959 0x14e0818105038e)) (q (w 0xf4a082c1f503a5 0x1dfa47fc26d04e2 0x18c19d477f8a32 0x147c26042f585ea) (w 0xd4c3cf87fc9203 0x205c46c819c8f3f 0x25c0108162833b 0x5bc0fe87b6902f))))) (q (q (q (q (w 0x3d629280f491b3 0x1cb640181a30e59 0xb12481c8cd0a11 0x25c0b149058fc2) (w 0x12e411b8224920f 0x2dc3d249098982 0xbde18282f68f4b 0xf7a485c3970726)) (q (w 0x2342486c0f10a4a 0x78a487c1f711c6 0x14641ef49118916 0x5840af81e69227) (w 0x1dd616b8774922b 0xb1248bc58f0dd9 0x1f7248cc293024e 0x1c444a47dd81de))) (q (q (w 0x159e2b3827c912b 0x6ce23581b308c9 0x177a232c0b7022d 0x1cf248dc5ed016e) (w 0x147c484491d8776 0x24861138250923f 0x232c0c28171031e 0x200c2d184189247)) (q (w 0x24963de87008833 0x23c2493c3990a11 0x15640e84929891a 0xc4418383948ab3) (w 0x24b624385b09257 0x1ffc465492f8a86 0x24ce24381b29263 0xf7a49ac29b0c29)))) (q (q (q (w 0x9417b4937821a 0x11a217bc3970726 0x24e629183dd064e 0x24ee49180231195) (w 0xe5a0ebc56703ad 0x7c44684567866e 0x24fe26484b8927b 0x1d8242dc51910b5)) (q (w 0x30a4a0c0bb016a 0xf7a061c005001a 0x24dc12949438a46 0x9f40bd8652926f) (w 0x194e2b0854b03a2 0x94c12780bb120d 0x5bc0c687e2928b 0x2ec0c281710fc7))) (q (q (w 0x1eaa4a3c251049e 0xc143d54949860e 0x146c26488509297 0x253622784a890a3) (w 0x19124a7c34d0939 0xf9c20946458692 0x3c004857a92a3 0x7e400449538dfe)) (q (w 0x6f40db495583fe 0x2ac037811a92af 0x256e075875292b3 0x240b0815f03c1) (w 0x1ed24aec179001e 0x1ed60f181e10086 0x1ed24aec01312b9 0x188a3dac48b03fa)))))) (q (q (q (q (q (w 0x122c0f0495f80de 0x12bc191848292c3 0x1a44af49638956 0x1cf4066811a92bf) (w 0x3a40768622819b 0x95404c865092cb 0x25a609e888892cf 0x1f7a4b5c51b0f99)) (q (w 0x23620d4c1e70352 0x63c0ef48d98916 0xd4c367418f832a 0x50408d46cf8696) (w 0x1bc05680cc92db 0x2fc0758794819b 0x150401784ba92df 0x25be077896e92e3))) (q (q (w 0xe4a495c92b08ad 0xcd41cb4973817e 0xe4c28284b8866b 0x11d623a84aa92eb) (w 0x1e52232c0db08c9 0x60c12a4977817e 0x16c02f879492f3 0x1dc08e497b817e)) (q (w 0x114145497d920e 0xa224bfc0ed0232 0x14e240bc119102e 0x15342c949818992) (w 0x121c242498382b6 0x11449c87ef08d2 0x1fbe4bf8816890b 0xc406a80a3019d)))) (q (q (q (w 0x65c06740318156 0x205e0ff81788147 0xb420d7c48f035d 0x4bc3e7493984e6) (w 0xdac176497f8752 0x9c0f2498586ca 0xc4443149878042 0x14424c4c50b0a1a)) (q (w 0x136c1c082e510c6 0xb8c1bc44db9312 0xba41b9437786ee 0x262e1a4841486f3) (w 0x26360f28045036d 0x10aa4c7c4450931 0xa941654991896e 0xdb61b682ec9327))) (q (q (w 0xa02398c1e90e61 0x1cd42b281d3007a 0x68c22d403d8346 0x116e1f0853c83a7) (w 0x1e824cac26508b1 0x122422a47a18a2a 0x5dc0e487b6932f 0x266e13285109333)) (q (w 0x25124cec0eb0ca1 0xe8c2f7499f82be 0xe8437943a3873e 0x17b21d1c3a30bf2) (w 0xb424d0c6d70752 0x26960ff89a384c2 0x10a24b3c0b512cd 0x109c1b48423061a))))) (q (q (q (q (w 0x10a6077811c86d3 0xc3422a84a71221 0x165e24785969223 0x269e17282e906e9) (w 0x26a607580ef02bd 0xe8e1d189a10dc9 0x1d824d0c237049d 0xfb41ec49ab8f2a)) (q (w 0xe3c183886a935b 0x17dc1d086f0935f 0x71e0e380489363 0x26ce0fc82b30595) (w 0x23c24dac04503c1 0x26d40f248f1891e 0xb8c1e2876a936b 0x3b407489aa936f))) (q (q (w 0xcfa4dcc0bf0aa2 0x258a4a4c9491222 0xc1c28849bb88a2 0x14544c04307871e) (w 0x26f61f0884a9303 0xbac21983cd0a11 0x56a4dfc2e7086e 0x16542a682170002)) (q (w 0x10b40c3831b0b26 0x83410383d28003 0x81410583d282b7 0x15364078426842f) (w 0x1d9a2c9c349082d 0x20122cac2930256 0x2ac30f47678762 0xb640174805814e)))) (q (q (q (w 0x218e2198862805f 0x23fa4a0c0bf1281 0x52447b48ff84c6 0x2016056880491ef) (w 0x189a4e0c51b0a85 0x145449f46278026 0x25a60558968927f 0x25e223ac48708e9)) (q (w 0xedc18349798182 0x18a6314887e860f 0x11323aec2eb0eb9 0x10cc1b4444d885e) (w 0x21fe3de898886d3 0x26ea018c1710061 0x121c477498982de 0x1216021848491df))) (q (q (w 0xcf24a4c4911291 0x5e431349bb8912 0x270e248890a8c4f 0xc20bbc17711b1) (w 0x4c44724031800e 0x1216291848491b3 0xcca3fac7f51291 0xbc6178834b00b2)) (q (w 0x1f1a472c1831195 0x255c0ef4949853e 0x271628c853892af 0x271e298853507ad) (w 0xb2a4e4c7630825 0x6da4e5c25b055e 0x7844da89cd837e 0x274612d82ca939f))))))) (q (q (q (q (q (q (w 0x120a4e9c8131125 0x2d442149d585c6 0x275e11189009087 0x183436b87570dcd) (w 0x276e04c822693b3 0x277611380070309 0x277e21984350955 0x94a4f0c23304a1)) (q (w 0x275422b49e38042 0x275606d865088af 0x474128823713b5 0x279605f890a93b7) (w 0xf324f3c40b07ad 0x5c405f88a30ac6 0xbc43f845504a6 0x27a628583110a82))) (q (q (w 0x18124f5c87f04a5 0x22ec32849ed824a 0x37408c48bb816a 0x27c605a890a93df) (w 0xb424f9c0ad022d 0xec00149f5828e 0xee2a3831a8007 0x23e22a3c18d1145)) (q (w 0x2ec49048f98272 0x57a490c185000e 0x24524fbc9450306 0x142a4fcc0b50176) (w 0x1943a349fb8482 0x142c11b82508e8f 0x3c009891493fb 0x7e40ff817912aa)))) (q (q (q (w 0x3c009857693ff 0x28060ff81f912aa 0x2400780130b51 0x96c13285a98e02) (w 0x1f62501c19503f2 0x22f43cc4a05800a 0x1dd403a89f713f2 0x282605a811c940f)) (q (w 0x1e5a505c46f0f9d 0x283600587611282 0x2652268c51509a1 0x2cc1284995840e) (w 0x28462908286941f 0x72a509c5b10981 0x914143405180a2 0x28560f1854103be))) (q (q (w 0x24007801302c9 0x8643134a178862 0x2866009815e8433 0xce250dc1f908b1) (w 0xbe617c8a1d85ae 0x284250fc02b067d 0x38c1424a118442 0x28860148252850b)) (q (w 0x884462802704a1 0x289628d85389447 0xe5c3cb83051011 0x8c4f148098726) (w 0xc34185851093c7 0x115e22b8962861b 0x266a513c0b904a1 0x28ae2288a29913a))))) (q (q (q (q (w 0xb44211819701ad 0xa9c1444a2d82aa 0x2f448d42a78a36 0x2ec2ef491b8712) (w 0x242d54a2f816a 0x1bee37d8013001e 0x58218ac1a50629 0x1302518c0130012)) (q (w 0xe1a519c261142e 0x1b2c009800f0012 0x1b2e10682ca870f 0xb2c4e284a50a15) (w 0x13ac127815a894b 0x254c103817902be 0x189c009800f0012 0x129421b84c909aa))) (q (q (w 0x56e16582070d96 0x254a252c4431191 0x285c31387a109d6 0xacc27989250026) (w 0xf4a365c15b055e 0x240af86cb049e 0x249400786270026 0xabc159817909e6)) (q (w 0x132428546cb82b6 0x56c4e3850a9193 0x108a0adc6cb08a2 0x13ac1e946cb87fa) (w 0x4c004857b04ca 0x10d431387a1001e 0x9cc137847d142e 0x13bc2bb49c582b6)))) (q (q (q (w 0x9cc13283d3138f 0xf4a51ac15b04de 0x9cc51bc26509de 0x2437c815b04de) (w 0x56c139826f146a 0x3c27786f8946b 0x9cc13283d3146a 0x1be251ac15b04de)) (q (w 0x9cc51a8013146e 0x257251ac15b04de 0x14641774a3793be 0x81c0ad84ab0a06) (w 0x28e64e28a350566 0x28e651c848b0065 0x1b42028c1b900a1 0x13bc38441b980b2))) (q (q (w 0x4e446d80509477 0x12c419081cd0286 0x140c23a8207059e 0xacc103815b0a72) (w 0x25ac51c89c5146a 0x140c25540518a32 0x14429e853f0a82 0x271451a82070566)) (q (w 0x4a400b405182b6 0x4942dd415b8b0a 0x242bb44758252 0x12ae37c800f0026) (w 0x254a281c2af0599 0xc2c1c745398026 0x50c16743038606 0x14f607783dc8617)))))) (q (q (q (q (q (w 0x1d220d5c1ab1421 0x8408b49538702 0x7cc16249c58232 0x10f40c3831a9423) (w 0x28d6132824e8637 0xf1c28683690a21 0xc3c040803686d3 0x10dc21985088103)) (q (w 0x1fec392869c9473 0x74e23781d2947b 0x183420186a90789 0x18a251fc3b50db6) (w 0xb3a520c2d905c2 0x5043aa4a43840a 0x20560ba88148eab 0x462522c48d0679))) (q (q (w 0x8542604a47828e 0x153e1f1854e9493 0x1d8212cc2591065 0x45a419c11901ba) (w 0x292e06f87ef8fde 0x1132526c19513ed 0xf942a7437d86fa 0x125c18084168a9f)) (q (w 0xd2418c435186a2 0x200c1a883e507c6 0x16bc3e087630ffa 0xb142b785710ae6) (w 0x38c3b0431988de 0xd4606d875281c7 0x4621f2c4ef0db9 0x88c260449780ca)))) (q (q (q (w 0x226e44d856e8ea7 0x293e06e89690ec1 0x312528c18303c9 0x16c442040c581ba) (w 0x16d427f89c89083 0x22ca27fc52d0f8e 0x13de27f84f909ee 0x109a1edc56507b5)) (q (w 0xffc4c244f986be 0x253a27fc4270846 0xf9433248b383ee 0x29e053811487cb) (w 0x45615682b10c55 0x1996266826f0a19 0x1b84367890f0dbd 0x27262458491091e))) (q (q (w 0x20021aac3550789 0x1e72529c27f01b2 0x18aa52ac2330462 0x116a15cc2b70572) (w 0x1d8c24d841508da 0x116e2b885730f82 0x34c067801d0fa9 0x206200ec239047e)) (q (w 0x25c42a1449b8392 0x108a3eac5150992 0x261240cc8bf077a 0x25c62118425077e) (w 0x126e3ea849b1095 0x295e28a84c90a75 0x23a2434c26d10d1 0xacc31548e9827e))))) (q (q (q (q (w 0x6ce46d81b294b3 0x12c2524ca4904f9 0xf1c1938329010e 0xdbc21384251026) (w 0x7c437085cd028a 0x1aa436d81e903e6 0xca61f68812810f 0x1daa1b7c0e10c19)) (q (w 0x204c213476b9026 0x109c201881294b7 0x95c4644403884a 0xfec52b4a5d8886) (w 0x29661578a5894bf 0x12f20d9c48d0365 0x1d82530c4c90a2a 0x44e089885300be))) (q (q (w 0x1d7a531c4df0dc5 0xf9c30680e1026a 0x130c221892694cb 0x1d8c2958855082e) (w 0x15c42b985af0f82 0x18aa493c3490ade 0xfa533c25f04d2 0x1172223c4470876)) (q (w 0x68c237803d0632 0x7cc162856d0b32 0xd9c1b6403d852a 0xd9e0d1827c8633) (w 0x117c1f3832f0b29 0x74409b843f0c1a 0x1cd42cc85cd0232 0x15b402b805901b2)))) (q (q (q (w 0x1b5c16287d7053a 0x2922197c1a3052a 0x8a21b6c56d0aca 0x8a6140827d011a) (w 0x14b41a3834506f9 0x8be20a8413045e 0xf9c30680e11001 0x15943b185ad045e)) (q (w 0xdb416182290ad2 0x68c19781ed03d6 0x192436386dd0dbe 0x122c244892d090e) (w 0x1b6435388c10a82 0x1b9c14a86d70486 0x12cc3a084f30cfa 0x293c08941ed87ca))) (q (q (w 0x173413580ad0e9a 0x4c4099860d0bda 0x1b5c0f6811f0256 0x27da0f6c3e50e82) (w 0x275412b811901ba 0x249c4ec82c3026e 0x17341a4846f00ca 0x123c4e486c70dbe)) (q (w 0xa5436b86a90922 0xf943a0867d0dce 0x8be46081ed0dc2 0x1abc23983e3088d) (w 0x1b741a489271316 0x16043b1848d0d8e 0xf42b685730dbe 0x8bc32481f3058a))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c36c86a71182 0x1d0433e86e7052a 0x21fa117c1ed0dc2 0x9fc2b285ad10f2) (w 0x94c089821501b2 0x2b4532874d04a2 0x4cc2f685cd04d6 0x7b4117811f0262)) (q (w 0x1b9c14a86d70486 0x44e1f287410cfa 0x7b637184e70db9 0x136a089c6930226) (w 0x2582117c87f046e 0x1902197c9b5036e 0xd163c588c90622 0x232452b8311080d))) (q (q (w 0xc4428643478f16 0xdb646984d508aa 0xdf6089858d03d9 0x1d7a1f1c21d09a1) (w 0x3641f28243027a 0x159444587a0880f 0x111e162856d0f76 0x12641f0846d1095)) (q (w 0x23241cc84430f1e 0x139c3e086e30f16 0x111a22ec2c50ae2 0x1eea223c6dd0b62) (w 0x111c149860d14be 0x68c37081f30dba 0x10c3b0445f8dbe 0x27543af811b12d2)))) (q (q (q (w 0x17b42e680ad0486 0x4ac09881330c1a 0x216c30644d1823e 0x16942ba82c50526) (w 0x1b743728445093a 0xd24247864903e6 0x123436384870dc2 0x1b8c4de898a8b2b)) (q (w 0x299c273876308f2 0xf94162845d0ae6 0x95c1a387ba88f3 0xa4c22d860d058e) (w 0xd242ca8479051e 0x1b8436386dd03e6 0x123c243848d0c92 0x150433e86a90db6))) (q (q (w 0x262c1f0853688f3 0x299c3b184c90392 0xb1422e85730f76 0x7b222ec3e5051e) (w 0xa4c12b860d068e 0x117422d82c5058e 0x1b7433e86a90db6 0x11b43bb43478692)) (q (w 0xe6422183110c8a 0x5fc451878b1192 0x1b6c15c82b704d2 0xade37083e50d52) (w 0x95c20389e90a19 0x15d42a582c304fe 0x8541f0898b0b22 0x1eec26487d50936))))) (q (q (q (q (w 0xf94354828f056e 0x7dc2e686dd0cfa 0x1d0424886c7068e 0x1a4c36b81130a82) (w 0xade1be848b0dc2 0x1f041618a5d10a9 0xa4c2c8858b0aea 0x11b41f0860d1316)) (q (w 0x7b44c08a5714be 0x124437086c7056e 0x1d0436b867d0916 0xade349811306fa) (w 0x9a422888c90f75 0x1e2a15cc3e50572 0xb0c20982570732 0x212c3b1856d07c2))) (q (q (w 0x9f423e85690aca 0x1e841f182150576 0x1b8415c87bb051e 0x1b742d8844703e6) (w 0x19240d1874107ca 0x11e436f867d056e 0x1a4c36b811306fa 0x299c46442b9851e)) (q (w 0x13244c082ef093e 0x1b7422f87bb0a82 0x192415c867d07ca 0x1b5c23c8741056e) (w 0x13441be81130d26 0x44e34983e50dae 0xade1198239049d 0x7b215cc55911a1)))) (q (q (q (w 0x5fc45141ed9182 0xd1e0a285cc85df 0x36402b80590232 0xa7614a829d0fae) (w 0x108a1bec4390931 0x74a203c3651026 0xae42b6843f0b32 0x1b7c0f981a311a2)) (q (w 0x123432486e10dba 0xa7215cc4910912 0x192436f81a3010e 0x1d04089848b090e) (w 0x7b437382b90d8e 0x752043c67d0d26 0x164459829d887a 0xca4213443f83e6))) (q (q (w 0xfac2114329884a 0xca41b289851026 0x10fc194c5cd028a 0x15b42b887350f82) (w 0x192436e81f311a2 0x1b1c35486db091e 0xd1c21243658572 0x200c1f08343069a)) (q (w 0x15c42d787c10ffa 0x1b1c14a88d10ade 0x1d041b286df0572 0x19f4349811303da) (w 0xae604386e10dce 0xca21a3c4070849 0x21c37082b903ee 0x44c34986a90db6)))))) (q (q (q (q (q (w 0xdac1fe40878e82 0x54e0a989708573 0x7b404383ef1069 0x4b42f640878226) (w 0x1b6c1a383c70b9a 0x7b608f84230d52 0x17b42e689850ea9 0x18341768123024e)) (q (w 0x1b6c1f883eb07da 0xdac3aa43298d52 0x1734093836e868f 0x1aa436d81530ebe) (w 0x38408b4365823e 0xe0c306863d1282 0xd942f683d10246 0x90c418842303da))) (q (q (w 0x1a4c1f28329023e 0x932043c0870226 0x761198171003a 0x98408a8a430c55) (w 0x44e1f2808704b6 0xb34168820b0229 0x21c2089c0870226 0x1c720f6c2650406)) (q (w 0x862194c4e309d2 0x1cc0f34365834a 0x172c1a485d486df 0x13b433543d18d9e) (w 0xf3221fc4f1080f 0x1434285837f0622 0x5e40078a3086ff 0x10dc21a8a24888f)))) (q (q (q (w 0x824107862688bb 0x83e37f85388413 0x7c60f880590fad 0x171a22fc1f310d9) (w 0x1c2a23cc69100b2 0x262a243c71d09ce 0x94a24dc45f0b46 0x754163817b04ae)) (q (w 0xb140e78280893f 0x21c20e7c5730ad2 0x39407144d18432 0x3960c988a281c7) (w 0x283a0c8c19104a5 0x16f212ec25d043a 0x1b92271c12b0266 0x40a194c32914c6))) (q (q (w 0x10fc1f241038e4e 0x1b742748708887f 0x37442945378f76 0x6460c880d48a73) (w 0x111a2b4c4cd0a15 0x139c33545958376 0x28ec338459989d6 0xbc42e245a38b32)) (q (w 0xabc50b42f18d02 0xabc47a45cb8566 0x5c40ba82128c57 0x75e0d181d68c83) (w 0x1a72322c4e70e09 0x17ca324c5f50262 0x1b4a335c5e309de 0xc2a2f5c5eb0752))))) (q (q (q (q (w 0x4bc2e646af840a 0x4bc2de46cf8bda 0x1aba23ac4750bba 0xf9c30c46af8566) (w 0x182c1f386d48db3 0x17ec1d086e68c17 0x1b6636c87208bf7 0x1b96105814b1271)) (q (w 0x6340cc88c51451 0x1cba38ec26102e2 0x104c20a85eb0692 0x9843b445eb881a) (w 0x1c643cf87128e5f 0x13b438645d98bb2 0xe842f946e78dce 0x1da615b88a28eab))) (q (q (w 0xb223ddc9250c4d 0x282a164c14b040a 0x189c3d047d583ea 0x214e1888996906b) (w 0x1e2c2b184530799 0x172c2b144539192 0xdfc1888a57079a 0x145426488c90f16)) (q (w 0x6ae15181aa8b97 0xe4a151c51508a5 0xdfc1eb44538702 0x242a25bc51f096e) (w 0x215612983970056 0x21b6172838110d5 0x1d22433c8670e91 0x7d4396474990da)))) (q (q (q (w 0x44e0a5811290db 0x1062164c2b10591 0x1384344441983ea 0xc4c1ca48798d02) (w 0x28ca01cc0390336 0xab44e8419b84b6 0x137c27087089117 0x1b441a585d68e13)) (q (w 0x1a2c0d187148697 0x24ec50f89229167 0x265426848c59196 0x121a268c2650f7a) (w 0x5c451544878e12 0x139c38348f584c2 0x1b3427386d0924f 0x5e40048a1892e3))) (q (q (w 0xc141ea4995801e 0x21fa1eac393072e 0x64c49049978992 0x266c28684d51146) (w 0x1fc63f883929243 0x944129818d0431 0x866152845d1326 0x1176009815f1469)) (q (w 0x3c0bc86270012 0x84a4dac8f70562 0x26d41844213838a 0x110419943098f7a) (w 0x167c2b0858103aa 0x7d44a784418b4a 0xc240cc83c8936b 0x23de47b8a290292))))))) (q (q (q (q (q (q (w 0x26f63de84db1145 0x11141a981f50939 0x276601581849393 0x277643889dd1145) (w 0x19324f4c4e10df1 0x584235464d83ea 0x189c4f487ba88d7 0xb44158820d10e2)) (q (w 0x73409c88f9059a 0x1c1427686de93d3 0x75e02c81d68dbf 0x282e34085d10d9a) (w 0x19f42e681d70d8d 0x24da505ca0b09da 0x221436f8a0b02f6 0xb440e68947042a))) (q (q (w 0x1874103857f051e 0x282e05f8854926f 0x13cc3dd861d126e 0x7344f48947043a) (w 0x282c3a049378a3e 0xcc649b8331141f 0xcc43f2c16f0fc9 0x7344f48947043a)) (q (w 0x1ac16b899e8663 0x277219cc33d0672 0x4e447c82d1041a 0x231405d8338926f) (w 0xce450585368673 0x210c28584a1094e 0x277411982cb046e 0x73449b89470fce)))) (q (q (q (w 0x25fa198c331090e 0x1294453433988de 0x184c14d81f5093a 0x1a0c38a870f0ba6) (w 0x185402c886c8943 0xf441f3860b0b7a 0x194c4018934894b 0x7bc0ae45d38346)) (q (w 0x8ac04685d508e2 0xa043fe852f085e 0xb2c147852d06ce 0x68c25285d303d2) (w 0x152c1e884b30486 0x1a141f38418811b 0xf4404685c50c06 0x1c6c02c8104811b))) (q (q (w 0x2342ed88b30daa 0x15843e085af0942 0x105c2c8858b0b12 0xd4c30a408d87a2) (w 0x121408c41058b7a 0xf3416e894501ba 0x142c4cd84cb1322 0x2fc09c82cd0562)) (q (w 0x37442b411984a6 0xf3c5208317128a 0x14741bb82fb0232 0x21d40b981970b1e) (w 0x63412980bf0176 0x225c1688199081a 0x4660e683310272 0x25140aec0dd0f01))))) (q (q (q (q (w 0xf342a182dd0926 0x142c4cd84cb096a 0x1d0412980bf0272 0x21d412980bf0232) (w 0xb4444b8199031a 0x734198840d0272 0x1c1c27686e08233 0x1844276860c82e7)) (q (w 0x68425b846883df 0xa6c3ab827d08da 0x152c28e8215081a 0xbc433d422b8b22) (w 0x8ac37342f18cfa 0x251c178841703de 0x105c2c38581039a 0x11d4198858f07a2))) (q (q (w 0x8ac46342f18232 0xe8433e422b83de 0x17ec11582fb8bca 0xf444a3847505e2) (w 0x4642c78a0b0662 0x8ae2c78a0f039a 0x150c1cc84b50a19 0x7344a38493011a)) (q (w 0x13b43cf85cc811b 0xf9c14d86df02e6 0x1d5a178c737020a 0x5cc0f7831788de) (w 0xbc617883778dbe 0x171434187d50d09 0x1b7a178c6e705e2 0x14b42db854b06ce)))) (q (q (q (w 0xddc20781050536 0x17ec17d850d0986 0xbee23a82f10732 0x94c40887e30309) (w 0xcc404682fb017e 0x251c10e821508ea 0x23611581cd0232 0x11d420683a305e1)) (q (w 0xa6c27085d885e3 0x41639b810507ce 0x184c30a81f50ba5 0x138438242fb8b7a) (w 0xf9c14d85d906ce 0x162c2a587c105f6 0x41608284170b22 0xbee39084e10e19))) (q (q (w 0x1a1434481f50671 0xce62f285c50d06 0xbec19c88e10209 0xcc404682f1017e) (w 0x4644a3821508ea 0x225a046c22b039a 0x4e447c82d10a8e 0x4160468331039a)) (q (w 0x251c32082330595 0x2340828487137a 0x267a046c1cd0662 0x45c08d80dd13c6) (w 0x275405f8797020b 0x41405d899e8233 0x82c0bc41058e9a 0x31408282d111f2)))))) (q (q (q (q (q (w 0x251a115c1430592 0xb4410282bd043a 0x8ac0a181cd059a 0x2ec44442c9811a) (w 0x464274811285e3 0x275417880c50af6 0x44e164808d0286 0x81415e8233128d)) (q (w 0xbee0a1887d05a2 0xaf44f080bf0651 0x50c16682d1040a 0x234164811305f6) (w 0x2fc08d408d839a 0x6341e4411392f6 0x64401b42c98612 0xb243b8419181aa))) (q (q (w 0x6441e5887d0792 0x8743ca82dd05c2 0x94412989e3133e 0x45c08d80430e9a) (w 0x34a164c13f015a 0x8d416e82e10796 0x278c4cf8119044e 0x45c08d804304a2)) (q (w 0x4fc47b89d5015a 0xb4400e87708233 0x4fc1648119059a 0x147c4f3401d815a) (w 0x8ac4cf82e105be 0x13a42bd41198e9a 0x46c02188bb1356 0x744b48119022e)))) (q (q (q (w 0x2b408b811b0086 0x76206808d027e 0x7413280bf0e81 0x88c3ca8740811b) (w 0x9940e6818504aa 0x236046801d04c2 0x147c25c861d0e91 0x236a08cc8850b62)) (q (w 0x236046822b8a3e 0xf5211ac4e10e25 0xb2628e885f110e 0x12e217dc0bb081a) (w 0x16c4184c51f10ce 0x2343a082fb0663 0x23600e826504c6 0x98e003818512cd))) (q (q (w 0x121a17dc1690f29 0x23600e8265011a 0x2fc131893b0235 0x6e60dc85d68673) (w 0x2021bbc06b0239 0x147c25c40818036 0xf2e0e68a3c8747 0x28ba1e7c0af1235)) (q (w 0x44506440f815a 0x10be37c8a008833 0x29a234c3891371 0x12441b740a7826a) (w 0x31609b80c486df 0x27f2238c2df0bc1 0x1234502448584be 0x129616e89b68943))))) (q (q (q (q (w 0x7b225bc2711459 0x14447a41ed88a2 0x162e4ef87b68a8f 0x27822e2c491140d) (w 0x10b401d45d38472 0x10b61328a288077 0x8ba26dc7bd09b5 0x5420c422f8f7a)) (q (w 0x175624683408833 0x2172173c2e70949 0x1f3404644a58256 0xde617283788bb3) (w 0x23604685250bb1 0x6ee22c81bb0af1 0x267c07681b11425 0x288c11085211482))) (q (q (w 0x25ac04641b18e9a 0xb744d483dc88b3 0x15fc1e685310a6a 0x24840c6818109a6) (w 0x10340b888a310fe 0x134e028813f04ca 0xca4269826513b9 0x134e0e6808d08b2)) (q (w 0x1496157864113a1 0x1440e6814309a6 0x2772269c08d0652 0xb4415788a3031a) (w 0xca4269826510fa 0xca604681cd08b2 0xa8c42584610b61 0x99426485cb06fe)))) (q (q (q (w 0x1634206813f0e82 0x268a22cc08d0652 0x96c28144d38416 0x1441a282d08a07) (w 0xca422c874104ca 0x133c1ea4329811a 0xf5609f80bf0b62 0x2341948487081a)) (q (w 0x121c164890a88b3 0x23420684591252 0xb2609f8329017e 0x24ac0b8826101c9) (w 0x11662a5827e81cb 0x270410c80f10375 0x14c42bf41bb817e 0x277419b818d0a86))) (q (q (w 0x15444be839710fe 0x89c003800d0132 0x9441c484190376 0x149405f826504a6) (w 0x94c4cb814300a2 0x734164826500a2 0x23619480bf011a 0xce449d82611175)) (q (w 0x1e520ddc0bf0236 0x46c02188bb13c6 0xbea10cc0bf022e 0x2fc08b811b0086) (w 0x864131c26104c6 0x2360e68329011a 0x1baa164c46f0dd9 0xca636b82fb89da)))))))) (q (q (q (q (q (q (q (w 0xab42d44337811a 0x133e1e284268673 0xefe21183bf117d 0x1eec004800f08b9) (w 0x13cc150871d02f2 0xa860e082650f7a 0x11760b881990859 0x142a292c23310e1)) (q (w 0x994119824103da 0x1d4444c87f683db 0x15e6237898e8a6b 0x10922e5c34d0e59) (w 0x138437545d987de 0x15e62bc842e8bb7 0x162a2f0c4e10955 0x1b4250445788ae))) (q (q (w 0x122c4178a368bcb 0x17ee39780330406 0x150a305c02f0981 0x123c4414613891e) (w 0x19ee24888c08c83 0x7e415685790df5 0xb4416681e903fe 0x7fc0fc83388af3)) (q (w 0x210219cc2d1059a 0x266422b4683910a 0x122c101879d0fce 0x115c0c9832e8d0b) (w 0xac40c9c48b12c6 0xcc101879d0d0a 0x108a197c8850d06 0x51c379445787e2)))) (q (q (q (w 0x6ac0cd81b08d07 0x121c11085211082 0x6ae05f82508337 0xe8a0d8c14f08ad) (w 0x1baa342c52b0986 0x59c308854f029e 0xa3c14c829b059a 0x112c224852b0a52)) (q (w 0x1bdc359863109ea 0x1a120b3c29709c2 0x25fc37542978536 0x52c0a785f30ba2) (w 0x68c32942998292 0x10bc225c0330893 0xa64166828f055a 0x12642d282970c22))) (q (q (w 0x11bc270868102ce 0x294001416783d2 0x289c2f9834f0aee 0x9742e8897904a2) (w 0xcc2178201043a 0x1acc318829b0892 0xe26381e90dee 0xb342bc828f0895)) (q (w 0x13f400186110532 0x1f0424c880309f6 0x7a40b385b70b66 0x1c1423786810b62) (w 0x11bc342400389c2 0x1cdc0a8872a814b 0x51c375875712a2 0x54608f86810c22))))) (q (q (q (q (w 0x1cac2e888390dd5 0x5440a4814b029e 0xa3c05285b50ec6 0xc16882cb023e) (w 0x1384386870508de 0x121c0cd85b10e82 0x29627087068007 0xcc424340038006)) (q (w 0xa5c30c40038006 0x195c33d85ea8293 0x1a0c08f801d0db2 0x16d43b18219027e) (w 0x1c64389846f0292 0x763a087210d12 0x1264019843903a5 0x52623781e91406))) (q (q (w 0x74a00ec3090039 0x11242ce85a506fa 0xce414781e90066 0x1a2409c82cd05a2) (w 0x546390871908de 0x59e02b80bf0ea1 0x1cd42cd859f0291 0x1bcc0b387450ab6)) (q (w 0x7a45018033011a 0x16a41588139059e 0x740a8825b04c2 0x1c6438586890e26) (w 0x16c424380030e42 0x1baa001c19b0e82 0x21aa00ec4e1028e 0x230c0a4c0ff101e)))) (q (q (q (w 0x176c27086f902a3 0x1474520858f003a 0x1904019808d0e82 0x54200ec003090e) (w 0x5c41774151828e 0xac40fc82ca82cf 0x1bcc0a381ba83a7 0x150c2478033011a)) (q (w 0x66c00187410a46 0x1c040a841bb803a 0x1bcc3a0858f0d82 0x6ec3208033011a) (w 0x172a001c01d0006 0x2342ed401d83ea 0x9843f241518066 0x51c0a841bb82e2))) (q (q (w 0x546019808d0d06 0xe2420c81190431 0xc0a884870e82 0x9762f085a88233) (w 0x78c02384631399 0x1d2c1b9879900ea 0x50c07284af098a 0x150c10180bf028e)) (q (w 0x80c0dd858b0916 0x1d0400181190916 0xcd41b941bb8336 0x92407284af0e96) (w 0x6fc23f89cf03c6 0x80c0c9817703a6 0x9840b340e58916 0x11dc445895c837f)))))) (q (q (q (q (q (w 0x6ec0a7814b01ca 0x66c0df858b13be 0x464101848b0e82 0x18e42fd40e58006) (w 0x66c0df858b01ca 0x4642458203039a 0x114c25f40e58006 0x24ac257874b05da)) (q (w 0x273c12482450f2e 0x64c130817708fe 0x19041b1832f0b62 0x277c0e6874101ca) (w 0xc08c848b0406 0x39605f82528007 0x46637584e10de5 0x1d0413182190e81))) (q (q (w 0x26340f0414b82a2 0x5460ff82d0829f 0x52c47883d5090d 0x9720bbc0030e82) (w 0x64e281877d134a 0x51c001814b02ee 0x52e001814b0326 0x289a0bbc09502c1)) (q (w 0x1b43ec41938446 0x66e270857680db 0x1a620ddc12f0b8d 0x88430541e189c2) (w 0x20a406342198a42 0x4dc32840c78442 0x87c05c882a84bb 0x2fc447879484c7)))) (q (q (q (w 0x86405f882a852f 0x1d0424383630442 0x1b343b185928443 0x1c1412c858f0ae6) (w 0x1c1c2f9803d052a 0x1acc37b870d0d32 0x121c0a5887909c2 0xa5a14cc2210066)) (q (w 0x1d0414c811f105a 0x15bc2d78684852f 0x1c14237829504b2 0x1c3434c87070be6) (w 0x19042d8887909c2 0x884243814b052e 0x884270872a8443 0x209c46a4221881a))) (q (q (w 0x1e2212cc0a90f7e 0x37c4f94297827a 0x31a14cc12b0c2a 0x121c1b18219015a) (w 0x22dc04340c78442 0xac6032884e8433 0xa5438287ed09ed 0x1acc37b870d007a)) (q (w 0x52c0f0887909c2 0x20b4062857685df 0x22a2184c6110ba2 0x1384184432f80ce) (w 0xbbc08f812b0266 0x31c019814b03c2 0x2cc4e188c0818f 0x88424380c70e7e))))) (q (q (q (q (w 0x20a446a40c7814a 0x1940ac4221843e 0x2d407a862285df 0x259402d811c8613) (w 0x111432685c70c46 0xcc2f383a90d32 0x13b434943098612 0x98e34c830904c6)) (q (w 0x18144b282ab0fdd 0x179c131811f024a 0x1e4a131c68f0a36 0x160434982591122) (w 0x19342cf8399073e 0x4f42e383531392 0x259405689f3023a 0x9660198699088a))) (q (q (w 0x96408f896513e5 0x966063814b04c6 0xa3c3eb80571411 0x87c14682890342) (w 0x31c28d80f50336 0x98e019825903e6 0x98c07680f30335 0x114475815884c7)) (q (w 0x146c08e811700b6 0x17a41558a4a808b 0x47c09581310bba 0x964063851b04c6) (w 0xa2410f81608557 0x27cc15541618516 0x1612144c263023e 0xa2407680e901be)))) (q (q (q (w 0x3a612c82630256 0x157212cc7d311b1 0x47414b80570ff6 0xa262ac82c484c7) (w 0x2a4126817b04c5 0x111c12c85f504ce 0xa34153828f0552 0x15f400a821f02c2)) (q (w 0x31c28d803301ea 0x3a437e814b0d3a 0x3b4079857c8153 0x1922054c0e90152) (w 0x1a74054811f0532 0x1272054c14b01d2 0x1ec43c740e98c7e 0x179a079c3e107f6))) (q (q (w 0x244c06341618376 0x93607586228377 0x7cc28c80f307ad 0x52c05481e109c2) (w 0x1caa079c0c70066 0x3cc1cc839f0432 0x52c054840d09c2 0x3ce07781ba8153)) (q (w 0x86606e80ad0bb9 0x161212cc0430236 0x4c412c80e101d6 0x784054811f0256) (w 0x2a6052814b0376 0x1c2212cc0b50f31 0x2543a089c30b1a 0x3cc05480c70336))))))) (q (q (q (q (q (q (w 0x85441540a98376 0x3ce4008486818f 0x14544a9419b81de 0x5f20ddc4c1097e) (w 0x2a607980a90336 0x1642079c13513e5 0x6ec51341358e62 0x4cc09885ba82fb)) (q (w 0x98e09585848337 0x138c30281290b8d 0xa36291893284cf 0x246214cc74f04fd) (w 0x1f7a153c1a30fc2 0xaae0c180730922 0x3a184c0c11021 0x21ba007c9ff0ef6))) (q (q (w 0xb5c1c743318996 0x9540568278866b 0x26c0af8163133e 0x10d4254409b82da) (w 0x21341ee416d8866 0x203c19184d88673 0x1b04176434f8766 0xd8e1d983b10e02)) (q (w 0x721bec34d121d 0x49c2dd401d80b2 0xea605e8888873f 0x16f21eac81b1045) (w 0xe4a1ebc123025a 0xe7c2ee40b7816e 0xf760b2846a873f 0xd6a0e1c1c300a9)))) (q (q (q (w 0x2ac4b6416d82da 0x10be076883686b7 0xb021cfc3d7073d 0x150a160c61b0532) (w 0xa540f843d78916 0x17bc09685ce8867 0x83449c419b8336 0x10e6190862e886b)) (q (w 0x17f20f0c1e10d41 0x13bc3374445812e 0x209449c44498e0e 0xb24377444b84e6) (w 0x54613881508593 0x1ec414984e10c31 0x8d611a87048527 0xe4c48480970981))) (q (q (w 0x296052871888a7 0x1642149c27b0525 0x1a5222cc21508b2 0x199a0b0c19b02c2) (w 0x177a231c6eb09de 0xb2437a446b818a 0xdac0a284268593 0x45c177811c88ef)) (q (w 0x11fe0ca834485df 0x27d2262ca171069 0x11443f444c784ca 0x5c42288273113a) (w 0xb6425c427380a2 0x12241ae82f88973 0x8743dd42f98766 0x138e0158a2089b3))))) (q (q (q (q (w 0x13d6308829b0d01 0x1344438823313b9 0x225c03f83c889a3 0x2bc09f87d101aa) (w 0x1c7a03fc2750776 0x105a1e4c3e70f46 0x90c2d144f78eca 0x97c4d0850c89f7)) (q (w 0x14861d9897289fb 0x14a627d86710a6e 0x121a2a7c6250e21 0x157c19945298a52) (w 0x2340f9869e8ab3 0x14a437884fb0ce2 0x77c13483648abf 0x60c4bc82531196))) (q (q (w 0xe21b2c0070182 0x12c0ef80850492 0x97c135820f034e 0x1bfc27d867106ca) (w 0x21606088ae8073 0x8bc11b89b3041d 0x234019825304a2 0x19c413285290de2)) (q (w 0x142c05f836589f6 0x125429b83b708aa 0x13ec338869f04ca 0x94c0bf83648af3) (w 0x14a4378808d0066 0x2fc27d867104ca 0x19c434f8893092a 0x14da1b2c53709f6)))) (q (q (q (w 0xd942bc817f01ca 0x1a7c046803304ca 0x14a437884fb0ce2 0x19c40a5869e81cb) (w 0x396072836589f6 0x83c0d5ca550355 0x15fc1398537037a 0xcc07287170406)) (q (w 0x99429486f1011a 0x13ec338869f06ca 0xa0c0888854892b 0x14b42618893075a) (w 0xd0c20a85890b5e 0x72430b84ad0792 0x78c0d5820f03a6 0xa3c29b811f092a))) (q (q (w 0x9cc2bf82d10e3e 0x80c1b2826500a2 0xcc07287170916 0x1af437f869f011a) (w 0x14a437884fb0ce2 0x2e605c857a81cb 0x19c40d5c0bf0a6d 0x20343cc436589f6)) (q (w 0x242c24885c500ea 0x14dc1b282530306 0x15421e4c4fb0ce2 0x60c0ec853712de) (w 0x6ac27d867104a6 0x6ae1e484fb0ce2 0xe4a05cc0c10171 0x91c35e86ff119a)))))) (q (q (q (q (q (w 0x14dc27d86710356 0xf2402782ee8793 0x91c11380990126 0x83c07282bf0a52) (w 0x6ac135826904be 0x14da027c4fb0ce2 0x13ec33882550172 0x14dc4e187a28127)) (q (w 0x13c04981830492 0x13e27d86710356 0x175a05cc45b058d 0x7a40fb8a1500c2) (w 0xdbc36883490172 0x9143da857b0e2e 0x146c143828b062a 0x1af402781a50552))) (q (q (w 0x9a412f820f04ae 0x6ac13585f70262 0x14a437884fb0ce2 0x1d2c1b8404f81ca) (w 0x77c0e583230492 0x175c02e804b0072 0xd2405c81e903ee 0x4c412b848b0e2e)) (q (w 0x14a4378826b0bee 0x83c02781a701ca 0x19c40d5826904be 0x150c29b86d109f6) (w 0x19c201cc5190f36 0x124429b84fb13ca 0x1401c80690fe6 0x9a412f820f009e)))) (q (q (q (w 0xe627d86710356 0x27407c80d90aa1 0x14bc20a831f089a 0x15cc16d85af0ec6) (w 0xe9c1d287c70ade 0xa7c25283e71092 0x4c427d86710d76 0x12e07285290de2)) (q (w 0xd2c38b849111d9 0x122027c07906a6 0x12c30b804d01ce 0xe438f81a70a6e) (w 0x13cc12b826b0bee 0x6ac134825f041e 0x12603484fb0ce2 0x1b8a025c1f70e2d))) (q (q (w 0x105c1cc89b11122 0x96405a86d10696 0x6ac13585f70262 0x14a437884fb0ce2) (w 0x1d8c2b6858101ca 0x194075857b0ae6 0x136024806f0af6 0x175a02ec21f0509)) (q (w 0x8c03089610096 0xa3c0d2805d0af6 0xb0c0f486170d0e 0x1341638849119e) (w 0x9a412f820f04ae 0x6ac13585f70262 0x14a437884fb0ce2 0x12401c871f01ca))))) (q (q (q (q (w 0x1c5c1a588e28097 0x7a40fe81fb058e 0x6bc50a836f0e22 0x97c1078257034a) (w 0x9ac2fb813104d2 0x39429486f10356 0x60c02580390e3e 0x24a026c4fb0ce2)) (q (w 0x60c0d5825f044e 0x17627d86710af6 0x69402681c103bd 0x83c2bd818300ba) (w 0x19c40d5826904be 0x126025804909f6 0x1fcc24889f10a6d 0x6ac134825f041e))) (q (q (w 0x1c02584fb0ce2 0x27c4338404d8092 0x17629b800709f6 0x175c02788030a9d) (w 0x12440f181e903f6 0x9a412f820f00ba 0x1c7c29486f10356 0x13ec33880490072)) (q (w 0x1262b887c10096 0x1a1a027c48b11d9 0xb1c46781e9142a 0x95c02787170092) (w 0x4c4134825f041e 0x19c40d5826b0bee 0x39429486f109f6 0x13402580390e3e)))) (q (q (q (w 0x3642a885368093 0x233c2b685650502 0x6840d28687052a 0xe438f804b0092) (w 0x9a412f820f04ae 0x6ac13585f70262 0x14a437884fb0ce2 0xbb201cc48701ca)) (q (w 0x11ec10788cd11ae 0x19c435e86ff08fa 0x126228844f09f6 0x12a429f85010725) (w 0x2334288404b8912 0x1bfc025804908f6 0x121c29b83650d7a 0x1c440d183da809b))) (q (q (w 0xe432a8339051a 0x122440f86870856 0x1c0638366809f 0x13c29188c50e22) (w 0x19c440f8687052a 0xe432a80e509f6 0x15941f0848906ca 0x9a423e820e809f)) (q (w 0x19c4026804b04be 0x121c29b836509f6 0x13623e88fc8097 0x12a422885d3041d) (w 0x1341b284fb0ce2 0x14cc481404d8912 0x12c026804908f6 0x14dc243804f0e3e)))))))))) (q (q (q (w 0x1261f086bd0dfe 0x12e1b283930a6d 0x124209404d8732 0x233c2b685730ec6) (w 0xeb435e82830d0e 0x14dc02586ff090e 0x14a4378804d01ca 0x11a4035857a8093)) (q (w 0xe427d86710442 0x142a027c53706ca 0x95c43d89450f06 0x2314024800d0436) (w 0xa0c408882b009e 0xe435e86ff0912 0xeb427d867106ca 0x149c243804b0a6e))) (w 0x126003890a801b 0x3402489311245 0x19c401c83650a6e 0x4f89f6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,138555109679287),(4,1026919682631073927),(6,8929309612993462288416),(7,589328374592813001318297878667),(9,1026919682631073939),(11,657604719695413264),(14,37783101309046414865981457),(22,7121280982050149761170),(23,16040878255),(24,6789163015433541066887),(25,1425454),(26,7822338328240803946633),(28,16241778802),(29,297137347494716228791800496162),(30,20771479611373918284407259527203119136),(31,55497419007051623021921723318199173186),(34,626465366808692820440123621515),(36,118211325640851),(37,16242114674),(38,16241279065),(39,8929309601448590196768),(40,139104932995265),(41,544755278406032920444406988938),(54,8781614063217202520198),(63,75264487676546081145290905),(64,114910240563337),(66,972895730905047175),(67,117660630597718),(70,106115153797167),(71,66498742218954119836795020),(77,74960559017599351705911430),(79,8892357587952331268290),(81,55617118610871343442477204),(82,16644964464),(83,86321931640974),(84,1117024661265236065),(91,14497276051),(97,963870386017198219),(98,10537279627),(102,7932933218243229982855),(107,66801121396443998319747208),(113,7896048723000072126550),(114,16241279040),(116,34155991763778153507848224),(121,100615851294873),(122,1532043),(126,121508115734677),(127,15772426445),(129,4624926718783162843926515575586956),(130,73449401707052269158244490),(131,123708816728209),(132,76471679376098848704438396),(137,968374535937212561),(138,7896075762190894997590),(140,16644833376),(154,1589867979603378208),(164,71032804631085203053936834),(165,16644579511),(167,71939720181063231424790694),(168,869290946692645017),(169,8412728728487013326993),(173,47153494062834282639663137),(174,113810192179339),(175,873790146729820294),(176,1008911879848984609),(177,873796743799586950),(178,124804368777350),(179,8929061902373466005673),(180,14429577351),(181,873793445264703622),(182,41875732783975197918256952181849161922),(185,16107880560),(187,7158106901357872103558),(188,107214464712872),(190,614091710067995925717968109715),(194,95668787273862),(199,833262149740863630),(200,4381495706021814894946548746158214),(201,1094492919300546707),(205,1008889889078911009),(206,623997044361407790160098787528),(207,106115221553297),(212,71937949244090909535092874),(216,123709555220637),(217,9224430507025914871982),(218,1053944579064430763),(219,1053944578930204810),(220,8929151952371149299727),(221,9150679559528766709938),(223,8929093428670369226921),(225,918831641232777354),(227,6973648476066569896075),(231,1059696320886729280101571313679),(233,869295894897729693),(235,264943046905883796468719206417),(240,16644571200),(246,75264524470952838343073969),(247,14362574876),(248,23878683284360327426474001),(260,8892357563211104788625),(264,1085473625686147217),(265,8855504605810728960144),(267,7121262966551994310710),(268,6752206471942394576920),(272,6899906537966760255622),(274,837769598330101906),(275,1089973376486105234),(276,52174511276858908223245567086349860904),(277,1990795),(279,76171514204273408931684519),(282,16644915306),(294,864776349868408896),(302,824245053807550609),(305,47153494035810483368894497),(307,864776900026572833),(313,1121529364297031849),(321,8892357580805304344770),(324,19647258394225192691089440),(329,1116978473857425467),(331,102814606057617),(332,1445688469694595098),(334,11142306355109513519118),(336,76171513983568989845381297),(337,5132066197314019215469570044534936),(339,2170378777931900061016850704842769),(341,70729798237272470224715911),(344,96217536315537),(347,103916131229862),(348,76472970819354333076275345),(352,623968930305139101836910133274),(356,9298240005718076661856),(362,76473745663674070997852354),(371,1085491218744606873),(376,100616052547719),(378,968388282986668167),(379,118211325640847),(380,1121528813467672783),(381,15033172055),(385,14430118089),(387,136903627710648),(388,118211393020039),(389,106115489988753),(390,136903225057464),(395,309519165923789306921090285597),(396,8892357580805304238225),(397,1621361843598065703),(404,15034138720),(407,932345738918305937),(408,616567590663125065427240788168),(410,14497276099),(411,1008923977228673071),(418,9335174031211018780849),(419,123708548259985),(421,8929151952371149709393),(423,42041906568330773486056716407083245762),(424,87971467567251),(426,68917073730263064254103705),(428,8412728724089973891266),(429,123705326944391),(433,8302012232500166361208),(434,16241582194),(435,11585037196439035723823),(436,9187491965288492302489),(438,76473745650139080577949864),(443,113809789468811),(444,1008923428546789520),(445,72543814259588907627249807),(446,309519165923708233881460408337),(447,75264635291046463315312792),(451,927840490828922958),(461,12987070831177098764368),(463,702645114417717281),(465,16376553698),(468,118208238592135),(471,118211795427478),(479,72846193360509894789431449),(480,9187505488733100589209),(482,8412728726838417309849),(485,1080969473349263407),(487,118207634554904),(488,1080977169931051089),(489,819754099772031030),(490,1094500068877729986),(491,16779190447),(494,75566645434545984024690822),(497,1139544311555612853),(498,14362787926),(506,1026942224498704541),(510,9335079445721964413122),(512,9335178522163108225184),(513,75264044999732556069077149),(515,12214526006),(519,100615448510488),(524,13087727702),(528,1085491220020134095),(532,10067493003),(533,1982691),(534,76171514204269011489185972),(535,123707608670347),(537,309508888504624925452580159505),(538,1121528811319795872),(540,1085498366912733360),(543,1753270),(544,111527207249060129654824974),(546,102266997989527),(547,1026919682631098536),(548,16107618416),(549,1121515067424448672),(553,75566829861466423732682934),(554,131957033337000),(555,123709554950301),(556,1589869078779486234),(558,76171514204247570341306537),(559,111225344855148633803726895),(561,15033876576),(562,118208238690451),(565,5792962266562240233496),(568,1058463574136578253),(570,702645114417979425),(571,123709555286161),(572,7600923328665922953231),(575,9335174031211018723497),(576,1080994218401956012),(577,1135037413930401964),(578,1121523862846480534),(579,2031858),(587,96218006110353),(589,279807093454708262015361998880),(591,6491118844266153468700924303376398),(592,1058463574068936843),(594,4612122915974116999197),(597,98967590600806),(603,1013428676367556761),(604,137455330025667),(610,76473745663674068514472104),(611,1121520015226888368),(615,68917073689727917956006041),(616,5050919227133181985891273334440104),(617,869295344739156113),(620,73449032767664997121982584),(621,76171514204273408931692711),(622,1135043461982617780),(625,109413756493959),(626,2031798),(634,837755300987322429),(635,1445708812606111776),(636,1013428677307007121),(637,1982519),(638,1121515066753458342),(639,68917073725751215135105169),(641,1139516820879220896),(649,1121520015226888345),(656,136904298913975),(658,6973698022811108753576),(660,16242188402),(666,68009678281171655074119814),(667,1982678),(668,707149264204210315),(670,16779018379),(674,97318457368710),(675,9187568552321285021865),(676,3023169),(677,3547451),(678,68917073721255315042222240),(680,118209782169742),(681,80273610948675),(682,96218006110347),(683,80273610948709),(684,1364634672860545038),(686,19647258394225192422604814),(687,1089933789570146351),(688,3547439),(689,1126033512673779925),(690,3383611),(691,1076478522334298255),(692,1121529913448792245),(693,1418702609883955260),(698,3547457),(699,80273610948710),(701,1089951383434608754),(702,1080944184179867760),(703,1121502422705299632),(704,3383631),(705,309517654212968340240143351840),(706,702641815480746012),(710,16980533486),(711,16309379279),(713,12987016787981637378080),(714,1026919682966642856),(715,1925295),(716,1491059),(720,1139536064882999490),(723,118761685704851),(725,1053922586415644778),(727,3416445),(728,1917155),(732,1116994424628682904),(735,1925340),(736,1126036812349587669),(738,932346290217803914),(746,129206509420686),(748,139103322112160),(751,684627416971264024),(754,1058463574069207179),(767,113809990828177),(777,16779141295),(781,1134992872366907451),(782,16779190479),(783,819735405792378934),(784,837749804301860922),(785,864771402066083904),(786,1925327),(787,1026919683100868776),(788,9298285049412207788244),(789,1139516820744831129),(790,1008886590141939808),(793,828762948696940718),(794,34156139261156903793066016),(795,16309297357),(797,42041906585665561145588307915515166914),(798,990879889489035403),(800,16309379247),(801,118761685917897),(802,15704416362),(803,7379494858986439647366),(805,8744783628215627874498),(807,8412683683694915371161),(808,100616052621459),(812,76473745596118426715701408),(818,1121529912375124149),(821,12215058456),(829,16309149871),(855,139101174341777),(856,1126025265732526274),(869,76472970819351583693226144),(871,7895891089862395871265),(879,15705227370),(882,1121502421430018193),(883,16913186940),(897,123709622239385),(900,1982585),(913,8264925050529462878257),(914,864786795631353905),(915,1026942225639678146),(916,130855776886926),(919,1085473625350676640),(921,75264044999737504878420162),(922,3383599),(923,1080943082252017745),(924,11806425149669892284448),(925,113810192146567),(926,14497276057),(928,2031830),(929,16644751542),(931,123706803404945),(934,133603012305043),(937,1126033512673501331),(938,684603224963620951),(939,37782916796570231252451357),(940,118208238657678),(941,118208238665881),(942,1139547611030290645),(943,720660613042978870),(944,963850593868234838),(945,3514721),(946,2892097),(947,8412728729038313152706),(948,8929075414271926919334),(949,616566985757479877998930313376),(950,3416379),(951,1134987379708313724),(953,76169447916704787734986908),(954,13893132463),(955,76473745663678469782438082),(956,1013416031312617608),(958,1139516820342284448),(959,139103523373250),(961,9187564044322335940742),(962,1071970522580246698),(963,123709823844545),(964,102815075868819),(965,1139547611231617208),(966,869295343665315976),(967,29319845722916825407553568),(968,12550586510),(969,864771402401169472),(971,14430003350),(972,113811198787734),(973,16778911919),(974,1085473625686343855),(976,1139547611231699122),(978,14429716627),(979,76171551088753261007356125),(980,1139547611231748312),(981,117661167575174),(982,1139543209829310624),(983,13960339631),(984,837755299443515453),(985,8929061886975671803965),(988,1130538209128112274),(989,6789212565475876470904),(990,16711983288),(992,3481969),(993,11806208971939372072977),(994,86321998798998),(996,1071974922706862215),(997,2048147),(999,34156139337730741036646417),(1005,12953297038),(1006,123155705282656),(1007,71939720181062681064751242),(1011,76171218835662161023672476),(1013,113810192121991),(1016,9150688575523980214422),(1017,1071960626908471438),(1018,70427825131357038657519750),(1020,1080959577744744497),(1021,1080943079768596527),(1023,14429773959),(1024,1990810),(1025,13577366650333239574576),(1026,84122774093878),(1027,7084252354570109820987),(1028,1026942225505419414),(1029,114363102191751),(1031,8412728726839155589314),(1033,9187505493132019597506),(1034,1116998273120706712),(1035,7195099482442733838508),(1036,75264524628598618993475744),(1037,1026944424931295426),(1038,14430052502),(1040,118761685901513),(1041,1990876),(1045,824256600021844102),(1046,824254400059039878),(1047,106115020226720),(1048,123709823721632),(1049,64683435014631663279849558),(1051,123705394077835),(1052,12987016787981636993041),(1053,123707608735891),(1054,137454054252698),(1055,8154384215269987958920),(1057,101167352160403),(1058,1013430876196315281),(1059,136904298913942),(1061,1139547611231781084),(1062,1071971074416271499),(1064,9335174031210079281335),(1065,1076488418610503848),(1066,968387181931847830),(1068,123709823844505),(1069,2072733),(1071,14497276039),(1072,130855844044935),(1073,131957033336999),(1074,1071971074416402571),(1076,1013416031648391321),(1077,972895730838077634),(1079,75264635363107906382389448),(1080,828762948696916136),(1081,10738606219),(1083,9224493566767821938869),(1084,16644522042),(1086,1121502422705299616),(1087,1121530463741477031),(1088,123709555318977),(1089,16309403883),(1090,16309428459),(1094,16778928333),(1097,1121530462130938039),(1098,113811735707783),(1099,72542670448848202592682128),(1101,1445724207648178236),(1103,869298094457725081),(1104,29319845722916825407553565),(1105,8929061902373466046630),(1106,1085498367919333552),(1108,100616052613262),(1109,139101174431901),(1110,113810192122001),(1112,37783211944482009621430304),(1114,16308740235),(1116,1135043461982617789),(1117,101167351988371),(1118,101167351947411),(1120,1990894),(1122,4908932446414184493383467316461714),(1124,1139547611231748280),(1125,8929061901822569136274),(1126,9187505488733838868674),(1128,11806479192865622065184),(1129,1139547610493149365),(1133,2048139),(1134,819740354131574838),(1135,819741454247182390),(1138,73146875099735434166681735),(1139,8412728729037172129949),(1140,106114684625049),(1143,1085496716772638891),(1144,16980467887),(1145,123705595478158),(1148,106115221594269),(1149,7121294492848293650486),(1151,869296444452053046),(1152,16309305522),(1154,19647258443765338347929626),(1155,873796744135131270),(1156,9224466535821524517010),(1157,118211325640838),(1158,187),(1159,309519165923712737481087778833),(1160,8597124086889448800398),(1162,71938244391981243870298246),(1163,1094497868645744736),(1166,16711868569),(1167,1094498966748709010),(1169,73146875099734884410867846),(1170,15369437304),(1171,16107069552),(1172,16980467919),(1174,16175194339),(1175,16779190499),(1176,73147945024406906249298055),(1181,73146875099734884410867855),(1182,96718677547955175890878481),(1183,139104933011682),(1184,100615448510550),(1185,1925274),(1186,873799495061913738),(1188,37783211921949165929889821),(1189,119311374540934),(1190,9187564047075276095689),(1191,13577312602188029493265),(1192,12987070831177165439005),(1194,8412584591307564245127),(1195,579413066993516285054074077322),(1196,96218006102151),(1197,10738671763),(1198,71939498793112749145948328),(1199,864787345521631296),(1204,10268844167),(1206,123705327009934),(1207,118209782177926),(1208,16242032718),(1209,14497276087),(1210,75567051298961999470731414),(1211,968374534997622918),(1212,968374537145409671),(1213,968374534997680271),(1216,1139547611231781052),(1217,13319008618069786681350),(1218,8412728724089973784721),(1219,1071953480082710663),(1220,76171514199768713148104873),(1221,12987016787981905813536),(1225,1139516821147680944),(1226,1026919682631073959),(1227,9335174031211018780839),(1229,1121523865061171383),(1230,12282232979),(1231,7158165463545855164550),(1234,869295345141883040),(1235,1080981022584717456),(1238,15101173914),(1239,1049457474863218882),(1241,1139516820946280621),(1242,279805884750195533073965260814),(1245,132505111486606),(1246,623997044361407767068206882996),(1247,1121522216330772632),(1250,10738679943),(1251,80273610948663),(1253,1139516820879220912),(1257,616567892451844588970341572791),(1258,100616052646035),(1259,133605830877331),(1260,109413085282471),(1261,74055635513298410416554126),(1262,73146875104243433854058664),(1263,132507124932784),(1265,101167351849095),(1266,118211325911174),(1269,9187577558970179969174),(1270,7084252339176946802713),(1271,87971467477131),(1272,968387181864444038),(1273,100616052621465),(1275,7158165463547801387146),(1276,71938244428025984411877514),(1277,1121523863249158325),(1279,71939498851661743459262606),(1288,11806425149670160719904),(1293,869297544769167533),(1294,130855844044995),(1306,1121502422369714342),(1308,16711983320),(1311,8302030247994227081244),(1314,129206576603278),(1315,123708011397262),(1318,58639654556873845323743370),(1320,8781474434586323828871),(1321,1414263877684125746),(1322,1085473625216540847),(1323,1139547611231649980),(1324,9335016377732847435862),(1325,75264044999732556740444320),(1328,139104933011634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404526,get4 s2404526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c12b84f70f85 0x1bc44bd89e30bae 0xe432a80e50a52 0x1e4402684fb0ce2) (w 0x13c485836500bb 0x14dc1b2800d0092 0x15ec0768044801b 0x39415f85291246)) (q (w 0x13ec33883650072 0x150c244805c808b 0x1c7c02283650a36 0x12c24383bb001a) (w 0xd9402289310a6e 0x121c1dd84fb0ce2 0x3438f85370096 0x114428389dc808b))) (q (q (w 0x1224141821b0952 0x1c11080491056 0x3438f847b008a 0x14dc24383ad119a) (w 0xd9401c86bd0dfe 0x3602584fb0ce2 0x11606f8137022d 0x25ba01dc18b0075)) (q (w 0x20e41a185d705ea 0x1bc427d8671082e 0x14dc00687170a52 0x1214113404f809a) (w 0x94445e886301e2 0x15d4163825704a6 0x15c2a8804f0b22 0xd9407284fb0ce2)))) (q (q (q (w 0x195400687170abe 0x14dc02583b70072 0x158424f405d890e 0x13c2a840618aea) (w 0x20e42eb853700ce 0x157c02e80610b22 0x39401c865506ca 0x1c5c02684fb0ce2)) (q (w 0x13629486f1001a 0x1eca027c3bb0725 0x154408d813701e2 0x18416280570372) (w 0xe6420b85910aea 0x13436883490096 0x3438b855f0a6e 0x14a437884fb0ce2))) (q (q (w 0xd9401c865501ca 0x36c4b4857a801b 0x185c2eb853901e6 0x4c409581330bee) (w 0x1bc40728365001a 0x3627d86710a52 0x34201cc99b0295 0xa025c42301fa)) (q (w 0x4fc08b40038a26 0x17616a878a809b 0x6d40db800500d9 0x19624685b080c3) (w 0x1a60a289850849 0x1b6202814d0845 0x1e60a284770d95 0x24e0088015002d))))) (q (q (q (q (w 0x232a04ec48910c1 0x206a05cc0070176 0xa5c3b040c786d6 0x1d82072c969018a) (w 0x1b5c41d8969085e 0x4c407285ec81cf 0x21cc3b040e58dae 0x52c17882651176)) (q (w 0x17b2076c11f07ca 0x21c091812b01ce 0x1d0a073c0ed0d26 0x41c27f89411026) (w 0x1b6c3548837008a 0x18340768087023e 0x3b404380df01ce 0x183407280e70c1a))) (q (q (w 0x3b4043869301ce 0x47c0538832808b 0x1b3c2e681290c1a 0xf92053c0450dae) (w 0x29c3b0804301e6 0x1734094860d06a2 0x47c02286d70d9e 0x1e3407d889e814f)) (q (w 0x13408d801b07ca 0x1a4c30680a70156 0x1b5c09981290d9e 0x29e02285cd023e) (w 0x21c072c77907c9 0x46c08b801b01be 0x37e053811f0156 0x2ac08d801b01c9)))) (q (q (q (w 0x37c30681270d26 0x29c02285cd023e 0x39643e814a81bf 0x47c096869307ca) (w 0x1142e680df0bda 0x45413089e281cf 0xf944a0811b01ce 0x4b409086930c1a)) (q (w 0x47c00280df0bda 0x23a06fc0450b9a 0x100c288841b134e 0x10c020806b0296) (w 0x18344ea876113de 0x1aa43bc85ed0242 0x29c02285cd0db6 0x6640cb872f01be))) (q (q (w 0x39e08f826105a2 0x183409080030bd9 0x1734073811514b2 0x47c07280a7008a) (w 0x32431e400387ca 0x45c3b08457147e 0x17b430680e30f12 0x21c349812d024e)) (q (w 0x173405380df0006 0x40a001c11f008a 0x8e44fd404580fa 0x29e137856880fb) (w 0xff2064c3c10f15 0x45a06fc153068e 0xa8416840e391be 0x2442072c26510fa)))))) (q (q (q (q (q (w 0x39e03a884d008e 0x17943fa81ad00c1 0x171400280e70aa2 0x5d40b8807504be) (w 0x39e273800c80c3 0x5c4076c31108a9 0x117a07cc9bd0a16 0x10402a40fb8a92)) (q (w 0x2842020c0890116 0x4ec418405581f6 0x22e274800c8113 0x26fa07dc38d0f55) (w 0x228a07ec7bd04d6 0x1bb2081c18d08fe 0x41e33f85cf03ae 0x39208ac34d0665))) (q (q (w 0xd02072c87d054a 0x1d403080391296 0x9942e280050922 0xe344a540398296) (w 0x242c27686c6829b 0x8bc25a879b0d9a 0x60c11b87bb1366 0x94c12889eb02fe)) (q (w 0x62e0a5826509e6 0x1b3427680bf0d8d 0x3b428541978316 0x53a0d0c4fd046e) (w 0x26f20a7c95d02fe 0x1da443f85310482 0x52c13282cb0cf6 0x2fc01c41a58f36)))) (q (q (q (w 0xe60a58265137a 0x228c27e80ed11a5 0x27fa076c14b04ca 0x3b443f81d909aa) (w 0x52c13287bd0072 0x27fa01cc1ff0922 0x28d443f81d9099a 0x7fc0fc803909b2)) (q (w 0x62c0cb8491034a 0x52c13287bd09e6 0x3b616b83408073 0x62e0a582650c65) (w 0x2fc0cbc4ed0dad 0xb440d2c1470dd6 0x2340a582650a8a 0x1da20d3c0270066))) (q (q (w 0x82c102887d09b2 0x994279819f0286 0xd9c48b41ab946a 0x6b633f828f0ed2) (w 0x6920d5c1ab0295 0x15aa0d2c033011a 0x2340d686f50592 0x163c1478a35042a)) (q (w 0x6b60a582650ed2 0x14ac0b9846f0dbd 0x1ada0d7c5650b5a 0x109439986b908de) (w 0x6d6296852b07c2 0x200c33c83430805 0x1f040b986df06ce 0xecc0d781b50b66))))) (q (q (q (q (w 0xaf40d683b30dce 0x163c28588c90986 0xadc0e081e90332 0x225c225828f0ed2) (w 0x6ac0d2887d05a2 0x1ef40d38a35042a 0x666019814b04ca 0xb440c681c10f75)) (q (w 0x21f20d2c4f3028e 0x8cc0d241a7828e 0x9941288253034e 0x225a0d2c1990296) (w 0x1bd20d3c2d1031a 0x1db44cb827d0536 0x68c0e8855b01ce 0x26f20d6c6eb02f6))) (q (q (w 0x6b437689290b1e 0x4e4307887f046e 0x85412981a70e46 0x52c132819904a2) (w 0x2340d286ef0cfe 0x50c45641a58066 0x1b220ccc199034a 0xcc0cc808d028e)) (q (w 0x13b436641a58072 0x112c1d986c7034f 0x1b2413281a5112e 0xe4019808d0332) (w 0xfb442241a58296 0x7041c3824113a6 0x55c43e82d109a6 0x66435286c9034a)))) (q (q (q (w 0x1ef401c8033011a 0x15fa01cc14b04ca 0x1e2a0ccc2b3040a 0x6964ee88c910a6) (w 0x29c51a831110c5 0xcfa053c21d0cca 0x129c05c811101f6 0x96c15b82cc8173)) (q (w 0xb4410387ba81f7 0x147c11341ad81f6 0x15fa0d7c61d012e 0x6bc15b821d0172) (w 0x224c285844f035a 0x28d412980970f72 0x12240a584f304ca 0x231205cc0390c3a))) (q (q (w 0x86c10e8485094e 0x99431984890496 0x6b4292857e835b 0x147c26841ad84ca) (w 0x6be132861d0afe 0x1ef40d782071329 0x2e40a581ad04ca 0xd744dd40b98072)) (q (w 0x9cc2c78988835b 0x122405c820d0296 0x1440a540b98072 0xe1a05cc0390172) (w 0x21f416881ed040e 0x52c0a382650e5e 0x1b220d7c0b90072 0xcc05c81af011a))))))) (q (q (q (q (q (q (w 0xf5c28f89708173 0x52a0d7c0390172 0x18403e41b584ca 0x52c0da879d0916) (w 0x25740de878480c3 0x1e7424589df00c2 0x52a030c203036a 0x5bc0a786410a8e)) (q (w 0x122c4ef806102e2 0xe405c81af0406 0x103c3f54039921a 0x47c00285c7025e) (w 0x8e011834080c3 0xd8a05cc0710239 0xfb429e411d8756 0x6be06d825c829f))) (q (q (w 0x27c20dac219081d 0xcd443541b9800e 0x74619a89ae8397 0x20b20ebc2e50661) (w 0x28e40ce41df800e 0x7de1a689b4833b 0x13420b6c48902d9 0x53427c41fb8a8e)) (q (w 0xcec0a2811b0052 0x75a0a6c35f00ce 0x97c1b641d785d6 0x7de02c81f683fb) (w 0x13a0ffc41b069d 0x9940fd404f8166 0x9c413680088167 0x81607087c483f7)))) (q (q (q (w 0x83e394864b0679 0x5c40a582650205 0x1eec4ca824e8207 0x52c13284f3124a) (w 0xb4428181030433 0xf3210dc14b04ca 0x94c065831100ba 0x14543c588c90ac6)) (q (w 0x8640df817f0b62 0x13cc49289b311e2 0xa8a10fc14b04ca 0x11843bb405d80ba) (w 0x1634188849300ba 0xcb4451878b1192 0x99427989250072 0x84c4c0405d8296))) (q (q (w 0x26cc0cc88a30596 0x9940ba816f0566 0x1720bac14b121a 0x13243c584b90196) (w 0x94c45182190a2a 0x24340ba821b04ca 0x132425c405d8296 0x21fa065c21f0a2a)) (q (w 0x70410c80fb0482 0x52c43e826505a2 0x99431e810482eb 0x3fc38241998296) (w 0x174435a801d1026 0x13cc49284ed0e1a 0x7601c814b04ca 0x7435488e70331))))) (q (q (q (q (w 0x1dcc26984f3124a 0x2841e189a50066 0x144c1de8171012e 0x94c22e8a3502e6) (w 0xecc13282d1031a 0x52c07281750896 0x1a04276867c803b 0x112c1d9801d0143)) (q (w 0x760a580e502ea 0x7207fc2bd0afd 0x131c0a5401d828e 0x8644d989dc82eb) (w 0x9941a2810303fa 0x5d448681038296 0x39c375401d803a 0x174046899701cf))) (q (q (w 0x9944e5801d0066 0x32c0b3405d8296 0x264c159821900ba 0x9942bf82d11396) (w 0x2434081801d0296 0x136c3a6862c80bb 0x99402e81710302 0x65a065c01d0296)) (q (w 0x21c44ec824b072e 0x1bac0a582650196 0x251400e8033011a 0x234356814b04ca) (w 0x13f2065c01d0066 0x261c4ff87b901f2 0x249424788830c26 0x2434065805d09e6)))) (q (q (q (w 0x278c51a8253012e 0x68207cc14b04ca 0x17413289bd037e 0x52c4868a350196) (w 0x59e4ab857e8207 0x24944f180f912aa 0x29c486826509e6 0x3e60a580cb0206)) (q (w 0x59e0a5890d02cd 0x59a0bac1f9102d 0x267c0ba82d10222 0x40c05380f90c82) (w 0x99451a8253012e 0x136a04bc0cb0296 0x150c2bf82410a3e 0x21fc02e81dd03b2))) (q (q (w 0x52c0658265012e 0x16141a4831681f3 0x1dbc2be85ab0c42 0x1fcc2a087530c5a) (w 0x286c3b9857f023e 0x29c10c81d303f2 0x1740a582650072 0x16c404b818302fe)) (q (w 0x29e07c80cb003a 0x11bc3e783990339 0x15f42d5801705ba 0x210c0af862d0ede) (w 0xb2c08f81e90402 0x136c12084d710fa 0x99443f805d014e 0x25c0c1814b003a)))))) (q (q (q (q (q (w 0x25e06585970196 0x1401c832d13c9 0xcdc01940a7812e 0x7409c80dd0aaa) (w 0x1b9a065c0a7012e 0x7bc32086df062e 0xcc050853702e6 0xcb402e808d07a2)) (q (w 0x7419480a70072 0x7648680cb014e 0x52c1328201033d 0x1b9407f40a1803a) (w 0x6142a2817102de 0x7448680a10356 0x25c002805d0296 0x634120800e803b))) (q (q (w 0x21fc2a281db03b2 0x3e00284f3124a 0x3c07d80cb0579 0x39443e82d10382) (w 0x52c132801d023e 0x2ca007c09700ba 0x52c2bf800f110a 0x16c42a084c0803b)) (q (w 0x1f4438842d1312 0x14412880270f06 0x52c132857f001e 0x8540a18106804f) (w 0xb440e68039004e 0x52c2bf828f04ca 0x74486817b011a 0x1364073401d839a)))) (q (q (q (w 0x73413284f30316 0x740078207041a 0x136200ec08d0296 0x9942798207041a) (w 0x71a013c00f0296 0x43408882bd037a 0x15fc16889450272 0x94c51a821d004e)) (q (w 0x14448686ad04ca 0x23400e814b001e 0x12b200ec08d01ce 0xba41bc88ef0906) (w 0x113c44980bf079a 0x295403e824104a2 0xcb40f187f3088e 0x122c27989250072))) (q (q (w 0x1f9c09f81430f3a 0xcc10182d10272 0x994028890d003a 0xf62013c00f0296) (w 0x12b445283730872 0x94452a82190392 0x1f9c0138111021e 0x1e7416881430272)) (q (w 0x74019848b0406 0x99401c832d121a 0x760a5800f00a2 0xb440e081ed0431) (w 0x52c132887d086a 0x3e00e8147001e 0x12f200ec4ed0d01 0x7243134027888a))))) (q (q (q (q (w 0xe63d08a571096 0x1a02028c38109b9 0x212a02ec65b09de 0x1b4a03eca570392) (w 0x1a2a046c6cd09c2 0x25e30d8603053e 0x160a050c13705e1 0x27bc31140a7852a)) (q (w 0x2ce19689d50f26 0x932065c0eb02c9 0x18405940e581de 0x171c0948605023e) (w 0x3c1f240618d2a 0x49c2e74087810e 0x2ce133860f0d2a 0x1a4207cc8db1289))) (q (q (w 0x144207dc69d0692 0x3e411240ff9026 0x1154431809902e2 0xf7c1c2850f097a) (w 0x1e9c16c843105da 0x5dc1c940f9891a 0x119c43088651002 0x3e4193832108e2)) (q (w 0x3e624687a705b2 0x47c055801b0235 0x12f410a8a528157 0x208c1f0852d0986) (w 0x40e2d7876d0a3e 0x88c0c98505097d 0x88c2d8817d0b4e 0xabc43441078b4e)))) (q (q (q (w 0x35411d80d0821b 0x3560ca801281a3 0xd610580350081 0x17742f7812b0bcd) (w 0x43e091860e8083 0x1f452b88510575 0x21341bb411187c6 0x50e1a3881a827f)) (q (w 0x3243c5881306fd 0x18940b640c98992 0xfb41f5835907de 0x59e07089c48297) (w 0x1a4c0b6c4ed0d31 0x47c44a4175801e 0x2e605d80b882ef 0x202c129417d81e2))) (q (q (w 0xa619d802902ff 0x5fa0c2c49114a1 0x2252010c0290042 0x3f40044029828a) (w 0x60c002817d0352 0x2c526849100e6 0x60c0f28005000e 0x175207ec49100e6)) (q (w 0x3f412f818b89c6 0x60c248817d0fbe 0x251207ec073000a 0x636135800b000a) (w 0x8e0c6802b0045 0x2c186888d05d9 0x132c01087bd0a82 0x21fc11b81a509b6)))))))) (q (q (q (q (q (q (q (w 0x604011848904a2 0x5f4058826b031a 0xf4386402181fa 0x1acc37b86eb0d02) (w 0x5cc36f84ed0047 0x1c47240b1810e 0x6361d980848303 0x85427682c10d01)) (q (w 0x9a446582550072 0x202c3fc825704be 0x1c0ba87af02fe 0x4ec01480bb010e) (w 0x18942d880b901b2 0xbe444a841d083e 0x1be2003c18d02fa 0x5f4043800709da))) (q (q (w 0x6143fc4007831a 0x52c210417f83d2 0xcc15386808297 0x147c2e887b10f36) (w 0x22c27681ef0dbe 0x1c51c814b02fe 0xa409d862501b2 0x2c03888950172)) (q (w 0x6340be808702ea 0x105c12b8134800f 0x1ba43de89df02ee 0x2141cc88cd0d2e) (w 0x1224003800f0016 0xa604e83570686 0x15d43e184ed0ba1 0x5d404e83610b22)))) (q (q (q (w 0x3f4019817d010e 0x2e6003802902ee 0x105c1d084ed0be5 0x2741a182fb0172) (w 0x840bb817d010e 0x14da05cc0070052 0x4d61cc850d0996 0x24f4251884b0e19)) (q (w 0x132c2e8837f0a16 0x15d400e808b09da 0x4d417d84170b22 0x5dc14180b904ae) (w 0x3f401089bf0066 0xa40be8175010e 0x2c04e834306c2 0x276c285401d800e))) (q (q (w 0x1c405d8945132e 0x16442ba82c704ae 0x1407484170886 0x1c1c0e687f90016) (w 0x1d52014c01d0e6e 0xe6404280870042 0x15d449e4071800e 0x105c01485910e1a)) (q (w 0x1cdc2e8868100e2 0x21a014c17d003a 0xa4276817d0612 0x21618485368053) (w 0xf8403e8a450161 0x1d8c20b84130686 0x13b42b984ab00e2 0x5f40b980870e72))))) (q (q (q (q (w 0xa4031801d000e 0x95c042826904be 0x18c0c540718612 0x1f603887bc80c7) (w 0xa8c1f1837f0071 0x8429b80b10992 0x16c403e817d0612 0x1c014807100c6)) (q (w 0x1f2407e401d803a 0x86003849100e6 0x743758309032d 0x1e0108033000e) (w 0x5dc003830902e9 0x7600282aa800f 0x1282010c0951285 0x4c40da402980d6))) (q (q (w 0x1c6439858480c7 0x1ce39c87650b25 0x1f621283550845 0x132042c24309c9) (w 0x2474335404d815e 0x139427883e5024a 0x71406a408b8486 0x22d44a684af0aee)) (q (w 0x8f442f8453125a 0x113c18383b70a12 0x147c35a86f907ea 0x1bac1d98426813b) (w 0xf94277811f0116 0x2c612184e509e2 0x147c05cc92f08a5 0x3a6081858881ab)))) (q (q (q (w 0x1c3420980fd89ea 0xe641d982d50dd6 0x27430880b101aa 0x13bc35a86f904f6) (w 0x13c41f283e109ca 0x276275800d0486 0x147c04e87270171 0x13ac00684f107ca)) (q (w 0x13bc35a86f904f6 0x9c286409d8486 0x2c6411800c804f 0x3204ec09d09d6) (w 0xeb40e540b98a3e 0x190c0e540d585ca 0x3f420841038d62 0x1c3441183e107f2))) (q (q (w 0x1be41cc88cd05aa 0x13bc36683490d6a 0x9ec272809d0892 0x13c41f284eb001a) (w 0x2dc2bb40fd8486 0xb8c3d4840b116a 0x217c41181cb03a2 0x13c41f284e501fa)) (q (w 0x1bac275800d0486 0x21342bb40fd89de 0x16fc4a180210642 0x20842d882ed091a) (w 0x1be41c9885f08a6 0x2542010c51f0d6a 0x184427a808b01d2 0xb54386882307ea)))))) (q (q (q (q (q (w 0x3f40108399076e 0x1ad437c84e504f6 0x3412184f107ca 0x22e27786eb09d6) (w 0x16c422280f90b7d 0x3542e08393097a 0xb941d684cb0eba 0x139404e827b0116)) (q (w 0x90c27883e50a3e 0x1a62045c4eb001a 0x47c3088949028e 0x109c12b83e107e2) (w 0x40c183870d1046 0x8417684c30992 0x18dc0eb8847004e 0xf9428f808b0766))) (q (q (w 0x9ec275800d09e2 0x1be412184e5013a 0x188a010c4ef0d6a 0x155c2a985ab007a) (w 0x247a013c76f0afa 0x22e006851f0f96 0x1d54375409d89d6 0x3e60a2849681d3)) (q (w 0x119207ec14113e5 0x211440941038272 0xf1c25b41358846 0xb9c40d83be8297) (w 0xfb43b5881a82eb 0x148c0d941779032 0x1f60aa807c82fb 0x133a09cc139105d)))) (q (q (q (w 0x17a41ea415582aa 0x17e438483b10be2 0xe8c006417f8766 0x62e0bf8392830b) (w 0x13ac0c6c8010019 0x206a0cbc5e30327 0x3bc0cb41998606 0x62a0bfc17f12e6)) (q (w 0x177a0bfc17f079e 0x62e06283a908ca 0x65e17889d508d5 0x17b20cec93f0019) (w 0x66c0cb85e309e2 0x62c15f8041023e 0x47c15f819b0082 0x62e480800c8083))) (q (q (w 0x178c0c9c0e10325 0x65e02085e7001e 0x21cc1d487a50bbd 0x17bc08f819708ea) (w 0xffc04f8402832f 0x66e260800c813f 0x320d0c58d0019 0xae409a41a594c2)) (q (w 0x72a0abc1570cb2 0x221400641a98766 0x6ce460800c8357 0xb32020c0410bcd) (w 0x21cc30f41b59172 0x6fe10e800c837b 0x320e0c4bb0019 0x12fc00641c5897a))))) (q (q (q (q (w 0x72628e800c838f 0x320e5c5150019 0x88c00641d38992 0x766259842a83af) (w 0x320edc6290019 0x18dc00641dd9096 0x7b62e0800c83c7 0x320fcc2d50019)) (q (w 0x12cc49141fd8b1e 0x80e25988ca8403 0x32103c4b31275 0x1e84006420b92ea) (w 0x8664c0800c841b 0x3210dc9090019 0x21dc006421d94ae 0x8862598536843f))) (q (q (w 0x1fc2111c4b3090d 0x12cc4b842278966 0x8ce320800c845f 0x32082c1050019) (w 0x8ac00642378546 0x8e64eb800c8457 0x7fa0ddc1bb0019 0x12e400641ff8966)) (q (w 0x39e25980e68483 0x32122c4c50019 0x41c00640398072 0x326064800c820f) (w 0x320c0c4b30301 0x50c0a9400d8222 0x19c06d80b28223 0x36e08f811b022e)))) (q (q (q (w 0x86a0a1c9770c3d 0x201407141538396 0x199a071c0c512d2 0x211432e421b87de) (w 0x92609081230b86 0x6f64b4895b0379 0x49409485e30b86 0x37e06f85c28497)) (q (w 0x23e1768325011d 0xe0c061804500a5 0x45c04782e90756 0xfc4044842511e6) (w 0xc2a022c13b01c2 0x4c432e86e511f6 0x40c062861e80a7 0xfec30040c38752))) (q (q (w 0x178c10d81250207 0xb341578216849b 0x67e35788ff033e 0x67c2e181290435) (w 0x199a10dc24d023e 0x19a4095812701be 0x86c32e40df8cc2 0x40e081824d01be)) (q (w 0x1972071c11f01c5 0x38c30080df033e 0x203c3a140df823e 0x199c0ab8079108a) (w 0x180409181250cba 0x178c08186610cd2 0xcac240407981be 0x14ec29f810b0a2e))))))) (q (q (q (q (q (q (w 0x84410b823d0476 0xad435788ab0616 0x199c022806c81c7 0x19a4071865d0262) (w 0x178c081811f0cc2 0x2012036c07901be 0x5440188535029e 0x72c20088ff07a6)) (q (w 0x21642cc83c5021a 0x178c333865d00fa 0x18040908129024e 0x40c03685c310b6) (w 0x1b608f86610cd2 0x220412487030bc5 0x92c33340798c02 0x180408f807900fb))) (q (q (w 0x37e08f81bc80f3 0x108c09a83ab0e85 0x178c092866700d2 0x47c330866901be) (w 0xf1442c40df8c02 0x48409485e30cce 0x198433480df0b86 0x1f203cc0790c02)) (q (w 0x44203ec601023e 0x37e03e86610cd2 0x38e03e83ed00f1 0x19a4063c0c714b5) (w 0x38c03e80790cc2 0xdac01a4103823e 0x16e413b881b07d6 0x19a4168882f0206)))) (q (q (q (w 0x1f403c811f0cc2 0x1f2a01ac0e301be 0x187c33984df0172 0x70c189808300be) (w 0x206c439847706d6 0x1e408f86610cd2 0x31c01a80e300fa 0x47c330866901c6)) (q (w 0xd6a01ac07d00f2 0x35c18780370102 0x52c1e38275084e 0x291c0778804806f) (w 0x170c09085e312da 0x20e300807d006a 0x198433483ed02a9 0xd42e181210bc6))) (q (q (w 0x31e300807900fa 0x47c03e80370e85 0x170c09085e300f2 0x1d7a01bc601006a) (w 0xdc1c480af0096 0x12dc04080d704da 0x178c04180c70e4e 0x19a401a85c30242)) (q (w 0x180403c811f0cc2 0x1984088403580fa 0x49c2e181230bc6 0xd432e812b0cce) (w 0x1d7a01ac6690c02 0xd408f80dd080e 0xdc4028204806f 0x8540e24037806a))))) (q (q (q (q (w 0x198401b804480f3 0x115a03ec0350cd2 0x1f603e8035023e 0x85c02980c30e85) (w 0x197408f812f0b86 0x178c03e86670262 0x1972029c035006e 0x178c01a81310272)) (q (w 0x402040c053006e 0x8ec07087db00f6 0x19742e182ad11f2 0x199c098812f0102) (w 0xdc2f18035023e 0x2e441e403580a6 0x1f401a403781c2 0x234414a889a806b))) (q (q (w 0x130c0e9867508de 0xecc21f4053806a 0x48c2f4407b89ca 0x43a03ec68f0c12) (w 0x27b434a40818262 0x1b2040c0410102 0xfbc059800f09d6 0x20e293810880db)) (q (w 0x7cc39289690c45 0x1f0424c40c3839a 0x31e50881f30ae2 0x35e0c680f10115) (w 0x22c413f84c300f1 0x19d401a865b0536 0x18040c680d901e2 0xf8405c83f50b42)))) (q (q (q (w 0x199c2c985910a96 0x198433480b10ece 0x1e601a83990cc6 0x25405e80ef0285) (w 0x1e41718809031a 0x1e633480b10cde 0x1e406b892d0365 0x63442680ca80f3)) (q (w 0x1c9c06b833d02d2 0x1e405886610cd2 0x19606b807900ca 0xe4c42f809511b9) (w 0x188a032c18d00ca 0x4cc311407984c6 0x1a8a00bc0170c5a 0x38404ac097100e))) (q (q (w 0xed439e40cb8a4e 0x1be4273818481af 0x60206fc4370862 0xf844c540e38182) (w 0x25404b86768203 0x86010805c812b 0x1a7433b83170d45 0x17630286950d36)) (q (w 0x25e0e485b1038d 0x1682081c0df05d9 0x37c1ac410981be 0x43606f880e8217) (w 0x4a087c0df10dd 0x37c004401381be 0x44606f88cc8013 0x7e2091c0df0c75)))))) (q (q (q (q (q (w 0x37c393412981be 0x4be06f87328257 0x1dfa099c0df0c9d 0x37c404413581be) (w 0x52e06f84028273 0x7fa0a4c0df0291 0x37c104414f81be 0x55e06f881a82ab)) (q (w 0x1a20c0c0df0631 0x37c2a6406981be 0x67e06f8594830b 0x7ea0dec0df041d) (w 0x37c12241c381be 0xe606f803883f3 0x32207fc0df01fd 0x37c0ba40c981be))) (q (q (w 0x5de06f817682eb 0x6620fdc0df1031 0x37c04f419981be 0x23e06f808e813f) (w 0x1d9a022c0df0089 0x25c0e240df81be 0x5060a08174812f 0x2434010c2430041)) (q (w 0x2c606f80b082eb 0x1a9a06fc4e10d65 0x37c35f84ed0a42 0x37e35981750cbe) (w 0x1aca091c3f30245 0x1b0a0ffc6a709da 0x181c12b84a5026a 0x3841cc830509c6)))) (q (q (q (w 0x6341c9839712de 0x3c34682d3017e 0x37c35581750cbe 0x4dc24b40df83fe) (w 0x37c27386b2826f 0x284062862281bf 0x53c2114175835e 0x14640a383ef0bb2)) (q (w 0x3a607486dc828f 0xb1416181890451 0x10920a7c5750a96 0x7f4083418987da) (w 0x108c1ff810a820f 0x37c01f410b884e 0xf606f803c807f 0x5d2016c00f0059))) (q (q (w 0x3c00640df801e 0x27e04f81fa801b 0x26a065c27b0195 0x13a4043409b801e) (w 0x13a42a8808682eb 0x3d4077806b0456 0x4ae09583d881eb 0x3d41ef85990171)) (q (w 0x7ee2cc808a81eb 0x75207ac0ef01e9 0x127421e843b0ab2 0x41c02441ff8882) (w 0x8140594049816a 0x1d840d486c08413 0x15dc16e84ed09c2 0x8b4180803a8353))))) (q (q (q (q (w 0x161c16282c70b26 0x1e94038403b8ada 0x64c01a40718752 0x49408f8071001e) (w 0x1c40c9847480e3 0x712038c00f006a 0x65a092c23d0462 0x17ba038c40d00e2)) (q (w 0x3c231417f82fe 0x59404e419380e2 0x3c01a811f0f4a 0x21cc486811f0752) (w 0x6240c24197823e 0x2161d98084830b 0x61404281990f0d 0x64c0078035023e))) (q (q (w 0x6160cc8426810b 0x2142e481210c11 0x1c60cb807102fe 0x6ec0e381530369) (w 0xcd41d9811d09be 0x3c16c82e105be 0x64c08f8465005a 0x6c40078044805b)) (q (w 0x24340c98071005a 0x2bc2b38758805b 0x1c60b48076808b 0x47c01680450341) (w 0x3c4017808a808b 0x10c007804500e2 0xb4026811f0eb2 0x9c405140458342)))) (q (q (q (w 0x4e048801311d2 0x1d64021873b138d 0x22ac0184071809a 0x1c403b81c30012) (w 0x1d6402180af0026 0x84c29f4009809a 0x1eb403f82cf044e 0x2bc004816f0566)) (q (w 0x1b420481388013 0x2bc00780350012 0x11408f802d0c56 0x56c0a387dc8013) (w 0x25640098179040a 0x114004877d02a2 0x1343ac8043015e 0x2608f802d0c56))) (q (q (w 0x59411284eb0315 0xea404186af0026 0x3c01a862b0012 0x47c3ac8043015e) (w 0x62a004c02d009a 0x4c0b2803182c6 0x5a43ac40138086 0x1340098758808b)) (q (w 0xb402280af0f2e 0x14404b4013823e 0x5ac04c80b70776 0x1d6402180450026) (w 0x1e5c004804d023e 0x191a004c02d015e 0x34c06783b90156 0x1d6441782cd047e))))))))) (q (q (q (q (q (q (q (w 0x9b40b880af023e 0x12a004c009005a 0x13ac0044013876a 0x812004c00f006a) (w 0x2402f80b3017a 0x240098208805b 0x2f408b801b00be 0xed40164013823e)) (q (w 0x2f408f801301a2 0x2f408f811b0036 0x6e05e83908027 0x9400d83b30445) (w 0x24009805f02c2 0x171c09086048037 0x6c08d4025873e 0xea200dc0bd023e))) (q (q (w 0x2c41c9402d823e 0x4c00d802d02c2 0x4e0058009017a 0x7940f38195033d) (w 0xb61f883d88037 0x1f408f81850845 0x26b408640458012 0x2bc016807d008a)) (q (w 0x116004811f022e 0x25bc0b2809d0069 0x1e94009804501de 0xf3c08b4045823e) (w 0x2431686230262 0x11408f87a50026 0x13608f875a8097 0x13408f887302c1)))) (q (q (q (w 0x12e02280090096 0x3bc07080790fb9 0x47c3d280450096 0x40a004c0130012) (w 0x40a009c797103a 0x2434004404585e6 0x12e14882c48013 0x6a2026c1eb029d)) (q (w 0x1d8c0e740518022 0xd2401d849c80bf 0x1b611980328077 0x15b4025859f0075) (w 0x94c0df801a8077 0x304247818312f2 0x3d418480308037 0x7401940318472))) (q (q (w 0x12e40e8148803b 0x1c60ce88f10b61 0x74c09481d10a11 0x1e62cb803280ef) (w 0xdd203fc9070335 0x5f2041c4251062 0xbcc099408583b2 0x16c40fd408b8206)) (q (w 0x25e00785988123 0x3c04ec065087d 0x7d402c829c801f 0x25c00740a383ee) (w 0xdec076400f8042 0xb7c16e848d143a 0xb6070802c812f 0xca037c06f0065))))) (q (q (q (q (w 0x734249407580ea 0x2be24880328157 0x802017c02f0065 0x73441540b1839a) (w 0x2f648a8032816f 0xca060c1cd040d 0x257c01940cf8eea 0x336066803281a3)) (q (w 0xca069c18f0065 0x1e6401940ed92f2 0x40e4fb803281e3 0xca086c9f90065) (w 0x7340ef41178e8e 0x4861eb8032823b 0xca094c2b10065 0x4dc01940f981f2))) (q (q (w 0x2160e680848267 0xca038c0710065 0x6c01940e381c6 0xe00480028037) (w 0x21cc4ad89690aed 0x22e1d7808a8067 0x4ec085812f0295 0x3ae07580f08217)) (q (w 0xe3a078c2e50245 0x146408880f1008a 0x1141718134808b 0xce09e8032808b) (w 0x772078c0e10265 0x15cc23687630202 0x126a080ca1100aa 0x87410c83e108da)))) (q (q (q (w 0x27a080c101051e 0x2e40f6409f8276 0x43407580bc8247 0x33c03a80af01ea) (w 0x2bc2cc81b280eb 0x7600e8074815f 0x7203ac1110b4d 0x48200ec0af00f2)) (q (w 0x21400e40af8172 0x2dc04c80b0810b 0x2da04cc0bf0aa2 0x7f205ec0b503ae) (w 0x3c0f040cf810a 0x374149890481d7 0x2fc0a1837701b2 0x1d040f981a3020e))) (q (q (w 0x88c01080a510f2 0x33c27280eb046a 0xc43a0410d803a 0x16c4111810d0016) (w 0x1d02018c4e5019e 0xc601880098012 0x58431680c50c1d 0xd5c0458158819f)) (q (w 0x3740d6811b06c2 0x50c1bb806b027e 0x1d0408380bf0f2e 0x1224010800f0446) (w 0x1d02018c4e50062 0xc627280310612 0x225431680b501b5 0x1342c8408b823e)))))) (q (q (q (q (q (w 0x37c4548080809b 0x18608f806100ce 0x47c059832f0101 0x116022822081b7) (w 0x8e32284e70045 0x702086c1d70349 0x3d4086816502c6 0x74c0e58241000e)) (q (w 0x9e013862c821b 0x21427386b50089 0x3d401340458062 0x249c0118698804f) (w 0x3c042804509ce 0x8404e4023803a 0xeb40de40458046 0x1ac02384670726))) (q (q (w 0x41c05f814306ee 0x11e24681c9000e 0x11c01480bd07b9 0x72404b8045000e) (w 0x8c00e8021091a 0x43401840298062 0x1c07a8620808f 0x3c01380450062)) (q (w 0x11c0188007003a 0x2f40118029008a 0x740118045000e 0x166403240238062) (w 0x562013c021087e 0x194403a83d907f2 0x25bc4bb841900ce 0x3c1c4804f0132)))) (q (q (q (w 0x3d40188007003a 0x12240d980270442 0x148411040078046 0x8e00380310b32) (w 0x2084087402983fa 0x7cc029843f00f6 0x197432d866f0cda 0x1c00e8021001e)) (q (w 0x11601480310046 0xbfc18e83e90001 0x18d405382890c22 0x68c08581f3018e) (w 0x1ad434c846f052a 0x5cc27686e70d02 0x43429080870dbe 0x3c0118029008a))) (q (q (w 0xc4279801d0042 0x8c0d94001800e 0x17fa000c0010912 0x5c04588ad00c6) (w 0x18407b89d502ba 0x1e08f889501b6 0xa00bc26b06d1 0xa00ec00109d2)) (q (w 0x8e007800102da 0x57c0b1807f04a9 0x3d405c899d02ca 0x642014c11f112a) (w 0x177c20783c704d6 0x540a68093025a 0x8c01482dd0022 0x1c08f8895003a))))) (q (q (q (q (w 0xc40078021006a 0x38c4f240018002 0x1e0ba85990002 0x1a6200ec0ad0251) (w 0x17a011c4e7001e 0x3840ea85930f62 0xe5406c87350732 0xac2a8803b02f6)) (q (w 0x8bc34086310406 0x40dc80b10182 0x8c0f984e7017e 0x1664111800709e6) (w 0x8e073892702ea 0x6e406880e10aa1 0x84007865d0002 0x39400d805c8053))) (q (q (w 0x3442a8868f00ee 0x197400080230372 0x3ac0148021001e 0xa6007800101f6) (w 0xa4015c4ed010d 0x192014c00f0d32 0x192018c0210046 0x6dc06940458042)) (q (w 0x334023c81504f2 0x6c0768103037e 0x124054800500de 0x161c48419001e) (w 0xbdc105801b0b61 0x6e05c88551216 0xc400280bf0002 0xc63a080058046)))) (q (q (q (w 0x1742024c02300d9 0x1d5c48781ef01e2 0x1a04366846f0692 0x427686df0dce) (w 0xc403880870052 0x160248023000a 0xe6412b80730119 0x3ac05f839310aa)) (q (w 0x40028023008a 0x95422c85928053 0x1ffc1cc80d90196 0xe4c0c686a31216) (w 0xe2420c80bf00ee 0x3c00086910cee 0x1260148023008a 0x16fc04a83e10f1d))) (q (q (w 0x82c1cc80e10b62 0x1dc1c9818d10aa 0x106405f800f0172 0x7cc027c0010712) (w 0x8c02280290092 0x1163a08029800a 0xa4043800f02d9 0x14e00081a68093)) (q (w 0xe6c1ce838b007d 0x15cc23987630b26 0xa54468858100aa 0x18c437b803d0076) (w 0x40427686e70d02 0x1240f980530692 0xa4043804509e6 0x6a002c0050046))))))) (q (q (q (q (q (q (w 0x40b98029817e 0x84002866f0046 0x1405240318062 0xf602d84288077) (w 0x1fec00f883f0b7d 0x242c17b801303d2 0x3c34e804f072e 0x1433780bf0062)) (q (w 0xec01180d50042 0x16c410540138002 0x2fc05c801310aa 0x1433780230002) (w 0x140b9803b0042 0x1401586ea800b 0x199c00081190052 0x4e0118021000a))) (q (q (w 0x2da00fc0050231 0x9fc10a82550ffe 0x173c4bd855101b2 0x15b439a85650146) (w 0x6e437a829511a2 0x1b24356867f00ee 0x8c01086670002 0x1bbc00981f30dd6)) (q (w 0x7c00780050d2a 0x1bac2768087017e 0x1601080050cce 0x23a009c4ed0aed) (w 0x109407e82e905be 0xfc407080830112 0x3bc2bb401f8276 0x45c07c80bb016a)))) (q (q (q (w 0x74412380fe8047 0xecc00d81e30316 0x6e05c8543005e 0x11a014c3ef0019) (w 0xbdc025822b024a 0x2fc20c80d710aa 0x84007838900ca 0x143a080b90002)) (q (w 0xdf42e84031800e 0x1a6434086cd0046 0x1b7c01484ed0dce 0x3c00d8037010e) (w 0x150c01780790002 0x2c02840238172 0xbc11c80010046 0x5ca011c0b90a86))) (q (q (w 0x24401186b90036 0x4002803100f2 0xbc404d401b800e 0x8e0a2899d10e6) (w 0x2ac2d881a103b5 0x2fc1c9804b0756 0x1411187410172 0xbe013801b0002)) (q (w 0x21c27688730aed 0x514178811d0226 0xc600280270036 0x171c23c834d03fd) (w 0x434e86910d32 0x21a01dc00f0796 0x7a01fc4ed0a42 0x400280270062))))) (q (q (q (q (w 0xc6c0c38982808b 0x4544a782fd0032 0x15b42b885810f82 0x1143d88a110aba) (w 0x3c1e584f30042 0xc42e880590076 0x9c017803f0d9a 0x1c1c00d8001000a)) (q (w 0x9c002802f007e 0x4400a81a88033 0x1400080190016 0x11dc0ab8422800b) (w 0x55c0344019828a 0x6600c83bd0786 0x6e0ce82950d89 0x26a004c0090009))) (q (q (w 0x10c4cf402f933a 0x9ac4f988a91176 0xee09880ce8063 0x20407b81af01be) (w 0x47c17880310082 0x40c06081048063 0x37413580ad1152 0x2cc0b089d501e6)) (q (w 0xd408f800f0062 0x2400c80318042 0x400f4043800a 0x8401a80090062) (w 0x179a00fc0050086 0x7c012c39f004a 0x240188043002e 0x1401a811f001e)))) (q (q (q (w 0x81430440178042 0x4b409385e9081e 0x7e008800b0126 0x1db413f84e90035) (w 0x5ec10a81d50ab6 0x94c12880d900ae 0x744f988a90186 0x4416c826b015a)) (q (w 0x1ab200dc68f002a 0x6c2f48131005a 0x19e435c801f0012 0x47c0018021006a) (w 0x5c002800f0d1e 0x7c004801b00fa 0x5c34786790d72 0x1408f8003006a))) (q (q (w 0xba001c021001e 0x16056813d007a 0x384212812b0845 0x2c43ff82028013) (w 0xfc40044017817e 0x68c0f840098276 0x2407981608037 0x47c007816701ca)) (q (w 0x26010803501be 0x384079803b0081 0x7607b811f02ce 0x20405982f10009) (w 0x5040124005823e 0x8840dc8016803f 0x1e2cc80070002 0xa6200bc0e1031a)))))) (q (q (q (q (w 0x95c12a82c3042a 0x215448587ff01b2 0x1d0414980bf031a 0x3c00b81e110f2) (w 0x5e27280070002 0x964a8804d1141 0x2674007801d0011 0x5c0108035023e)) (q (w 0x5c01a800f000a 0x8c00f40058042 0xc0078005006e 0x1c0108017006a) (w 0xc00380ae800b 0x2fc10588548013 0x1a6401580178172 0x400781b3125a))) (q (q (w 0x9c00380050006 0xe41348236803b 0x7e05c821f07f6 0x8e05080c50025) (w 0x7c37384330ba1 0x8e407080f30046 0x7e200fc6cd002e 0x113c13484b108fa)) (q (w 0xfdc08481550192 0x2e410f800d041a 0x92006c1230302 0x1b9c1f3803301d2) (w 0x1ec40f885d1001a 0x1bac0d1801f03de 0x13b434086f70d9a 0x24b400b80870dbe)))) (q (q (q (w 0x8405c81b30242 0x1c01381ab0002 0x7400280310006 0x9c01f8680801b) (w 0x174200fc005001a 0xfc36f86cd0036 0x5c04a801f003a 0x6cc08f892d0052)) (q (w 0x6ac00781770032 0x9c004800d013e 0x1c0008003000a 0x25dc00980868003) (w 0x19840058011002a 0x48680010042 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h79 h95 h101 h105 h109 h115 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2404526 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1216,Z2369,Z3944⟩,⟨Z386,(R (R Z1471 u31 31) u61 61),Z2802,(R Z4059 u115 115)⟩,⟨Z718,(R u34 Z1813 34),Z3111,Z4150⟩,⟨Z951,(R u98 Z2157 98),Z3680,Z951⟩⟩,⟨⟨(R u65 Z125 65),Z1274,(R (R Z2482 u111 111) u128 128),Z3986⟩,⟨(R Z509 u66 66),Z1527,Z2892,Z4077⟩,⟨Z788,(R u98 Z1942 98),(R u127 Z3163 127),Z4167⟩,⟨Z1023,Z2230,Z3829,Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),(R u59 Z2614 59),Z4018⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),(R (R Z2964 u105 105) u123 123),Z4100⟩,⟨(R u79 Z810 79),(R (R Z2010 u101 101) u111 111),(R u127 Z3254 127),(R u79 Z810 79)⟩,⟨(R u82 Z1113 82),Z2265,Z3900,(R u82 Z1113 82)⟩⟩,⟨⟨Z332,Z1425,Z2727,Z4037⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1732 98),(R u63 (R u59 Z3023 59) 63),Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3543,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1177 u95 95),Z2329,Z3922,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,Z2375,Z3948⟩,⟨Z404,(R Z1496 u95 95),(R u127 Z2840 127),Z4063⟩,⟨Z722,(R u98 Z1829 98),(R (R Z3118 u123 123) u128 128),(R Z4155 u115 115)⟩,⟨(R u18 Z981 18),Z2170,Z3759,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R Z2537 u115 115),Z3994⟩,⟨Z541,Z1535,(R Z2906 u128 128),Z4082⟩,⟨Z792,(R u98 Z1949 98),(R (R Z3198 u61 61) u64 64),Z792⟩,⟨Z1053,Z2242,Z3866,Z1053⟩⟩,⟨⟨(R Z244 u101 101),Z1375,Z2664,Z4023⟩,⟨Z595,(R Z1653 u95 95),Z2992,Z4105⟩,⟨Z815,Z2019,Z3335,Z815⟩,⟨(R u82 Z1120 82),Z2269,Z3905,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z340 79),Z1429,(R Z2751 u101 101),Z4043⟩,⟨(R u79 Z656 79),(R u98 Z1739 98),(R u63 (R u59 Z3030 59) 63),Z4134⟩,⟨(R u82 Z901 82),Z2054,Z3595,(R u82 Z901 82)⟩,⟨Z1182,Z2348,Z3927,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1228,(R (R Z2456 u47 47) u64 64),(R Z3955 u115 115)⟩,⟨(R u65 Z437 65),Z1502,(R u127 Z2852 127),Z4067⟩,⟨(R u79 Z755 79),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4159⟩,⟨(R u82 Z999 82),(R (R Z2218 u105 105) u111 111),Z3764,(R u82 Z999 82)⟩⟩,⟨⟨Z175,(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),(R Z4005 u115 115)⟩,⟨Z546,Z1540,(R Z2911 u128 128),Z4090⟩,⟨Z796,(R (R Z1979 u47 47) u55 55),Z3210,Z796⟩,⟨Z1069,Z2254,Z3875,Z1069⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1390 u95 95) u123 123),Z2691,Z4029⟩,⟨Z613,(R (R Z1657 u95 95) u128 128),Z2998,Z4111⟩,⟨Z820,Z2028,Z3488,Z820⟩,⟨(R (R Z1151 u31 31) u55 55),Z2273,(R Z3912 u115 115),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z344 79),Z1437,Z2762,Z4047⟩,⟨(R u109 (R u79 Z660 79) 109),Z1763,(R u63 (R u59 Z3037 59) 63),Z4138⟩,⟨(R u82 Z907 82),Z2058,Z3617,(R u82 Z907 82)⟩,⟨Z1190,(R u109 Z2359 109),Z3933,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1262,(R Z2461 u64 64),Z3959⟩,⟨(R u65 Z449 65),Z1509,(R (R Z2881 u55 55) u64 64),(R Z4073 u115 115)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1874 u45 45),(R u127 (R u109 Z3153 109) 127),Z4163⟩,⟨(R u82 Z1009 82),Z2223,Z3801,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R u59 Z2596 59),Z4012⟩,⟨Z554,Z1546,(R (R Z2959 u105 105) u123 123),Z4096⟩,⟨(R u79 Z806 79),(R (R Z2005 u101 101) u111 111),(R Z3225 u128 128),(R u79 Z806 79)⟩,⟨Z1075,Z2258,Z3881,Z1075⟩⟩,⟨⟨Z310,Z1413,Z2710,Z4033⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),Z3015,Z4116⟩,⟨Z829,Z2042,Z3536,Z829⟩,⟨Z1161,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3916,Z1161⟩⟩,⟨⟨Z353,Z1446,Z2788,Z4052⟩,⟨Z694,(R Z1796 u115 115),(R u59 Z3075 59),(R Z4142 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2062,Z3632,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,(R u109 Z2364 109),Z3938,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1217,Z2370,Z3945⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),Z2804,Z4060⟩,⟨Z719,(R u98 Z1826 98),Z3112,Z4152⟩,⟨Z960,(R u98 Z2158 98),Z3686,Z960⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R (R Z2484 u111 111) u128 128),Z3988⟩,⟨(R Z510 u66 66),Z1528,Z2897,Z4078⟩,⟨Z789,(R u98 Z1943 98),(R u127 (R u109 Z3164 109) 127),Z789⟩,⟨Z1038,Z2233,Z3831,Z1038⟩⟩,⟨⟨(R u65 Z231 65),Z1341,Z2647,Z4019⟩,⟨Z562,(R (R Z1629 u31 31) u64 64),Z2965,Z4101⟩,⟨(R u79 Z811 79),Z2011,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u79 Z811 79)⟩,⟨(R u82 Z1114 82),Z2266,Z3901,(R u82 Z1114 82)⟩⟩,⟨⟨Z333,Z1426,Z2735,Z4038⟩,⟨Z650,(R u98 Z1735 98),(R u63 (R u59 Z3024 59) 63),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z3553,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),Z2341,Z3923,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1225,Z2381,Z3949⟩,⟨Z405,(R Z1497 u95 95),(R u127 Z2841 127),Z4064⟩,⟨Z723,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R Z4156 u115 115)⟩,⟨(R u18 Z985 18),(R u59 Z2178 59),Z3761,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),(R Z2538 u115 115),Z3996⟩,⟨(R u79 Z543 79),Z1536,(R Z2907 u128 128),Z4085⟩,⟨Z793,(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z793⟩,⟨Z1058,Z2250,Z3868,Z1058⟩⟩,⟨⟨Z276,Z1381,Z2665,Z4025⟩,⟨Z598,(R (R Z1654 u95 95) u128 128),Z2994,Z4107⟩,⟨Z817,Z2020,Z3339,Z817⟩,⟨Z1126,Z2270,Z3906,Z1126⟩⟩,⟨⟨(R u79 Z341 79),Z1430,(R Z2752 u101 101),(R Z4044 u115 115)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1742 98),(R u63 (R u59 Z3031 59) 63),(R Z4135 u115 115)⟩,⟨(R u82 Z902 82),Z2055,Z3596,(R u82 Z902 82)⟩,⟨Z1184,(R u109 Z2356 109),Z3928,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R (R Z2458 u47 47) u64 64),Z3956⟩,⟨(R u65 Z440 65),Z1503,(R Z2855 u115 115),Z4068⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1840 98),(R Z3123 u128 128),Z4160⟩,⟨(R u82 Z1000 82),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3793,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),(R Z4006 u115 115)⟩,⟨Z548,Z1541,Z2912,(R Z4091 u115 115)⟩,⟨Z797,(R (R Z1983 u47 47) u55 55),Z3221,Z797⟩,⟨Z1070,Z2255,Z3877,Z1070⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1392 u95 95) u123 123),Z2693,Z4030⟩,⟨Z614,Z1659,Z3003,Z4112⟩,⟨Z821,Z2031,Z3495,Z821⟩,⟨(R (R Z1153 u31 31) u55 55),Z2274,Z3913,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z345,Z1438,Z2767,Z4048⟩,⟨(R u109 Z663 109),Z1777,Z3071,Z4139⟩,⟨(R u82 Z909 82),Z2059,Z3618,(R u82 Z909 82)⟩,⟨Z1191,(R u109 Z2361 109),(R Z3934 u115 115),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1264,Z2472,Z3960⟩,⟨Z460,Z1510,(R (R Z2883 u55 55) u64 64),Z4074⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z1877 u45 45),(R u127 Z3154 127),Z4164⟩,⟨(R u82 Z1010 82),Z2224,Z3803,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,(R u82 Z1328 82),(R u59 Z2602 59),Z4014⟩,⟨(R u79 Z555 79),Z1547,(R Z2960 u123 123),Z4097⟩,⟨(R u79 Z807 79),(R (R Z2006 u101 101) u111 111),(R Z3226 u128 128),(R u79 Z807 79)⟩,⟨(R u82 Z1103 82),Z2259,Z3895,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1421,(R (R Z2722 u55 55) u61 61),Z4034⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),Z3016,Z4117⟩,⟨(R u18 (R u1 Z833 1) 18),Z2043,Z3538,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1162,(R (R u109 (R Z2325 u105 105) 109) u111 111),Z3917,Z1162⟩⟩,⟨⟨Z382,Z1447,Z2793,Z4053⟩,⟨Z703,(R Z1798 u115 115),(R u59 Z3079 59),Z4144⟩,⟨Z917,Z2063,Z3633,Z917⟩,⟨Z1211,(R u109 Z2365 109),Z3939,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,Z2371,Z3946⟩,⟨Z402,(R Z1494 u95 95),Z2805,Z4061⟩,⟨Z720,(R u98 Z1827 98),Z3113,(R Z4153 u115 115)⟩,⟨(R Z966 u115 115),(R u98 Z2160 98),Z3756,(R Z966 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1282,(R (R Z2485 u111 111) u128 128),Z3991⟩,⟨Z512,Z1530,Z2898,Z4080⟩,⟨Z790,(R u98 Z1944 98),(R u127 (R u109 Z3166 109) 127),Z790⟩,⟨Z1051,Z2236,Z3832,Z1051⟩⟩,⟨⟨(R u65 Z232 65),Z1369,Z2652,Z4021⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),Z2978,Z4102⟩,⟨(R u79 Z812 79),Z2013,Z3317,(R u79 Z812 79)⟩,⟨(R u82 Z1115 82),Z2267,Z3902,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1427,(R Z2747 u101 101),Z4039⟩,⟨Z652,(R u98 Z1736 98),(R u63 (R u59 Z3025 59) 63),Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z3589,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),Z2343,Z3924,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1226,Z2435,Z3950⟩,⟨(R u1 Z423 1),(R Z1499 u95 95),(R u127 Z2846 127),Z4065⟩,⟨(R u79 Z751 79),(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),(R Z4157 u115 115)⟩,⟨(R u82 Z997 82),Z2205,Z3762,(R u82 Z997 82)⟩⟩,⟨⟨Z146,(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z4000⟩,⟨(R u79 Z544 79),Z1538,(R Z2909 u128 128),Z4086⟩,⟨Z794,Z1958,(R (R Z3200 u61 61) u64 64),Z794⟩,⟨Z1063,Z2252,Z3873,Z1063⟩⟩,⟨⟨Z281,(R Z1388 u95 95),Z2671,Z4027⟩,⟨Z610,(R (R Z1655 u95 95) u128 128),Z2995,(R Z4108 u115 115)⟩,⟨Z818,Z2021,Z3439,Z818⟩,⟨Z1129,Z2271,Z3907,Z1129⟩⟩,⟨⟨Z342,Z1432,Z2753,Z4045⟩,⟨(R u79 Z658 79),(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3035 59) 63),Z4136⟩,⟨(R u82 Z903 82),Z2056,Z3614,(R u82 Z903 82)⟩,⟨Z1187,(R u109 Z2357 109),Z3929,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,(R (R Z2459 u47 47) u64 64),Z3957⟩,⟨(R u65 Z443 65),Z1504,Z2859,Z4070⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1841 98),(R u127 Z3151 127),Z4161⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z3794,(R u82 Z1007 82)⟩⟩,⟨⟨Z186,(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),Z4008⟩,⟨(R u79 Z550 79),Z1542,Z2945,(R Z4092 u115 115)⟩,⟨(R u79 Z804 79),Z1991,Z3222,(R u79 Z804 79)⟩,⟨Z1071,Z2256,Z3878,Z1071⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2696 u115 115),Z4031⟩,⟨Z616,(R u34 (R u1 Z1666 1) 34),Z3004,Z4113⟩,⟨Z822,Z2039,Z3496,Z822⟩,⟨(R (R Z1154 u31 31) u55 55),Z2275,Z3914,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z346 79),Z1439,Z2781,Z4049⟩,⟨(R u109 Z664 109),Z1790,(R u59 Z3073 59),Z4140⟩,⟨(R u82 Z910 82),Z2060,Z3619,(R u82 Z910 82)⟩,⟨Z1192,(R u109 Z2362 109),Z3936,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,Z2474,Z3982⟩,⟨Z471,Z1513,(R (R Z2884 u55 55) u64 64),Z4075⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1916 34),(R u127 Z3161 127),Z4165⟩,⟨(R u82 Z1011 82),Z2228,Z3809,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R u59 Z2603 59),Z4016⟩,⟨(R u79 Z556 79),Z1551,(R (R Z2961 u105 105) u123 123),Z4098⟩,⟨(R u79 Z808 79),(R (R Z2008 u101 101) u111 111),(R Z3227 u128 128),(R u79 Z808 79)⟩,⟨(R u82 Z1107 82),Z2261,Z3896,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,Z1423,(R (R Z2724 u55 55) u61 61),Z4035⟩,⟨(R u79 Z646 79),(R u98 Z1730 98),Z3017,(R Z4118 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2045,Z3540,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1174,(R (R u109 (R Z2326 u101 101) 109) u111 111),Z3918,Z1174⟩⟩,⟨⟨Z383,(R (R Z1469 u31 31) u61 61),Z2794,Z4054⟩,⟨Z704,(R u34 Z1802 34),(R u59 Z3080 59),Z4146⟩,⟨Z941,(R u34 Z2131 34),Z3639,Z941⟩,⟨Z1212,Z2367,Z3942,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2374,Z3947⟩,⟨Z403,(R Z1495 u95 95),(R u127 Z2834 127),Z4062⟩,⟨Z721,(R u98 Z1828 98),Z3117,(R Z4154 u115 115)⟩,⟨(R u18 Z974 18),(R u98 Z2161 98),Z3758,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R (R Z2486 u111 111) u128 128),Z3992⟩,⟨(R u79 Z539 79),Z1533,Z2904,Z4081⟩,⟨Z791,(R u98 Z1948 98),Z3177,Z791⟩,⟨Z1052,Z2241,Z3848,Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1370,Z2653,Z4022⟩,⟨Z590,(R (R Z1631 u31 31) u64 64),Z2989,Z4103⟩,⟨(R u79 Z813 79),Z2016,Z3328,(R u79 Z813 79)⟩,⟨(R u82 Z1119 82),Z2268,Z3903,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1428,(R Z2750 u101 101),Z4041⟩,⟨(R u109 Z653 109),(R u98 Z1737 98),(R u63 (R u59 Z3029 59) 63),Z4123⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3591,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1181 u95 95),Z2345,Z3925,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1227,Z2446,Z3952⟩,⟨(R u65 Z434 65),Z1500,(R u127 Z2847 127),Z4066⟩,⟨(R u79 Z752 79),(R u98 Z1838 98),(R Z3121 u123 123),Z4158⟩,⟨(R u82 Z998 82),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3763,(R u82 Z998 82)⟩⟩,⟨⟨Z159,(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z4003⟩,⟨(R u79 Z545 79),Z1539,(R Z2910 u128 128),Z4089⟩,⟨Z795,Z1962,(R (R Z3201 u61 61) u64 64),Z795⟩,⟨Z1064,Z2253,Z3874,Z1064⟩⟩,⟨⟨Z293,(R (R Z1389 u95 95) u123 123),Z2690,(R Z4028 u115 115)⟩,⟨Z612,(R (R Z1656 u95 95) u128 128),Z2997,Z4110⟩,⟨Z819,Z2027,Z3452,Z819⟩,⟨Z1132,Z2272,Z3909,Z1132⟩⟩,⟨⟨(R u79 Z343 79),Z1433,Z2755,Z4046⟩,⟨(R u109 (R u79 Z659 79) 109),Z1746,(R u63 (R u59 Z3036 59) 63),Z4137⟩,⟨(R u82 Z906 82),Z2057,Z3615,(R u82 Z906 82)⟩,⟨Z1188,(R u109 Z2358 109),Z3931,Z1188⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1259,(R (R Z2460 u47 47) u64 64),Z3958⟩,⟨(R u65 Z446 65),Z1507,(R (R Z2880 u55 55) u64 64),Z4072⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1850,(R u127 Z3152 127),Z4162⟩,⟨(R u82 Z1008 82),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3800,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z4010⟩,⟨(R u79 Z551 79),Z1545,Z2947,Z4094⟩,⟨(R u79 Z805 79),Z2003,(R Z3224 u128 128),(R u79 Z805 79)⟩,⟨Z1074,Z2257,Z3879,Z1074⟩⟩,⟨⟨Z300,Z1394,(R Z2697 u115 115),Z4032⟩,⟨Z617,(R u98 (R u65 Z1689 65) 98),Z3007,Z4115⟩,⟨Z823,Z2040,Z3498,Z823⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),Z3915,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z349,Z1444,Z2783,Z4050⟩,⟨Z671,(R Z1795 u115 115),(R u59 Z3074 59),(R Z4141 u115 115)⟩,⟨(R u82 Z912 82),Z2061,Z3620,(R u82 Z912 82)⟩,⟨Z1202,(R u109 Z2363 109),Z3937,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1273,Z2479,Z3984⟩,⟨Z472,Z1516,Z2886,Z4076⟩,⟨Z777,(R u34 Z1917 34),(R u127 (R u109 Z3162 109) 127),Z4166⟩,⟨(R u82 Z1012 82),Z2229,Z3826,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1331 82),(R u59 Z2609 59),Z4017⟩,⟨(R u79 Z557 79),Z1606,(R (R Z2962 u105 105) u123 123),Z4099⟩,⟨(R u79 Z809 79),(R Z2009 u111 111),(R Z3229 u128 128),(R u79 Z809 79)⟩,⟨(R u82 Z1109 82),Z2262,Z3899,(R u82 Z1109 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1424,(R (R Z2726 u55 55) u61 61),Z4036⟩,⟨(R u79 Z647 79),(R u98 Z1731 98),(R u63 (R u59 Z3019 59) 63),Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3542,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),Z3921,(R Z1176 u95 95)⟩⟩,⟨⟨Z385,(R (R Z1470 u31 31) u61 61),Z2795,Z4056⟩,⟨Z716,(R u34 Z1811 34),(R u59 Z3081 59),Z4148⟩,⟨Z948,(R u98 Z2154 98),Z3661,Z948⟩,⟨Z1213,Z2368,Z3943,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
