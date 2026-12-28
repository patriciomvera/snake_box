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
private def s2404526 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 113261375242286) (lf 548871) (lf 548871)) (lf 1400875) (lf 14564270217) (lf 137455262777522)) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (lf 132504104607919) (lf 14832836821) (lf 1139548160517701820)) (node (lf 119309428072601) (lf 94300641405253634983526424) (lf 139103322218701) (lf 3359055)) (node (lf 15100813465) (lf 7084401006900703232156) (lf 130307900334251) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 14832738445) (lf 9298276040562678857908)) (node (node (lf 88520417992841) (lf 131955757547606) (lf 88520417992841) (lf 88520417992841)) (lf 32439284441139) (lf 66526963769431) (lf 3490065)) (node (lf 10537361547) (lf 136901614182553) (lf 123709555343520) (lf 3309929)) (node (lf 811043) (lf 106115490054304) (lf 139104396091627) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 1712209) (lf 136905641238745)) (node (node (lf 10403111059) (lf 16913309820) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 136903762026649) (lf 3244331)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 15638225063) (lf 3277173)) (node (lf 1876149) (lf 1679555) (lf 16175194287) (lf 133051376877596))) (node (node (node (lf 112711552868493) (lf 13825065027) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 132505178595473) (lf 16846315707)) (node (lf 12282159251) (lf 101717107859607) (lf 53332555767837) (lf 3375425)) (node (lf 18143888220177) (lf 68723570810909) (lf 16712081641) (lf 83572547584016)) (node (lf 2751782921) (lf 14430036103) (lf 8892402629997261095088) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 58829174300683) (lf 112434528969722038816768052)) (node (node (lf 13892706443) (lf 123159127523406) (lf 13892706443) (lf 13892706443)) (lf 132503030833297) (lf 14832803989) (lf 3162371)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 139103053652125) (lf 3244381)) (node (lf 88521223381137) (lf 9298023808193998979228) (lf 9224444023324234498218) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 44535523139599) (lf 942167)) (node (node (lf 114910844559503) (lf 15369764960) (lf 114910844559503) (lf 114910844559503)) (lf 102816619602099) (lf 53332287234073) (lf 3490077)) (node (lf 12550627467) (lf 1531963) (lf 8929278099347788546210) (lf 3457387)) (node (lf 1859747) (lf 581699) (lf 139104127639725) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 11142049619144025096206) (lf 62127843434513) (lf 136905574121688)) (node (node (lf 10182981059645553156114) (lf 138554169589866) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 136903761928345) (lf 3506479)) (node (lf 8117414155484147122316) (lf 1126002723126591642) (lf 16040878279) (lf 3309943)) (node (lf 30239724199943) (lf 1876169) (lf 1958095) (lf 11678277678))) (node (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 132506252353737) (lf 2072701)) (node (lf 14429642887) (lf 101167352135830) (lf 12839492372788570325020) (lf 3506497)) (node (lf 53328528777233) (lf 106115557187741) (lf 16712016041) (lf 100065222246416)) (node (lf 7046897705) (lf 5973352521) (lf 1990771) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 96218878664843) (lf 5436448843) (lf 139104664576213)) (node (node (lf 13892968591) (lf 131955220676686) (lf 13892968591) (lf 13892968591)) (lf 132504104607889) (lf 119311441649815) (lf 3326211)) (node (lf 32437539397643) (lf 136901614297257) (lf 1585320401323098144) (lf 3473761)) (node (lf 123708011454621) (lf 1441187618913386528) (lf 1941613) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 105565599039546) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 1504245711217672206) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213631667) (lf 123709622509769) (lf 3260709)) (node (lf 12550627467) (lf 1414162721943142426) (lf 893029) (lf 3342701)) (node (lf 1384611) (lf 1859779) (lf 132507057627309) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (lf 97318524510351) (lf 123709085573325) (lf 136904768684216)) (node (node (lf 47830433718291) (lf 136355683172466) (lf 47830433718291) (lf 47830433718291)) (lf 12685058197) (lf 9150593986187708924056) (lf 3211577)) (node (lf 10805764239) (lf 35738222026781) (lf 130857454813382) (lf 3219847)) (node (lf 12282306727) (lf 1026937276964864194) (lf 1657386792527921232) (lf 12483584058))) (node (node (node (lf 43433863536651) (lf 1876163) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446929) (lf 8265082710607389065360) (lf 1711436585662906428)) (node (lf 1253401) (lf 35737953558581) (lf 15101304989) (lf 3195205)) (node (lf 53330676293657) (lf 103916399599773) (lf 1925227) (lf 13087408144)) (node (lf 15637749927) (lf 14027399367) (lf 138005152948451) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 14832771277) (lf 136905641074869)) (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320592) (lf 118761685827734) (lf 3195149)) (node (lf 1286299) (lf 136901614280857) (lf 123709890961617) (lf 3309923)) (node (lf 8265006124671490523280) (lf 106115557105825) (lf 68726792478765) (lf 10201374744))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 114363102445710) (lf 8121032793)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 1941733) (lf 3457393)) (node (lf 1482921) (lf 630857) (lf 9298240007367613317292) (lf 123155772080156))) (node (node (node (lf 9887797121271134789642) (lf 131954281152576) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1071953480082833550) (lf 132505178595529) (lf 2072827)) (node (lf 12282175639) (lf 3825655847) (lf 16779018394) (lf 3506491)) (node (lf 10738679950) (lf 68723570860061) (lf 130857051930790) (lf 3473789)) (node (lf 12282290311) (lf 14430052551) (lf 132507057856689) (lf 13825761358))) (node (node (node (lf 96216999387275) (lf 16107724912) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 8855446076609772716176) (lf 139104664395965)) (node (lf 101715094462613) (lf 66524816023605) (lf 14832738461) (lf 3342661)) (node (lf 12953329821) (lf 106115557073053) (lf 1630362445917274154) (lf 15369109520)) (node (lf 12416524425) (lf 14564335817) (lf 137455330025698) (lf 102266258800686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117659421818926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 15638012041) (lf 2007157)) (node (node (lf 13892722831) (lf 16912449603) (lf 13892722831) (lf 13892722831)) (lf 132503030849681) (lf 16443449557) (lf 1139544861982818492)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 123709890863261) (lf 3408207)) (node (lf 12953329809) (lf 9298023808194401697948) (lf 138004616011947) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 8633913991695749628042) (lf 15906480269) (lf 991347)) (node (node (lf 97316511015049) (lf 133055269191766) (lf 97316511015049) (lf 97316511015049)) (lf 32439284424723) (lf 53332287348761) (lf 3522833)) (node (lf 12550643867) (lf 7084382990303170461848) (lf 1859683) (lf 3342697)) (node (lf 1368227) (lf 106115489988768) (lf 132507057873101) (lf 136349643374616))) (node (node (node (lf 5033271307) (lf 131953878499386) (lf 5033271307) (lf 5033271307)) (lf 8707709976289488486540) (lf 53331750412361) (lf 136905641238713)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 136904298930377) (lf 3359023)) (node (lf 8117288054694580748428) (lf 1126003273486450858) (lf 16040927431) (lf 3309941)) (node (lf 1026919682631073954) (lf 1745091) (lf 1958123) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 13826023502) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 132506252353741) (lf 2056427)) (node (lf 14429642899) (lf 100617327796375) (lf 68725987057741) (lf 3408193)) (node (lf 35736342732825) (lf 95509714830349899516968988) (lf 16175145161) (lf 85771570872336)) (node (lf 7046766631) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 1335397)))) (node (node (node (node (lf 1597575) (lf 128654538260526) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 12175202411205714526218) (lf 139104933028083)) (node (node (lf 113811198697611) (lf 13825253454) (lf 113811198697611) (lf 113811198697611)) (lf 106114751733905) (lf 16443416725) (lf 3187075)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 9298167940976408625308) (lf 3318163)) (node (lf 106113677893785) (lf 1581121) (lf 1071986469458690218) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 1504246261309063238) (lf 942135)) (node (node (lf 114910844690577) (lf 128657893703776) (lf 114910844690577) (lf 114910844690577)) (lf 100617462112403) (lf 66526963769369) (lf 3178789)) (node (lf 1269899) (lf 1414163272303001642) (lf 1876069) (lf 3506539)) (node (lf 368681) (lf 614467) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 12885450816) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 62128917192781) (lf 136905574121656)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 9150593986187843240136) (lf 3522863)) (node (lf 8117414157133615890572) (lf 1548349) (lf 16040878247) (lf 3342711)) (node (lf 10846928731713944436742) (lf 1745101) (lf 1958063) (lf 12214255651))) (node (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 123709085524113) (lf 68726792364093)) (node (lf 14429905047) (lf 101167352037526) (lf 15101305045) (lf 3522881)) (node (lf 53330676293661) (lf 139101174472891) (lf 136905372803273) (lf 102264245534736)) (node (lf 11879653543) (lf 7047159881) (lf 7852679267) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7315497035) (lf 139104664576181)) (node (node (lf 7600842263877932630150) (lf 133054732320846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7084346957107568115856) (lf 14497276102) (lf 3350935)) (node (lf 10537361555) (lf 136901614297241) (lf 1585320401323032608) (lf 3490145)) (node (lf 123705863905425) (lf 1441187618644951072) (lf 68727060930667) (lf 113259898847256))) (node (node (node (lf 92918464454791) (lf 12482797626) (lf 92918464454791) (lf 92918464454791)) (lf 11611234445) (lf 114912858267791) (lf 8121131113)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945163411) (lf 136904298930391) (lf 3309861)) (node (lf 1286173) (lf 103916399648939) (lf 958565) (lf 3285391)) (node (lf 1417379) (lf 598083) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 11476885643) (lf 123158187999296) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 132505178595533) (lf 1121530463204868280)) (node (node (lf 10268893331) (lf 138554706460786) (lf 10268893331) (lf 10268893331)) (lf 16443220149) (lf 2048220) (lf 3359035)) (node (lf 87971266216078) (lf 68723839311931) (lf 130857454813350) (lf 3375485)) (node (lf 100617059360903) (lf 1630279) (lf 1657386792527921200) (lf 12886237248))) (node (node (node (lf 43433863536647) (lf 15704342595) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783085) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 16980353237) (lf 3227973)) (node (lf 53330676293649) (lf 139100906021037) (lf 59930564976683) (lf 113259361976336)) (node (lf 12416589993) (lf 14564270279) (lf 138005152948403) (lf 16644333688)))) (node (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 15906513101) (lf 9298276040563618513076)) (node (node (lf 82209907429036952849055752) (lf 14362124374) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497287824) (lf 14430027926) (lf 3293453)) (node (lf 102814874558611) (lf 106115288604825) (lf 123709823844560) (lf 3342691)) (node (lf 319523) (lf 106115288670369) (lf 68727060930605) (lf 15369175064))) (node (node (node (lf 756688309946753158) (lf 123157785346106) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906250925) (lf 130855844044942) (lf 8121032761)) (node (node (lf 10134659219) (lf 16241279077) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 136903762043033) (lf 3309863)) (node (lf 103914386186389) (lf 138001260109995) (lf 2007269) (lf 3482023)) (node (lf 1876137) (lf 696393) (lf 16175194347) (lf 15369207836))) (node (node (node (lf 112709673787531) (lf 133053792796736) (lf 112709673787531) (lf 112709673787531)) (lf 1071952929991475342) (lf 114912858284177) (lf 16980598971)) (node (lf 14429659287) (lf 3691405351) (lf 2048154) (lf 3522875)) (node (lf 10738647182) (lf 68723839311925) (lf 1908841) (lf 3506557)) (node (lf 6715398561535624495238) (lf 14430101703) (lf 132506789224625) (lf 14362001443))) (node (node (node (lf 113809185431691) (lf 16241279043) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 6241853525) (lf 1139548161054703836)) (node (lf 119307280507029) (lf 35737953443865) (lf 16980353181) (lf 3162443)) (node (lf 15100813469) (lf 139101174472877) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 15637881001) (lf 15638077641) (lf 1126034063570518194) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 123156980039726) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 8560262142083443769480) (lf 68727597867123)) (node (node (lf 113811198713999) (lf 16913031292) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 14564368533) (lf 2056431)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 139103322218653) (lf 3490127)) (node (lf 15100813457) (lf 9298023808194401632412) (lf 138004481728683) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1062970472298815628) (lf 991319)) (node (node (lf 114908697059465) (lf 136353804124246) (lf 114908697059465) (lf 114908697059465)) (lf 63225878470707) (lf 66526426882073) (lf 3277077)) (node (lf 12550627475) (lf 9150418326558640242840) (lf 13060808269526108487714) (lf 3359083)) (node (lf 1400995) (lf 106115221553312) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 62128917192783) (lf 136905641107641)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 123709622395033) (lf 3408175)) (node (lf 8117414157133615939732) (lf 1126003273486450842) (lf 16040927399) (lf 3162487)) (node (lf 1368103) (lf 1679561) (lf 16040943823) (lf 138548935098396))) (node (node (node (lf 918820095555379338) (lf 14362001475) (lf 918820095555379338) (lf 918820095555379338)) (lf 35737416622097) (lf 123709085556881) (lf 16846250171)) (node (lf 118209782145171) (lf 828762948696850582) (lf 53332555702301) (lf 3440961)) (node (lf 53328528777241) (lf 106115557187765) (lf 16175145129) (lf 10939924496)) (node (lf 3825606697) (lf 1646665) (lf 1085498367650955440) (lf 1876131)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 12175328511995280900106) (lf 136905641320661)) (node (node (lf 11745222791) (lf 15369617486) (lf 11745222791) (lf 11745222791)) (lf 132504104607913) (lf 1761367) (lf 3227907)) (node (lf 1269787) (lf 136902151184567) (lf 1843297) (lf 3375457)) (node (lf 106113677893777) (lf 1441187618913452080) (lf 1126030764565946538) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 1504246261309063182) (lf 712759)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 123709622509781) (lf 3195173)) (node (lf 1532059) (lf 1414163272303001626) (lf 827491) (lf 3539307)) (node (lf 434217) (lf 811075) (lf 139104396091597) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 62128917192777) (lf 136905573990584)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 8265118743802991411352) (lf 3162419)) (node (lf 10805797015) (lf 35738222026805) (lf 15235342503) (lf 3449251)) (node (lf 100617059377319) (lf 1876173) (lf 16040714415) (lf 12215148598))) (node (node (node (lf 43431850270727) (lf 1876035) (lf 43431850270727) (lf 43431850270727)) (lf 62125695672337) (lf 132505178546321) (lf 1711436585663037532)) (node (lf 118209782145159) (lf 100617260679318) (lf 15101305037) (lf 3547567)) (node (lf 35736342700049) (lf 103916399665309) (lf 136905372803241) (lf 105562780467216)) (node (lf 12416524455) (lf 5973286921) (lf 7852679219) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 7315529805) (lf 139104933028053)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 14497276054) (lf 3482023)) (node (lf 10537361547) (lf 106115288703129) (lf 1585320401054597152) (lf 3514795)) (node (lf 123708011454617) (lf 106115557171377) (lf 62129722712141) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 13087752250) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 131405532684431) (lf 8121131097)) (node (node (lf 7674638256168252850312) (lf 15705350250) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 123709622509721) (lf 3326245)) (node (lf 51129237069837) (lf 138001394393267) (lf 1876195) (lf 3375473)) (node (lf 1482915) (lf 630851) (lf 8855504637150434525356) (lf 113260167282716))) (node (node (node (lf 765696608578928779) (lf 15369502784) (lf 765696608578928779) (lf 765696608578928779)) (lf 1071953480082866342) (lf 114912858316945) (lf 16980599027)) (node (node (lf 100615582834835) (lf 138555109113976) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 1802394) (lf 3391803)) (node (lf 87971266216078) (lf 33539064504349) (lf 127558517047462) (lf 3391869)) (node (lf 12282355879) (lf 118211393167559) (lf 1657386792527724592) (lf 1335363))) (node (node (node (lf 9961593089371192508422) (lf 15705071722) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524526737) (lf 8855446076609906966672) (lf 139105067245757)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 14832803997) (lf 3260741)) (node (lf 10805813401) (lf 106115557138589) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 11879653513) (lf 15638012103) (lf 134706483716275) (lf 16912769148)))) (node (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (lf 6862972516324592599178) (lf 14027432077) (lf 9150688575524852891828)) (node (node (lf 97316511015053) (lf 15369683030) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827363070096) (lf 1777753) (lf 3293455)) (node (lf 10537361555) (lf 136902151184553) (lf 123709823844512) (lf 3178857)) (node (lf 352291) (lf 869298094524989600) (lf 110016824868412175078228012) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 12483076154) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 1071971074416623758) (lf 8120901689)) (node (node (lf 10403094675) (lf 16242221170) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 136904298930389) (lf 3326247)) (node (lf 121506572230805) (lf 138001260109979) (lf 16040927459) (lf 3506545)) (node (lf 1482925) (lf 11953940565911115726914) (lf 1974511) (lf 128653330300956))) (node (node (node (lf 112710479093899) (lf 136352327729216) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 132506252353743) (lf 16846315755)) (node (lf 100615582834823) (lf 101717107957927) (lf 1810525) (lf 3277117)) (node (lf 10335993998) (lf 35738221912093) (lf 66528037642281) (lf 3539325)) (node (lf 1384489) (lf 118211393151111) (lf 1085498367919587536) (lf 14362632278))) (node (node (node (lf 9731956871) (lf 16241942642) (lf 9731956871) (lf 9731956871)) (lf 132503030849705) (lf 6241820693) (lf 1139548161054703804)) (node (lf 119307817394327) (lf 66524816023593) (lf 139103322218709) (lf 3195211)) (node (lf 10805780625) (lf 139101174472861) (lf 131407546245347) (lf 131951059927056)) (node (lf 15637749897) (lf 14027399305) (lf 137455330025650) (lf 11677491246))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 58829174317131) (lf 68727329415221)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (lf 132504104607917) (lf 16443482325) (lf 2048238)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 139103053717661) (lf 3539279)) (node (lf 15101075617) (lf 9298010295745849426076) (lf 1126030764565946594) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 1695823) (lf 991287)) (node (node (lf 97317584773263) (lf 138552827412566) (lf 97317584773263) (lf 97317584773263)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3424537)) (node (lf 1269907) (lf 9150449853405299277976) (lf 16309379299) (lf 3391851)) (node (lf 1466531) (lf 1597507) (lf 139104127639757) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 53331750412305) (lf 136904835801273)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 136904298930329) (lf 3457327)) (node (lf 8117414157133615939724) (lf 1126003273486385306) (lf 15637995687) (lf 3252619)) (node (lf 30239724216359) (lf 1745097) (lf 16040943791) (lf 11677319203))) (node (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 132505178579089) (lf 2056379)) (node (lf 12282159239) (lf 101167352135846) (lf 68725987057693) (lf 3473729)) (node (lf 35736342732817) (lf 106115557187757) (lf 16712016073) (lf 95667175669776)) (node (lf 7046832169) (lf 7047028807) (lf 1085497268139327664) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 1679437) (lf 136905641320629)) (node (node (lf 13892706439) (lf 128656685744206) (lf 13892706439) (lf 13892706439)) (lf 132503030800529) (lf 5973401671) (lf 3293443)) (node (lf 32437539397651) (lf 101717107875993) (lf 1585320401323098192) (lf 3408225)) (node (lf 123705863938193) (lf 1441187618913452064) (lf 1126030764498763946) (lf 105563317338136))) (node (node (node (lf 13745036271623) (lf 138550679928886) (lf 13745036271623) (lf 13745036271623)) (lf 11879686315) (lf 1504246261309030414) (lf 1684412238985347126)) (node (node (lf 7674566190327676371080) (lf 133055940280416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619585683) (lf 136903762043093) (lf 3227941)) (node (lf 12550627475) (lf 1414163272302936090) (lf 860261) (lf 3244397)) (node (lf 10773348927599370633250) (lf 1630403) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 10403045515) (lf 113262583201856) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 62128917192721) (lf 1121530463204868280)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 9150562459341049888920) (lf 3309875)) (node (lf 10805797007) (lf 35738222026797) (lf 16040648871) (lf 3187075)) (node (lf 11745435815) (lf 1876181) (lf 1974385) (lf 12482723875))) (node (node (node (lf 43433863553039) (lf 1597541) (lf 43433863553039) (lf 43433863553039)) (lf 62125695639569) (lf 132506252353681) (lf 1711436585663037500)) (node (lf 7896026202252887867526) (lf 1515577) (lf 16980386013) (lf 3178821)) (node (lf 53328528744465) (lf 139100906021045) (lf 9150666052578913616040) (lf 9664225296)) (node (lf 11342766217) (lf 7047028745) (lf 7718330419) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 105565330604086) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 7315628109) (lf 139104933028021)) (node (node (lf 82209907429036952849072140) (lf 138552290541646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855234388183685070992) (lf 118761685827734) (lf 3547567)) (node (lf 12550643867) (lf 136902151184565) (lf 12986944727638820388896) (lf 3539297)) (node (lf 123708011454609) (lf 106115557171361) (lf 62129722712109) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 113262180548666) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 130855844044998) (lf 8121131065)) (node (node (lf 7674638256168252833928) (lf 16107044965) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3162407)) (node (lf 51131384569869) (lf 138001394393259) (lf 1908965) (lf 3408241)) (node (lf 1417385) (lf 696387) (lf 9298226494919463764140) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 128655746220096) (lf 1155085) (lf 1155085)) (lf 1071953480082866318) (lf 123709085573321) (lf 16980599019)) (node (lf 10268893319) (lf 3825655859) (lf 16779018394) (lf 3473723)) (node (lf 10738679958) (lf 68723570860085) (lf 130857454583974) (lf 3416479)) (node (lf 11745419399) (lf 13893181639) (lf 1657386792259289136) (lf 1597603))) (node (node (node (lf 9731956875) (lf 16107044931) (lf 9731956875) (lf 9731956875)) (lf 132503030849709) (lf 8855446076609906933904) (lf 139104664527037)) (node (lf 84122774184073) (lf 35737953542169) (lf 16980353229) (lf 3293509)) (node (lf 10805813393) (lf 139101174472885) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 15637815465) (lf 13490512009) (lf 138005018599603) (lf 100067235512366)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 8633859947400709554314) (lf 15906611405) (lf 9298262528114529304756)) (node (node (lf 114908697059469) (lf 128657222615126) (lf 114908697059469) (lf 114908697059469)) (lf 1466419) (lf 53332287348821) (lf 3457297)) (node (lf 102814874558603) (lf 136902151184537) (lf 123709823778976) (lf 3211625)) (node (lf 417827) (lf 106115490054320) (lf 110016824881924623227781164) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 15369453626) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 130855776862350) (lf 66527500640313)) (node (node (lf 12013707411) (lf 16644874360) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 123709622493337) (lf 3162411)) (node (lf 121508719730837) (lf 138001260044443) (lf 15638225095) (lf 3539313)) (node (lf 1876141) (lf 1646787) (lf 16175194319) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 123709085573265) (lf 2056435)) (node (lf 118209782161559) (lf 101717107957911) (lf 68725987057749) (lf 3350935)) (node (lf 1318945) (lf 68723839311901) (lf 13282196222757233557544) (lf 3383707)) (node (lf 3825541159) (lf 13893165191) (lf 1085498367919587504) (lf 15033172003))) (node (node (node (lf 96216999387271) (lf 16643981379) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 7852433429) (lf 1139548161054572732)) (node (lf 101715631349897) (lf 66524816023577) (lf 123709890928797) (lf 3244363)) (node (lf 12953329817) (lf 139100905906333) (lf 138004616012003) (lf 133050571571216)) (node (lf 8560118009301034123400) (lf 15638143177) (lf 134156727894194) (lf 13087653934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e3bb82691009 0x1fea2cec5310b39 0x1db246cc26904e2 0x236646c876704ce) (w 0xf4246dc4450855 0x1d7c37048dd87f2 0x238622a843a91bf 0xe4c375c6970dd5)) (q (w 0x2396293855091c7 0x1b4a473c75f0d85 0x237c36146d38ebe 0x237e0f8856e8d87) (w 0xf42474c75f0e69 0x1a8222dc45508b6 0x23ae39e86a18e2a 0x1cd2476c21904b5))) (q (q (w 0x99c1c948ef91ce 0x23ce1a887be91e3 0x145247ac0d702b5 0x125247bc44f02de) (w 0x49c26b48f981b6 0x2044312880291f7 0x1894316882c91fb 0x2294313881e91ff)) (q (w 0x81c12548ff91fe 0x145431f85d69203 0x1b8438687350726 0x240e0c2815a8c7f) (w 0xa9c355874f0d99 0x3ac0ae46cd835e 0x241e1a9838c920b 0x241a484c2cf0c41)))) (q (q (q (w 0x177a485c2470d86 0x243634285e50836 0x98e131855d0ba5 0x12622aec01f007d) (w 0xad2487c3f107f2 0x8d433e49118586 0x1b4c37049138462 0x245e0c3815a922b)) (q (w 0x154a48cc5a10bb9 0x16f42b0891b83aa 0x217442c87fb102e 0x247e30585fc923b) (w 0x70a490c5a10b0d 0x13142904923862a 0x1a9439986f4924b 0x1d5c38746a5877a))) (q (q (w 0x36c0ad46f58eaa 0x24a606d8156924f 0x36c40f492b9006 0x5a496c15701b2) (w 0x5a497c8670fba 0x1fdc40d87cd010e 0x24ce38a87129263 0x24de28989358dd2)) (q (w 0x22fc18f84c70ca5 0xe92329c5370a76 0x11a42904939851a 0x1c1638a87049277) (w 0x24f63aa87570dc5 0x47608e8121002d 0x47249fc7570da9 0xe4208ec8350fa2))))) (q (q (q (q (w 0x221400b4937926e 0x1f4c00b49418fea 0x21ac00b47d3909a 0x1f4400b47e18fc2) (w 0x8dc1c347d1906a 0x25161d083a51287 0x10da4a3c45707a1 0x13b44a3494987b6)) (q (w 0x140427e83d0928f 0x1a0411d83a289fb 0xc6c491494b86f6 0x196427b84d89247) (w 0x1b1e34a86c6929b 0x20124a7c6e7049a 0xf424a8c8890122 0x1f9400b495388a2))) (q (q (w 0x5a4aac3d10fcb 0x19ea4abc1270256 0x134a4acc5390a76 0x23524adc65909de) (w 0x19ea4aec8a70c4a 0x1a5c39f495f8836 0x189c40e49618bae 0x18b440b4963912a)) (q (w 0x1f3400b496590a2 0x36408147cd9036 0x1a5c36549678616 0xdec13983a292d3) (w 0x25b6316882e92d7 0xf424b7c1d505d9 0x1d5c3aa497189ee 0x25ce25d864c8eab)))) (q (q (q (w 0x25d644c86251161 0x5624bbc4eb07a1 0x1fd449149798112 0x25ee1b3836b1182) (w 0x70a4bec2730385 0xd0a3eec89d0fba 0x19f24bfc1a5034e 0x248c4c0c5390a76)) (q (w 0x70a491c65b12fe 0x248c3fac8c10fea 0x211a491c3150636 0x23fa4bfc8390c4a) (w 0x1ad24c1c4b5098e 0x55a349c1af0d26 0x261609286b581a6 0x25f24c3c60b0c99))) (q (q (w 0x14ec2fd497d84f2 0x259a4c5c5351313 0x196c1a3498d82fe 0x2646473870c931f) (w 0x24d41c84993849a 0x265e04487d2932b 0x26660d181a705d9 0x213a4cdc21904a9)) (q (w 0xebc24d4997932e 0x267e048815c933b 0x268642e862310b5 0x268e41086271161) (w 0x2696428862910b5 0x145a4d3c281073d 0x182c2fd49a98dea 0x26b629385889357)))))) (q (q (q (q (q (w 0xe424d7c6590d0d 0x49c0ab49b1929e 0x26d63af87009367 0x182c32449b78e1a) (w 0x26ee2b088a09373 0x194416981f70385 0xe8a4dec2370c9a 0xb9a4dfc37b050e)) (q (w 0x26f44e0c1a3034e 0xe9431884c70ca6 0x194e18581950742 0xb44244813f019d) (w 0x26f616282e6827f 0x147409fc0bb027d 0x25f24e1c10b0212 0x25f64e081d5137a))) (q (q (w 0xb4405e813b019d 0x259c4e18157090a 0xc2c0ca83a101b2 0x7542e5855692cf) (w 0x27062e6843a937b 0xd443e249c38116 0xd4442247c586a6 0xd7c40949c58f82)) (q (w 0xec42ac49c78f52 0x1ffc00b49c9875e 0x266400b49cb8f92 0x4f40674999933a) (w 0x5a09ec0bd0912 0x17e23ecc8630fb2 0x24324e6c5350a76 0xdfc0a449cf84ee)))) (q (q (q (w 0x17cc15c49d18a12 0xaa41a149d38592 0x14ec32549d586ca 0xabc17449d78a6e) (w 0xffc2f249d981aa 0x1a5439c49db87f2 0x200c250881093bb 0x8c411f858c93bf)) (q (w 0xf1c1e5847893c3 0x1d7e3af872488f3 0xcba4f1c22f0539 0xc924f2c359040e) (w 0xe4a4f3c1b7037a 0x253c1c949e984ca 0x27ae47785d2929f 0x1c924f6c12d0689))) (q (q (w 0x1c962bb85d311d2 0x36c4f7c17502ad 0x27ce0f9829293e3 0x1d4a4fac93d071d) (w 0x49c26d49f78ebe 0x27ee165838693f3 0x5a4fec12d09b5 0x16da4ffc0e901c6)) (q (w 0xb2c1a24a018a72 0x5fc4934a038586 0x281e3a78688940b 0x33a504c4dd09b1) (w 0x100401e40cf890a 0x92c36183909417 0x1a2c3448002941b 0x4640bc81588d13))))) (q (q (q (q (w 0x283e3aa87368d17 0x1f82508c6030cdd 0x8bc1104a13824e 0x1b543ab86c4942b) (w 0x285e48a832e8dab 0x6e41468387073d 0x81c4084a19836e 0x11641e84a1b908e)) (q (w 0x1a5e34b86da943b 0x56a36dc6d30ea5 0x139c3364a1f811e 0x288e029858e9443) (w 0x1c022c4c5a10b11 0x1a54373470191d2 0x168433d46958e72 0x14c02881588e73))) (q (q (w 0x25c6279897091d3 0x136a4f5c9eb0495 0x120c30e4a25825e 0x4be09784d6944f) (w 0x1b5c394c73b0e51 0x1a04169867a9453 0x8c411b82569457 0x15e4514832e945b)) (q (w 0x1c9e3ab87269453 0x1d5e1a585910d01 0x92a517c5630bb9 0x25c426c4a3191de) (w 0x28d62c885dc9467 0x1bea51bc4870d01 0xef420586ef0e9e 0x28e60c381568df7)))) (q (q (q (w 0x146a4a3c4eb128d 0x2444e54a3b88ba 0x23c47a4a3d811e 0x28fe30a867e91eb) (w 0x29061fb83f503fd 0x290e40682650ef9 0x290a522c24504ce 0x164c3394a4391b2)) (q (w 0x29264bb84d2948f 0x1752525c65f09b5 0xf6c21f4a4d8b26 0x2522528c5c9149f) (w 0x13b41e849498b92 0x29561ac87ae94a7 0x125452bc48107a1 0x2702487c419121e))) (q (q (w 0xf5421b4a598122 0x213c047899687ab 0x296e0de829c932f 0x297625684b107a1) (w 0xf7424d4a5f892a 0x298626183d087bb 0x20c2531c1b7064d 0xb3c30f4a65840e)) (q (w 0x294a533c6490ca2 0x199c3434a6989d6 0xa6c0db829894d7 0xa6e219815c8533) (w 0x1942219c65f09a5 0x86c12d4a6d83ee 0x29c6100858e94df 0x10fa4a9c45712a5))))))) (q (q (q (q (q (q (w 0x10da539c5cd0122 0x1b2a53ac5bf08ba 0x1e1c00b46cb92c2 0xb2c1d147878f22) (w 0xfc0574961874a 0x29de03b80b30516 0xef40018a070ddd 0xad416283a08ddf)) (q (w 0x6c400b4a079222 0x29e623483d08363 0x29ee324853b14cd 0xbb253ec07702b1) (w 0x9c24d4a7f8562 0x148420c851c9503 0xf141e584cf1507 0x2a1e2ad864a950b))) (q (q (w 0x2a260ac80c1122d 0x2a2e34282b10691 0x2a363428367068d 0x136a547c5c3113d) (w 0xfe428e4a918d0a 0x120c33d4a938a3e 0x2a5e34284d2952b 0x2a6603b818502b1)) (q (w 0xe60dd803907a1 0x144254dc3f307c5 0x113c28a4995932a 0x2a7e38a873c953b) (w 0x10da550c1811309 0x13c426b4aa38b8a 0x19240fd864c954b 0x26b62e189ac954f)))) (q (q (q (w 0x1984554c2b10c01 0x2ab615582e89557 0x2abe0cb84650a3d 0x2ac61fd83f10aad) (w 0x19ea559c4b30929 0xd7c1c74ab5847e 0x16de20f85b6956f 0xfa55cc5930ae9)) (q (w 0x1792010c02107ee 0x62c1d043f78ac2 0x131425f83d09577 0x298625e8a60957b) (w 0x16da53cc46314f1 0x16de2f285dd0476 0xf4255fc12309b5 0x2b064ed85df0b62))) (q (q (w 0x19ea561c6610d0d 0x6c01f4ac58caa 0x126a01fc0b70166 0x13c21d4ac787b6) (w 0x2b2e0be815a9593 0x17ea389ca9f0e25 0x4640ac4a9f8562 0x17f2567c177159b)) (q (w 0x5f40a94ad1853e 0x26dc2154ad380ee 0x11142e84ad58a2a 0x7442b2855295af) (w 0x2b6e1b48aba95b3 0x154a37cc6f90779 0x24f43394add805a 0x2b7e0c28472927b))))) (q (q (q (q (w 0x255a570c1810a39 0x2ada4abc7c90ffe 0x1252571c7170dd6 0x1a1a572c4930056) (w 0x134c24385f90afa 0x1c4c287457d8cba 0x6541d04ae78ba2 0x2bae24e849295d3)) (q (w 0x146a576c4450ba9 0x19742694aef8966 0x1ffc2be83d1083e 0xd1c3fc457d9012) (w 0x2bce18482e695e3 0x15a42a981ed0ca1 0x2bde0e8855295eb 0xab42fd4af98ad2))) (q (q (w 0x1bcc1de4afb8c1e 0x1744507866c8de7 0x154c01683e295fb 0xf7c2ac4aff8aa2) (w 0x154446f85589603 0x2c0e2b0864891bf 0x2c163fd830d05d5 0x27fa583c60b1589)) (q (w 0x1a1a584c7ff0f92 0x1bdc1de4b0b8b8a 0x180416486208def 0x61c5414b0d8bf2) (w 0x44c03e8016961f 0x1d9c08a89ff02b6 0x5ac0b9892b0f52 0x12343ff87c902be)))) (q (q (q (w 0x27fe32e86868f93 0x4c426d4b118b76 0x2c5627584d29627 0x144258bc4f31589) (w 0x12042904ae395c6 0xf6c2494b198a3e 0x2c762b085dc9637 0x197429385c30b0d)) (q (w 0x56a2bec57d163f 0x2c8e0ab8b21809e 0xe4a592c3d3085d 0xc343264b2785ea) (w 0x15760f7855c9653 0x76a15cc1a70571 0x14ec30e41db8346 0x187e29d861e8c3b))) (q (q (w 0xf8a294c1a90a51 0x69c15b43e3875e 0x8760d2821c856f 0x87a110c1a50441) (w 0x14ec30d421f834a 0xad60d382b48c37 0x1882484c53b1211 0x69411146218a76)) (q (w 0x16d629c85b48447 0x16e22b7c5370add 0x69c48845b98a72 0x274e0d389d29223) (w 0x28f2521c38b1485 0x14ec5134a3d8112 0x28560d28a14944f 0x26b254dc3af1535)))))) (q (q (q (q (q (w 0x67410549ad8cba 0x10361d5840c8417 0x832205c3ab0815 0x14bc2af420d833a) (w 0x182629986088abf 0x167a153c19f054d 0x674104459f8a62 0x72e0cd81ca8413)) (q (w 0x2742292c1a10a49 0x21c53749d180c6 0x248e4bd892294df 0x1b324bdc1a7140d) (w 0xe544be419f833e 0x243e4ce890e8d9b 0xa347c68f0005 0x1a3400146918d22))) (q (q (w 0x1a3635581ae8007 0x6ba355c6ad035d 0x1ac40d746ad8d5e 0x6be35981ae8d5f) (w 0x18ba1dec6f10779 0x1d2c31746b18e92 0x18be3a2862e8d67 0x1a7a353c74d0d4d)) (q (w 0x1c54354469f8e76 0x1a8e37686a28d53 0x1afa35bc74f0d6d 0x1d3c31746bf8e9e) (w 0x1a663a886988c5f 0x1aaa376c7510df9 0x1d441de46ab8ea2 0xe3a38002877b)))) (q (q (q (w 0x1bca356c7470d59 0x1ccc35746f18e8e 0x1a6e385869a8d5f 0x1a3a34ec70b0d39) (w 0x1c2c37b468f8e16 0x1af636f86bc8de7 0x5a348c6df0d21 0x6d400b41a38346)) (q (w 0x6a60d48016836b 0x5a0d2c1a5002d 0x6cc00b41a7834e 0x1b7e3ea80168367) (w 0x5a37bc7e3002d 0x1fac00b46fd8fde 0x1c563d380168e17 0x5a399c7f3002d))) (q (q (w 0x1d9400b473b8fce 0x2600481c2802f 0x70a007c00f0385 0x1f5c0e140138026) (w 0x14b41d685248387 0x1d1643887e48a4b 0x6a2294c5350a51 0xe9c36f41a98762)) (q (w 0x1bde43786f68dbf 0x29ba0e1c8710385 0x198c26947478b8e 0x1bf643e86fc8e93) (w 0x1c52385c8790e15 0x220439947158f66 0x1cee43a873a8e67 0x244200bc771002d))))) (q (q (q (q (w 0x197c58a474b85be 0x1d363ff880907a2 0x1d3e0078009034d 0x178a3a8c351071d) (w 0x14c10f4765883e 0xd14118821e8f4f 0x1a542ea47d58692 0xa9c34786ce8faf)) (q (w 0x1f960e282ea8fc7 0x1d343f3c4ed0865 0x1fae08b81448e9b 0x29223f7c5bd0d0d) (w 0x28023f9c7ff1012 0x21be2ee85e50476 0x244633f823f0b69 0x17524bec9f71571))) (q (q (w 0x281e220845f11b2 0x50a524c60d1605 0x29be08a81590092 0xe4258ac3790745) (w 0x236450383530d2a 0xe42503c45f0ff6 0xb44066493d927a 0x55c0a181470176)) (q (w 0x11940c7851e8177 0x1f5c1c84b2b8a06 0x4c00489ca8faf 0x7142ab49cb801e) (w 0x3841744b2d8ab6 0x16da598c2b3165f 0x97449e45b78ac2 0x15842ee85e50b22)))) (q (q (q (w 0x2cce1b58680927b 0x1ea41a981230ff1 0x135a59acab7071e 0xf8424d4b37821a) (w 0x2cee25e8a489673 0x2cf612e834b0745 0x25de3ff880912ed 0x163c2dcc2350b71)) (q (w 0x1bcc3904b3f8b0e 0x2d0e03e815a9683 0xa5a5a2c0e702b5 0x2d1e1d283a1046e) (w 0x13525a4c12b0125 0x1d543374b4b92ae 0x2d3e3118810969b 0x2d4e3a68b51901e))) (q (q (w 0x2d4c25e89770a39 0x2d563ff880907a2 0x1854488c9110cf5 0x146c56f8b5496af) (w 0x20241e884bd12ee 0x125256fcb530ffe 0x19442a98b5585c2 0x2d6e34a85d696b3)) (q (w 0x15845ac4b5d8726 0x18ac31487f71006 0x2d4c25e880f15be 0x14a4342880907a2) (w 0x1ffc3a687f30cc6 0x164c0c38a0695bf 0x204c56f8a3b101a 0x199c32c880b0ff2)))))))) (q (q (q (q (q (q (q (w 0x147428d815f0cc6 0x2d4c25e89770fe6 0x1fce3ff880907a2 0x1a024bbc309052d) (w 0xb4c30e4a0785a6 0x2d4e1858aba95bf 0x2b7e33d8adf0d01 0x26524e5c8091395)) (q (w 0x7142a94b5982d6 0x141c28483d096bf 0x1c1a5b0c6810a0f 0x8044d64b638dd6) (w 0x2a562408a9496cb 0x5c41c74b6795be 0x2dae2c9866c96d3 0x15423e4c7c90f11))) (q (q (w 0x2db61ec85bd0ac6 0x1f225b7c2910745 0xf642a847c982e2 0xfd41f885dc96e3) (w 0x178c1fd85de96e7 0x23962e188e496eb 0x2dde32e85271619 0x17e25bcc5270b0d)) (q (w 0x17ea5bdc6550c22 0x19642694b7d8c26 0x2e060bc83a096ff 0x13745c1c11909b1) (w 0x16f42d08b78970b 0x1c242744b798cc6 0x255c26c44e98de2 0x1c261be8b808de3)))) (q (q (q (w 0x10ca5c0c375001d 0x16ec48c4b8789ba 0x2e260768b389233 0x203a490c5bb1241) (w 0x204426e84330c46 0x2e3634987229717 0x1fba5c7c6630d0d 0x16ec3434b918cbe)) (q (w 0x19c437a85109727 0xe3c49a8510972b 0x188c5c8880e972f 0x2ddc1e3857c9733) (w 0x18cc336457d9012 0x15f440585930ba2 0x1c4438789dd0eaa 0x2e6440684450a1e))) (q (q (w 0x188c4078b8b0cd2 0x3ac24d457d9022 0x204c269897107b2 0x1fdc407865f0afa) (w 0x1ffc47e86270c46 0x12522bec8111012 0x1e2431387f701be 0x15f424e89df0956)) (q (w 0x4b40ab457d9022 0x4c609884d893bf 0x2dde2ac83f50aa5 0x1882545ca8b1585) (w 0xffc48c462185a6 0x3141744b8b87f2 0x147a5cdc0c11733 0x197c3434b9d94f2))))) (q (q (q (q (w 0x2e862e18686973f 0x42a5d1c66709a5 0x4fe1d08109027e 0x2e965ce84ad0a39) (w 0x1fca5d3c3f10925 0x11a628d846908c6 0x1d3425883d90925 0x15f440288fd16a2)) (q (w 0x16f42b1886e8afb 0xac417348fd878a 0x2ea633184d696a3 0xf425d5c2ef071d) (w 0x2e8227ac4f909ea 0x107c2dc44f98cc6 0x192a2dcc5870b1e 0x19c41778bad8c06))) (q (q (w 0x1c3c3758755071e 0x24f422085130e2e 0x1ab4360820a927b 0x24f62b0893c8417) (w 0x2e4a5d7cb8912ad 0x5bc3b34b938cc6 0x564584878900ee 0x57c40181571256)) (q (w 0x248633189209257 0x15442a9802d0de1 0x157a378c5bd0ac2 0xc341cf4b099682) (w 0xd2c4e387fb1683 0x1d542ea867304ba 0x144c388870f13ba 0x1fdc5c187a909ce)))) (q (q (q (w 0x203422285930c56 0x204c405857d0de2 0x15440168b4a8de3 0x14a42be85610aa6) (w 0x1f5a5a5c6850ffe 0x5dc3fd88d906a6 0x1bd433947d782f2 0x1bd627383590a26)) (q (w 0x1ea408c87d702ad 0x200c3fb80eb0dea 0x11142c986290c56 0x20144078b4b101a) (w 0x199c3fc88131016 0x2d2e08c84d48faf 0x1bc25d8c4e70f52 0x14a4402880f0fae))) (q (q (w 0x2c12378c4f90ffe 0x56c3e48957004a 0x200c3fb80eb02ae 0x57c2be86290c56) (w 0x1bc6402880f0de2 0x154c2a8802d03b5 0xbac16182b8805b 0x39c0ec87c985da)) (q (w 0x1bc65bf86f08faf 0x2034582c5bd0b6d 0x2ece4048441088a 0xf9437a84f50f51) (w 0x1b04204855f0412 0x1ab455c85770e46 0x8a430385eb0d26 0x1754336867303ce)))))) (q (q (q (q (q (w 0x20243ff85930ba2 0x1c343af87c7100e 0x1c3c3aa871113ba 0x16da104c4dd0a26) (w 0x24aa204c5bd121e 0x10244068209175e 0x18ac40187f701d6 0x18c44048bb30c52)) (q (w 0x826409880b0afa 0x10261ec84b70931 0x18ac40187f701d6 0xe4a2dbc57d0c52) (w 0x16dc4b846c185de 0x1ffc27c86f10412 0x826402880f1012 0x57424c806b1649))) (q (q (w 0x1bc62b583d08b6f 0x1c8e25b84af07a1 0x163c2d580530439 0x159c2a845ab8b0e) (w 0x24ae2b38b70921f 0x2c962a883f315fd 0xf42360c6eb0d81 0xe92260c4c90982)) (q (w 0x121c5334b71863e 0x2ece2b08b03175f 0x2376240841911b9 0x2ed61e3856b14cd) (w 0x299a5dbc5a30bb9 0x7cc4e54bb98ace 0x16a44f086809777 0x2efe1a9838e977b)))) (q (q (q (w 0x2c225e0c7210abd 0x17442ea83eb03ce 0x2f0e1a983909613 0x2f1630b83070c95) (w 0xada5e3c68f0d75 0x2f261a18347018a 0x2f2e1e383fb14cd 0x61c3fd88d91785)) (q (w 0x156c2e8873f0dd6 0x1fcc1e5846514ce 0x134c3338bcb0ff2 0x110427c880b0b26) (w 0x11a428d815f101a 0x8242be88090a3a 0x2ee43f944699026 0x82423484eb09da))) (q (q (w 0x8244ad88090afa 0x2ee6314880288d3 0x824234857d0966 0xabc1764209901e) (w 0x2f36183864c88d3 0x1a025e7c2d30c3d 0x2f4632b85a906fe 0x15a45e9c3110ca1)) (q (w 0x177c0f9865097ab 0x2f5e2d085bb0ada 0x2f661e383cb0fe5 0x2eda5edc6650d0d) (w 0xfd42494bb794f2 0x2f363078bcc87eb 0xb24fac9f50ce1 0x170c4ff4bdd95ea))))) (q (q (q (q (w 0x2b9a5f0c20917bf 0x2f962228be38b26 0x2f9e2d882890bcd 0x23f25f4c3531279) (w 0x8fc33f4beb87f2 0x21bc5f3876697db 0x20325f3c441088e 0x2fbe2ad8be50ac2)) (q (w 0x1c7c30483bb0abd 0xeee35786ab0e82 0x19cc0f382c10452 0x27743aa85d50cda) (w 0x2f9428787110e1e 0x8a62f484450b26 0x2032160c41f09a5 0x201c11487418fde))) (q (q (w 0x127440586310f8e 0x2f96104865f0afa 0x204c5f8c4f7160d 0x1ffc39182c117ca) (w 0x82432f857d1012 0x1274318822897cb 0x197c3e388070e82 0x2f8440588130412)) (q (w 0x2b9a3a0c57d100a 0x203458384450b22 0x156c1ff856112e2 0x2b9e24e88090ffe) (w 0x2dc1a8814f15e1 0x10043d48a430162 0x13ec46e85af0482 0xd2c33f867d12e2)))) (q (q (q (w 0x1bac1c9838f04ba 0x5c448985110e2e 0xc443c487fb1396 0x192c1778313061a) (w 0x1d043058ae7178a 0x2f94401862d0fee 0x20142be88090ffe 0x1274104865f17c2)) (q (w 0x1452058c209170e 0xb04391424182e2 0x255c52547418cbe 0xc4c32647a995ca) (w 0x2bf425186030f12 0x164c222855b17de 0x8245c38561101a 0x128c12049138afa))) (q (q (w 0xc4c18687890ff6 0x290e158834492af 0x2cd41a583530ff2 0x1c5c0b886eb071e) (w 0xc344ab87890ff6 0x197c2be82ef0626 0x101c58447898412 0x123c4da89dd11b6)) (q (w 0x8a43a98759093e 0x201c21984dd0cda 0x111440187c70ffa 0x193c301880b0b26) (w 0x244c31884450f12 0x1ea4401862d0fee 0x202c409857d0412 0x1e245f389ca8453))))))) (q (q (q (q (q (q (w 0x16f43288bd5179a 0x1fdc4898229101a 0x204c3d488030c5a 0x8a6405857d0412) (w 0x1ffc21983f512e1 0x2fb458343f59012 0x2f342b389cb12e2 0xfd4401862d0fee)) (q (w 0x8a43058649154e 0x1ffc5f0865f0162 0x20142be82091012 0x1c8c3a08bf08163) (w 0xfd62208a348453 0x17742f285a51775 0x16bc33e44078b76 0x2c42b3874c893f))) (q (q (w 0xe7a327c57d0412 0x170c495474186ce 0x271c4fa47898a4e 0x57c4fa47f98ff6) (w 0x11ac355852106b6 0x272c3fd88d9044a 0x1fdc38f8bd5061a 0x1ea4401862d0abe)) (q (w 0x1d644ee85d503ce 0x202c2c98afd0cda 0x18c43e3880717be 0x183c301881307ca) (w 0x193c32882ef0c92 0x15f4104874d0986 0x65c3fc41e78162 0x1d9c290815f031e)))) (q (q (q (w 0x204c0f384410892 0x194417786490c06 0x2c43a684c30c9e 0x23f20f3c57d0412) (w 0x1924328860f080e 0x79c4068a790ad6 0x130c5ec88090ffe 0x15f405882090e9a)) (q (w 0x146a0f3c209170e 0x182c32483fb09de 0x2c43a684c303ce 0x562058c57d0412) (w 0x82604181e782ee 0x2004203c5c5171d 0x11045f1457d8162 0x20042b08949101a))) (q (q (w 0x2ee42ad849d0162 0x204c402857d1016 0x168c1e8464f901e 0x17241ed85508e9b) (w 0x2ee405888010ecf 0x1ffc2be8529101e 0x23745de457d8c9e 0x195c0e889491396)) (q (w 0xf6c5e285290aae 0x18ac3fb85c90ece 0x193e3ff8809101e 0x25223d4c5ad0981) (w 0x193c27b864112be 0x1ffc31488030e46 0x200432c880f1012 0x8722bec57d0162))))) (q (q (q (q (w 0x2c6c401464f846a 0x1f1e05888010c52 0xf423fcc4870e91 0x17244d7480796ae) (w 0x15f43e3880e9017 0x1f1e06183448afb 0x2e0a406c7130ba9 0x169c56f491389f6)) (q (w 0x10ea4abc65707a2 0x15f45a7495f80a2 0xaec0cf457d901e 0x271e32e8b0a8577) (w 0x156c51ac25d0ba5 0xe8256fc64b073e 0xc341d04ae7831a 0x1bcc3a1860895e3))) (q (q (w 0x1d0e2e486868c13 0x2c44008afd8cbe 0x1954343457d8afa 0xe8c14289229613) (w 0x1252491c36b0742 0x23841e84b0b81ca 0x2cd6229894891c3 0xf42229c4531439)) (q (w 0x28762d08b8b152a 0x132a471c8e30e2d 0x1a1a5a7c3c50796 0xb1415a4b578b7e) (w 0x2e2e0bc83a29707 0x2eee2df8459086d 0x17445dec7130a29 0x2f8e051803c97c3)))) (q (q (q (w 0x204c2be84dd1761 0x7645804805900a 0x2c060608ac69027 0x2ec62a883ff11bd) (w 0xc862b483210ca1 0x243e2e483d7121d 0x15f426e8b7f1009 0x20160938a3c8afb)) (q (w 0x192a51ec1eb03b5 0x16d25f2c5690622 0x1c4c2eb4be78796 0x5525f6c44f153a) (w 0x3840ab4bef8226 0x10ec40284d497e3 0x2f644a98a5d09da 0x202405888010afa))) (q (q (w 0xa4a5f9cbb90ffe 0x254c1ea4bf5830e 0x2024058880117b2 0x15f427687f30ffe) (w 0x2f644a9851b1772 0x2c440087ff1012 0x136a1eacbf30afa 0x2f644a9843b100a)) (q (w 0x15f432f87ff1012 0xf5440780b11002 0x2c605888010b92 0xb9a1eac4fd12ad) (w 0x185c326457d853e 0x1ffe24383d08fe7 0x201633d88dd0c91 0x148428f84c309f9)))))) (q (q (q (q (q (w 0xf4420f85dc9013 0x255e2b0855092a7 0x14725dcc45114c1 0xc743284bd9830e) (w 0x2fde11d867c97e7 0x1dc5fcc12b02b1 0x187e241861e97f7 0x203454e4bfd8c96)) (q (w 0x38415c480d889e 0x2e525ffc2e705d6 0x56a600c4e702d2 0x20c0ad4c0381b2) (w 0x7d40518b46980b 0x136a603c10902b6 0x4ac3e64c098256 0x303608987cc9817))) (q (q (w 0x2652571c4e715c5 0x1252607c35f09ce 0x38c5634c11893a 0x2a060118a809827) (w 0x163a60ac2190691 0x4546064c178a4e 0x306634a8a4c981b 0x306e1a98a171785)) (q (w 0x307628184ff07a1 0x307e1a682f7071d 0x2094009800f0f99 0x308e17e86929843) (w 0x28f601282531479 0xcba610c0091841 0x294a612c4d7021a 0x285412d4a538902)))) (q (q (q (w 0x199c0974a1584b2 0x12f45db8a60825f 0x309e32b8738976f 0x1a1a614c1cf0aa5) (w 0x1a1a2c1c5e30b06 0x5ec0ac4c2b8cae 0x1442617c117185b 0x4943e64c3189ba)) (q (w 0x20946104c338252 0x30d618d83a49843 0xdd461bc3150741 0x2c561428b149873) (w 0x8261dc3750741 0x8605780b303ea 0x2ce1bc83751841 0x2dc0fe8403007d))) (q (q (w 0x7f60c183a4807f 0x2072201c1cf04a9 0x113c22287690106 0x51411e8066987b) (w 0x9a412540678286 0xc5418d8c20828b 0x25341eb83d0987f 0x279436d8a469883)) (q (w 0x196451946db86b2 0x310e0e2824c9467 0x1352622c65f0c01 0x10dc21f88dd009e) (w 0x113c4d48a46988f 0x2ebe5d786489353 0x31260618023034d 0x932589c6671625))))) (q (q (q (q (w 0x81c51846cb8d96 0x49c0ae4a31949a 0x285e50b83909897 0x313609381290fc1) (w 0x69a627c0e90fc1 0xb2415a4c518186 0x2852629c6010bf2 0x38c4d94c5580a6)) (q (w 0x4b433384da9367 0x9c460c8bc298af 0x316627d84d89833 0x316e268848109a9) (w 0x136a62ec1d505d5 0x29ca62fc8a70cb2 0x7c40ed4a7387b6 0x22aa0f8c5510ab2))) (q (q (w 0x59c1c84c61840e 0x4ac5094c6386a2 0x2d160478b449427 0x199c3318c611075) (w 0x1b541954c6189b6 0x163c32785868dab 0x319607181568c9f 0x1e1a633c3ff0aad)) (q (w 0x1562634c79501c6 0x13ec3db4c6b87b6 0x23e625d88f898db 0xf42637c4fb028d) (w 0xf6c0f84c7187b2 0x31ce32f8c5283e3 0x145e52687130a2d 0x2f6a36dc4e70db5)))) (q (q (q (w 0x275c45f4c758b8a 0x31e624e864898ef 0x1d9a63dc4dd09a9 0x2c9a63ec5350a6e) (w 0x1b0c1234c7f84ce 0x320e1ed85569903 0x1efa642c06f0499 0x19e45e74c8786b2)) (q (w 0x322636a824e979f 0x322e01280270ab1 0x126a646c667068d 0x182c2fc4435886a) (w 0x244e32c8912991f 0x324607380e1125d 0x324e002800d01dd 0x136264ac66309b5))) (q (q (w 0x16ae59f85b90b56 0x91c19581c50af9 0x2cfe4b486970afb 0xbac17380e718a1) (w 0x32662b08552992f 0x57264dc1c5048d 0xd5c1954c9d80d6 0xf5c63342a18542)) (q (w 0x276c3a643578b92 0x96a633c5e30e9b 0x15ac2ee4c9f83aa 0x27ae13389ea9943) (w 0x2f82651c4490bad 0x139c2884be1888a 0x1dfc13f885a994b 0x2cce32d8b32994f))))))))) (q (q (q (q (q (q (q (q (w 0x22f400780090df9 0x9e4139874e9953 0x95411882209957 0x3c00487d0995b) (w 0x2340ad4caf907e 0x49c35a4cb181ae 0x6940d182549967 0x32d60e1800f0012)) (q (w 0xada657c013195d 0xade1a383410cc2 0x1f4a65ac0131969 0x85c0048cb78026) (w 0x32da65cc855041e 0x32de42a8009001e 0x95265dc08d0fa5 0x106c5004cbd8b82))) (q (q (w 0x6d265fc5df0bca 0x32ea660c087011a 0x2340d24cbb810e 0x32f42e082590422) (w 0x2ddc1f14cc384ee 0xbb40628bf0998b 0x33262938558998f 0xd0a665c5270aa5)) (q (w 0x7b412a4ccd8596 0x5f45a14ccf83e6 0x315662a825a99a3 0x1872669c65b13f9) (w 0x3141764a37946e 0x335e046815c99ab 0x333266cc66709b1 0x28dc30d4ccd8586)))) (q (q (q (w 0x111c22788908c37 0x3136626883a946f 0x266266dc18102b5 0x1e1266ec0eb024e) (w 0x337266fc7c30956 0x29e42f24cdd8256 0x338e075849499c3 0x126c62dc3f318b5)) (q (w 0x276e2de89da99cb 0x1492673c5a10bbd 0x3192674c6930e36 0x4946324ceb8226) (w 0x335e0748cd698cb 0x2662676c0eb1331 0x33be075807700fa 0x155a646c12d1919))) (q (q (w 0x24c0ae4cf18b86 0x231267acc5119e7 0x1441a34cf78c0a 0xd1267cc12902b2) (w 0x19f2624c1591892 0x199c5124cfb8c16 0x312667c8c48944b 0x40a67ec06f0ed1)) (q (w 0x35c01a8109019e 0x1a1c19f825a806b 0xcfe20f85b4819f 0x23b267fc1f50205) (w 0xc741d248ed8b8e 0xcfe19f867e9a03 0x5bc4064d038cfa 0x75c12c4d058956))))) (q (q (q (q (w 0x14a42a94d079916 0xf42684c6650cc2 0x962685c46508d6 0x1362686c0230052) (w 0xf1423b4d0f8242 0xf2c238447588ea 0x3446222851288ef 0x333c12c80510441)) (q (w 0x344e0f981ed036e 0x23f268ac36b073d 0x23f61e383bf14f2 0x1ce62d08a070e71) (w 0x1a02503c5bd145d 0x16f42ef4a2f92e2 0x29e428d4d178ac2 0x1a0c165864a9a33))) (q (q (w 0x11b41e84d1b8c2e 0x48e0918cd89a3b 0x7ec66cc3ff0add 0x6b41534d1f8c8e) (w 0x1a3c35d86cf0396 0xcac19780190172 0x239c36982470496 0xa9e103838d0dc2)) (q (w 0x1b4c1258045065d 0xa9c37086cf91ce 0x1b3a153c207071a 0x81c2bb46cf840e) (w 0x348e2b485529a43 0x1792692c4dd0d01 0x6f41c24d278b7e 0xdfc34143838706)))) (q (q (q (w 0x19544d5437f8a0e 0x26ae1fd856e870b 0x2fc2694c30d0ca1 0x68c64b4d2b824e) (w 0x128425287969a5b 0x1e8c25188b0894b 0x12ac3ca44a5894a 0xc241d24d2f9132)) (q (w 0x331e0708cc69a63 0x2a0c28e83fb0ffd 0x4ac0ae47ff8a42 0x34d62e38b8e9a67) (w 0x34de1e383cb08e5 0x146e5d78a670a36 0x34e6093812b0345 0x34be2528d2f1149))) (q (q (w 0x24ba69dc2c905cd 0x172c64f4d3d9332 0x34fe27684d4993f 0x350645584a30f39) (w 0x350e3d084a3115d 0xe7a6a2c23d00a9 0x9526a3c27306f6 0x171c6154d4980a2)) (q (w 0x35366718d2e9a97 0x24ea6a4cd4904b1 0x1d326a7c3c5157a 0x194465f864b0906) (w 0x354632e85f88e9b 0xcd65ff833505cd 0x33ea6a9c56d197d 0x19446974cfb8caa)))))) (q (q (q (q (q (w 0x85c6284d55893a 0x1a1a6abc345068e 0x40e54d598b96 0x1c7438f86b7077a) (w 0x629781e30abe 0xef614682871841 0x356e41484451039 0x30826aec2010b19)) (q (w 0x14826afc2850516 0x342c14b4d6194ba 0x111428a4d6394f2 0x31be08c8c6e9acb) (w 0x24de1a8816b126d 0x1f32529c4b114a5 0x1a026b3c0d301ae 0x35a6211805f0702))) (q (q (w 0x35ae1e283cb0999 0x2f3a294c3b10a51 0x16f458e4487890e 0x2f3e0758c90963b) (w 0x30e261fc30b187d 0x3646b34c398316 0x359e32d86869923 0x1d3a58bc611162d)) (q (w 0x1954647474f8026 0x100e2e58402991f 0x339a668c0d719a1 0x195c39c4ce78b76) (w 0x34263428d088e73 0x2ed2635c5c918d5 0x27345864bb58792 0x287632b8a1c961b)))) (q (q (q (w 0x18223ebc0070fad 0x16ec5db46098a66 0x7c62e481f0976f 0x1ffa620c3af1881) (w 0x5ac60747ff8a6e 0xdfe0df837e981f 0x354a01ac1b90069 0x1453b4d53836e)) (q (w 0x2b060df8ac094ef 0x311a2c1c5bb0b05 0x1846b44c478022 0x24f62de893c80c3) (w 0xd23a7c1c30e9d 0x60c53b4035800e 0x186210806094ef 0x14a2657c83f195d))) (q (q (w 0x15fc2944d698cc6 0x35be32c867c9adb 0x23942938add07c5 0x19d433c84d295bb) (w 0x19e649985108ceb 0x35c61818377073d 0x9546a482350441 0x35d6181839e9ae7)) (q (w 0x1f4a6bbca611651 0x2ab26bcc011002a 0xacc6224aad81c2 0x226437a88a69af7) (w 0x14e42ef4d7d8f6e 0xb141744d7f8a6e 0x360e01182ea9b03 0x1c3c6c2c755148d))))) (q (q (q (q (w 0x36260898bf09b0f 0x3846c5c2b305d9 0x32dc10881b29b1b 0x35e66bc82ad0566) (w 0x68a6c7c5930aed 0x134a6c8c00f0386 0x5943d7450b8a16 0x36562c285289b27)) (q (w 0x15be2a98b770add 0x4a6cbc0e10349 0x2e645f84aad955a 0x4540ac4b9981c2) (w 0x312a6cdc0871b33 0x34e44824c4b81c2 0x367e0088a329b3b 0x4646d0c0d902ad))) (q (q (w 0x36962e189ae9b47 0x2626d3c1870749 0x2e342af406d80da 0x36a632c8680971b) (w 0x17ea6d5c5290aa1 0x7ac5ff45fb8a96 0x36be2de89ae9b5b 0x29da61dc1791875)) (q (w 0x74c0d14db18096 0x21c5fc4db3992e 0x36d6169864a97f3 0x36de3bb84491111) (w 0xba2481c0811205 0xb9a6dcc64b0592 0x36f61568dbb83aa 0x2400780130e65)))) (q (q (q (w 0x33540ae4dbf917e 0x3316662855899ab 0x20326e0caf90539 0x2f3c4ce4dc38b26) (w 0x22ba6e2c00b125e 0x11e42664dc7830e 0x372607081b488f3 0x154c66285db14b1)) (q (w 0x37360298a4a9b97 0x32f25bec65516f9 0x1e9c1a24dcf8426 0x1e9e1b281bd13aa) (w 0x127a4eac6610685 0x90a6e8c5af0c36 0x23ac04c406580ca 0x3c00981a891d7))) (q (q (w 0x1d3a6e9c5350012 0x4c0d14dd58552 0x37660e1800f1baf 0x376e3bf84491125) (w 0x34426eec3af086d 0x139c6c24d879b0e 0x283c5264d858e1e 0xaa41a04a0f948e)) (q (w 0x170c2c6436d86da 0x275615889d48b1b 0x19f26efc11b0681 0x186e30d8de18cb6) (w 0x126c4ce83f314ad 0x11245264a57892a 0x37960278c9e9bc7 0xcfe32d833f1bc1))))))) (q (q (q (q (q (q (w 0x196c30d8be70c39 0x946c1433f867e 0xfec1fc86508c3b 0x2f9e0e9825a87f7) (w 0xcfe19f823b0c35 0xba417581d11ba9 0x379e5fe8d289b07 0x37a6325861f0ca1)) (q (w 0x4fa6f5c31d0ad2 0x6541d2851d03ea 0x37be18e864a9bdb 0x9626f8c0eb18b9) (w 0x75466280911b96 0x372e29486850fae 0x374a4abc68512ad 0x374a6f9cccd199e))) (q (q (w 0x37be3258def062e 0xdbe32d836f0689 0x31a26fac5930f39 0x1e1a634c48d01d2) (w 0x19fa6fbc0e101ce 0x2ad655a8df98cb2 0x2439d4dfb8cb2 0x37f645a8013001e)) (q (w 0x1b0e12586c30719 0x37fe00980090349 0x38061848dd30c01 0x4c00780090fb1) (w 0xa341cf47d9911a 0x35bc2ec864a9c07 0x195c2c44d6f873e 0xef617383bc8b13)))) (q (q (q (w 0xef2702c65b0685 0xa1c0e181a30c56 0x4c00780091952 0x14ec30586170e9e) (w 0xe7c1438e031ade 0x2eb62ad8bac877b 0x1d3c1c2862b1951 0x18c463b80131ba6)) (q (w 0x35be1de837706f6 0x68c6b782e71841 0x3c3a780130012 0xdec0e1863118ee) (w 0x192a6b7c3bd06ee 0x81c5144e038c16 0xef433a864a9453 0xf421decd6f0ada))) (q (q (w 0x13f428e467588ce 0xc343158c209adf 0x3c00980090dfa 0x374c29c874f070a) (w 0xef418e83170b5e 0xb62de802c9c0f 0xb2702c36b1c09 0x382e1228e098ac2)) (q (w 0xc5c18e8dd3061a 0x35fc65a4e0d877a 0x38344e582810b82 0x272e1de831d062e) (w 0x177c3218659093d 0x272c1bd8287077a 0x1704058449f9c0e 0x19224fc49f1c1b))))) (q (q (q (q (w 0x1bc44940658446 0x5e460480648447 0x179c20c82450306 0x190c67382870746) (w 0xdec14383bd0cfa 0x334c24f8e071396 0x2054103882680cb 0x19632c8064893f)) (q (w 0x1a0c34286430bbd 0xa1c1bd80650d02 0x1961de8e071396 0x3c00980090fc1) (w 0x1c540b48016877b 0x5a40b287609397 0x383e00780169c0f 0xe821dec8a90779))) (q (q (w 0x4c6544e1186ee 0x38562de85529c27 0x124a693c4611a4d 0xe8a70bc3f107f2) (w 0x4ac26c4e198306 0x242624189089c37 0x55a70ec201048d 0x38860ac8e1f8046)) (q (w 0x157a711c2670721 0xc341734e2583c6 0x38a62b48bf29c4f 0x37e2715c15f0741) (w 0x37e645387b709f6 0x38b6315862d1145 0x131c32687ff0ca1 0xf2718c1811c5f)))) (q (q (q (w 0x1922052c3fd014a 0x2162719c53b0a6e 0x3482522ca4511b2 0x219c55e4e358b26) (w 0x12d444e87b70a06 0xec41e18b0c9c6f 0xd9c10a89d4961b 0x38ee6a48c969c73)) (q (w 0x249271ec2850745 0x6f453149258302 0x38fe2e2843a94c7 0x189c1a682f9054d) (w 0x139c62f42f98c46 0x11040a387b7126e 0x141c5e188a698bf 0x24dc38b87b70dd6))) (q (q (w 0x219c44e84dd0a26 0x390e0c381589c83 0x24ba722c4df0de5 0x55a723c159022a) (w 0x11c1064c499892 0x9d413d87dc808f 0x91c023824c841b 0x9ee2718e44808f)) (q (w 0xbaa36ac6d5048d 0x2e3206ec1d901ba 0x640e54e4583d2 0x1452724c2470496) (w 0x392e22685d107d6 0x308a726c43b110d 0xe44478834f069a 0x111437d4c2384ce)))))) (q (q (q (q (q (w 0x293472584e309be 0x1d544ee8933148e 0xe4437186e70dd2 0x46c49744df8b26) (w 0x9340358e3e8237 0x1bee5bb83d089c7 0x392235ac1130d69 0x38fe34686b78d6e)) (q (w 0x11042228aa3110d 0x394606c82ea9c9f 0x228a729c5271c59 0x395645286230a4e) (w 0x2d9272bc08102b1 0x86c12b4b658b22 0x2d365a686e29cb3 0x45472dccd1125d))) (q (q (w 0x29f608a8a7c9cbb 0x19e272fc591163d 0x19c44fa875b0c7a 0x18dc31a8b968cf3) (w 0x1b4c61246358cf2 0x19e62b0864a8c6f 0x1f724fac1cf1a45 0x342a5cbc27d04ee)) (q (w 0x3096290851d09fe 0x2fba691c2711945 0x197c6ac40d381a6 0x398640f8e2d17df) (w 0x1822731c3790fb9 0x19c420a83e908fe 0x144433985130272 0x340473143e989ce)))) (q (q (q (w 0x64420ac3a312c2 0x18261ba8e6288ff 0x398e30783170c99 0x227a732c3171875) (w 0x171c4508a371832 0xf42733c5c10b9a 0x2af2734c4c11492 0xb0c4d34e6b88a2)) (q (w 0x31c1f44e6d858a 0x1aa449987530272 0x339a063c6d90da6 0x164469241398aca) (w 0x277449985d50a26 0x1be21f4c6e70dd2 0x7c50544a7894e 0xb2c16881070206))) (q (q (w 0x1aa65ba8970803f 0x1f7236cc0570485 0x12f428e46f98b5e 0x19546ac4a0b973a) (w 0x12fc6854d259146 0x19fa737c51d0a3e 0x2ba2738c6550c16 0x339c6894ae9862a)) (q (w 0x1be637c81fb0b82 0x1f7261ac17f1869 0xb6c1954e7386f6 0x120c5604e75848e) (w 0x19e42de874d0ca2 0x227445089bb1a2e 0x16f46704e7790ce 0x227445089bb1676))))) (q (q (q (q (w 0x16445084b3b90ce 0x39e632e89ad0bf2 0x2b3273dcc090c9d 0x119c58e4e7d80d6) (w 0x26ec32884c10b46 0x39fe433889d1142 0x1d5473a8b650cdd 0x1b8437188e70da6)) (q (w 0x243c4704b6586a6 0x2e32470c5c30106 0x175c287820307d6 0x25a44ee8933048e) (w 0x19c43ae87590eb6 0x221c2228b8506a6 0x1e543ba8e7f11c2 0xbcc17882d90f6e))) (q (q (w 0x5ac0b8817305de 0x226c5b28bc3120e 0x18c443387db113a 0xbc6716865d1ca6) (w 0x39dc4dd864517b9 0x1834178825d04ce 0x170c7298d510c06 0x207c40188a71c5a)) (q (w 0x239c3698e7485e3 0xb5c16c86d485e7 0xd4c17986e1120e 0x11b4734832285af) (w 0x32fc2f2841b037a 0x1dd42de8d171aa6 0x99473b88a11376 0x81c16b825d04ce)))) (q (q (q (w 0x23fc71682f1113e 0x20e4433889d1132 0x229c7308803103e 0x319c29042f190a2) (w 0x16ec0c2846f1632 0x99c13288a10eea 0x1916433889d04ba 0x1c642cc85251a41)) (q (w 0xa8c344868f0d1a 0x1b3c19582a1054a 0x7240e386d30ebe 0xd4c483890b0dc2) (w 0x15a43ee4689840e 0x35442a982250c1e 0x228c3478527035e 0x7240e382a50546))) (q (q (w 0xa841978045038a 0x2194361890b0656 0xd4c40f87db1136 0x241c37086d30b86) (w 0x38b42938e788547 0x1b8c3aa82a30402 0xa8e1a9881f120e 0xbbc17a8e310f29)) (q (w 0x219c32282a3054b 0x179a151c8a7103e 0x131c20f8421007e 0x11bc290851f14c2) (w 0x9944508775030a 0x219c44e825d04ce 0xfc1528688807f 0xbc447f82a3113e)))))))) (q (q (q (q (q (q (q (w 0x1f6c44d886510a2 0x3984401881f10ce 0x305a151c839114e 0x26ec69342a58cba) (w 0x13b453042f19142 0x191608c87b68843 0x18243ee83170741 0x283a344c28d050e)) (q (w 0x227c4508a3704d2 0x2e7c5ef87ef0b92 0x1edc1ac84e70cbe 0x1b0e0c181790eea) (w 0x28c4077825d16e1 0x8c44389f9088a 0x55c2e4806b1142 0x197c5cf81590fde))) (q (q (w 0x2f7c361810d113e 0xa8c73088031072 0x1b0e47f88a71132 0x227a063c4e7018d) (w 0x31c4f286d597be 0x5fc3db879506b2 0x17a4432815f02f2 0xa1c6f7802c818f)) (q (w 0x22844dd8d17051a 0x19cc52386030b22 0x974125402d8ce2 0x1edc566841500d6) (w 0x2f7c44f802d09ce 0x1b5c36986c70ea6 0x1b5238cc803065e 0x1b564018719040e)))) (q (q (q (w 0x113c44f8e7d1461 0xa1445089ad0eea 0x1f74143822f0476 0x1edc12e8317063a) (w 0xd2c1ac83a30742 0x20e436180c70daa 0xa8c4538e611006 0x31e47f86311132)) (q (w 0x345a20ac6890829 0x31c71646898b22 0x298449d40c7903e 0x1b5653085208d87) (w 0x8f43ba801d0159 0x2a244fd826901de 0x2dc41d28b3b122e 0x974035847f0746))) (q (q (w 0x81c0c38247049e 0xa8c47f8bdf113e 0x39844018839018e 0x3be1348a4c803b) (w 0x118c23288a10eea 0x147428f8a610882 0x27743a9802d09ba 0x219c44e86d70da6)) (q (w 0x1194049423d9006 0x260c5308bb91926 0xb426e851d0a3e 0x7401186c50eaa) (w 0x43416d8e431472 0x227411e832f0656 0x81c0c388a710ce 0x207c47f8bdf113e))))) (q (q (q (q (w 0x200c41c80c70546 0x140c530402d9cc2 0xcc211ec51f0a42 0x390c00e810d05b6) (w 0x1cfc03589690d2e 0x8f42208a4d1462 0x1edc12e84151142 0xb41a583590746)) (q (w 0x23fc5ef889f040e 0x200c40f8867113a 0x61c41c88a71cc2 0x207c71680c70546) (w 0x99c68b88a0803b 0x15dc123859104ba 0x148c293889f040e 0xbcc370838c805b))) (q (q (w 0x182c32a8ad0818f 0x207c7298c8e8547 0x2c0c1788b2485b7 0x22844dd87750b7a) (w 0xb412e826704ca 0x1b5c3638729048e 0xb6c44f82070656 0xb630588670546)) (q (w 0x2c0c68b87a90f29 0x99c37088a116d2 0xcac06386d304ba 0xb6c16c889f040e) (w 0x2274305802d0546 0x200c40f883910ce 0xb644c801d1cc2 0x38b2063c61508a5)))) (q (q (q (w 0x323a016c81f005a 0xb447f42d98a4e 0x13ec738402d90a2 0x1edc1a58e2d05e3) (w 0x214401688ff06a2 0xb600e881f1072 0x19d2179c3771ce5 0x171473d4415962e)) (q (w 0x140e12e824c88ff 0xdec17985691bdd 0x182c32a85fc8aef 0x34842c88cfa8ceb) (w 0x17e430585230aee 0xcac36b87290aef 0x81c3058655053e 0x20e400e82d9113e))) (q (q (w 0xb433a8e611006 0x207c71688ff003a 0x60c68082f28d8f 0x97413487751c32) (w 0x1c6603288a1048e 0xb643058577113d 0x398440188390caa 0x15de47f802d003a)) (q (w 0x1c62151c2a31c59 0x25a416d889f040e 0x207c71685770e5a 0x200c01688ff003a) (w 0x1a3a38cc8391cc2 0x1b741b18111021e 0x37e2087c1af0d5e 0x7240e3810f06aa)))))) (q (q (q (q (q (w 0x89415183310e32 0x1cb410385b50d2e 0x39c42bb889f083e 0x38b416d860b19f6) (w 0x226c43288ff00ca 0x200c40f88390fb6 0xe2c00e86691cc2 0xb6363834b005a)) (q (w 0x170c29386110df5 0x7262e182a4821f 0x1552151c4ef0a39 0xb2152ccf10a52) (w 0x228200ec01d12b6 0x227c15382671722 0xb543ed886517be 0x742f4883906a6))) (q (q (w 0x24ba016cbef1006 0x54e0a98ad300fa 0x228a016c02d114d 0x229401682db8c46) (w 0xd562938cc4805b 0x1edc08c81751259 0x13c69e436389ce 0x24b40ad877500fa)) (q (w 0xd8c31a815f02e6 0x20e41a9889905aa 0x74598801d01b2 0xbfc3ca82ef114e) (w 0x229416d88a5005a 0x180c2ad8c78805b 0x24cc3378ad70a2a 0x1b9c374875513ba)))) (q (q (q (w 0x1f721b1c4450dc6 0x15e22bbc3070622 0x81c2c986cf09be 0x99c1c886e10ebe) (w 0x16c437844df86a6 0x34722bcc5e30bca 0x15e62bc85b188ce 0x1f72357c2070655)) (q (w 0x1bc3ba828f0512 0xaea363c25d141a 0xaee197832b0172 0x3645988e5d02a5) (w 0x1edc3ca87750626 0x57c0b5817102e6 0x56408a8db282a7 0xe3c0bb8d8905de))) (q (q (w 0x164c04083631afa 0x221c44f8775088a 0x219c2e685c71cce 0x20e445383531132) (w 0x2e44450801d005a 0x2e8444f4363973e 0x1a141b1880309be 0x226444d8865173e)) (q (w 0x2e444508839114e 0x74016889902a6 0x36cc0ea874682a7 0x9dc13e8577155a) (w 0x740168867113a 0x1b762d28d1686c7 0x2ab46608e591b65 0x15dc71d81cd0fba))))) (q (q (q (q (w 0x219c44e83630dba 0x1a1a1b1c01d005a 0xd8c0a9801d1b96 0x156c48d43639006) (w 0x1b9c4ee85d30de3 0x7441c83530722 0x164c0a985291006 0x22844538b8f113e)) (q (w 0x75471d46fb86c6 0x2040ea82588e33 0x1bec12e82710eea 0x7440183631142) (w 0xb8464e824e86c7 0x26ec0868e15038a 0x1b8447386d3065e 0x741a982ef071e))) (q (q (w 0x54c294802d114e 0x20e45c7889f040e 0x3852127c8a106c6 0x239c4dd8247038a) (w 0x22841a983910dc2 0x1bec12e8e768df7 0x14a401688a7049e 0x2e3c44f820702a6)) (q (w 0x227c26f83631072 0x226c4328363171e 0x214445388991072 0x93e2de88a082a7) (w 0x200c12784df151d 0x226c43281530b96 0x214445388991072 0x2c8c5cc8e5a82a7)))) (q (q (q (w 0x1e543ba831301b2 0x54c0af817102e6 0x2264428801d005a 0xb3c165867c805b) (w 0x229458482da82a7 0x13746fd424f805a 0xe3c37489330a26 0x11041bf87b706a2)) (q (w 0x177c2f18b750c86 0xc1c2bb8b970df2 0x7441c886705de 0x2e5c4dd8bc486c7) (w 0xd8c38c801d1142 0x7443388a1049e 0x93e01688511132 0xb445286231a49))) (q (q (w 0xffc28343639006 0x1be64c38e031ce2 0x14a44ee86f10bad 0x1dd467d86e7089e) (w 0x83411d82370726 0x3902378c01d04ba 0x2143ba8271089e 0x322c3218cc50d06)) (q (w 0x33ec294891b16ee 0x96412a8d730462 0xc1c2bb81d50de2 0x1bc600e883905de) (w 0x12742ad8bed0ee9 0x36f44c38e03041a 0x237462f420d84ba 0x14c02689c30156))))))) (q (q (q (q (q (q (w 0x19346288085193e 0xb1401583e3053a 0x2ddc2ac81bd0c2e 0x8342948bff15f2) (w 0x317438c82e704ba 0xd8c61586f103aa 0x2274401824f0b9e 0x226400e883910ce)) (q (w 0x3742026c02d10a2 0x2c7c042c7dd046e 0x195c2d0815303e6 0x8c472a8588841b) (w 0x2dd409c8a2f0fba 0x22742d08153041a 0x30c20a9c65710ce 0xb2c182867f1a5e))) (q (q (w 0x7ec57b420d859e 0x71470e89ac849f 0x93c3ee856f0b52 0x83416d801d0a4e) (w 0x1b8437488e71266 0x54c450826711e2 0x229444c801d05de 0xab45be41538cae)) (q (w 0x25c21b1c527041b 0x281a378c867113a 0x168414986f108da 0x6e40de87390d52) (w 0x1341228867113a 0x36b2354c02d0b42 0x2145bc801d02a6 0x2ffa042cb790cae)))) (q (q (q (w 0x28bc11885890a82 0x339c09c8b750fba 0x16843548b79010a 0x195c00e8867113a) (w 0x2144016804d02a6 0xab430985fc810b 0x277472f85d28273 0x169c08741538dce)) (q (w 0x1edc28386810cfe 0x54c1c8834b06a2 0x7442a98b770ab6 0x20e4433889d0fba) (w 0xd8c29382670cae 0x1134253410f803a 0x18fc2888c230896 0x239c26e89330dc2))) (q (q (w 0x8c412386810d92 0x15bc4d681c50402 0x149c08781b70b52 0x20e43ed889b10ca) (w 0x22841338657114a 0x214444c808505b6 0x216452804d005a 0x104421486ed0815)) (q (w 0x392428a857b0d72 0x239c3af86cf1266 0x1b8437482fd0c7a 0xd2c1c88a0d054e) (w 0x7416a87db10ca 0x1442087c839040e 0x1bac49983930c7a 0x1374690872d0e56))))) (q (q (q (q (w 0x43c33e867f0b22 0x20e4309820d0a46 0x43e32a85e9003a 0x24cc28a83f51a41) (w 0x1b84374863d0ebe 0x167a0a9c391054e 0x1c9c690857b0826 0x1cc435c8e490d8a)) (q (w 0x54c1a786930d56 0x15940e885530a46 0xbe408787dd03ba 0xb543ed889b10ca) (w 0x81c45286691132 0x17a42e7801d1072 0xbf436982ba821f 0x81c1c882a70dc2))) (q (q (w 0xd44636868082a7 0x8942d781530696 0x21942f48655021e 0x7416a87db1136) (w 0x229416d8839114a 0x7fc3758baa821f 0x148c69080330e5a 0x155c2c88ab107c6)) (q (w 0x177c2f28d270aa6 0x1792019c56503a2 0x1f72106c56308da 0x7441c80330272) (w 0x18441e841398caa 0x141c340867f0b5a 0x22741a583510f6e 0x178a17cc65510ce)))) (q (q (q (w 0xbe409c85af082a 0x83441c8867113a 0x974132877505b6 0x43e44f88a5021e) (w 0xa9c2cb863b0ba5 0x1b9c31189dd02a6 0x1a0209cc2670722 0xe4c2c8863d1862)) (q (w 0x1c9c49986e11a42 0x392436286c911ce 0x1aac38d86b90a4a 0x19542f482070d26) (w 0x141c1eb843882a7 0x221c03585910d02 0x1104222890104c6 0x1b9c1f488e713ba))) (q (q (w 0x54c17e83930dc2 0x99c433889d0caa 0x1edc1a6834f0696 0x2294450813906a2) (w 0x1f6c41c801d05aa 0x43c16d88651136 0x21444528085113e 0x216026802d1132)) (q (w 0x221c1a58d5d0d8d 0x43e44e886708a6 0xfec28982ef11c5 0x43c3408a2f09ba) (w 0x1104402825d0c2a 0x195c2d0891919ce 0x15845e28867113a 0x17a4359410f803a)))))) (q (q (q (q (q (w 0x2e42a986910a52 0xcbc19581c50032 0x239c36986cf048e 0x81c1c88a0d0dc2) (w 0x16bc01987dc82a7 0x9741328d170eea 0x20e43ed886502a6 0x15845e2863105aa)) (q (w 0xdfa019c89f003a 0x2c745b98aff018e 0x2be42a887dd0b5e 0xd443db82f10a52) (w 0x2f1408780330696 0x20e4433889d0ac2 0x2c1a019c01d1132 0x26542e984dd0b22))) (q (q (w 0x261c701849d0ab6 0x16a411889ac818f 0x277400e80c70aee 0x31e1a583910dce) (w 0xf4422080610849 0x2a5424383f30a2a 0x2f543258557093a 0xa540dc856903a2)) (q (w 0x914433889d0532 0xe4437489330cae 0x228413380c70696 0x2264016804d0066) (w 0x74042857710a2 0x133401b877480c3 0x127454a8a41153a 0x7445ea855703fe)))) (q (q (q (w 0x19ea01bc8990ad2 0x2f1430b85670de2 0x195c03080370fba 0xd2c1c886e91266) (w 0x13401988a104ce 0x2142bb8851005a 0x2a1c2e94037803a 0x15dc01b85910cee)) (q (w 0xe4437389dd003a 0xcc45082670696 0x2144026802d010a 0xde016865713c2) (w 0x1f74288849d17a9 0x19f4340861709ba 0x7441ab84cc80c3 0x19443ee86150982))) (q (q (w 0x174c2ad8bc50c96 0x221c03085910b4e 0xfa44ee8933088a 0x219c44e86e70dd2) (w 0x1862bb86571132 0x2f54063c3f30aad 0x1bc43ee856703a2 0x195c33e86810c2e)) (q (w 0x31c266410f803a 0x1f7430a84c103a2 0x22745e2864b0ca2 0x28fa063c57710ce) (w 0x31c2b383d10a0e 0xd443db810f0b4e 0x219c44e80610722 0x18632b801d1072))))) (q (q (q (q (w 0x111444383d71c9d 0x195c133839107d2 0x31c1a88c6c818f 0x1842d486810de2) (w 0x226441c8657006e 0x21401988a104ce 0xde0268851005a 0x15ec2ca84450815)) (q (w 0x156c2f785d30bae 0xc37f81530d62 0xcac00c80b90d1e 0x1b3c4ee8247065e) (w 0x1b9c47386d30ebe 0xe1c88a0d0dc2 0xb543ed88650696 0x81c133801d0c62))) (q (q (w 0x15f2030c839113e 0xe4437088e70da6 0x20e444f820704ce 0x3932063c01d0aee) (w 0x27ac5f0841b00d6 0x127434185910b6a 0x156c2b3864d0a0e 0x2be43ee8bc50c2e)) (q (w 0xd443db82f10a52 0x219c44e8577018e 0x2284030889f040e 0x20e444c801d0066) (w 0x81c1338002818f 0x18c22084248007 0xfcc1e885150a0e 0x192c3288615093a)))) (q (q (q (w 0x24cc370839305de 0x71412386c911ce 0x219c44e85530aa2 0xcc45082671132) (w 0x159c2838da880c7 0x18e433889d00c6 0xe4c2e98e4b1c89 0x239c49986e10e6a)) (q (w 0x1b045ff410f8d92 0x154c2ad85d30e7e 0x16440878247038a 0x1edc178852900c6) (w 0x8940018351069a 0x81c03080c7037a 0x22841338037113e 0x13404286310066))) (q (q (w 0x20e43ed889b10ca 0x214444c801d05aa 0x1ac0ad4003805a 0x3344027892e8067) (w 0xb546c4892d02b6 0x1324328403781b2 0x1dd2026c3130ace 0x5cc3db8795006e)) (q (w 0x1860af816b02e2 0x214444c801d0006 0x18e2e588028007 0x18c2de81391141) (w 0x20e43ed889b10ca 0x216452801d05aa 0x1e543ba8189006d 0xe4c48082ff00de)))))))))) (q (q (q (w 0xfa4473801d1072 0x221c13384450c7e 0x18c2de85c91142 0x2141a583510f6e) (w 0x227c3428839114a 0xa01bc8990b86 0x11ec37740638b96 0x145405c83eb0b2a)) (q (w 0xcbc2eb85d51a22 0x1b4c4ee89330656 0x1b9c374807100e6 0x11141c88a0d0dc2) (w 0x1724450888704ce 0x226c432834b0b7a 0x18c40182070fb6 0xc2e1889f1072))) (q (q (w 0x2ffa038c8511132 0x185c08780739936 0x18c4340867f0b22 0x25a4039408584ce) (w 0x34442b38717178a 0x1be404284dd0a0e 0xd441a682ef0f6e 0xfa41c888f1069e)) (q (w 0x22844438267088a 0x81c03885bd0b92 0x227c01b80631006 0x1f6c44e889b0b86) (w 0x226400e883910ce 0xc342802d10a2 0x214400e889900c2 0x7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,1008923977161588822),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,117660227911766),(15,467996044942069503757403734160),(16,62871485144761566481203340),(25,10738647055),(26,6789163015433541066887),(28,7822338328240803946633),(31,75263934269661439043444783),(35,747805852612901954708832616486),(38,136902688039065),(50,139104932995265),(51,544755278406032920444406988938),(54,673463562802440916150167601159),(82,941344690694856838),(88,1425454),(89,7121294492848293650486),(93,66498742218954119836795020),(103,8781492448434473623694),(105,720662262310920334),(110,101167351931015),(119,111225787599529898594918417),(141,64684431138816591129526358),(142,837755852756664378),(145,14765482141),(151,14765482131),(152,137453718954123),(156,1349348909921403812259743812062564110624374816),(158,121508115734677),(159,66801121396443998319747208),(162,11142342353119804006414),(169,1459110875685603465639118250177789022863169832843217223712),(207,282280554095039643588122443794),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(228,16309379242),(229,1324087979945549830),(237,819750800968704134),(243,86321998733454),(248,8338896709048270700678),(254,106115221553297),(260,113809990828177),(261,2150183021712667094620374800023562),(262,1085498365570318481),(270,837765199746654346),(271,1053937981860438154),(272,1053944578930204810),(273,8929151935873978343439),(276,76473745663674070997852354),(286,75264044999732556069077149),(288,12986944725439260139545),(295,1071980968544755881),(317,122408351372412926619615298),(332,1080969475564880016),(333,941366134929834134),(336,11585118260682304167978),(337,139103322177696),(338,133056477839526),(339,155186539079191546771280519075977541050402),(346,837769598330101906),(347,56826413423925238221193362),(348,1089973376486105234),(349,52174511276858908223245567086349860904),(352,16779157709),(363,37781330205429361757511722),(364,139104933011691),(365,133055269249110),(377,9335016377732847435862),(400,136903694557337),(410,75869024256231153060970662),(415,42041906583190285751315287569256054961),(426,73451025250231382111993990),(427,119310904795302),(438,6899906541816393212058),(439,1139513522210095258),(449,1135012671898730652),(450,1139547611231699122),(477,2434178864865653355518960026845218),(478,1008905284121591904),(490,5132063721132041249219137427275970),(494,118211392749703),(497,963883583378350214),(507,1121528814340014256),(509,136903225057464),(513,96768768688297),(515,1925327),(516,136903627710614),(518,1486246156249423882),(528,9187505493132288139458),(537,1990876),(538,1076478522334298255),(553,8892357580805304344770),(557,8412670175645416308881),(564,842273746773524627),(570,1080987069898670224),(571,8265100726655300206736),(572,594278926709731764407953981584),(575,9224430507025914871982),(591,8633913996085943459883),(594,1117015863091470423),(608,9187505488733100589209),(623,20771479611373918284407259527203119136),(625,91282570287481671347724326),(628,307039356319737415769300418588),(634,1026942224498704541),(636,235),(638,9335079445721964413122),(641,1360184397399375886),(643,9335079443521531822237),(645,9298285036215987699868),(651,2535581007247682056356713288040480),(653,41875732786451682386022610691887317136),(660,16242262243),(686,109962371203209),(687,1621361843598065704),(695,9150666055327558205606),(700,5050916750347700426093199841665169),(705,1085496716772638891),(710,137454793089194),(718,13429788191944845393964),(725,623997346519066714172261089454),(728,8892357580805304238225),(730,1080994218401956012),(731,100953275899619970961244239),(732,76171551088753261007356125),(765,9224471048770557460647),(772,7896075762190894997590),(781,626473226892803394847127330996),(782,101167351849095),(783,1135041812513890484),(784,1135043461982617789),(791,1751966233395904566),(794,37783396411922745173442592),(795,15238136625741238329386),(802,117658146750492),(807,75566645434563578895384714),(809,1121520015226888345),(826,139104933011634),(828,136905574195384),(836,136905372336237),(837,12953297038),(838,14315123789751604543522),(841,15089887040847405711394),(842,3023169),(843,3547451),(844,3219725),(845,3318029),(846,3318031),(847,3481873),(848,3514641),(849,3547409),(850,10219946622982417875010),(851,3449113),(853,14499591230488700059682),(854,14647165183078376472610),(855,11585037196439035723823),(856,1819520227806462006),(857,1837534626315943990),(858,87971467567251),(859,117579178034163979120885800),(862,3350823),(863,3186987),(864,1950160347839463456),(865,616566985757479877998930313376),(869,34155991687194967395319822),(870,8412584596255769239727),(873,3383611),(874,75264044999732556740444320),(876,8707709976289488486413),(877,309519165923789295375412863002),(878,1121528814138425517),(879,80273610948675),(885,3547457),(886,3219787),(889,14942313105852063088706),(890,37782916796570231252451357),(891,80273610948709),(894,1089951383434608754),(896,3023183),(898,3514703),(900,139101174431901),(901,1080944184179867760),(905,3023201),(906,702641815480746012),(908,8781523978580808564911),(913,9187505488733838868674),(914,34156139382775536758947882),(915,3416427),(921,1116972981198831736),(925,1053922586415644778),(928,869297544769175725),(929,2048207),(930,125903880405126),(931,129204361674891),(932,1925340),(933,837771247530205330),(934,343046002966324822253793276812472977064108),(935,1026919683100868776),(936,11806208973589243494429),(938,3416445),(939,1139548159443050557),(943,3383659),(946,8892402621749313249456),(947,127558517186767),(963,684627416971264024),(964,1121529913650372809),(979,619040748924423079455949734062),(994,1134992872366907451),(995,9224218816399394660499),(996,8929061901822569136274),(998,819735405792378934),(1000,837749804301860922),(1001,864771402066083904),(1002,75566497644411818020651146),(1003,133053390708871),(1004,927840490828922958),(1006,963869287847886934),(1008,1008886590141939808),(1009,2312358119223893354409706884513798),(1010,101167351906343),(1011,16309297357),(1013,8117414171977224265876),(1015,2048241),(1017,1139547609419415733),(1018,1135006073687965820),(1020,16443597013),(1023,9039954058540412846240),(1026,5132068675008150652491811234914498),(1027,42041906585665561145588307915515166914),(1028,76473745596118426715701408),(1029,2072783),(1030,34156139337730741036646417),(1033,1071980970021150855),(1079,76171219038350535755956428),(1131,8264925050529462878257),(1132,864786795631353905),(1133,12322934001327489499206),(1134,1026942225639678146),(1135,74962256325244460224544966),(1138,133606435258566),(1139,3383599),(1140,11476926603),(1141,111526358554691710335696904),(1142,1058448728514674830),(1143,3023151),(1144,11806425149669892284448),(1145,8855139778499468304443),(1146,113810192146567),(1147,12987016787981636935697),(1148,16711868569),(1149,16779018387),(1150,9298244509317973418185),(1151,16644751542),(1152,11142315338119512449038),(1153,123706803404945),(1154,118209782169742),(1155,11806479192865622130736),(1156,1135043461982658745),(1158,1130536013192077488),(1159,136904365957321),(1160,76473782561672416254984396),(1161,2072733),(1162,2629947),(1163,123708011364494),(1164,1139543212648366288),(1165,1071984269831102639),(1166,68311392898444385069744174),(1167,1139548161390305458),(1168,139104396075234),(1169,76471679376098848704438396),(1170,123709018415257),(1171,118208238657678),(1172,118208238665881),(1173,1121527164267323593),(1174,720660613042978870),(1175,963850593868234838),(1176,6715272446999947296814),(1177,3514721),(1178,2892097),(1179,29319845686888028321480733),(1180,1085473625417785504),(1182,616566981956874076480680198176),(1183,3416379),(1184,1134987379708313724),(1185,9298010295745849467036),(1186,76169447916704787734986908),(1187,8412728729037776216258),(1188,14430109903),(1189,9335178522163108225184),(1190,16980222106),(1191,19647110820272602746191886),(1192,1008884938055467054),(1193,4888650044064862661540323073261762),(1194,64080595611984007657504902),(1195,1130540411842740422),(1196,139105000005852),(1197,2072801),(1198,138555109851260),(1199,1071971074416402571),(1200,106115020226720),(1201,136353267761230),(1202,117660630564928),(1203,1013416031312617608),(1204,3547439),(1205,1139516820342284448),(1206,138550679928919),(1207,100617260753046),(1208,1139536064882999490),(1209,1121530462063755417),(1210,136354475982944),(1211,594269556353898501132059508880),(1212,113810192154763),(1213,7121280982050149761170),(1214,14056981996249688064074),(1215,136353804664890),(1216,139105000005820),(1217,123709622239385),(1218,102815075868819),(1219,1139547611231617208),(1220,1126033512875180210),(1221,137455262802098),(1222,869295343665315976),(1223,1139514072368496794),(1224,2892079),(1225,1589797059895279630),(1226,29319845722916825407553568),(1227,864771402401169472),(1228,7932924192900087103622),(1229,8781708627814328426662),(1230,14430003350),(1231,113811198787734),(1232,136355683762240),(1233,136354475720800),(1234,133055269830720),(1235,1085473625686343855),(1236,2535581007247682056356711945732113),(1237,1117024664621293736),(1238,133606502391978),(1239,2072814),(1240,19647258394225192422604814),(1241,14429716627),(1242,3383631),(1243,2892111),(1244,1139547611231748312),(1245,1121524414682103894),(1246,127556637876399),(1247,1139543209829310624),(1248,114363102257294),(1250,8929061886975671803965),(1251,16309379279),(1252,15973507238),(1253,47153494062834282639663137),(1254,16779206885),(1255,9261351020069498773677),(1256,9334975834338937225364),(1257,1130538209128112274),(1258,1094478076094898346),(1259,16711983288),(1260,842274297670213779),(1261,132505715417264),(1262,3481969),(1263,12550668438),(1265,8855301943827295961232),(1266,94905289007684416478355482),(1267,1116994424628682904),(1268,11806208971939372072977),(1270,137451571470514),(1271,86321998798998),(1272,118208037339289),(1273,7084382987553988771984),(1274,1121527164266995881),(1275,3121515),(1276,2048147),(1277,9298010295746184970396),(1278,2048187),(1279,16309403883),(1280,1135037413930401964),(1281,1126002723596443802),(1282,118210453250190),(1284,16778477661),(1285,75264524628598618993475744),(1286,19647258394225192691040270),(1288,1711502556964683836),(1289,123155705282656),(1290,71939720181062681064751242),(1291,19647258443765338347929626),(1292,76171218835662161023672476),(1293,9150422825756194070571),(1294,76473450479740094625972418),(1295,113810192121991),(1296,14020088509751603503133),(1297,9224444022773874122891),(1298,1532051),(1299,1117027414004408500),(1300,32644945066126123295170586),(1301,1139548160517701813),(1302,1071960626908471438),(1304,309519165923712734181814820878),(1305,1139536063473664154),(1306,1657421977235587176),(1307,1080977166776803345),(1308,123708011397270),(1309,1085491220020134095),(1310,100067437764751),(1313,9224466514930870706330),(1314,8855301942176215605295),(1315,14020088508102268911676),(1316,1121529914053034197),(1317,1990810),(1318,13577366650333239574576),(1319,130856313806990),(1320,14430101646),(1321,8412728729038313152706),(1322,7084252354570109820987),(1323,1026942225505419414),(1324,13960339631),(1325,8855301946026721869968),(1326,8412728726839155589314),(1327,8412728725738905682070),(1328,9187505493132019597506),(1329,1116998273120706712),(1330,7084387452663326171179),(1331,76171514204269013838266580),(1332,1026944424931295426),(1333,1949883),(1334,1121515066820534441),(1335,990879889489035403),(1336,1126030764498763819),(1337,14430101679),(1338,132506252337350),(1339,62871522186868501603516555),(1340,8892357587952331268290),(1341,9298280542513307254996),(1342,87971467501707),(1343,1094477526070509718),(1344,14429577351),(1345,123709555318944),(1346,9150598488137598763160),(1348,1013416029769064590),(1349,1094477526070542490),(1350,8818412964777196601498),(1352,1958042),(1353,123709823721632),(1355,1958108),(1356,123705394077835),(1357,977398780709625990),(1358,12987016787981636993041),(1359,9224471048769685119159),(1360,123707608735891),(1361,129206576603334),(1362,137454054252698),(1363,136905573990569),(1364,1126033512673534135),(1365,133605830910135),(1366,8412544060559849750675),(1367,1013430876196315281),(1368,130855911104678),(1369,136904298913942),(1370,1139548161054572717),(1371,11806479192865420607517),(1372,13356005721448725102666),(1373,869298094524833945),(1374,8412728726838417309849),(1375,16778748061),(1376,596759038582087010818897346733),(1377,16309403835),(1378,1139544862452711644),(1379,14430101654),(1380,1071971074416271499),(1381,84122707042446),(1383,10537279630),(1385,693638465322098827),(1386,29319698112943136233275424),(1388,1085498367248097449),(1389,869297544769020057),(1390,73451025250241278253842632),(1391,911199133549191299056666550380),(1392,123709823844505),(1393,37782510927659966457446429),(1394,14497276039),(1395,869298094524833937),(1396,1013416031648391321),(1397,14430027865),(1398,13577312604388260962352),(1399,1121520017039089872),(1400,1121502422705299616),(1401,869295345343209638),(1402,1121527164267331753),(1404,1121527164267061417),(1405,9224493566767821938869),(1406,1990863),(1407,71939646574251814482936002),(1408,118211392790675),(1409,136905574195416),(1410,76171514199766513722564816),(1411,1139547611231781084),(1412,16980533486),(1413,118761685704851),(1414,1135044561695826115),(1415,123709555318977),(1416,16309428459),(1417,1532043),(1418,869289846577012881),(1419,139104530301141),(1421,14497276111),(1422,136905372827856),(1424,87971333324939),(1426,71939646574253464287297730),(1427,11806208971389683367961),(1428,1121530462130938039),(1429,123708816728209),(1430,130855172120615),(1431,101167352135827),(1432,133603012305043),(1433,1139540462862344379),(1434,132505581248717),(1435,16779018267),(1436,14429634695),(1438,106113609998385),(1439,1072111691360620170398830813226),(1440,1121502422705299632),(1441,87970997739655),(1442,113811735707783),(1443,72542670448848202592682128),(1444,7600842269925313732742),(1445,1802397),(1446,1445724207648178236),(1447,1117015867454570701),(1448,1094477526137757862),(1449,869298094457725081),(1450,972895729428652199),(1451,16779190479),(1452,29319845722916825407553565),(1453,1445717609772875824),(1454,34155991687204313848217632),(1455,130857454813223),(1456,626473226450018466892508266653),(1457,2744641),(1459,76473782579687914410311897),(1461,14020088509751939129436),(1462,132506319511753),(1463,1085473625686147217),(1464,1121502421899804825),(1465,1085498367919333575),(1466,1085498367919333552),(1467,130857051955366),(1469,139104530219221),(1471,2072796),(1472,68915893012521213693763723),(1473,851282596369686674),(1475,1990749),(1476,14429905031),(1477,106115489988765),(1478,297137347420929252496962289698),(1479,1949931),(1480,1990897),(1481,1974507),(1482,37783211944482009621430304),(1484,101167351988371),(1485,101167351947411),(1486,72846193360509895997669536),(1487,1990894),(1488,2048235),(1489,1802427),(1490,72846193360509896198996128),(1491,118761685917897),(1492,15772385434),(1494,136901546647657),(1495,76171514204269013838307544),(1496,74962256325244460224684230),(1497,76171514204273961640632536),(1498,9298280542513911234761),(1499,616566986015765833424005963970),(1500,75264044999737504878420162),(1501,132505044328646),(1502,1661881594719895584),(1503,11806479192865622130720),(1504,1819520227202367528),(1505,11806479192865622065184),(1506,1139547610493149365),(1507,10883876259756947619846),(1508,75566792796825545340256426),(1509,76171514204266814009647305),(1510,1121529912375042229),(1511,100615448510550),(1512,1139539913106366621),(1513,1121523865061089449),(1514,136903694672041),(1515,9335174030111171870889),(1516,123709823844545),(1517,15973834939),(1519,1990891),(1521,7379494858986439647366),(1522,136905573720233),(1523,8781474434036232470663),(1524,5050916750343899878843975983390752),(1525,1135039612953764041),(1526,34155991763778151360233489),(1527,1990831),(1528,100616052621459),(1529,1121523865061171369),(1530,68008608284445888696557712),(1531,9335178535356912246957),(1532,11745362059),(1533,10738606219),(1534,76171514204269013099806900),(1535,8929061902373466046630),(1536,37783211944479808718872593),(1537,100616052613262),(1538,113810192122001),(1539,4868313153310832181483881819742358),(1540,2048139),(1541,819740354131574838),(1542,819741454247182390),(1543,4612122915974116933661),(1544,14429634649),(1545,14430101651),(1546,9224430485583491883162),(1548,309519165923712737481087778833),(1549,37781330205425513064038426),(1550,8412728729037172129949),(1551,11806208973589042167833),(1552,819754099772031030),(1554,68917073725751215135105169),(1555,1139544862318485724),(1556,1071984269831037097),(1558,123705595478158),(1559,123707608768654),(1561,842273196279382070),(1562,106114684625049),(1563,869298094323531929),(1564,106115020071065),(1565,106115221594269),(1566,6715258919705907961910),(1567,869296444452053046),(1568,9335079438574199300250),(1569,1360178899908419598),(1570,16309305522),(1571,8781677119111691813003),(1572,9224245838549129363610),(1573,12282126478),(1574,1008891537675518010),(1575,8265109701964690702432),(1576,873796744135131270),(1577,9224466535821524517010),(1578,71939720181062681064857742),(1579,187),(1580,139104999415962),(1581,9150593986186836131992),(1582,101167352111254),(1584,1008890985369165867),(1585,11806208973588706598929),(1586,118210050654355),(1588,968357492902936600),(1589,124259244040358),(1591,1139514070556450956),(1592,8412683688093364576450),(1593,1094498966748709010),(1594,15772278971),(1595,15369437304),(1597,1261661),(1598,15369691343),(1599,96718234826095207838384153),(1600,1445681871819456550),(1601,1071984269093101734),(1602,11142189231282564939793),(1603,8855139785649448001595),(1604,18136064235225958058344462),(1605,130857051480199),(1606,12617998506),(1607,139104933011682),(1608,84122774093878),(1609,963870386017198219),(1610,1925274),(1611,873799495061913738),(1612,1121528814340161702),(1613,1360178899908419626),(1615,100617059385486),(1616,9187564047075276095689),(1617,13577312602188029493265),(1618,12987070831177165439005),(1619,8929021365024385925136),(1620,8929034874177625145458),(1621,564559297937638673671957897362),(1622,589330187833995492820373520522),(1623,837768498281513018),(1624,96218006102151),(1625,10738671763),(1626,71939498793112749145948328),(1627,864790096045736000),(1628,58035339234529919429312576),(1629,864787345521631296),(1630,1085464278964977830),(1631,76171219038350535755694252),(1632,873797845257437327),(1633,8892204438074592379026),(1634,8781668110263102259334),(1635,100616455323795),(1636,1094505567106941094),(1637,1094505567107219622),(1638,1126002723596443818),(1639,1071958427885191337),(1640,10268844167),(1641,2072763),(1642,824250001341440142),(1643,118209245298823),(1644,1117024664621359272),(1645,123705327009934),(1646,118209782177926),(1647,9150287705671201398812),(1648,596759038582136557562832109744),(1649,14497276087),(1650,74961665934851357686300822),(1652,34458075653716626754568226),(1653,118208238690451),(1654,968374534997622918),(1655,968374534997680271),(1656,129208187142310),(1657,62266099870727869073277062),(1658,510089935692546072168654520454),(1659,8929278042715825545322),(1660,1126003273486303371),(1661,1139547611231781052),(1662,6715263404610951700495),(1663,55617118610871343442477204),(1664,1121502421899878560),(1665,76473782561672416254722220),(1666,36574175493945280184918033),(1667,1071980967940710535),(1668,1130531062839468198),(1669,8412728724089973784721),(1670,1071953480082710663),(1671,137453718708363),(1672,12987016787981905813536),(1673,8781704123665549222057),(1674,1139516821147680944),(1675,136905372827824),(1676,72846193360509896266252482),(1677,9335174027362191507637),(1679,131957033476281),(1680,13355929156955920621615),(1681,13577312602188029632529),(1683,1085495067438088337),(1684,1121523865061171383),(1685,12282232979),(1686,7158165463545855164550),(1687,1117015867252736089),(1688,869295345208991904),(1689,10067493003),(1690,1925295),(1691,1080981022584717456),(1692,106663836344454),(1693,1103483076057931942),(1694,6752183951195412414550),(1695,15101173914),(1696,8634085116382599127127),(1697,8929233021562488823895),(1698,6973648476066569896075),(1699,1139516820946280621),(1700,1071953480082833547),(1701,16980467887),(1702,9150593985636006559833),(1703,72846193360499449428967577),(1704,134156727967970),(1705,76171514199768713148104873),(1706,8560298174177856389209),(1707,619028659481759488027248484486),(1708,2048175),(1709,8855364996965891448886),(1711,7121262966551994310710),(1712,68917073721255315042222240),(1713,4624946526731039330177480918401192),(1714,12987016787981637378080),(1715,16980492475),(1716,16846307555),(1717,1008925627905581208),(1718,138004951572707),(1719,76472970819351583693226144),(1720,1139516820879220912),(1722,869298094457921712),(1723,616567892451844588970341572791),(1724,4929100957977402469016370397888576),(1725,133605830877331),(1727,132507124932784),(1728,851281496925184150),(1729,8412557571909225906326),(1730,106692315775975040330727453),(1731,309519165923789313519502458912),(1732,100616052646035),(1733,1094475325906272403),(1734,133602945056915),(1735,13356005721448725102634),(1736,68915413320611904489668742),(1737,7084252339176946802713),(1738,138004951490731),(1739,7158160953349493571718),(1740,87971467477131),(1741,96218006134923),(1742,7932973750639339356294),(1743,1139536063473336459),(1744,100616052621465),(1745,100616052646041),(1746,2072811),(1747,123708011643056),(1748,139104060407996),(1749,1090001967412740294),(1750,73146875104243433854083241),(1751,2072817),(1752,62871522186870151340761227),(1754,1121523863249158325),(1755,8265069165717538734161),(1756,9187523484988258820246),(1757,101167352135855),(1759,1116991675178483832),(1760,5050914274467547978278315410948240),(1761,309519165923789311318398599185),(1762,878302542450212950),(1763,1089977223501201504),(1764,7158160958847051710598),(1766,16308854923),(1767,8892389086209204658342),(1769,124806650757288),(1770,8412557571359201657000),(1771,564559297457987292910505246854),(1772,8412526040113757872262),(1773,8929151952371149840465),(1774,130855844044995),(1775,6936818042713054355603),(1776,1139544861982556347),(1777,111225787599529898527817745),(1778,824254950486007947),(1779,623997044361371742119478616244),(1780,9298280542513306992820),(1781,9298280542510689714345),(1782,8302007716804031750297),(1783,9187577554575019221164),(1784,118209849516207),(1785,619041959104621292196482875562),(1786,8633760842366491402264),(1787,824242304827080728),(1790,1053941280395296874),(1791,68915929865476964667949194),(1792,619043469007508205172270973100),(1793,1139547611231748280),(1794,1139516821147631786),(1795,684626314707345437),(1796,9187564040474582171816),(1797,9187564040474582122543),(1798,16175194158),(1799,564555065922452710034360025104),(1800,1139516820946329760),(1801,8929251051358054056050),(1802,132506722255014),(1803,14430118089),(1804,106115489988753),(1805,16779018379),(1807,87971266158727),(1808,10738679943),(1809,11806425149670160719904),(1810,1621361843598065703),(1811,1121502422369714342),(1812,136903694753961),(1813,106115490054177),(1814,16242098231),(1815,9187491965288492302489),(1817,16711983320),(1818,109412398870107956040917039),(1819,8302030247994227081244),(1820,8965986917367544127627),(1822,869298093786661009),(1823,50180385215554181418736295569766285346),(1825,123708011397262),(1827,64683435014631663279849558),(1828,91284746309640615218200616),(1832,101167352037529),(1835,96218006110353),(1841,1121529912375124149),(1842,136902151151773),(1845,68917073730263064254103705),(1846,1085473625216540847),(1847,68917073743765613644554385),(1848,1139547611231649980),(1851,76171514078141832502313046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404526,get4 s2404526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb616282cb05cd 0xe3c12e82ef0e31 0x228a01bc3531786 0x1864528623173e) (w 0x2442c98a3504b1 0x246c662855b1376 0x1b9c4ee81d50fae 0x7444f8061114e)) (q (w 0x2e7c01b8b8f0a52 0x20e445388671006 0x54a01bc01d10a2 0x22844dd8d1704ba) (w 0x17bc3378e350b22 0x1d7c3aa832b0bda 0x219437086e30da6 0x18c41a982d50fb6))) (q (q (w 0x227c41c8207003a 0x99c1778e7680c7 0x18c5e1838f04ba 0x20e445383531146) (w 0x2e7c5c7806110a2 0x256c0014037806e 0x7345ff4037806e 0x81c64d855280c3)) (q (w 0x200c09c889e80c7 0x226c43285cb0b86 0xd4c00e82d50fb6 0xdc2de88a11072) (w 0x1dd2038c8a510a2 0x1bc0ac8073830a 0x306c506810d00d6 0x1c4453408586a6)))) (q (q (q (w 0x1194530851c80e3 0x81c01f8084818f 0x17042dd8803113e 0x172444380710006) (w 0x20e44288037114e 0x147c2108520807f 0x2984275851c810b 0x61404284651a16)) (q (w 0x1cc28f40858eea 0x293426e84410892 0x1b9c3aa89dd148e 0x221c1a98bc30dc6) (w 0xdc2e1889f0b92 0x229c41c88510006 0x147a039c03f1142 0x9c404240c7818e))) (q (q (w 0x227401f88a100e6 0x1c4001885110ce 0x1c623584fc807f 0x2a5a039c1931cdd) (w 0xc01b803f09de 0x1dd40b68794806f 0x219c44e80c7098e 0x249201fc15f0a3a)) (q (w 0x59c3ca87751a16 0x13b43db83d102c6 0x219c44e84f109d6 0x31e2358924810b) (w 0x24b43ba81670c89 0x57c433889d00e6 0x4e608c8156821f 0x12143db8a6f179e))))) (q (q (q (q (w 0x43c3ca84cf02c6 0xb54549851d007e 0x214400e808502be 0xb92001c0370006) (w 0x7e16281b9003e 0x1f7201bc74d0bbd 0xc0c18486091c7a 0x182201fc01d0006)) (q (w 0xfc1d083a50516 0x18a4468403f8006 0xf4c2ab40858c4a 0x54e2b28d26821f) (w 0xd141a482310711 0x8fc11b8d168313 0x7fe2b088288327 0x28dc3b984450ef9))) (q (q (w 0xa562b4855684c7 0x192c24083ff0999 0x71408742e58c9a 0x70c0078dfe821f) (w 0x14ec29c8de085e3 0xbf64e688bc85f3 0x28321b1c8bd1c25 0x2bb21bfc26500de)) (q (w 0x1c4c688438984ce 0x106423843e98712 0x344449a88f087eb 0x10460e88bfe8817) (w 0x714209c2ef05d5 0x194220ac24d0726 0xebc2a844218ac2 0x47c08d44258762)))) (q (q (q (w 0x3c6ea836e8237 0x240098e0e823f 0x10e627387c086df 0x231a0f7c1ef05d5) (w 0x188c44944879436 0x54e1478152894f 0x13260b581730ec5 0xb6e04282db1149)) (q (w 0x133e44785931121 0x229a0a1c8dd0285 0x4c38a452592da 0x2b4a2b1c00f0012) (w 0x4c3854577822a 0x4222bec00f0012 0x183c32541ef83de 0x16562d68b1c8b13))) (q (q (w 0xbc22cbc23f0bbd 0x18ac37e459f845e 0x3084004800f0026 0x18fe1458cae8b53) (w 0x19164238207118d 0x19de0de83771a05 0x19ee42182071185 0x1dec3c18a310ef9)) (q (w 0x189c46a468f8ed6 0xddc61b4691905e 0x36dc0378a308d53 0xa5a363c8890eee) (w 0x3222367c1b9037a 0x189c42346e3840e 0x2252378c8150ddf 0xd9c71e46f98c4a)))))) (q (q (q (q (q (w 0x1e7c0b888588df7 0x20a431388cc8dff 0x15f645c857c8e27 0x1c6e3c984ab1129) (w 0x111c3c084ab0ec1 0x1c6e28885130e36 0x3812394c2851c31 0x1cae17c8dd505e2)) (q (w 0x1dd239cc3d319e1 0xdba3a6c79502de 0x5bc3b1436f8ef2 0x1ca23a9ce070f0a) (w 0x12ac46a475986f6 0x139c3e147a98f4a 0x1ed427388968fb7 0x233c27387be9007))) (q (q (w 0x1e9425188a6903f 0xa14148857c9137 0x1f6e3ed88d4914b 0x3402470c6250fb9) (w 0x379a471c28b031a 0x6e40f581f716a2 0xc2449c490b8612 0x1be637c8886924b)) (q (w 0x1e0446689a9118d 0x1f0c31287b69273 0x133e26788969277 0x256e3c981650f69) (w 0x23324b6c62306c5 0x2ffa4d4c8a10c4a 0x122406649bb805a 0x13320a3c141028e)))) (q (q (q (w 0x31dc3a744898c32 0x634142839c9387 0xe163a78384873b 0x126a4e6c5c317b5) (w 0x27ae17589e18a9e 0x281e173854b0c01 0xfa507c2691461 0x6a45d8403f831a)) (q (w 0xf6c58d80e5188e 0x124a50dcb89158e 0x38022a1cd290a86 0xe72517c3030e9e) (w 0x15042ff439d86f2 0x19042a84a358c96 0x151c6944a378926 0x28d42f88a370922))) (q (q (w 0x17c634282e91c4e 0x28d617184910ab1 0x28d417585470935 0x17dc2f98b290c96) (w 0x17fa2f8c6850be2 0xdd46c84a358906 0x28fe1ce818d0742 0x126228bc2690a2d)) (q (w 0x63458a4a419762 0x2a3e1e584d0950f 0x380254ac1d115e5 0x152c5544a978606) (w 0x6a22a5c66114fe 0x36fa53fc0e501da 0xde45c0496d92da 0x10e621c88d29553))))) (q (q (q (q (w 0x1dfc566c6230f01 0xc346dc8de695a3 0x224c223877e95a7 0x126c62d849495af) (w 0x2bb63e482ed018a 0xbb40628a910add 0x31f45204a918f92 0x81c4644a4187b6)) (q (w 0x76469e4af79092 0x6e42084b158f92 0x1e9e15487a68823 0x1d0a281c503073d) (w 0xcd43f74b198cce 0xa341cf81b903a2 0x188c46643358612 0x2252591c8cb163f))) (q (q (w 0xf6c24c44a7894e 0x2d962de8b089677 0x3c0e180091bad 0x380c29e85f896d3) (w 0x13425bcc6550c16 0x126c1f9854916f6 0x2fdc6814b7b892a 0x126c1f984d096fb)) (q (w 0x289c24a44d1892a 0xbac0f58dd4944f 0xdac17c8d1505d2 0xc342f887ee9703) (w 0x2e162b28cbe8be3 0x286a5c7c1b7051a 0x2de45844a1b8b92 0x389a5d5c30d172f)))) (q (q (q (w 0x245d8c0130346 0xde400781c30e9e 0x124454d4bdd9872 0x1d0c2aa8be18056) (w 0x389c32585f30bea 0x744714856905d6 0x305e11d829697ef 0x2f764eb8bdd1575)) (q (w 0x2d0260dc5611a51 0x2dc2611c6cf05a6 0x379c0c58bdd03ee 0x164c67b418b9872) (w 0x30c61348bec9857 0x2c2418580df13d5 0x19845038ac293d7 0x7dc2a94a078562))) (q (q (w 0x6942c74c3783a2 0x158e3dd8562988f 0x17c45f5860d0999 0x17c65888c1b0cf2) (w 0x1822371c06f0dc5 0xde40758ca90c52 0x30ec08c83a102ae 0x133262dc1791b12)) (q (w 0x2fac56984830922 0x306c2b0867912ae 0x2e4c16d8beb8a52 0x317e2868b910fde) (w 0x10e63ed86230871 0xae44b482c50a05 0x24c38d800d0e2e 0x10e4281c06b048a))))))) (q (q (q (q (q (q (w 0x71469c815d158e 0x3ac17482eb133a 0x316c3a987d718be 0x1fbc5c98beb066a) (w 0x227a19ac50d1722 0x240424387db8c4a 0x1c5c0358969167e 0x98c08a851502b2)) (q (w 0x2f7c5868743192e 0xe9412e83a10696 0x74417580eb12fe 0x9140bc8b4717ee) (w 0x1a142fb8c3697d7 0x7445798beb18b7 0x5e41d28245168e 0x1e74518879e97d7))) (q (q (w 0x2fac0b7878d0f4a 0x34bc12e8bdf0d1e 0x98c28682eb01d6 0x4540ac806b0e86) (w 0x2bcc62d8b0d192e 0x2d1c0e88bf7074a 0x2fae0bc8245066a 0x300262fc5931a09)) (q (w 0xd6413485d7175a 0x2324461877b0f7a 0x1bc5074bad9082 0x200c3b187bf141f) (w 0x321a401c26309ce 0x30061038b3f149a 0x1df42cc8261033d 0x19cc29982bd0172)))) (q (q (q (w 0x19c4357832f148e 0x300412e839f0696 0x17a416a82071006 0x145a0cfc69704c6) (w 0x1dac3d6884309ce 0x5120cfc263033e 0x2bdc44b88cf00de 0x2eb40cf81458f06)) (q (w 0x1c3c4b489dd0eaa 0x98c28a87170e22 0x1e7c25188a084c3 0xe7c12e85d7057b) (w 0x27743aa86710696 0x282428987110e1e 0x156c2a282eb029a 0x180c286889b1aaa))) (q (q (w 0x98424e864d0a86 0x2f7c343874304c6 0x2fdc5a38beb0ea6 0x2eb2130c245066a) (w 0x145e461877b089e 0x14ce3b1844f0f7d 0x9822a1cd41113d 0x18cc33842618cbe)) (q (w 0x231c61884e706b2 0x2104461877b0f7a 0x1c444ee8717033e 0x98c28a870f0eaa) (w 0x145438b8969028a 0x12746a6414584c6 0x14341308afd028a 0x2fac3a98bdf066a))))) (q (q (q (q (w 0x67e08a8978828b 0x9863c684a31071 0x1eda2ccc5930de9 0x3002319c7850946) (w 0x1d8c3de87bf04d2 0x211c1348c5e8deb 0x1e343b588411086 0x876474821c8f7b)) (q (w 0x30ec1d28dad168d 0x51419a824502f2 0x379c611864a9007 0x1d8c61887be9187) (w 0x291c2f688ca91d3 0x1d5428b86710d5e 0x1c44387869713ba 0x139c1ac85110e2e))) (q (q (w 0x1e0c61888ce8a2f 0x1dac61888429413 0x145e4748a090a2e 0x113c3b084a30ee9) (w 0x19c43ad89330a26 0xaf431984e706b2 0x151c51b82611136 0x180c6118bff0a8a)) (q (w 0x156c28b849d0c9a 0x14a43a982451186 0x51419a880309f2 0x14ce29986f48a2f) (w 0x19c449c8c2b0ce5 0x27743aa853306b2 0x144438b87110e1e 0x1d4c3de8b230872)))) (q (q (q (w 0x235431188d28a67 0x140c6ce45338a66 0x267424c81c507b6 0x139c07582e905d6) (w 0x12743d48cdf1a5e 0x14343eb85170a66 0x51440184f90ea6 0x18746964145866a)) (q (w 0xcd60ab815b022a 0x233446389dd01dd 0x257431287110f02 0x9142d540ef8a2a) (w 0x3ac4ce83348a07 0x39c69645179b12 0x70a19acb31066a 0xcd41d28c3b0516))) (q (q (w 0xe760c1839d14fa 0x2e7c299c65f0bf5 0x16ae156802d05a6 0xe841d28285070e) (w 0x17ee0a2839d0306 0x18ce69681d9192d 0x34b2338c0e71685 0x18a401f467397f6)) (q (w 0x19c453e86fd0a2e 0x17ec0a281831b12 0x13341e18672807f 0x193432580eb0ace) (w 0xa141c382d31b02 0x2e643388af1074a 0x3ac16d46738306 0xe9414283871b02)))))) (q (q (q (q (q (w 0xfc33981830742 0xfe28681450bf6 0x51667780eb02b5 0x17ee5ee81eb16e1) (w 0x7be08481ef0079 0x2bc45b885fb1285 0xefc1e181ef0996 0x187469682ad1332)) (q (w 0x13c59882e905d6 0x5fc06c815702b6 0xf0c26581068bf7 0x145c15c82c7077e) (w 0x13c174861d1a5a 0x362406c815702b6 0x250a0c5c17f0316 0x62c1d083a5003e))) (q (q (w 0x7e06c817f0bf6 0xf0c1e0865f0a15 0x62e598839d1a5a 0x2e6469e86290df9) (w 0x62c0ab815b009e 0x56c027801f19a2 0xfc0bf80d902ae 0xb7c622401f8a1a)) (q (w 0x362400f81390352 0x197c54b403f82f2 0xb7c024814706f2 0xc0c08a815702b2) (w 0x62e0bc8d890616 0x62c01f80e70271 0x227a01fc01f02f2 0x3bc3ba88a1141e)))) (q (q (q (w 0x98c4ae897f0df2 0xfc3a98bdf15fa 0xc34185850d1a5e 0x3ac5c8803f803e) (w 0x13442a68a3481df 0xacc58582ed0936 0x14345c8803f1332 0x3bc00f830d0616)) (q (w 0x4e632f8c0881df 0x2e2401f40ef81de 0xe8a01fc0ef1722 0x2662077c2870b2e) (w 0x62e02780931602 0x28ba1ceca811331 0xc241868b0d0366 0x2fec69584cb8e8a))) (q (q (w 0x142e0c186710cbe 0xb6c01fc01f007e 0x135228bc01f061a 0x34e426883cb14ae) (w 0x3ac4ce87d715da 0x16f46bf85170b2f 0xe6c186830b0a1a 0x2a4228bc03f003e)) (q (w 0x1c5c4b4824d038a 0x129c38d826900de 0x14a4591843915a2 0xc2434387430b86) (w 0x5e428b82db01d6 0xc2c186803f02be 0x1bc4c945fb803e 0x2b44253871b04d2))))) (q (q (q (q (w 0x29040e28b230872 0x1a1433185290ade 0xb6c07583090bf6 0xfc0af81790a2e) (w 0x10e600f830b061a 0x3ac0ab818b02b5 0x9143eb82db0a2f 0x10e401f801f061a)) (q (w 0xb844e481b28873 0x26cc0a245fb81c2 0xfc00f830d05b6 0x225200fc4390306) (w 0x1dfa01fc78100de 0x2240ae42238446 0x572339c1290873 0x76464582ed067a))) (q (q (w 0x1bd633387ee867b 0x29238dc5bb17b5 0x197c2fc40a58036 0x1ea61228a448eb7) (w 0x37da3dec0db18d1 0x16f456c480381b2 0x23a60ba86b49187 0x23f2452c28b1149)) (q (w 0x446e248fd8792 0x250e3308a9e9273 0x83248dc5cb1235 0x5d4069420d8b7a) (w 0x28260bb8a7c81a7 0x2b72507c3071b71 0xefc6a74a2f8b86 0x28de0dc8dea946b)))) (q (q (q (w 0x37ca520c31b1bd9 0x172c38c4a458b96 0x29f61e48bca8e33 0x186a548c52f1719) (w 0x39c2fd461b8cb6 0x15e60df85788bf7 0xcfa54fc30d1bcd 0x1a1419e433f8cb6)) (q (w 0xde6bf8036867b 0x10fa49cc0151271 0x61c5444ad98b8a 0x28d61e48a349513) (w 0x15e253ec3f914f9 0x5ac57145798512 0x2b8e2de8be895bb 0x55c19e81291331))) (q (q (w 0x10b219ec0eb18ca 0x27f400f4b01888e 0x11de1e3847693fb 0x7e00f866713f9) (w 0x2a324efc0eb13bd 0x365a3a0c741045e 0x3c31949fd81ce 0x2c36669801e951b)) (q (w 0x1daa11ac23505e1 0x301a598c843101a 0xe9424e8d2f01b2 0x2eb61868410971b) (w 0x2a360e18aad1519 0x1bc21685730491 0x1854266890f106e 0x25a44da864b0ca2)))))))) (q (q (q (q (q (q (q (w 0x30c438b870d0ab6 0x1dac5988a9d089e 0x92628688411086 0x81c1118629113d) (w 0x1c5c4b48247049a 0x1332598c2630a2a 0x2cc25e5c6510c2a 0x5fc0c182491016)) (q (w 0x2ffc0e280650a52 0x2a341bd839f04ba 0xc344eb8b0d175a 0x1dd2124c01f05b6) (w 0x175c227877f0c52 0x81c12388e70e6a 0xaf46aa855b0a86 0xe7c12e824904c2))) (q (q (w 0x2ffc0e28a8d06f6 0x60c18689d70a1a 0xb6c5d6806502fe 0x35d2124c01f161a) (w 0x922130c3770d9e 0x9140c1826109f2 0x92600f82db00ca 0xdec5ff81eb1519)) (q (w 0x2bc41d283770a87 0x922546c30d13ae 0x2c3416d8a8d02be 0xac44f64249803e) (w 0x2a3632a836b13db 0xfc03786250ee9 0x17d42aa4b0d8df2 0xe7c68181f71663)))) (q (q (q (w 0x231a5d6c1b70caa 0x2eb41a586af0fb6 0x1be4586842f07a6 0x1e023edc29f12fe) (w 0x36fa5d6c7750c4a 0x9a448048e191c2 0x2fa644f88a117bb 0x18944668bdd118d)) (q (w 0x25fc5868bad17d2 0x145438b896917bb 0x2fa632a874304c6 0x924546818302be) (w 0x14340bf8d2f003e 0x7c5b28248951b 0x2a361248bdf151a 0x2a345b2c30d16f1))) (q (q (w 0x2a3600f82491612 0xe8c67c822f043d 0x87e32a836b13aa 0x103620686ed0d71) (w 0x924546821f17d1 0x2e3210fc245003e 0x34c235ccd2f0616 0xc0c70846ed8516)) (q (w 0x1d4c0f58e5096f3 0x2e3638483a5168e 0xa5c5f4c23918dd 0xc2c3a9837d0746) (w 0x1ae410f8b8d0612 0x91400f8a8d0a1a 0x7c12486550fde 0x1d6437688e0843f))))) (q (q (q (q (w 0x7c5468b79043e 0x2c245b2824917be 0x295a10fc01f0492 0x289c30d867f083e) (w 0xdac17c826101d6 0xdac32d89ed0cb6 0x2b1c67a42498306 0xbe615c800d018a)) (q (w 0x1d9c126806f094d 0x30c438b855b12d2 0x2c8c5688269153a 0x1f5c17c82ed038a) (w 0x57c246893901d6 0x924294818304c2 0x3044122801f043e 0x2dea124c21f01d6))) (q (q (w 0x14340bf86b981d6 0x7c10f82491612 0x1fba124c01f1b4a 0x36bc12449ed8cb6) (w 0x4b43a04249803e 0x1d060758d671702 0x1d0415c800705f1 0xc34174848d1272)) (q (w 0x60c032826101d6 0x914124830d172e 0x25da124c21f003e 0xe841d1823b19de) (w 0x2de41b5861b18ca 0x13441e7801285f3 0x2e643ac86ed0616 0xbe43eb8b150316)))) (q (q (q (w 0x56c0278b79091a 0x26620c5c0eb02ae 0x56c0278b990c3a 0xe7217cc0eb02ae) (w 0x3ac0ab815b009e 0x62c5bd8b08873b 0x36bc17c830b01d6 0x87c12482f9061a)) (q (w 0x7e122850d003e 0x26ba0c5c5931155 0x61c4ba421f8b7e 0x9a46f14249803e) (w 0x1fbc3a188a1110e 0x1b1a268cbdf113e 0x17c445688d715fa 0x2f7c455818302fe))) (q (q (w 0xc341228a071076 0x18a44578bab1166 0x61c124801f1132 0x17c65cc86328493) (w 0x1f8230dc411168d 0x2af429047419412 0x147425f8b9c910f 0x226431488ae897f)) (q (w 0x2ec24ccc01f12ef 0x70c4e18009001e 0x275c31883651216 0x2a7a485c237061a) (w 0x28fa546c1b903ee 0xe1c5ff80090026 0x342c02d8a76947f 0x275c4338bcf1aee)))))) (q (q (q (q (q (w 0xc3432684bd0ca6 0x159c17489990c52 0x28fc16282d30c96 0x275c11b890b168e) (w 0x9241d28a8d15e2 0x16e16d8245061a 0x1bf46858db11531 0x12f45cc805b10fa)) (q (w 0x192c32681d90ace 0x2d1c51f82d3005a 0x275c12289990ca6 0x2a34578890b046e) (w 0xb6c124830d074a 0xc34169867880b7 0x26642b08a9e9333 0x92416d8af100b6))) (q (q (w 0x245c5a48a3880b7 0x2a7e1118900947f 0x2bc41d2836b0a85 0x2de416d830d13ae) (w 0xe8202dc24900b6 0x2a5a2a1c2490612 0xac433089d5045e 0x14b62968ce895a3)) (q (w 0x2c34591c4491461 0x2d2657e8b0d8df2 0x2f7c4ae897f113e 0x2d244634b65975a) (w 0x25744bf8b650c4a 0xa144d48bad17be 0x974181854311c2 0x9241d083a315a2)))) (q (q (q (w 0xa1c4704ad180b6 0x2b441d083a30606 0x121a2a1c2490a86 0x1cd419584d10c4a) (w 0x2f7436288e7127e 0x2bcc14f8c5b0e86 0x91437681eb175a 0x16ac470448792fe)) (q (w 0xd2c124895d090e 0x150c1ca8a07046e 0xe5602d8bdf00b6 0xac43308367152d) (w 0x13444778bdc86cf 0x197c2858bad0e86 0x2c345d6448792ba 0x231c32f850b0e86))) (q (q (w 0x25744bf84870c4a 0x9a42858bac890f 0xe941b389a9090e 0x16c2a18249072a) (w 0x16c5c8805b17be 0x24fc38287da86cf 0x2f7422486c50d92 0x26a45d687430df2)) (q (w 0xe941b581eb15e6 0x92418486ed0742 0xe5602d83670caa 0x27541d1822f0e55) (w 0x252a243cb7906d6 0x7c4ba88e109de 0xd9c1ca8b790caa 0x147a124c24900b6))))) (q (q (q (q (w 0x2f7c124439589de 0xd9c58485bd00b6 0x171c4cd405b80b6 0x172c2b741cd839a) (w 0x128441d424983aa 0x272438c43679072 0xe82268c1d50b96 0x14d46e986cd0606)) (q (w 0x142e13982790492 0x2c22a1c5c713fd 0x16ae16d805b17de 0x172c1d18d491959) (w 0x330a2e3c50b03aa 0x1472395c9fd1b16 0x235c45647db89e2 0x22c241cc183030e))) (q (q (w 0x6443ed48ef830e 0x1ac07589168323 0x1b662c886d89337 0x22ba030c1b900c1) (w 0x61c00f89ff8c46 0x61c4594a978162 0xc2461b871895a3 0x75412485cb1392)) (q (w 0x2bce4e68529152e 0x1042586c2691645 0x35a41244b498612 0x2d2454b8b659ab2) (w 0x38e42654a9795e6 0x3b407286011ba6 0x152c54a87a7140e 0x2b0c15886610b96)))) (q (q (q (w 0x286c36344cb97be 0x22b4454883b1156 0x2f7c0c381831072 0x2a5c26580b1003e) (w 0x2c400f8ad10b56 0x17dc13c856e8a97 0x7544e482e70e32 0x29fc17647a78b96)) (q (w 0xe6c1248d490bee 0x7542e587a70612 0x16ac54b854b1ab2 0x20e62d589df0a97) (w 0x55c28b81270289 0x297a503c7d701d6 0x281a50dc465133a 0x20e641c85ab0a96))) (q (q (w 0x126c2a689090bfd 0x34f46638b0b0566 0x55c0ad804f1502 0xbe617c848d01d6) (w 0x20e62a585ab1072 0x95419b823113f5 0x172c28583a50746 0x152c41c81d51ab2)) (q (w 0x56c5408d3c866f 0x3ac6c48157022a 0x1b1c455450b891a 0x152c28546c79076) (w 0x1c6219bc3370b56 0x2d94285c30904f2 0x152e2e581d51392 0x171c1cd8d4914fd))))))) (q (q (q (q (q (q (w 0x17dc26587a705da 0x61c4ef45c78a4e 0x204400f88ee8bef 0x17dc50347a7866e) (w 0x20e63eb85168bef 0x22c42d587a70bed 0x17de19b8811003e 0x2c3422089491129)) (q (w 0x1e9e134899b1462 0x1e9c3c0819705f1 0x23345ef88c7108e 0x204400f88b111aa) (w 0x16ac2fb84cb066e 0x15bc2e3854b05f3 0x7546ac85cb0a16 0x16ac19b888105f2))) (q (q (w 0x16aa19bc6f505f3 0x2c400f88a90b2e 0xcde19b818702fe 0x1fbc38d85290679) (w 0xbe42d58337140e 0x18219bc2f91722 0x61c576433d8612 0x8c41d1872b01d6)) (q (w 0xc0c1858cb5041e 0x27246a4850b0e32 0x17046bf81d5197a 0x16ac17c83370502) (w 0x36fc25083bc85f3 0x9e41d2430b8fba 0xef61e98aea866f 0x22c2265c06f1201)))) (q (q (q (w 0x152e058801f13fe 0x152c58489eb0d71 0x152e17c80b100b6 0xe8419f8309090d) (w 0xcfe5bc836b0746 0x25b2243c1870a95 0x16c5bc88390eb2 0x152e5a482f90162)) (q (w 0x152a2cbc37b1c79 0xbe46d28487067e 0xe744f08cc6867f 0x16c19f8b0901d6) (w 0x16e17c84870162 0x359c294833d0491 0x369402d85cb1612 0x16e17c8daf05f2))) (q (q (w 0x1c6415782a91955 0x27f2154c1d505ce 0x5bc3b6433d8436 0x20c40b8878c867f) (w 0x121e0bb8bf0873b 0x26122a5c9331ac9 0x6a455545ab82fa 0x17de0408aca8b8f)) (q (w 0x47a35cc0831805 0xd1e32d834706e6 0x57237ac0810331 0x85408f471b80ee) (w 0xd2c506411f868e 0x8561a483450402 0x23c21a2cc810721 0x2ef42eb43478dd6))))) (q (q (q (q (w 0x1c5c31d83468693 0xd1e13385150692 0x18f42eb869511e1 0x1e3a31dc2670c72) (w 0x49c3e9433f867e 0x45406c87848c7b 0x1e9e070899e8e57 0x2422408c65918b1)) (q (w 0x20e630085ff0caa 0x2e52466c1751b41 0xd4419746058c0a 0x10de229843691df) (w 0x24260b981710ec1 0x1db24b6c16b0e29 0x132626487af02d2 0x1aba4cdcb9f0fad))) (q (q (w 0x3b41ee499f853e 0x10e6095843893bf 0x38ca066c0cd0291 0xebc24949e18966) (w 0xbb406c832693d7 0x6c40d181a71a5a 0x29f423949fb836a 0x281e062890493ff)) (q (w 0x27ec1df83af11bd 0x10ea3a2c1a90e8a 0x106c5b34a318112 0x36aa52fc4b314ba) (w 0x93c2084a7f8cc6 0x2a5e66e84d6952b 0x1552555c1450a2d 0x22041e84acb838a)))) (q (q (q (w 0x2b4625984b1117e 0x3122575c06f1619 0x59c3b04aed825a 0x2bce0748b428ec3) (w 0x1d8a586ca690865 0x12523b1c16302da 0x1d843c24b4381c6 0x1df40b6879e8ec3)) (q (w 0x68c0d8856e96cb 0x2d9e0d48c468363 0x291a5bdc23900d1 0x27ac6384b8186be) (w 0xc8c4eb4b8d8926 0x20a25cbc1c10376 0x2e7640e87691a46 0x354a5d5c5611649))) (q (q (w 0x158470a8bb183d6 0xc8c3284bbd9c12 0x2c0c57a85610c32 0x199c5764bdd8b7a) (w 0x2fae09586fc95db 0xbd45ae4bf789aa 0x35c66d4c0184e2 0x1da460c8814980f)) (q (w 0xec400a8c529857 0x31260948a98988f 0x209a3b0c7630ec1 0x5cc3b94c598c4e) (w 0x291a62dc889109e 0x9c45934b3d967a 0x43e087824c964f 0x293262ccc59118d)))))) (q (q (q (q (q (w 0x5b43bb4b3d967a 0x3402484c9090f2e 0x10643b24c5f851a 0x319e2b68bd28ecb) (w 0x17e23a5c0c30e95 0x34022fcc6490a7e 0x22b2536c31d14da 0x1a6438f418b8316)) (q (w 0xcde18d83368d33 0x214a38fc46b0a41 0x1c7a19fc909067e 0x1d7c690471f832e) (w 0x23ce479885898d3 0x2e1237fc4450dfd 0x1e1a5c2c5bd036e 0x27dc5234c6d9412))) (q (q (w 0x172c0e7829493ef 0xf840eb8558839f 0x172c4fa41d78b96 0x62e0c588b2852b) (w 0x102a4fac627117d 0x1482205c17105ea 0x31c62358c6f830a 0x1bd60ab86f502b9)) (q (w 0x27521c2cdd30709 0x23424eaca4300a6 0x20b263cc6270c56 0x320663c882b0c46) (w 0xd8a5f3c02317cd 0xc346d34c8783e6 0x2ff42b68bf29913 0x1940dc856d063a)))) (q (q (q (w 0x2ff615689c297e7 0x2a7a64dc4b30925 0x232c40788c504d2 0x16f42e585c30b92) (w 0x8ac5484a9f812a 0x1a2264ec5d70baa 0x180c328866d0736 0x194581856111a6)) (q (w 0x24cc2898dc68737 0x9a40af85d70e7a 0x23141ac8a468cdb 0x199c33188d3108a) (w 0x1a262e58d59135e 0x32a62b98cf11189 0x92c2ea855b038a 0x203c134866d049a))) (q (q (w 0x19b60bc87c10d12 0x16f42b08a7f0d0d 0x10bc1e9866d1196 0x2b02336cc79085a) (w 0xe6c1408cbf095e 0x26bc33188cb0ac2 0x2c42e58d590d12 0x38b443e866d0446)) (q (w 0x1f04449809518f2 0x2cb4126439b82f2 0x24440782690692 0x5bc47b871712d2) (w 0x1e8422a88cb0efe 0x12ec39188af086e 0x22f424e84b3095e 0xf6c2e48c7910fa))))) (q (q (q (q (w 0x294403589490882 0x10de7168b1b1c5a 0x115663c88f91c59 0x4245a380a316e1) (w 0x12ec06d817f140a 0x26bc46940a3863e 0x356247bc4e70213 0x2d6c1c64a7f8cb6)) (q (w 0x193432482ef0ab6 0x7745e04ac184ce 0xc8a0eec3230de6 0x2d2c3e046f3859e) (w 0x1c5c68884dd09ce 0x1dfa596c4371126 0x1f04138811703ce 0x2efc55b8393108a))) (q (q (w 0x79e22a87a105ea 0x56c07480e30df9 0x2faa5adc1791b32 0x56c0ac80e901c6) (w 0x1dfa5e0ce2d16e3 0x1d545e081830736 0x144c388870f13ba 0x216c5ad87c109ce)) (q (w 0x2cb4375896903ce 0x224c222806b1c5a 0x2b3c3e0439b886e 0x19646ac4acf89ce) (w 0x346c0ee8650965b 0x14542c8849d0952 0x2774499855b0712 0x2d7426e84e109ca)))) (q (q (q (w 0x99c20586e70dd2 0x1f0442d82f518fe 0x21ec45d81770306 0x11543d0862705aa) (w 0x31e421b8893088a 0x2cb44078b7103bb 0x300442d440b9c5a 0x138659680b08953)) (q (w 0xe6c469840b0446 0x14821cdc06b086e 0x12a40c38b0f13fe 0x356432c851b0ab6) (w 0x254224806f0162 0x1e8421b8893117a 0x22bc25985cf08aa 0x102e7168c790736))) (q (q (w 0x6146388a690a39 0x22bc259840b0efe 0x31e443e88bd0736 0x60c5b8439b9c5a) (w 0x38b446981e710b6 0xe6c38386eb00d6 0x172c05841e78efe 0x34440ee88f70817)) (q (w 0x6140bb88af0f82 0x224c71681e716e2 0x26d4386806b086e 0x2f620eec77f0736) (w 0x137427388af0966 0x1f0459688d30d12 0x2c4593885b16b6 0x1bac3aa81dd00de))))))))) (q (q (q (q (q (q (q (q (w 0x1ac1cd87070e06 0x1e8421b889318f2 0x2fda0eece2d08aa 0x2dc454089b309ba) (w 0x190c2aa41e79c5a 0xe8c1d08b7d147a 0x240412e8d008737 0xdac1bd88450b52)) (q (w 0x31e416a88bd06ee 0x12a432c839a8953 0xf4c4078b3d11a6 0x27743aa842f0d12) (w 0x1c443878969136a 0x111468887170e1a 0x7742e784371126 0x23142948b7103ce))) (q (q (w 0x31e416a8e2d09f2 0x147453e8a6883cf 0xa8e25985210546 0x21f445e81e7115e) (w 0x51a0f3cc791c5a 0x2e2c11c81191366 0x22f451b85a906f2 0x3994716845505aa)) (q (w 0xe6e63c81e70f82 0x2e2c18e8be90b51 0x39941cd837d0e12 0xb5445e81e70f82) (w 0x1d5433641e798f2 0x1c3c4b489b513ba 0x344438b870d0e22 0x376c3bf81dd1126)))) (q (q (q (w 0x61c45784370306 0x24044c88514863b 0x4b424c8845093a 0x10bc1e984d9029a) (w 0xe6e71684371126 0x175442285911665 0x26d44b48735153e 0x203c134839b0e0e)) (q (w 0x23dc46986850b96 0x231418e84dd09ce 0x1dfc6ed88af09f2 0x5e40c181870f82) (w 0x79e0ee843703ce 0x2dc462b81771389 0x2c9c058877f0102 0xbd47168c7f071e))) (q (q (w 0x11543d081e710b6 0x14541de8e2c83cf 0x26d421786e91266 0x10dc44981e70dc2) (w 0x326c457431d83ba 0x31e421783d3063a 0x77471684371126 0x7760f386e1136a)) (q (w 0x111445784b318dd 0x77444984411bb6 0x77663c8e2d086e 0x22bc3e084b30fb5) (w 0x79e0af817102c6 0x57c43e88bd0545 0xa8e63c8e2d03ba 0x39944718a870b51))))) (q (q (q (q (w 0x5bc0b2877f0f82 0x79c42d82a3115e 0xb5463c88bd03ba 0x77671684550f42) (w 0x32fc23881930e51 0x2db414085e5121a 0x15842de85291c12 0x38b45f9866300ca)) (q (w 0x774465843705aa 0x31ea0f3c50d18f2 0x75c2a98ae31a72 0x199c29488451c12) (w 0x158443e88d309f2 0x1a1c0f3885b02e2 0x77446582d50b7a 0x11543d08e2d18f2))) (q (q (w 0x232c2de86870cb2 0x36bc46541e783ba 0x2ec468442a383ba 0xc762b085bd0cca) (w 0x13e429482951779 0x16f463c81e70546 0x79e16a81dd1196 0x185419181f319c1)) (q (w 0x345a151c2cf00ca 0x2f740f985290afe 0x2e940c386870646 0xb3c1518bb314ce) (w 0x22bc2598b030842 0x232c2de856103ce 0x31e4716845503ba 0x77643e88bd05aa)))) (q (q (q (w 0x79e2a98b5515fd 0x93421781c50e71 0xe4c37088e7136a 0x203c3bf822302da) (w 0x97413b82890882 0x14a42d28d17163a 0x28ec3d0889303ce 0xbbc167831306c6)) (q (w 0x319c5da8bb310b6 0x22f460d86511606 0x16f40ee882b10fa 0x29c5fa41e78ac2) (w 0x230c11d843b0a3e 0x2c74582891b1756 0x12f4231852919c2 0x79c2598a61176e))) (q (q (w 0x774415887d117a 0x16520f3c5610b7a 0x16bc58e42a388c6 0x319c30a836314f2) (w 0x2f141518a611606 0x21f445e856103ce 0x2c20f3c1dd1056 0xa8e177825d0e32)) (q (w 0x234c191c65b0e85 0x1f041af89c50737 0x388c151838e877b 0x36546e042a38722) (w 0x34ec3264437845e 0xac1f14455860e 0xc440e784c318ba 0xdac48541cf97aa)))))) (q (q (q (q (q (w 0xe6618683990c36 0x20ac231c4b319c5 0x88c407449983ba 0x14a44da891b085e) (w 0x146c1c98da50dc2 0x22f404a844904e2 0x216c44981e71196 0x20ac32882ef1a52)) (q (w 0x19c41f144a983ba 0x12a2272c18518e2 0xf4c272877f02da 0x1e84694885b0932) (w 0x77441586510626 0x14a4565824c8953 0x146c3708da511ce 0x2540b689e900de))) (q (q (w 0x147427e8bae812b 0x2543bf818518e2 0x12a44de880f04ce 0x216c17783130f42) (w 0x21f445e8d290ca2 0x77441581e71196 0xd7c56040959126 0x2ca446987c110b6)) (q (w 0x203c22084fd183a 0x240c290851d0ffe 0x232c43e88bd030a 0x159c0ee882b03ce) (w 0x2d740b687a08953 0x77441582ef0626 0x88c36544e584e2 0xbac62e81c5101e)))) (q (q (q (w 0x774415827109ca 0x2ca2272cddb0efe 0x139442d81870ffe 0x21f404a855b0952) (w 0x77441581e71196 0x216c0ec8a3e812b 0x347c27282eb18ba 0x20ac0f388cb0ab6)) (q (w 0x17c2254c09503ba 0x28e448b851b809e 0x1a022bfc187061a 0x14a41a58b250d0a) (w 0x369427e85b31362 0x203c30f83630446 0x317432581c503a2 0x2984261849905d6))) (q (q (w 0x9c42548a0f117a 0x216c0b681e71196 0x21f40ee882b0afe 0x25426387a10efe) (w 0x203c111824c8b2b 0x77441581c503aa 0x10b41e98ca88b53 0x224c111824b085e)) (q (w 0x34243eb45b38b52 0x172c4de86871536 0x17542d485b30162 0x1b9c47389b513ba) (w 0x165417783930dc2 0x376c254827102da 0x12640f388cb0efe 0x216c04a84c70f42))))) (q (q (q (q (w 0x21f40ee882b0afe 0x331c0e289b08953 0x234c0b186fd06be 0x1f04035807704ce) (w 0x2cac0ad880f1012 0x614481867108ca 0x1e842bf885b0952 0x22f404a84c714c2)) (q (w 0x232c0ee882b10fa 0x6145fd409583ce 0x20ac07380e10dfa 0x156c2d944a983ba) (w 0x26d44ee8d230baa 0x224c37086e711ce 0x15fe3bf82711bb6 0x144024836d028d))) (q (q (w 0x1f040948c2f02f6 0x3645e1835f108a 0xd2c07380e10dfa 0x19043428afe86db) (w 0x2a0c20d86830d02 0x34dc1fd83d109fa 0x2a6c2aa43fb9012 0x47c171856917aa)) (q (w 0x5344e2865b042a 0x369429483fb02f6 0xbbc1a5836d11a6 0x88c2bf83931c46) (w 0x1bf424c887d117a 0x232c13880e701c2 0x12a43bf816d03ce 0x20ac04a80d90f42)))) (q (q (q (w 0x278c64f411f83ba 0x7540e780871a92 0x12a408f80b10b96 0x1bf424c81e70716) (w 0x20ac04a80e701c2 0x2fec1cc411f83ba 0xc3457883a50d9a 0x1bf408f885b030e)) (q (w 0x22f404a80e701c2 0x2560ee882b03ce 0xe64721845f1591 0xe942f886cd0112) (w 0x22f40c3830d15e2 0x56a08fc5c910fa 0x2540c280830952 0x39c0708bea842b))) (q (q (w 0x774415815b02b2 0x1d8c1de89b08447 0x331c6c487a1038a 0x203c2f886fd0626) (w 0x1ac0488089011e 0x1dfc138887d0446 0x25408f885b042a 0x79c46581dd1056)) (q (w 0xa9c20388c48447 0xbac23482ef108a 0x203c37e89b1038a 0x2440448151011e) (w 0x20ac3f6887b00d6 0x312c1b6c15f03ba 0x9c4111817b077a 0x216c46582150efe))))))) (q (q (q (q (q (q (w 0x77441581e7023e 0x14a42ac4399812a 0x7641ef89cd07f7 0x327a234c5c90fae) (w 0x10de0ea8d49086e 0x12662eb84411461 0xd12254c4070129 0x23142a98207038a)) (q (w 0x12642ad84a90a52 0x57c1c886e713ba 0xe6437e8437101e 0x5ec1de836d08d2) (w 0x232c3bf82710446 0x172408f821510b6 0x20ac0f380950e86 0x2c64422411f83ba))) (q (q (w 0x2b1a04ac095023e 0x774415811f81d6 0x177a0f3c09505b6 0x16f43f78e151ada) (w 0x333c6ca891a842b 0x15fc05885cb1ab2 0x7ec0f982151196 0xbac0f3805b10b6)) (q (w 0x20ac04a82db01d6 0x12d424a422383ba 0x61401989b086db 0x7140ea85a9101e) (w 0x20ac075805b10b6 0x79c04a82db03ba 0x61466381448067 0xb0c11183268733)))) (q (q (q (w 0xcc176839905d6 0xbfc1c986e111ce 0x216c075836d0f42 0x77441582db00b6) (w 0x33ba019c09511a2 0x55c3bf87c10226 0x57c0b6816302b6 0x216c1b687a10066)) (q (w 0x77441580eb00b6 0x32d2019c09505b6 0x85453182c30aca 0x7546f8836d05da) (w 0x99446580b10b7a 0x16c42d88bd04e2 0xb6c0ee882b01d6 0x232a10ac25d012a))) (q (q (w 0x12b42a7854719c2 0x203c24a849b04ce 0x8543bf89030732 0x216c43e88bd04ba) (w 0x77441580eb00b6 0x271210ac09505b6 0x6140a28d8918ca 0x331c0ea85168447)) (q (w 0x4b458a436d800e 0x56c0ab804f06da 0xcc11180eb010a 0xb6c02d885b042a) (w 0x2160ee882b012a 0x203c3f7857f1195 0x234c1c98a7f0cb6 0x27143d0835f05fe))))) (q (q (q (q (w 0x57c0bd81810f82 0x8540198223010a 0x16c42d88d103ce 0x774415809505b6) (w 0x93c0e685288067 0xbb45318dd503e6 0x2160ea85cb18ba 0x216a03dc07b0879)) (q (w 0x774415801f04ce 0x108204ac033115e 0x73616d8d430626 0x2ffa0f3c5c90875) (w 0x8560ea82a908aa 0x57c325855b17d9 0x1b345ff8af10592 0xaa4173825d194e))) (q (q (w 0x21f445e81d50e32 0xcc457801f0162 0x774415885b061a 0x22f410a4223893a) (w 0x22bc00f80b110fa 0x20ac42d830d0066 0x216a10ac22303ba 0x88e0ee882b00b6)) (q (w 0xc3438c4215842a 0x85446582810446 0x21f442d801f0162 0xcc45781dd1056) (w 0x20ac43e8718842b 0x3174415422383ba 0x2ac0ac42a983ba 0x331452c8561053a)))) (q (q (q (w 0x8bc029891b052a 0x21c3a3825b0a52 0x39c37e85cb03aa 0xe2c15480eb01c2) (w 0x88c0ee882b042a 0xa5632384948447 0xd8c17685cb0bf5 0x20ac1118311060e)) (q (w 0x327a154c1d503ba 0x84464f4399810e 0x88c188830706c6 0x84604381dd1056) (w 0x228a1dec2711195 0x145424e8d430b6e 0x1e9c070889315ae 0x88c18987a102e2))) (q (q (w 0xcc45781dd1056 0x24cc37089b5042a 0x20409386fd0dd2 0x10de108808d0dfa) (w 0x1dfa234c2af1bbd 0x9403f8cbd077a 0xd2c10784690dfa 0xe3c12e87c1108a)) (q (w 0x10dc1c98ab7177e 0xc44183836305de 0x88c18987a102e2 0xcc45781dd1056) (w 0x84459688d3042a 0x77464f882a804b 0xa7c1544025804a 0x2efc37086d30656)))))) (q (q (q (q (q (w 0x804107884506a6 0x2cb44698211004a 0xc44183836305de 0x88c18987a102e2) (w 0xcc45781dd1056 0x7cc0304025842a 0x946f882da80ff 0x20aa108c1dd1056)) (q (w 0x1452111c1dd01d6 0x1ba431c82a99266 0x5cc227839316ba 0x9dc13a88cb0efe) (w 0xbb40f982c306c6 0x97410882ef0446 0x85401988af04aa 0x7542e588d105b6))) (q (q (w 0x8460ee882b004a 0x234a111c22f190d 0xd4c0a4c1490a0e 0x2fc0628b77138a) (w 0x21143e485290656 0x83c10982330462 0x172c10a887d117a 0xbb414f82110402)) (q (w 0xef60ee882b03aa 0x110422285e11195 0x16041ed85151126 0x1e8429489bd0956) (w 0xd8c187824f03f6 0x1ba43698933077a 0xb6c01988af0dc2 0xb0c11185cb11a2)))) (q (q (q (w 0x940ea82eb05da 0xef610881dd1056 0xf645df8b6111a5 0x26f442289c50b02) (w 0x7ec04285291b2a 0x21f445e830f049e 0x172c10882db0716 0xbbc1de838f0696)) (q (w 0x20ac01281d505d6 0x522042c21503ba 0x2efc05f80c516ee 0x21143e489c50a52) (w 0xd8c10782130466 0xef41c7834b010a 0x172c10a887d117a 0xbb416182ef0422))) (q (q (w 0x77441581d505d6 0x5cc040877e810b 0xb0c1118259010a 0xcc45782eb05da) (w 0x20ac0ea85cb042a 0xb6c075821103ba 0x960ee882b004a 0x2161838d3b0cf1)) (q (w 0x77c17b835d1c7d 0x2544788e23048e 0x82423087c11196 0x8540ee87ed1176) (w 0x21120a4c025101e 0xbdc71f834f1626 0x27a41c8824703be 0x25a40a4877f04ca))))) (q (q (q (q (w 0x110428a87170dd6 0x7743f688bb12be 0x203c10a8033115e 0x8460298201004a) (w 0x84466284f90a51 0x1e8443e89fd01ce 0x228c01980d91a86 0x8460ee882b01d6)) (q (w 0x52412382650efd 0x145438b86eb12d2 0xcc457895f0882 0x804012880f042a) (w 0x122411a414980a6 0x345c33c8421041a 0x99404a877f1196 0x85401988bd04ba))) (q (q (w 0x83616d8025101e 0x158458e8bc50469 0x111456788cb11a6 0x1454288844115ae) (w 0x83412386c91266 0x350c0e881491126 0x14445182db0f42 0x22f44fe80eb01b2)) (q (w 0x203c01988af10fa 0xb840e28201004a 0x5260ee882b0422 0x20ac0b880d90f41) (w 0x85401988af03ba 0x77406c882a841b 0xbec1158e3e8423 0xe441c48223857e)))) (q (q (q (w 0x1bac4b489dd0726 0x111428a87170e22 0x16f444988cb012a 0x3ac4518d430b92) (w 0x8040a482110f42 0x77441587ed1176 0x203c10a8033115e 0xe420a4c20d004a)) (q (w 0x1bac4b483930446 0x1dc0f388928423 0x14543bf8441088a 0x88e01988af153a) (w 0x392403a869d0d75 0x92c40683890032 0xbec4b48211048e 0x234a03ac6eb0726))) (q (q (w 0x27146078129131e 0x85401988af0f82 0x16404d42118696 0x113c54883b90062) (w 0x28243bf40319862 0x1a6c10881330062 0xbec03a8227035e 0x27741c98391057e)) (q (w 0x1c5c38886eb0d46 0x1fb445d80950446 0x944078215115e 0x1043d08149041a) (w 0x189407080e70dfa 0xcc07588a31a86 0xc60ee882b01b2 0x22bc3e08c0f0211)))))))) (q (q (q (q (q (q (w 0xcc4518d43042a 0xc446585bd01b2 0x1060ee882b01d6 0x22bc2208a3115ad) (w 0xa4a03ac5bd0066 0x32842ab823b03a2 0x13344ed83f907e6 0xbbc33c84210906)) (q (w 0x145438b86eb0726 0x22bc0208a0900ea 0x83401282150716 0x350c07080e70dfa) (w 0x16f406c80331146 0xb6c01888cb0ac2 0x1060ee882b01d6 0xb842d085a5006d))) (q (q (w 0xf8c57f85570a52 0x17943bf846d08c2 0x10412e82651a2e 0xc446585bd0ac2) (w 0x21f407380eb05b6 0x203c10a81dd1056 0x77c1234031804a 0x1d62de83f68083)) (q (w 0x2f142948af906c5 0x2c742b085a10b5e 0x6be30a8b028293 0x77441581cd1145) (w 0xc424a849d0066 0xc424a41cd893a 0x1c5c37589e883bf 0x16c417785150efe)))) (q (q (q (w 0x52421081af0882 0x22f42de81df05b6 0x22bc0ee882b10fa 0x9440782150066) (w 0x8ec03a420d839a 0x5dc3f54211963a 0x27a45df877f108a 0x110428a87170dd6)) (q (w 0x2b740c987c10422 0x299c177848b06c6 0x319c5818bb3141e 0x22bc45e85610842) (w 0x9440782150066 0x7340ee882b0062 0xb6a106c20d11a6 0x836018820d092a))) (q (q (w 0x9ec37484430551 0x36bc4698ae31786 0x243459a825d1126 0x158439187ef0d62) (w 0x22ec43e88bd0c62 0x85401988af10f6 0x123410681cd03ba 0xa9c5d488c48447)) (q (w 0x1e843bf82ff04ca 0x1f040ab89f102ee 0x18d426e84e719ba 0x22bc3f6887b06a6) (w 0x9440782150066 0x77441587d70062 0x424422822311a2 0x5dc0ab41098b7a))))) (q (q (q (q (w 0x24f44684223822e 0x22bc1af84e70c6a 0x422119c2150066 0x104a084c5bd14d6) (w 0x1bac4b483930b52 0x22bc56b85150e2e 0x77441580310066 0x203c3bf8265039a)) (q (w 0xa6a154c215004a 0xd8c3e08211022e 0x234c18e89570466 0x1d0c63a89ed0a52) (w 0x20ac2b08a0f10fa 0x42416d803103ba 0x2eac5ed85288467 0x16f4106887d0466))) (q (q (w 0x1b72119c10905b6 0x155c0e883630512 0x21f45d58a9b0a52 0x15842de81dd1056) (w 0xa241b1429b85b6 0x158414d81531a4e 0x1b0433c415385b6 0x114c28a84830e2e)) (q (w 0x27cc33c429b8882 0x1d40a482110c3e 0x1dfc15482650536 0x283c11987d702a6) (w 0x16f408482db0ac2 0x21f445e81cd041a 0xcc45781dd1056 0x9440782150716)))) (q (q (q (w 0x2f0c2ce41098062 0x1cbc1dc8149840e 0x1ab45488e3f108a 0xafc0f4822b1b06) (w 0x25a41c9839105de 0x30c440687170dd6 0x1fb445d88bd153a 0xcc45781dd1056)) (q (w 0x232c04a8031042a 0x54e012880f0212 0xd8c55684390369 0xc4c17581d103b2) (w 0x20ac43e88bd1a86 0x736018803303ba 0x734106cb3b1145 0x18c40188153093a))) (q (q (w 0x271403589b0839b 0x2e645cd817502ba 0x232c04a82150572 0xba4012880f0212) (w 0x20ac01882eb038a 0x19cc37e423383ba 0xbac0ec823313b2 0x7744158d430626)) (q (w 0x26a119c0310066 0x8041f7824300ae 0x7a41a58e3f193a 0x27741c98391057e) (w 0x164437589690d46 0x30c440687170e22 0x15e112844f153a 0x15c24e82330419)))))) (q (q (q (q (w 0x22ec31881cd037a 0xcc45781dd0fda 0x203c46580950062 0x8541c582990efe) (w 0xd1a04dc0250212 0x1cd464e41cd8c76 0x16a41f581e911ce 0x20ac3f682eb09ca)) (q (w 0xafc177803103ba 0x26c2bf83910726 0x1dfc22781cd11a2 0x232c04a8033115e) (w 0x854012880f0212 0x26c02b81528137 0x1dfc14c844f039a 0x22bc0ee87ed1176))) (q (q (w 0x25410a838b0066 0x9440781091196 0x196c5e5867c80af 0xca4023859311a6) (w 0x9440780950066 0x52442287e50b22 0x1b44246830101e2 0xee435f862f0e62)) (q (w 0x1a3434986ab07ca 0xd2c1158e3f193a 0x175417782bf03d2 0x25a44ee83930722) (w 0x156c38b87110dd6 0x1fb445d83490a2a 0xcc45781dd1056 0x232c04a8031042a)))) (w 0x2344012880f0212 0x8f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,117660630597718),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,117660227911766),(15,106115153797167),(16,62871485144761566481203340),(18,16241778802),(22,103916131229862),(24,16241582194),(25,16242188402),(26,6789163015433541066887),(27,5111783787106347393113879137878188),(28,7822338328240803946633),(31,9150512881256066572303),(32,11142090152090762821673),(35,8928764626308776460320),(38,136902688039065),(43,133050571571232),(45,16644579511),(48,8929061902373466005673),(49,747787723374943879019815632943),(50,139104932995265),(51,544755278406032920444406988938),(54,673463562802440916150167601159),(56,76472970819354333076275345),(57,8412728728487013326993),(58,136905372598448),(61,8781587041620981850251),(63,8929061901823307538601),(66,1121528810648805542),(74,1089933789570146351),(81,75264487676546081145290905),(82,114910240563337),(88,1425454),(89,7121294492848293650486),(93,66498742218954119836795020),(99,123708548259985),(102,4462655056206179551408873255616652),(103,8781492448434473623694),(105,86321931640974),(110,101167351931015),(119,8892402627795620307104),(132,133057081131040),(135,91282681075957737871237134),(141,7896048723000072126550),(142,837755852756664378),(143,14430101687),(145,14765482141),(151,14765482131),(152,137453718954123),(156,1990795),(158,121508115734677),(159,66801121396443998319747208),(161,4624926718783162843926515575586956),(162,968374535937212561),(163,465519862336850895076083253388),(164,495504297567688632768814535452146192965664),(196,623997344747949569275357003930),(197,9298240005718076661856),(200,123709555220637),(201,136905372442797),(207,113810192179339),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(215,1139547611097399509),(216,614090803816393593364407206022),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(228,16309379242),(229,1324087979945549830),(230,36574175444396339576037408),(231,75263934269727417660989609),(235,124259243778183),(237,819750800968704134),(238,16241279031),(239,133055404236914),(243,13960339598),(247,4381495706021814894946548746158214),(248,8338896709048270700678),(254,106115221553297),(255,1121524412534620214),(260,113809990828177),(261,2150183021712667094620374800023562),(264,136905372598445),(266,16241279040),(270,837765199746654368),(271,16980517071),(272,1053944578930204810),(273,102814874517649),(276,76473745663674070997852354),(282,1067478468093370536),(286,75264044999732556069077149),(288,12986944725439260139545),(292,9150666048727602815144),(295,1071980968544755881),(304,76473413397076021429518480),(305,1080977169931051089),(317,122408351372412926619615298),(330,1121524414749810838),(332,1080969475564880016),(336,11585118260682304167978),(337,96721223730091791860858912),(338,133056477839526),(339,155186539079191546771280519075977541050402),(346,837769598330101906),(347,56826413423925238221193362),(348,1089973376486105234),(349,52174511276858908223245567086349860904),(350,8855401009271242760281),(352,16779157709),(363,37781330205429361757511722),(364,139104933011691),(365,16644980950),(370,75264635291046463315312792),(376,1026919682631098536),(377,9335016377732847435862),(380,138555109679287),(382,16779092082),(389,74961665921321318558793817),(400,136903694557337),(401,16980238523),(410,73449401707052269158244490),(411,869290946692645017),(414,8670843513588258529431),(415,1008911879848984609),(418,19647258394225192691089440),(419,299615645240530850851462701088),(420,34155991763778153507848224),(426,73451025250231382111993990),(427,119310904795302),(433,1089970077414260850),(435,8265105217604838694970),(438,968374535937220752),(439,810742502202146832),(447,23878683284360327426474001),(449,1135012671898730652),(450,76473745663674068514472104),(452,111225344855148633803726895),(458,139103322112160),(460,100617059385483),(461,1089984921827508338),(462,7084387477404552478753),(477,2434178864865653355518960026845218),(490,5132063721132041249219137427275970),(494,118211392749703),(497,963883583378350214),(500,279807093454708262015361998880),(506,8265136755452319170704),(509,1090001967412461734),(513,96768768688297),(515,1925327),(516,136903627710614),(517,1957934),(518,1328620169291456522),(520,1089973376754573481),(522,6491118844266153468700924303376398),(528,136905372663992),(530,15973810371),(537,1990876),(538,1076478522334298255),(553,8892357580805304344770),(554,1121515066753458342),(557,8412670175645416308881),(561,136904298913975),(564,6936818045461833425043),(570,1080987069898670224),(571,1008923428546789520),(572,594278926709731764407953981584),(575,9224430507025914871982),(579,824245053807550609),(591,8633913996085943459883),(594,1117015863091470423),(595,136355683876942),(607,72846193360509894789431449),(608,9187505488733100589209),(612,864776900026572833),(613,91277847339953085911261201),(615,9298240005716868702286),(616,101167352119471),(623,20771479611373918284407259527203119136),(624,2072622),(625,91282570287481671347724326),(628,307039356319737415769300418588),(634,1026942224498704541),(636,235),(638,9335079445721964413122),(641,623997346519066714172261089327),(643,9335079443521531822237),(645,873804442864312489),(653,7158165463546794827919),(658,138552827887740),(660,16242262243),(662,4206303533759142887458),(665,1099011915781652647),(673,16309379247),(677,15827815375332908326944),(686,109962371203209),(687,1621361843598065704),(689,810742502202245148),(695,9150666055327558205606),(699,707149264204210315),(700,75264524673627466696597649),(702,1080962878159519856),(705,1085496716772638891),(708,1121529913448792245),(710,137454793089194),(715,1139516820207960209),(716,309519165923789306921090285597),(719,1026919682966642856),(725,102814606057617),(728,8892357580805304238225),(730,1080994218401956012),(732,76171551088753261007356125),(739,8965959893568273334406),(760,873799495061864586),(763,96217536315537),(764,9224493567318718873799),(765,8781483445633735123082),(770,309521584070576447957808676896),(772,7896075762190894997590),(782,101167351849095),(783,1135041812513890484),(784,1135043461982617789),(793,873799495061749898),(795,15238136625741238329386),(797,36574175408367542557073440),(798,864776349868408896),(799,58337533795946528882434106),(802,9150639005135377129515),(807,75566645434563578895384714),(809,1121520015226888345),(824,100616052547719),(826,139104933011634),(827,76473782561672416254763189),(828,136905574195384),(829,8855491099955487432747),(837,12953297038),(839,41875550224941885146564326238527291406),(840,138555109589116),(842,3023169),(843,3547451),(844,2957581),(847,3481873),(848,3514641),(849,3547409),(850,10219946622982417875010),(851,3449113),(852,1139516820744831129),(854,14647165183078376472610),(855,11585037196439035723823),(857,1837534626315943990),(858,87971467567251),(859,117579178034163979120885800),(860,932345738918305937),(862,3350823),(865,616566985757479877998930313376),(867,38884462646547523806025379523173154863),(869,34155991687194967395319822),(871,1080963428250927248),(873,3383611),(874,75264044999732556740444320),(876,6936768500368373817357),(877,309519165923789295375412863002),(879,80273610948675),(881,264943046905883796468719206417),(885,3547457),(886,869295344739156113),(887,136351924568119),(888,136351925583930),(889,9039769388963176186008),(890,67706930236359245284180118),(891,80273610948709),(892,136353804828750),(893,869297544030847121),(894,1089951383434608754),(895,72542633411202530060918817),(896,3023183),(898,3514703),(900,139101174431901),(901,1080944184179867760),(905,136355549462640),(906,702641815480746012),(909,84672462856331),(911,1013428676904624273),(913,9187505488733838868674),(914,34156139382775536758947882),(915,3416427),(916,106115489964177),(917,6752206471942394576920),(921,1116972981198831736),(925,1053922586415644778),(928,8264848490437457002592),(929,2048207),(930,614090803816240464929762656390),(931,129204361674891),(932,1925340),(933,102266997989527),(934,7895891089862395871265),(935,1026919683100868776),(936,11806208973589243494429),(937,702645114417979425),(938,3416445),(939,1139548159443050557),(940,139101174341777),(941,16376553698),(943,3383659),(944,702645114417717281),(946,1085498366912733360),(947,127558517186767),(963,684627416971264024),(964,1121529913650372809),(980,1080969473349263407),(990,118207634554904),(994,1134992872366907451),(995,9224218816399394660499),(996,8929061901822569136274),(998,819735405792378934),(1000,837749804301860922),(1001,864771402066083904),(1002,75566497644411818020651146),(1003,133053390708871),(1004,927840490828922958),(1005,123709554950301),(1006,963869287847886934),(1008,1008886590141939808),(1009,2312358119223893354409706884513798),(1010,101167351906343),(1011,16309297357),(1015,2048241),(1017,1139547609419415733),(1018,1135006073687965820),(1020,16443597013),(1025,100615448510488),(1026,5132068675008150652491811234914498),(1027,42041906585665561145588307915515166914),(1028,76473745596118426715701408),(1029,2072783),(1030,34156139337730741036646417),(1032,16979828890),(1033,1071980970021150855),(1039,9298239962829606887517),(1052,9150679559528766709938),(1079,76171219038350535755956428),(1091,68917073689727917956006041),(1101,9298122867041077305433),(1106,869293696008462448),(1121,132506319249577),(1126,100615851294873),(1131,8264925050529462878257),(1132,864786795631353905),(1133,12322934001327489499206),(1134,1026942225639678146),(1135,74962256325244460224544966),(1136,1117010367413059752),(1137,1121502421430018193),(1138,133606435258566),(1139,3383599),(1140,10537345171),(1141,111526358554691710335696904),(1142,1058448728514674830),(1143,11584848044703789326362),(1144,11806425149669892284448),(1145,8855301932278463569979),(1146,113810192146567),(1148,16711868569),(1149,16779018387),(1150,1135039612953829577),(1151,16644751542),(1152,11142315338119512449038),(1153,123706803404945),(1154,118209782169742),(1155,11806479192865622130736),(1156,1008889889078911009),(1157,76171513983568989845381297),(1159,136904365957321),(1160,76473782561672416254984396),(1161,2072733),(1162,2629947),(1163,123708011364494),(1164,1139543212648366288),(1165,127558516924591),(1166,68311392898444385069744174),(1167,1139548161390305458),(1168,139104396075234),(1169,76471679376098848704438396),(1170,1085473625350676640),(1171,118208238657678),(1172,118208238665881),(1173,1121527164267323593),(1174,720660613042978870),(1175,963850593868234838),(1176,6715272446999947296814),(1177,3514721),(1178,2892097),(1179,29319845686888028321480733),(1180,13087727702),(1181,136353804419100),(1182,616566981956874076480680198176),(1183,3416379),(1184,1134987379708313724),(1185,1099011914909311159),(1186,76169447916704787734986908),(1187,8412728729037776216258),(1188,14430109903),(1189,9335178522163108225184),(1190,16980222106),(1191,19647110820272602746191886),(1192,1008884938055467054),(1193,4888650044064862661540323073261762),(1194,64080595611984007657504902),(1196,139105000005852),(1197,7600761203479598972961),(1198,138555109851260),(1199,1071971074416402571),(1200,106115020226720),(1201,136353267761230),(1202,117660630564928),(1203,1013416031312617608),(1204,3547439),(1205,1139516820342284448),(1206,47153494035810483368894497),(1207,100617260753046),(1208,1139536064882999490),(1209,1121530462063755417),(1210,136354475982944),(1211,133055941099616),(1212,113810192154763),(1213,7121280982050149761170),(1214,14056981996249688064074),(1215,136353804664890),(1216,139105000005820),(1217,123709622239385),(1218,102815075868819),(1219,1139547611231617208),(1220,1126033512875180210),(1221,137455262802098),(1222,869295343665315976),(1224,2892079),(1225,1589797059895279630),(1226,29319845722916825407553568),(1227,864771402401169472),(1228,9187564022333110149301),(1229,130854367453319),(1230,14430003350),(1231,11585361481450796834863),(1232,136355683762240),(1233,136354475720800),(1234,133055269830720),(1235,1085473625686343855),(1236,136355549724784),(1237,1117024664621293736),(1238,133606502391978),(1239,2072814),(1240,19647258394225192422604814),(1241,14429716627),(1242,3383631),(1243,2892111),(1244,1139547611231748312),(1245,8929075414271926919334),(1246,127556637876399),(1247,1139543209829310624),(1248,114363102257294),(1249,6789212565475876470904),(1250,8929061886975671803965),(1251,16309379279),(1252,15973507238),(1253,47153494062834282639663137),(1255,9261351020069498773677),(1256,9334975834338937225364),(1257,1130538209128112274),(1258,9224466514930870706315),(1259,16711983288),(1262,3481969),(1263,118211393020039),(1264,136904567431383),(1266,94905289007684416478355482),(1267,1116994424628682904),(1268,11806208971939372072977),(1269,14497276099),(1270,16980517051),(1271,86321998798998),(1272,118208037339289),(1274,16644874295),(1275,13392899209596144156732),(1276,2048147),(1277,74960559017599351705911430),(1279,623997044361407779714067169424),(1280,1135037413930401964),(1281,1126002723596443802),(1282,118210453250190),(1283,968374537212289166),(1284,10537279627),(1285,75264524628598618993475744),(1286,19647258394225192691040270),(1287,1121523862846480534),(1288,1711502556964683836),(1289,123155705282656),(1290,71939720181062681064751242),(1291,19647258443765338347929626),(1292,76171218835662161023672476),(1293,8412728725739240865937),(1294,76473450479740094625972418),(1295,113810192121991),(1296,14020088509751603503133),(1297,9224444022773874122891),(1298,1532051),(1299,9150688575523980214422),(1300,32644945066126123295170586),(1301,1139548160517701813),(1302,1071960626908471438),(1303,8966176093292985958600),(1304,130855844044939),(1305,1139536063473664154),(1306,1085491218744606873),(1307,1135044011536949417),(1310,100067437764751),(1311,68009678281171655074119814),(1312,1013428676367556761),(1313,9224466514930870706330),(1314,75566239389998634444882090),(1315,14020088508102268911676),(1316,1121529914053034197),(1317,1990810),(1318,13577366650333239574576),(1319,130856313806990),(1320,14430101646),(1321,8412728729038313152706),(1322,7084252354570109820987),(1323,1026942225505419414),(1325,8855301946026721869968),(1326,8412728726839155589314),(1327,42041906568330773486056716407083245762),(1328,9187505493132019597506),(1329,1116998273120706712),(1330,7084387452663326171179),(1332,1026944424931295426),(1334,1121515067424448672),(1335,990879889489035403),(1336,1126030764498763819),(1337,14430101679),(1338,132506252337350),(1339,62871522186868501603516555),(1340,8892357587952331268290),(1341,9298280542513307254996),(1342,1135044011537080521),(1344,14429577351),(1346,9150598488137598763160),(1348,123708011339918),(1349,1094477526070542490),(1350,76171514204247570341306537),(1351,9150593986187239162008),(1352,36271648728982117673140258),(1353,123709823721632),(1354,8929296112644034846889),(1355,1126020867551584390),(1356,123705394077835),(1357,977398780709625990),(1358,12987016787981636993041),(1360,123707608735891),(1361,129206576603334),(1362,137454054252698),(1363,136905573990569),(1364,8412584596254762442891),(1365,7932924206095166226566),(1367,1013430876196315281),(1368,130855911104678),(1369,136904298913942),(1370,1139548161054572717),(1372,13356005721448725102666),(1373,869298094524833945),(1374,8412728726838417309849),(1375,16778748061),(1377,16309403835),(1378,1139544862452711644),(1379,14430101654),(1380,1071971074416271499),(1382,136349106462736),(1384,8302012232500166361208),(1385,76171514204269011489185942),(1386,29319698112943136233275424),(1388,129206509420686),(1389,869297544769020057),(1390,4612122915974116999197),(1391,911199133549191299056666550380),(1392,123709823844505),(1393,616566981956874076480680189984),(1394,14497276039),(1395,869298094524833937),(1396,1013416031648391321),(1397,37783101309046414865981457),(1398,106665245892768),(1399,1121520017039089872),(1400,1121502422705299616),(1401,118208238592135),(1402,1121527164267331753),(1403,9298212957725321977899),(1405,9224493566767821938869),(1406,1990863),(1407,71939646574251814482936002),(1408,12322861933837510909966),(1409,136905574195416),(1411,1139547611231781084),(1412,16980533486),(1413,118761685704851),(1414,1094500068877729986),(1415,123709555318977),(1416,16309428459),(1417,1532043),(1419,139104530301141),(1421,14497276111),(1422,136905372827856),(1423,136355548913776),(1424,87971333324939),(1425,2535581007247017824929279593553934),(1428,1121530462130938039),(1429,123708816728209),(1430,2072751),(1431,101167352135827),(1432,9039999098383769165990),(1434,132505581248717),(1435,16779018267),(1436,14429634695),(1437,118761685901462),(1439,1072111691360620170398830813226),(1440,1121502422705299632),(1441,14497276051),(1442,113811735707783),(1443,72542670448848202592682128),(1444,1089977225179488425),(1445,1802397),(1446,1445724207648178236),(1447,1117015867454570701),(1448,1094477526137757862),(1449,869298094457725081),(1451,16779190479),(1452,29319845722916825407553565),(1454,34155991687204313848217632),(1455,130857454813223),(1457,2744641),(1458,8855121781696299016225),(1459,75566645434545984024690822),(1460,1026919682631073959),(1461,14020088509751939129436),(1463,1085473625686147217),(1465,1085498367919333575),(1466,1085498367919333552),(1467,130857051955366),(1468,1139516820879220896),(1469,918831641232777354),(1470,76473782561672416254722225),(1471,2072796),(1472,114852565058373786924490781),(1473,851282596369686674),(1474,1135039612953428137),(1475,1990749),(1476,14429905031),(1477,106115489988765),(1478,1026939476726415564),(1479,9298244511517399064745),(1480,1990897),(1481,1974507),(1482,37783211944482009621430304),(1483,1121522214183026840),(1484,101167351988371),(1486,911196412064095052748571549750),(1487,1990894),(1488,2048235),(1489,1802427),(1491,118761685917897),(1494,136353804320784),(1497,76171514204273961640632536),(1500,75264044999737504878420162),(1501,132505044328646),(1502,623997044324505298112630669486),(1503,11806479192865622130720),(1505,11806479192865622065184),(1506,1139547610493149365),(1507,10883876259756947619846),(1508,75566792796825545340256426),(1510,1121529912375042229),(1511,100615448510550),(1512,1139539913106366621),(1513,1121523865061089449),(1514,136903694672041),(1515,9335174030111171870889),(1516,123709823844545),(1519,1990891),(1520,119310837670039),(1521,7379494858986439647366),(1522,136905573720233),(1523,8781474434036232544391),(1527,1990831),(1528,100616052621459),(1529,1121529364297031849),(1532,11745362059),(1533,10738606219),(1534,73449032767664997121982584),(1535,8929061902373466046630),(1537,100616052613262),(1538,113810192122001),(1539,123705326944391),(1540,2048139),(1541,819740354131574838),(1542,819741454247182390),(1543,4612122915974116933661),(1544,14429634649),(1545,14430101651),(1546,9224430485583491883162),(1547,8855504605810728960144),(1548,309519165923712737481087778833),(1549,1121528812863496375),(1550,8412728729037172129949),(1551,11806208973589042167833),(1552,819754099772031030),(1553,616568195125877223662843969680),(1554,68917073725751215135105169),(1555,1139544862318485724),(1556,1071984269831037097),(1557,30908242657111673064529238687224348704),(1558,123705595478158),(1559,123707608768654),(1560,34155991763778151293124625),(1561,842273196279382070),(1562,106114684625049),(1563,1071980968410489001),(1564,106115020071065),(1565,106115221594269),(1566,6715258919705907961910),(1567,869296444452053046),(1568,9335079438574199300250),(1569,1360178899908419598),(1570,16309305522),(1571,1126033510593151158),(1572,123707608670347),(1574,1008891537675518010),(1575,8265109701964690702432),(1576,873796744135131270),(1577,9224466535821524517010),(1578,71939720181062681064857742),(1579,187),(1580,136355146809450),(1581,8265069192107898028065),(1582,101167352111254),(1583,1121528811319795872),(1584,1008890985369165867),(1585,11806208973588706598929),(1586,118210050654355),(1588,15237497052474294886447),(1589,124259244040358),(1590,5792962266562240233496),(1592,123709555286161),(1593,1094498966748709010),(1595,15369437304),(1598,15369691343),(1600,16644980918),(1601,1071984269093101734),(1602,11142189231282564939793),(1604,1121520015226888368),(1605,130857051480199),(1606,12617998506),(1607,139104933011682),(1608,84122774093878),(1609,963870386017198219),(1610,1925274),(1611,873799495061913738),(1612,1121528814340161702),(1615,100617059385486),(1617,13577312602188029493265),(1618,12987070831177165439005),(1621,564559297937638673671957897362),(1623,837768498281513018),(1624,96218006102151),(1625,10738671763),(1627,864790096045736000),(1628,58035339234529919429312576),(1629,864787345521631296),(1632,873797845257437327),(1633,8892204438074592379026),(1634,8781668110263102259334),(1635,100616455323795),(1636,1094505567106941094),(1637,1094505567107219622),(1638,1126002723596443818),(1640,10268844167),(1642,824250001341440142),(1643,118209245298823),(1644,1117024664621359272),(1645,123705327009934),(1646,118209782177926),(1649,14497276087),(1650,74961665934851357686300822),(1653,118208238690451),(1654,968374534997622918),(1655,968374534997680271),(1656,129208187142310),(1657,62266099870727869073277062),(1661,1139547611231781052),(1662,6715263404610951700495),(1663,55617118610871343442477204),(1664,1121502421899878560),(1665,76473782561672416254722220),(1667,1071980967940710535),(1669,8412728724089973784721),(1670,1071953480082710663),(1671,137453718708363),(1672,12987016787981905813536),(1673,8781704123665549222057),(1674,1139516821147680944),(1675,136905372827824),(1676,72846193360509896266252482),(1679,131957033476281),(1680,13355929156955920621615),(1681,13577312602188029632529),(1684,1121523865061171383),(1685,12282232979),(1686,7158165463545855164550),(1689,10067493003),(1690,1925295),(1691,1080981022584717456),(1692,106663836344454),(1695,15101173914),(1696,8634085116382599127127),(1697,8929233021562488823895),(1698,6973648476066569896075),(1699,1139516820946280621),(1700,1071953480082833547),(1701,16980467887),(1704,134156727967970),(1705,76171514199768713148104873),(1707,619028659481759488027248484486),(1708,2048175),(1709,8855364996965891448886),(1711,7121262966551994310710),(1712,68917073721255315042222240),(1713,4624946526731039330177480918401192),(1714,12987016787981637378080),(1716,16846307555),(1717,1008925627905581208),(1719,76472970819351583693226144),(1720,1139516820879220912),(1723,616567892451844588970341572791),(1724,4929100957977402469016370397888576),(1725,133605830877331),(1727,132507124932784),(1729,8412557571909225906326),(1730,106692315775975040330727453),(1731,309519165923789313519502458912),(1732,100616052646035),(1734,133602945056915),(1735,13356005721448725102634),(1737,7084252339176946802713),(1738,138004951490731),(1740,87971467477131),(1741,96218006134923),(1743,1139536063473336459),(1744,100616052621465),(1745,100616052646041),(1746,2072811),(1748,139104060407996),(1749,1090001967412740294),(1752,62871522186870151340761227),(1754,1121523863249158325),(1755,8265069165717538734161),(1757,101167352135855),(1761,309519165923789311318398599185),(1764,7158160958847051710598),(1766,16308854923),(1767,8892389086209204658342),(1769,124806650757288),(1770,8412557571359201657000),(1772,8412526040113757872262),(1774,130855844044995),(1778,824254950486007947),(1780,9298280542513306992820),(1783,9187577554575019221164),(1784,118209849516207),(1786,8633760842366491402264),(1790,1053941280395296874),(1793,1139547611231748280),(1796,9187564040474582171816),(1797,9187564040474582122543),(1798,16175194158),(1802,132506722255014),(1803,14430118089),(1804,106115489988753),(1805,16779018379),(1807,87971266158727),(1808,10738679943),(1809,11806425149670160719904),(1810,1621361843598065703),(1811,1121502422369714342),(1812,136903694753961),(1813,106115490054177),(1815,9187491965288492302489),(1817,16711983320),(1819,8302030247994227081244),(1823,50180385215554181418736295569766285346),(1825,123708011397262),(1827,64683435014631663279849558),(1828,91284746309640615218200616),(1835,96218006110353),(1841,1121529912375124149),(1842,136902151151773),(1845,68917073730263064254103705),(1846,1085473625216540847),(1848,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79a04dc1e91521 0x714078c24d00d6 0xc40a9c2ef05d6 0x1104012880f012a) (w 0x22bc02384451126 0x20ac08488cb0066 0x78c078420d83ba 0x11144498441012a)) (q (w 0x203c08488cb008e 0x3c601988af004a 0x3c4548835b0735 0x1114449844d0fda) (w 0x85408488cb008e 0x1a02115c033115e 0x164433588d30cb6 0x1c72119c4dd0696))) (q (q (w 0x8ac2af82270d6e 0x144411985d301e2 0x83447886e91266 0x203c04a821503ba) (w 0x22bc023844d004a 0x3c608488cb0066 0x1cfc37581530725 0x254018821501e2)) (q (w 0x224c2208025101e 0xcc4578047088a 0x77441581091196 0x7a41128a9081e3) (w 0xbbc15f85d31b06 0x1cd428883930466 0x1b2447389330dc2 0x20ac3f688bd01e2)))) (q (q (q (w 0x254018821503ba 0x11c2268025101e 0x4244658033115e 0x174c2c88da881e3) (w 0x239c37083930136 0x232c04a82150fda 0x54e012880f0212 0x2f1437e854700f5)) (q (w 0xba41b181d90556 0x774415841105d6 0x1ee46885c90062 0x231410387e5048d) (w 0x774415807b17a2 0x9440780950062 0x1a94064407b908a 0x3d445180d108fa))) (q (q (w 0x1ac0f08a5101e6 0x81c4808e3f048e 0x1b945e886a7118a 0xc4447887a106c6) (w 0x1ec17783070626 0x1fb443d88bb02a6 0x203c04a81dd1056 0x11342208057004a)) (q (w 0x11c22288930896 0x4244658033115e 0xd3c1a889c50696 0x21141a988d3069a) (w 0x1374468821501e2 0x3460208e3e8193 0xf440e8835717a9 0x185c30a85a706c6))))) (q (q (q (q (w 0x195c5e8867f0d02 0xe4c0688207118a 0x32439f86eb12d2 0x22ec43e88bd09ba) (w 0x2540ee882b0fda 0x11144498025101e 0x232c01988af008e 0xd3c4e2834b0212)) (q (w 0x21141a988d3069a 0x326468821501e2 0x1cbc3d082fb0d59 0x174c2838149009a) (w 0xbbc04d80d100f6 0x1bac4b489dd0726 0x32428887170e22 0xd4c1a7834d11a6))) (q (q (w 0x22f40788845138a 0x20ac3f688bb10fa 0x203c04a821503ba 0x11044688057004a) (w 0x1114449844b089a 0x232c01988af008e 0x198c2c6404d8212 0x81c46282010b22)) (q (w 0x138a03dc025101e 0x1ec2e98a9103c6 0x2543f68207118a 0x11342208025101e) (w 0x22bc02384451126 0x32608488cb0066 0x11405c80190fc5 0xcbc1958345141a)))) (q (q (q (w 0x7743f6887b0192 0x1b8436988e7012a 0x85471186e713ba 0x9440781091196) (w 0x2e400c8bc68193 0xd145068e49008a 0x134a00cc32f0656 0x1c8413d88d30cae)) (q (w 0x1ec46285d30abe 0x3240d68019040e 0x7743f6887b1176 0x265426e8047089a) (w 0x239c04a8033115e 0x1b9c4ee86e10da6 0x42446582151c46 0x62022c025101e))) (q (q (w 0x21ec02281ab0406 0x239c04a81dd0fda 0x85471186e10da6 0x9440781091196) (w 0x303c09187c08033 0x64422832311a6 0x224c026899509ba 0xcc4578047088a)) (q (w 0x4244658095042a 0x224a00cc025101e 0xd1c16d8445158e 0xcc45780190c62) (w 0x4244658031042a 0x224a00cc025101e 0x18ec16d84451676 0x85401988af0c62)))))) (q (q (q (q (q (w 0x232c0188025101e 0x9600c849d0212 0x11600c849d03bd 0x5f42f88b211b41) (w 0x1144518d430626 0xcc0ee882b10fa 0x234400c80570062 0x25a420a4019804a)) (q (w 0x12ec24a40258dd6 0x44c66886fc808b 0x1f043bf8577119a 0x5c40b581730f42) (w 0x22bc10a80310032 0x660ee882b0066 0x412018cd2900b5 0x10ba019c51d027a))) (q (q (w 0x11e2228515136e 0x55a026c65305f1 0x22c0d3405782fe 0x25607687d280f7) (w 0x305205cc37108d1 0x7542ac40c98cca 0x33e067815c81db 0x2f22078c4531639)) (q (w 0xa7c19840f3999a 0x4161178c8c81eb 0x4c4084c12d0fa9 0x15842de84248247) (w 0x3174323891a8263 0x342c28f413d9052 0xc1c3194149830a 0x14140c7851c82a7)))) (q (q (q (w 0x6146388d6e831f 0x6b64f588668357 0x77658e853b14f1 0x77e0088015002d) (w 0x16f457a8bd70a51 0x7720f0c56d1372 0x223a0eecb03035e 0x195c41b852900c6)) (q (w 0x144c26e86810cb6 0x1b8437488e71266 0x97413b880113d2 0x11043b9888918b6) (w 0x15e40c981dd1a2e 0x213c3ec85af0422 0x15842de8425035e 0x2c0c305861703c2))) (q (q (w 0x2552031c42105de 0x3c00485ad121e 0x84458e8dd30026 0x14ec30b806308a6) (w 0x15842de842503c2 0x2d72007cb03035e 0xfc42a8406384ce 0x9c42ea41dd95fe)) (q (w 0x80e1e982a483d3 0x29a2106c6611485 0x2274433821588d6 0x28242d5892e844f) (w 0x3124497422b99a2 0x8ce44c8aa119a2 0x22640b8822b0f29 0x2e645fd892e8457))))) (q (q (q (q (w 0x7402d8671061a 0xd94576424382be 0x9ee433815f0486 0x24bc05b8227025d) (w 0x390c54c807d00d2 0x22646808a8503f2 0xe8c1b487b702ca 0xa2c1d2831b0f2a)) (q (w 0x90c37d827b0fba 0x1f4056412f82be 0x4a40928069125e 0x59444c8a85025e) (w 0xc6c0fc87b70f2a 0x34041d183a506d2 0x1bec13d87dd0516 0x1e52092c15f0486))) (q (q (w 0xc0b1816b0466 0x23fa094c12510a2 0x2cac6128bcf14c2 0x22744338a990446) (w 0x1edc092800302be 0x49400181170252 0x1edc11581290f6e 0x49400188510252)) (q (w 0x57c0698e46824b 0x1d343ba81690f6e 0xada069c1251132 0x144466801d06d2) (w 0x30e4069892f009e 0x21440b487b70d6a 0x22643a6877502e6 0x2d4a069c15f024a)))) (q (q (q (w 0x6c00e898d0276 0x35c02b815b022e 0x1d3442887b701a6 0x57c44c817302d2) (w 0x72069c1250eea 0x6c08b800312ce 0x57c06b815b02ae 0x4b400e412981a6)) (q (w 0x56c0ab801b12ce 0x1edc0b3885101ae 0x4943ba815f0252 0x387c617412981a6) (w 0x2bc402d4117822e 0x34c08b801d025f 0x1edc0af816d10a2 0x1dd4094879502c2))) (q (q (w 0xc2430e413b824a 0x2f3c0ad813b0c12 0x21443db8117003a 0x4a43ca816d02c2) (w 0x4943ba815f000a 0x34dc05d411781a6 0x16c11e86510a32 0x366402780490112)) (q (w 0x5843db8d89125e 0x227443389670f2a 0x45c06981250eea 0xe940fb81f5124a) (w 0x1e52094c15f0612 0xbcc3db8161009a 0x4943ba81290c12 0x1360af812f01a6))))))) (q (q (q (q (q (q (w 0x13400ecc570039 0x38dc07d8a6e809b 0x26140ab892f0fb6 0x59c3ca87b70236) (w 0x134001885102da 0x4943ba80d3022e 0x27c0a1404d82be 0x15942de85e4813f)) (q (w 0x227c316882681a7 0x46e1658db4822f 0x1942092c3170b11 0x261a094c6490de6) (w 0x113c289412f8982 0x1cc06384fc8277 0x6f430b8d028287 0x88e3fc8c2683f3))) (q (q (w 0x55a113cb9d102d 0x1a7c388422b981a 0xea119c0970a2a 0x7b4050801b01fe) (w 0x19442028557087a 0x130c2b383d70a42 0x322c64f403b8b92 0x1e414e40a18b96)) (q (w 0x91a07fcd4904b6 0x242c1d2424384ce 0x3a13dc30d15e2 0x168c078429b943a) (w 0xa7634a838881e3 0x116422989710445 0x2dc02480688447 0x3043e34069816a)))) (q (q (q (w 0xa7614e8e22816b 0x2bea154c17b1525 0x9dc3a742e18cbe 0xbde1338a4c85e7) (w 0x326217cc6290031 0xaf445642fb8b7a 0x98c6db88ac857b 0xc26247842e8603)) (q (w 0x20ec3bb86e31155 0xc8e1a58e2a863b 0x2d421a3cddd10c5 0x10ba1a6c31103a2) (w 0x280c17843578892 0x183c33c435b83da 0x4c443c435d860e 0x2bc41b5827a86c7))) (q (q (w 0xe6e06281a484f7 0xee602d830d18b9 0x16c186827309a1 0x15646b48686877b) (w 0x2ff422a8be10b96 0x275c31882791956 0x389c0618863061a 0xef40ea84d100b6)) (q (w 0xef61dc805b061a 0x16c1f2c30d09a1 0x257c0c3847887e3 0x10fc01583db034a) (w 0x69607e85cd04b6 0x27240d2802300f5 0x1154164864b07fe 0x26ec5ff80c315e2))))) (q (q (q (q (w 0x16c18681d51c4e 0x389a011c27f0b9a 0x9cc0118bfd03aa 0xee41de83f104f2) (w 0x8e02d830d0c62 0x192c03dc547087d 0x9e602d81a5861a 0x29441eb81870999)) (q (w 0x3f607e8483087e 0x3f4018c07b0061 0x376411b8af104f2 0x16c18689d703d6) (w 0x3f413c407b8052 0x16c1868031074a 0x308c13c403180f6 0xb4c0d2407b80b6))) (q (q (w 0x1ec0c1805b15e2 0x5445a340318062 0x376203dc30d03a2 0x3f637683a5046e) (w 0x1724018808300f5 0x2ff44dd403180b6 0x60c145828515e2 0x389c186863103fa)) (q (w 0x26ec11b8bfc80f7 0x18c43768af1074a 0x16a0d2ce27061a 0x182c5be407b80f6) (w 0x284456f42798caa 0xd6459f873f0eba 0x5e43dc88b30316 0x20ec45688ab040e)))) (q (q (q (w 0x2d0412e801f061a 0x2ffc4e38279030e 0x16c1868b410d9e 0x62e058803100f6) (w 0xc340c58afd1375 0x1d0a0c5c03100b6 0x26ec0fb864b0be6 0x62c57883a5168e)) (q (w 0xc340188e2700f6 0x8dc4e1403180b6 0x18c40c383a503d6 0x9fe0c38af08317) (w 0xbac13f82c50315 0xc402d830d05d2 0x165c5bc89c28317 0x2d1a13fc1970dda))) (q (q (w 0x61c162c3a503d6 0xd644d788b28773 0x91c362893f0656 0x172420388ab040e) (w 0x235c0bc801f0f72 0xa7c17581c5058a 0x16c186803105d2 0x7c0c588ad1076)) (q (w 0x60c602418b8162 0x2222018c0310316 0x2c4018801f030e 0x2f84598418b8046) (w 0x7dc53682eb0c96 0x2bc45a382c51376 0x8c018830d0316 0x222402d8c8900b6)))))) (q (q (q (q (q (w 0x8c0588031003e 0x62c1dc8e268317 0xc4444805b061a 0x62e01180b1003e) (w 0xb4c6bb84ed155d 0xe9437682370fb2 0x22240c5819715e2 0x2c400f803110c6)) (q (w 0x16c18689d70046 0x2de407e8af08047 0x2d02018c30d13ae 0xe8207ec37b050a) (w 0x19e20c5c303005a 0x389c17580c313a6 0x8c5ab805b061a 0xb1616486788187))) (q (q (w 0x28c469642c9861a 0xc344eb84530b7e 0xd8c33c861901c2 0x173c16482e90052) (w 0x64c6ec42c9861a 0x270a181c2e90052 0x18c45a083030326 0x2da21b1c30d13ae)) (q (w 0xc344eb8363050e 0x8c061805b0592 0x2fcc4e38d528187 0x16fc061828d00b6) (w 0x19402d40c38046 0xe52061c0230186 0xa1c3ec42c988ba 0x249457883a51332)))) (q (q (q (w 0x8c02d8187061a 0x7c44443638186 0x30e05880c306c6 0x16c061828107c9) (w 0x126a011cc570046 0x287a061c3db01ca 0x143b6816f1006 0x374c4c440e582be)) (q (w 0x1984545823106b6 0xd6e16581ed0562 0x2d633080b50b8d 0xba4176835b0419) (w 0x622106c12d0562 0x6f41b98371025a 0x62615886610046 0xd6e16985330059))) (q (q (w 0x17243ec834d0df1 0x8341ad80eb0312 0x2d20c4c2b11586 0x8340c489d501ce) (w 0x14e411a40b58cc2 0x8362568ad08313 0x3a11ac66113a9 0x115c01d400f80ca)) (q (w 0xd362e18cca8077 0x386a1adc5bd171d 0x44c243436389da 0xdce395880286e3) (w 0x30a21dcc6631a1d 0x9ec0d243bd8b96 0x77621281dc834b 0xa6a105c19d0415))))) (q (q (q (q (w 0x20c0f3429b80ca 0x2f845e941e788be 0x172418882eb0aaa 0xf962b481d10aa6) (w 0x2ef2018c0310349 0x146452f41a58b7a 0x11606f804487e3 0x37e18d83150011)) (q (w 0x27ba01bc561006d 0xf840d443f38232 0x4e4525849b024e 0x7c46458a5087ef) (w 0x51e024814687f3 0x101621381871b6d 0xc342b48e031691 0x2da4173440780b6))) (q (q (w 0xc343188c771386 0x104e203841180b6 0x2c403781870eed 0xc340118d4701fa) (w 0x1bc3be441580b6 0xe7c60b8cfa884b 0xdec6a380fd17fe 0x315c18681bd036e)) (q (w 0x315c209839f80b6 0x2f842e583fa886f 0x8c21387f3055a 0x16c18682eb1c4e) (w 0x17c46b18db087f7 0x1ac17c886702b2 0xffc329863118ee 0x7545a384bd0966)))) (q (q (q (w 0x46c0c5854105c2 0x8dc20882d31652 0x16c578830d074a 0x227c10e858a8873) (w 0xbe42c888a70b26 0x93447387350ba6 0x150417085450872 0x75459484b30162)) (q (w 0x71408d855b05a6 0x2bc411b84110316 0x9ec18683a504ba 0x18a4450427b80b6) (w 0x1504170827b1196 0xb4c08d8b290966 0xe9411b84110316 0x62e02d8af1061a))) (q (q (w 0x389c32585f507c9 0x62c0f58a8d03ee 0x62e02d830d074a 0x2f9c2ac85851429) (w 0x62e0c3818a84f7 0x7640c38031168d 0x315c203805b061a 0x9fc14b40318316)) (q (w 0x18c40188e27073e 0x315c203805b061a 0x13e41fd40318316 0x9fe6a381d50822) (w 0xc3462b84070062 0x104a018c18b00b6 0x2d046b88d1506f6 0xc340c5803105c3)))))))) (q (q (q (q (q (q (q (w 0x235c642403180b6 0xc34170418b8eee 0xc3413f42e180b6 0x98213fc40700b6) (w 0x98613f8b790306 0x34a434084f70e45 0xbe42ad86591132 0x2bc46db84150d96)) (q (w 0x3f411d8279038a 0x10446d2843706f6 0x7c456886b04c2 0x109c203827f0162) (w 0xc343188c770046 0xb8412e803100b6 0xc3464b40fd98ae 0x2c400f886b00b6))) (q (q (w 0x126c4bb42618062 0xb8c1598ad30a8e 0x3f401880b1003e 0x7643f08b2f00b6) (w 0xc34058801f04c2 0x9ea130c03100b6 0x1a1c628861d0056 0x36ec62e8c571392)) (q (w 0x16c18681d50b96 0x11142cc426184c2 0x1ee62b807a84f7 0x1b3c3638bdf17fd) (w 0xc34011842704ba 0x1ec456805b18ae 0x3f4058801f1166 0x2f7c4dd427f8062)))) (q (q (q (w 0x9fc46b86c71682 0x7c45688b300f6 0xc3401184270162 0x16c62b80fd0062) (w 0x15643a3852880f7 0x32ac5fe845517c2 0x13442e5850b04e6 0x109c71382eb00f6)) (q (w 0xc343188c770046 0x984006801100b6 0x308c472861e80f7 0x10bc3258d2907a6) (w 0x1b2436587050ab6 0x36dc363818b00de 0xc3421388d70eee 0x22b401181c500b6))) (q (q (w 0x754058801f1166 0xc601880fd00f6 0xc4130818317f5 0xc458982608063) (w 0x16ec0c980368063 0x2d040188065061a 0x2e14181403780b6 0x18c463b85610236)) (q (w 0xc345a0803100ca 0x60c18e407b80b6 0xe94011807b053e 0x16c5a0834b061a) (w 0x1ee62b81c5003e 0x7c03d886b006d 0x1ee5c98030806f 0x306c1ae8be11b55))))) (q (q (q (q (w 0x109c17485610b7a 0x104402d830d0046 0xb140188287051a 0xa34208830d00f6) (w 0x16c01b8031050e 0xa1c1468bfc806f 0xc402d830d0c62 0xe1c1188d4480f7)) (q (w 0x325c0bc814d02a2 0xab403d8b41074a 0x21ac18682eb1c4e 0x16c018806518ae) (w 0x2ffa00fc01f006e 0x315c186801f010a 0x7e01b805b0062 0x11dc2c18a010bc5))) (q (q (w 0x2ca407584cd0796 0x46c16982e90ad6 0x95c51682f11cda 0x18c463b8023084e) (w 0x5fc0c189a70b82 0xa041d281791432 0x19462b801f0162 0xde018805b061a)) (q (w 0x2dd4238876509a9 0x39b4208823f0bc6 0xdc0a8814f05d2 0xe940c181791432) (w 0x2c42e08281134e 0x8c2138c57003e 0x16c0188065061a 0x8dc4cc8410803f)))) (q (q (q (w 0xc345788c5f074a 0x7c0c3803100b6 0x8e1ce883a803f 0x211a018c60d0bf1) (w 0x100a01bc78d05fe 0x95202dc3bd03ee 0x1104108407b8462 0x39c411f8b0681fb)) (q (w 0x1eb41af8848829b 0x9f4179414f8f8a 0x5fe0bb867082a3 0x175c2e98445099d) (w 0x161c0c4858e8317 0x265c6cc87d28313 0x6a211fc4271b12 0x4ac31e4257824e))) (q (q (w 0x57c072823e84c3 0x214c3b681690f5e 0x120446e895281cb 0xc00f801c847f) (w 0x144437f850e8007 0xb1627d838084ff 0x1ee442981670eed 0x5d46d142e18992)) (q (w 0x2164222884e85c7 0x35c00d815a85e3 0x183c6a840d782be 0xbfe062891e85e7) (w 0x1a0207fc21b01fd 0xc0e28383d10b5a 0xc361a082c70281 0x15842de823f1765)))))) (q (q (q (q (q (w 0xd061bb8ae8863b 0x13bc11b823b1b51 0xe1e2c985d086bb 0x14143dd87b309f9) (w 0xdec1ae83a2873b 0xa2c01c806886bb 0x1a62b384fc8073 0x213a1cfc60b154d)) (q (w 0x223a1dec7b506a2 0x11240f443fb840e 0x33644d5852083d3 0x37618980dc8807) (w 0x101e3e181770f01 0x104668b841b00e9 0x175a078c3cb01e1 0xfb61f583ed11d6))) (q (q (w 0x24cc09d8135012d 0xe1209ac44f0d42 0x261c1cf8e330596 0x31a437042cb9ce2) (w 0xe4c4838022870b 0xe7e10382d68047 0x1e143cb816b0f1d 0x10560b187b88827)) (q (w 0x332220dc1271929 0x31c53444378b86 0xb2e0a682ca818f 0xbec68b81eb1c11) (w 0x261c53082e48873 0xcaa097c60b025e 0x46471042e58d2e 0x110e2e48812887b)))) (q (q (q (w 0xbac17681fb1ba9 0x2d44cd444b8a6e 0x2b6205ac5c9084e 0xf7c05a8529011e) (w 0x99c1a440b58886 0x19fc55a8380889b 0x38cc50d852088a7 0xdce0b8837288ab)) (q (w 0x296a22bcbfb0e29 0x8d40a744598372 0x7ec2b742358696 0x24d46b2445f8aa6) (w 0x39ac28e446991e2 0x38c399446d8a3e 0x4b4639447981d2 0xfde52583f7024e))) (q (q (w 0x197c1fb8c0908f1 0x18ac00c862d003a 0x294223cc62705aa 0x36c02b447d8106) (w 0x1104577830080af 0x175c712824c8903 0x2e4400c448384d2 0xf42244c62b090f)) (q (w 0x1e242de886f174e 0x1c8c52489b907a2 0x4c42de8d7f0822 0x374c17d448b8ac2) (w 0xa41ee449996d2 0x1482014cc6b03e2 0x10cc00c43dd8966 0x12a632f80188867))))) (q (q (q (q (w 0x304c0d444ab8c56 0x12d6528808f0112 0x3a4071812b0351 0x130632f83f709b6) (w 0x6416a862d003a 0x9c43c144c98c56 0x13365df8393119e 0x18ac00c80e307ed)) (q (w 0x31cc16a862d003a 0xca41fbc62b0032 0x1f4a264c4c905aa 0x1bdc36f873b09be) (w 0x31ca267c9410e16 0x64271c65f13f2 0x14160bc8d9889cb 0x363c15081a10a59))) (q (q (w 0x1cfc34b862b040e 0x124a0d0c7350ebe 0xc639183d10062 0x1f5a076c5cb01d9) (w 0x3314013802b019e 0x33e2e581d501da 0x395a150c17b1b11 0x6046d04507830a)) (q (w 0x94c101842e8a17 0x5e4675420380d6 0x145e3808ca284a7 0x4ea017c02f00d9) (w 0x2982036c2691326 0x50209dc51d155e 0x131c5204519859a 0x28d453484be8a5b)))) (q (q (q (w 0x13b43618a68897f 0x198c23f45339416 0x15063338abe88ff 0x2582236c19508d9) (w 0xb0c4b7454582f2 0xf5e1eb8bba8a8f 0x153e0fb81eb19e1 0x3362228c4511545)) (q (w 0x8dc52245598966 0x6560ca88868abf 0x9546dd855f0685 0x32ea1a1c5cb03aa) (w 0x7c0ea88ed055e 0x2f9c51187d2855f 0x25bc06483430182 0x7c10c8665055e))) (q (q (w 0x32ec64f40c98b96 0xcf44b780e1003e 0x8664b7801f109a 0x213a157c01f1349) (w 0x7ec6bc433d8122 0x7c26882551a0e 0x26b20fdc5cb03aa 0x7dc2cf8cb70476)) (q (w 0xd3429382ad03f6 0x8640ea801f10aa 0x1d2c68f849483f7 0xab60de827717fe) (w 0x6d407f85d90b15 0x75c156874f0556 0x7c42a884d1236 0x1fc10c85cb03aa))))))) (q (q (q (q (q (q (w 0x330207fc0c903f6 0x2154426874f0556 0x125a0ebc01f0432 0x214a156c53f1a3e) (w 0x268424e84b3008e 0xdb41e9849502be 0x2b1c156884f137a 0x2ffc15c88590e96)) (q (w 0x75c0de827704ea 0x75464f806b01fe 0x7ec03f801f0432 0x2543e440ff8192) (w 0x3fc10d859f0556 0x75400f885500fe 0x1fe0fd82190192 0x314127858509b5))) (q (q (w 0xb0c10987c90e9e 0x1fc26882550e96 0x32410c81fb055e 0x1fec2e581d510aa) (w 0xa544d2407f803e 0x322c2688c511342 0x246c426825100a2 0x1fec2e5807f0a52)) (q (w 0x24146624095803e 0x3fe2e581d50193 0x14a407f8c6b1349 0x7c3fd81d500fe) (w 0x270406440ff800a 0x285402980fe8193 0x1fc2e581d5012a 0x343204ac01f0ff6)))) (q (q (q (w 0x37542258d57186e 0x83c19d83330672 0x75442a884d012a 0x1fc294891b0b96) (w 0x355a04ac01f0ff6 0x6d401680c10cce 0x7c42682171972 0x6cc06a8a62805b)) (q (w 0x32206ac01f0442 0x3546a485db00a2 0xb448d884d08be 0x36ec01585cb049e) (w 0x14a4076809512de 0x7c3fd81d500fe 0x32dc6a485fa8193 0x75442a83070b3e))) (q (q (w 0x2546dd824f12de 0x1fec2e5807f0a52 0x14c06440ff803e 0x93c01680ff01aa) (w 0x2544b78dbb0056 0x3b42e581d5109a 0x7c3fd807f0a52 0x7c3fd83990057)) (q (w 0x15bc13b8cb71b92 0x172c0ea8255109a 0x1fc29480a100b6 0xb600f87fb0056) (w 0x1db404ac51706ad 0x1f4c0458079109e 0xb4318891d01c2 0xf4c48d855b05aa))))) (q (q (q (q (w 0x1fc29480a101da 0x95412e8c9f00d6 0x1fec2e581d50056 0x25419e402d803e) (w 0x54413a88590eda 0x31744b782c3196e 0x16c035825d005a 0xf4c0158c9f04aa)) (q (w 0x14a448d80ed0ab6 0x1fec2e581d510aa 0x1fec5f7801f00fe 0x1724641402b803e) (w 0x16e2e18354805b 0x2c3203cc14702b1 0x1fe258879b0f22 0x1e8c03f86230031))) (q (q (w 0x1d6c00c407f8966 0x25603f84948117 0x18ac050ca4b0031 0x26e206ac78b0193) (w 0x29a2034c2cb00d2 0x4ac06a40ff9c2e 0x25203fc07f19c6 0x27fa03fc07f0f7a)) (q (w 0x6204ac41909de 0x33ac3c340d5886e 0x31b20a3ca0915e6 0x620a8c6711b12) (w 0x18b43ca41b5991e 0x57c48481510f16 0x104c0a3838b0826 0x51e0af838b1212)))) (q (q (q (w 0x3220a8cc450031 0x7c3c580c98232 0x1e1a0ebc1470f1e 0x1d4c5fd8af31366) (w 0x75e3cb815f03ae 0x2a720fdc707085d 0x29e411e42138e2e 0x180400c421789fe)) (q (w 0xebc53a88628433 0x88658480188437 0x6211ecb0d0031 0x19d400c424f84f2) (w 0x2024038813a84a3 0x184c33b4071832e 0x2f7c00c42558caa 0xaae588801884eb))) (q (q (w 0x62156c3170fe5 0x357c67e42af973e 0x1e3a161c01f103a 0x30644634147828e) (w 0xce631083a08667 0x1daa19dc2771b9d 0x20dc657806f0516 0x18fa19ec36b06f6)) (q (w 0x20dc037876b0e52 0x7219ecc57067a 0x10a452643438c5a 0xd6436b8a2913ba) (w 0x4340968caf13ca 0x164c345856302b2 0x60c035825d1bfa 0xa2c3fa87d9114a)))))) (q (q (q (q (q (w 0x170c2c74355850a 0x198c0ac812d043a 0x374c0c1806b048a 0xdbc1aa828b050a) (w 0xca419e87d900de 0xcf62128890843b 0x91a082c2370209 0x1cfc0d08969038e)) (q (w 0x61c6b041a1840e 0x110418084b3161e 0x41441b81a1149a 0x974431888f112e) (w 0x7419e8225037e 0x6413c801f0c5a 0x6f416184790c56 0x4161438237050a))) (q (q (w 0x10142598b0f1ac1 0x71e22082630602 0x29340d08c8d0ed5 0x1dc43bd8783038e) (w 0x6413c810500de 0x18b423c862b003a 0x8940df825d003e 0x6f41618237045e)) (q (w 0x4161428287067a 0x18ac0d0c9ad0031 0x6f4161822f0476 0x5bc6e14105820a) (w 0x22243c9888f112e 0xd34701833d0ee6 0xa2c24e84b30976 0x7dc0f581f3051a)))) (q (q (q (w 0x17f20dec25d1c52 0x17c1ba814b058e 0x1ed426e865f031a 0x256a0c6cca50a22) (w 0x149c17941c79cca 0x1cf4499818c83d7 0x7ac12a818b112e 0xa5c4488889038e)) (q (w 0x156c24e85590e46 0x49473189730cf2 0x6f43ec83170c1e 0x20744b1862d003a) (w 0x7c1228863111a 0x143a0c6c10504ba 0x62c39e8933170e 0x7ac24e855b088a))) (q (q (w 0x210a0dec1251cc6 0xe841b281c78992 0xa5c0de88290306 0x41412e801f048a) (w 0x6f618b81b9031a 0x15840de81eb04a9 0x1b6c40a41bd824a 0x303461986910f56)) (q (w 0x43412a8c590e26 0x5645ef829115e6 0x23fc23c87690306 0x1bc035801f037a) (w 0x2fec3e641bd831a 0x245c3b480e903d7 0x268c23c81871512 0x284a117c01f11fe))))) (q (q (q (q (w 0x15640c1815915e6 0x8de0928e630372 0x206c4108a690275 0x8dc00e862d0306) (w 0x398c1ff8561052e 0x7040de822f024a 0x1ac00f82450372 0x6f60c6806f020a)) (q (w 0xa2c6e9821d09c5 0x8be082801f043b 0xdbc3bb84b31c51 0x11e40378105045e) (w 0xb0c316801d031a 0x19ba117c01f037a 0x24cc3aa85150646 0x29342c9873d0e6e))) (q (q (w 0xcf43bd86030f06 0x12743258e0304c6 0x7dc0f9828d17be 0x41412e836f1c52) (w 0xb0c0c6847900de 0x6f410e822f037a 0xd22082c105003e 0x1564220882102ca)) (q (w 0x156c1ff8a77093a 0xb4c08d804b0c9a 0xe843c580c10f9a 0x20a40ac8af302b6) (w 0xa440c18a050f56 0x6e418b87691876 0x7440e82c300de 0x6464082f90c56)))) (q (q (q (w 0x1ac12e801f020a 0x4162f482b88097 0x620c6c5fd0031 0x197400c41bd8bfe) (w 0x8be2938018843b 0x6211bc5e90a51 0x195400c423b8bea 0x9563058018848f)) (q (w 0x62131c6110031 0xacc00c42798562 0xa2e2f489a0850b 0x62148c5e914f5) (w 0x2b1400c4297960e 0xace3f380188563 0x6215cc8e50031 0x17a43eb42c3962e))) (q (q (w 0x8a61148018858f 0x62169c5e914f9 0x17a41ea42f3979a 0xc8e2f487c885f3) (w 0x621a6ca2f0031 0x33ec00c43559286 0xdae2f48d9486cb 0x621b6c5e9146d)) (q (w 0x314c00c43999c06 0xffe6e6801887ab 0x62202ce710031 0xb6400c441395f6) (w 0x7260e4801885b3 0x289a16dc5e905b5 0x17a425344258bd2 0x10de2a180188853))))))))) (q (q (q (q (q (q (q (q (w 0x6219ac3350031 0x17a403041398272 0x112e6bd801880c3 0xfc222fc8390031) (w 0x17a454a43f18bd2 0x129e2f48c80892f 0xa92258cc470031 0x17a407942a58bd2)) (q (w 0x13464dc801881e7 0x62092c1250031 0x17a46f444e397de 0x143e4c5801889ff) (w 0x620a6c14d0031 0x8d400c42ff85fe 0x4be0978018846b 0x6218ec5e90639))) (q (q (w 0x17a410140318062 0x33e2f480ce8407 0x62165c2cb0031 0x130400c448b8916) (w 0x145e6c680188983 0x6202dc05b0031 0x1a400c452795fa 0x1a62f480948033)) (q (w 0x210a039c0c700e5 0x38462e409591e6 0x31e04680870fc2 0x14a60ea80e119a9) (w 0x313410780b90de9 0x384003801f1076 0x13345b183568173 0x35644e889cf115a)))) (q (q (q (w 0x1bd4323872307a6 0x18a444c84950936 0x25bc28b80c5017e 0x1ac070801503aa) (w 0xbbc3bb824512a2 0x2e400f88531212 0x22a418883070026 0x14a404080c70626)) (q (w 0x543918b1a8173 0x20c08982e0817f 0x31e0af815b02ae 0xf52107cced0f99) (w 0x2bcc3a043d5848e 0x3344648822a899b 0x13bc410422b9412 0x363c10080f28a53))) (q (q (w 0x205c30185eb15be 0x291c5c08b6b0696 0x20a45d088270b26 0x23744178667163a) (w 0x209440d8723083e 0x1c444ee870d0ebe 0x594288870f0eaa 0x13743d584bb0f16)) (q (w 0x13dc2598821093a 0x129c412881b0e46 0xd7c273893c81e7 0x1446208882886bf) (w 0x58c3b48aaf102d 0x3cc5d1453f82c2 0x8dc2d6843881e7 0x253221cc82f094e))))) (q (q (q (q (w 0x20a41338a17021a 0x1eac1a8816b0872 0x3cc24f882f102a 0x12cc25344398162) (w 0x10e42acc8210a87 0xf1425982f88873 0x8c42c642f98796 0xe2c51586810702)) (q (w 0x1442118c6570b4e 0x13745ac825d04ce 0xbe441084a70462 0x206c41280b10872) (w 0x20543d58351093a 0x20bc596882f01e6 0x209439184a68463 0x44410542f99036))) (q (q (w 0xcb4133826b148e 0x20a434b87550656 0x1c5c38786070bda 0x32945ca81e506be) (w 0x139c56e8c0f094e 0xd4424e882302d6 0x8c407988150f56 0x2a3a088c55905f2)) (q (w 0x1d5c690420b878a 0x8c63af86590c6e 0x8c42f78b370661 0x359438b870d0d2e) (w 0x2c4014849f103a 0x20944b88b2d0cb2 0x209c40a849d1036 0x36146524231846e)))) (q (q (q (w 0x1274118882f06b2 0x20840b280f3102a 0x129c25b87ab0a86 0xa040d240f3904e) (w 0x20a2118c0650822 0x1c8c11b823101e6 0x205c25388251036 0x129a079c4f90222)) (q (w 0x3ce079878b0976 0x4466688cb303d5 0x5940b4878b0ed2 0x8c6314801c83d7) (w 0x50c3b440f381e6 0x131460e8b4a8287 0x9ae079881b104a 0x2ee1e8841d0175))) (q (q (w 0x1214649809f00cd 0x55c05d83cb095a 0x13c4154851f185a 0x9ac033c17b0232) (w 0x27e07988251036 0x238c135c0b31c31 0x24da140c171102e 0x1f3217cc7ab09ba)) (q (w 0x94e57982531412 0x594195c4fb0f55 0x357a198c78b0a52 0x30fc0fe83a106ee) (w 0x5a429441fd8eb2 0xcc40af81fd0ed2 0x59c0a1882086bf 0x50e40d882502d6)))))) (q (q (q (q (q (w 0xcc40a1835f102d 0x57c115432b8656 0x50c0fe88168457 0x50e0af822b0f56) (w 0x6ac5578a5d11fd 0x59440b882100e2 0x206c41287ab02c6 0x1c60a1878b0656)) (q (w 0x52c32b84230b69 0xb3c166867f0d06 0x1c2470c8b6f1abe 0x63a0fec37d0eb2) (w 0x205c0b8882100ce 0x57c40d882503fa 0x1c40a1878b0656 0x28fc1b18c9080e3))) (q (q (w 0x30fc6108337006a 0x2af41a082471296 0x205c2368ae101e6 0x5a40b3878b1042) (w 0x1da448987ab02c2 0x206c412832b00e2 0x260c3c5407182be 0x50e3d58b0f0a7e)) (q (w 0x50c0c7c1eb1041 0x4420a1c7ab02be 0x12b447f411182be 0x20840a4851d0276) (w 0x2094088878b02ca 0x7ae3d5815f1036 0x1e2c4108abd15c1 0x7ac3b4816102d2)))) (q (q (q (w 0x50c3d5881b104a 0x1eac0af818e8287 0x206c4128072831f 0x13b40a141eb831e) (w 0x85436a41fd831e 0x50c40d8825042b 0x8ae0af81fd031e 0x29a4275846b0071)) (q (w 0x258411589e7064a 0x57c40d8825074a 0x7f40f5818f0286 0x7ae25489f88073) (w 0x1f43e6882d0c46 0x11ac5bd8401015e 0x20945348bfb18e2 0x63c0a1815f1036))) (q (q (w 0x7f410a803903fa 0x50c0af881b104a 0x2946034039831e 0x148409f83fd007a) (w 0xf629684c7063e 0x336c721812b1921 0xe43b481610f16 0x6520fec7ab031e)) (q (w 0x1e2c40d882509da 0x63c01c876902c2 0x23fa0cac7ab0286 0x50c0af818f007a) (w 0xe43b481610f16 0xcc496403d8f56 0xc5401e848d01b6 0x237452080a5027e))))) (q (q (q (q (w 0x5843c581fd032a 0x206c41280390ed2 0x63c3d5814302be 0x1e2c40d80728073) (w 0x20840b3876902c6 0x1eac01c881702d6 0x32440814039904a 0x1dc03e87cc807b)) (q (w 0x29bc0fa803c80e7 0x57c1d080b3186a 0x8e45c5403d8072 0xf461f83790296) (w 0x2b8201ec03902be 0x205c0b988211306 0xf60888769007a 0x205c0b984f11041))) (q (q (w 0xf408887690072 0x30344bc87cc807b 0x23a40af80a591ea 0xdb415c41438072) (w 0x20b45758a9b104e 0x7d431288290216 0x30d440a828d03ee 0x50405983690636)) (q (w 0x1fdc49689f10092 0x146cd81151b32 0x2074038882f02be 0x1da401c803d0286) (w 0x32441f9403d8222 0xf601c803d0217 0x2082085c10b0071 0x4443b481730fb6)))) (q (q (q (w 0x57c01e815701f6 0x209a0a1c039022a 0xa344148aeb0772 0x2b6c1d280b3102a) (w 0x50c40b83a1027e 0x55c07b80fb01f2 0x42c6cd81150fee 0xe4038882f02be)) (q (w 0x207401e81110ed2 0x57c01e80cb014a 0xa7c0c6403d8072 0x206c01e8066814b) (w 0x1f6a065c039104a 0x32e065803902be 0x357c140825311fd 0x205c0af816f0ed2))) (q (q (w 0x1e2c065882102e2 0x205a07bc039007a 0x1e2c01c81710a8a 0x50207cc0f7007a) (w 0xb3408c868b013a 0x205c3b483751876 0x20840b8816f01f2 0xf43c5803902be)) (q (w 0x12a4552403981ee 0x32c01c403d8232 0x27660681548073 0xf2065c17b0fb5) (w 0x89a065c0cb013e 0x1a0a07bc55b0ac2 0x58c3c840f9873a 0x144a07dc84d0f66))))))) (q (q (q (q (q (q (w 0x38c627410b8e1a 0x4fe0b884148223 0x51c09f8d9310a5 0x1e6c0b187ba827f) (w 0x2fec4d987e08283 0x18ac038414395e6 0x158a038c2e1003e 0x52e65b836f02ce)) (q (w 0x248a038c4ef00e1 0x33443e941558cd2 0x5be122826711b2 0x6363c081670f85) (w 0x99c37389dd0ba5 0x4b4272418f9c46 0x180c05241958142 0x20541ac8b95065a))) (q (q (w 0x434096882f0072 0x13d44b887ab0142 0x1c5c34b84dd0952 0x10cc52988211aca) (w 0x127440e881b104a 0x4ac10740a58072 0x295c05080c101d2 0x10cc41480a5078a)) (q (w 0x95a052c487104a 0x10ec54080a11592 0x206c41288dd032a 0x2942e480a50866) (w 0x2b940608c0a814b 0x29605080a5092a 0x20a433481a5094d 0x1c8c00e412d846e)))) (q (q (q (w 0x209440d8629094e 0x20bc2848b7e832b 0x8da0fac19501e6 0x116c01483db1546) (w 0x43c21741f78796 0x1c340378969136a 0x119c28a87690e2e 0x207412e8b1d0882)) (q (w 0x2cd42de84110b46 0x127441481ff025a 0x65404f88210072 0x7425381f50fee) (w 0x2bcc0ed410f8c52 0x153c1a4855b0aae 0x11142e1825d0156 0x156c152412d8072))) (q (q (w 0x2b440b855d089a 0xe4035817704a6 0x2cc57340ad888a 0x347c2b4844d102e) (w 0x173c01c849d0ab6 0x7fe1b6826a83fb 0x7141268267102e 0xf1409680ad0aae)) (q (w 0x1c5c4b485c30fee 0x2b620e80391aca 0x10bc03581770139 0x2b41e98be107c2) (w 0x654079847503fa 0x12ec0fa86690fee 0x173c2538629003a 0x1c344da8445084e))))) (q (q (q (q (w 0x43c04f88211aca 0x155a04ec49d0072 0x8601080af0aba 0x155c51e855d016d) (w 0x84035804707a6 0xf1402f81fd02ee 0x8624e8039088a 0x10c02c86990905)) (q (w 0x26458083ef0b36 0x9a4406806f012e 0x27401087691862 0x25a435189b513ba) (w 0x359438b870d0e22 0x4cc01c849d088a 0x103c04f882101e6 0x18c40fa87f7032a))) (q (q (w 0x129c314801d0976 0xb2010c5c3021e 0x1c5c2ad89691886 0x1da454e8c3104d2) (w 0x127452881f700d6 0x2084412881b0072 0x743fb8195013e 0x1da2016c10f0c52)) (q (w 0x974134881703fe 0x209c4ee8a4d05ee 0x11146b280210e22 0x1274087802d103a) (w 0x27c41080f30072 0x129c0fa86690fee 0x5d46588c0c8043 0xb65a7820b13e2)))) (q (q (q (w 0x3cc010811919ad 0x1741b580548087 0x38c248820f0aa2 0x8b404d404782ba) (w 0x7a41f383930466 0x1044414822704e2 0x11c0358203085e 0x26d44ee8c1f01ee)) (q (w 0x1c5c38687110dd6 0x356440e84470a2a 0x1f2c24e8a730b96 0x205431888210072) (w 0xb425d878b18ae 0x303404f81950042 0x205c0bb87690086 0x83a016c0f302f2))) (q (q (w 0x10c0168d9b19d6 0x86118802101e6 0x1f4a016c96d0fa5 0x5e00b87e102e6) (w 0x108458182cf0931 0x217a021c27d04ee 0x2552023c14f14aa 0x2fec4aa40599412)) (q (w 0x362402c836e80bb 0x7040af814102da 0xf340df81bb0792 0x17e3cd8871079e) (w 0xd4c1a880f91181 0x14e429d83c90696 0x179c237836e8133 0x6ec0e0825d04ca)))))) (q (q (q (q (q (w 0x22e429c8537037e 0x131c719409d84ce 0x188c45f409f972e 0x14ec04589e1015b) (w 0x18b43ee408b8a6a 0x6ec0e081bf0116 0x14d43148354815f 0x6fc04587dd0a76)) (q (w 0x2bc41281bb0382 0x22c31487dc816f 0x38e0df81c10376 0xd3405886af1169) (w 0xb7448d85530b92 0xf2429a88e113ae 0x6ec0e081bf0a6e 0xe4437086d3053e))) (q (q (w 0x20fc04c80af104a 0x38c254850f196e 0x2dc0e081bf0116 0x246c058408b8376) (w 0x2094045809d0133 0x32dc29b8535015e 0x22e0df81c10376 0x27d204ec4a905f9)) (q (w 0x17204fc825013e 0x7040a58d2b0ce2 0xf340df81bb0792 0x22c0af8871079e) (w 0x34ac21e895480bb 0x21c41e783cd0792 0x27c02e808b02be 0x4846d0805e815f)))) (q (q (q (w 0x22c0af8cb7000a 0x1740e081bf0376 0xc2a002c09f015e 0x145424e8e3318fa) (w 0x5cc5e186e91266 0x974141877908e2 0x17042ee8d7f0882 0x14e429b83cd0792)) (q (w 0x1fd400288a9196e 0x20fc0e081bf0376 0x9043cd405d98ae 0x65437483131266) (w 0x1274177838d0c56 0xf34056829113ae 0x144548537079e 0x6ec3fa8cb706a6))) (q (q (w 0x12a402fc1c1037e 0x1eec6cc83348117 0x241c5e182ef02d6 0xa7c35786d30dc2) (w 0x1445488710a1e 0x7040dd8cb706a6 0x209402f80b1037e 0x22c2c388b5073e)) (q (w 0x97414980ab0152 0x14d42ee8d7f0882 0x315c41f85390a6e 0x6fc0dd87f5196e) (w 0x16f402e80b10382 0x2604162895880bb 0x6fc0e0868500bf 0x5c41a2408b80ba))))) (q (q (q (q (w 0xc4c70a879b038a 0x188c41288bf18ee 0x22c6bf825d0c56 0x2c449088b5040e) (w 0x6ec65b85370a6a 0x1445481bf0382 0x2272045c32900ba 0xa0c238862918fa)) (q (w 0x22c2e085dd1afe 0x14e429b83cd0792 0x13ec3dd408b800a 0x22c1a583510d06) (w 0x6ec65b85390a76 0x22e02e81bf0382 0x174045824705f9 0x22c4f6883e8117))) (q (q (w 0x70402f405d80ba 0x1374688405f837e 0x18ac48d88248117 0x17e32c805e813f) (w 0x152a054c21d05f9 0x1e6c44686e902e2 0xc4c3b3849d071a 0x31dc44e829105de)) (q (w 0x188c3148825117e 0x2c413380a90c56 0x22a429b83cf0a6a 0xd4c02e88b9000a) (w 0x6ec65b805f0fea 0x2ae41f81bf0382 0x27e29b8535013d 0x272054c0ab0152)))) (q (q (q (w 0x19c402c409d813e 0x20943dd836f1b12 0xe7c0af816b02e6 0x274058826709be) (w 0x17c3fa80a9116a 0xf3c1e683c9107e 0x32dc438886d0a56 0x22a40df81c10376)) (q (w 0x315c02e88b9000a 0x7c2558824800b 0x18ac17e4059800a 0x164002801f104a) (w 0x166312885c800b 0x11e023814f1061 0x2164418859910bd 0x1763d7885310ae))) (q (q (w 0x2aa202fc0890a09 0x1427e409d800a 0x2a60028970813f 0x237a055c00514b9) (w 0x1453c40ad800a 0x2de0028a60815f 0x22009c0050025 0x143914009800a)) (q (w 0x3e6002880681c7 0x2372087c0050451 0x144024121800a 0x5060028808825b) (w 0x28ca0a5c0051771 0x14620414f800a 0x6560028d1882e7 0x367a0ddc005128d)))))))) (q (q (q (q (q (q (w 0x1452b41bf800a 0x7d600283f08383 0x29a20fbc0051719 0x142d841fd800a) (w 0x6ae00281aa83ff 0x35820a4c0050291 0x142cf4203800a 0x83e00282228417)) (q (w 0x2da210ac0050535 0x1406f4223800a 0x89e002830281bf 0x3c2114c005047d) (w 0x1409740f1800a 0x8ae002831c825f 0x1262018c0050061 0x1425f422d800a))) (q (q (w 0x8ce00285328463 0x282a09dc0050275 0x1400c423f800a 0x8f6002823c8033) (w 0x85a07fc00501fd 0x1405f4217800a 0x2ee00280ba817f 0x294a033c00500cd)) (q (w 0x140214241800a 0x7c2448820800b 0x94e2e4843e8087 0x139212bc0e31635) (w 0x604118426b845e 0x1dbc0c281408463 0x10ac03788690882 0xeac1d4843111b6)))) (q (q (q (w 0x43c0fb4141874e 0x164415882c309ee 0x50438187270aea 0xeb41d383ab04aa) (w 0x170c439410f90c2 0xeac38187271572 0x5062448877075a 0x21a4220818307b9)) (q (w 0x2bac46d842b0ede 0x21cc08788830282 0xeac1d48275055e 0x189c43f84271066) (w 0x122443b8c570c56 0x43c44141418ffa 0x99c62b8833073e 0x43e24488770ffa))) (q (q (w 0x8bc4418a7105ad 0x21cc2e182d9043a 0x5044258267021e 0x21dc315862710fe) (w 0x315c41987fd0912 0x18b4432410f884e 0x8bc23f410f821e 0x9de2598b1a8283)) (q (w 0x9f62e2822f07f1 0x18b443284b50051 0xa6087886105aa 0x11140b589b50215) (w 0x13ec43487b111b6 0xeac1d484dd09de 0x43e22880aa8217 0xa42e5862b055d))))) (q (q (q (q (w 0xf640fe84d28053 0x90421942818926 0x12a41d38281074e 0x104c312887e8483) (w 0x7f45bb81d10312 0xe9c2e1822f0866 0x219425480291032 0x27dc55c42818482)) (q (w 0x23f4441823510ee 0x13740fe84ef09e2 0x212c1d683a70756 0x21cc0148819003e) (w 0x8d614084a909a6 0x1474441815f1785 0x1cb443f86eb0032 0xeac103857b0c4a))) (q (q (w 0x7c42583ad074e 0xa363fe80291032 0xa3441982790211 0x206400f884b04ce) (w 0x90443284a90052 0x8d414088730ffa 0x6541e3823c8213 0x4261d3810910ee)) (q (w 0x1ec443b897d1701 0x13bc278888311fa 0xe9c1d584dd03fa 0x206400f884b075a) (w 0x48a0cac8730052 0xa440c84a904f2 0x164c14b88828247 0x90c00087250b22)))) (q (q (q (w 0x81c2bd872d12d2 0xeac13381231066 0xedc1d983b5075a 0xa440c801f1096) (w 0x643f88730ffa 0x21dc05782c11639 0x21fc05b84bd0002 0xa040ca81090c4a)) (q (w 0x90443284a9074e 0x3e2000c4a91ab2 0x1d0c43040af89e6 0x42c14b40f98952) (w 0x2ae42ba88830b22 0x206400f884b075a 0x236c38187270052 0xea41d5800110d2))) (q (q (w 0xf9420981888213 0x21cc091c5c3045e 0x189443f80f90212 0x12a4014881910ca) (w 0x12a409140f990ee 0x220c0858a968213 0x7c42588731572 0x2e2438187270952)) (q (w 0xeac000886911b6 0x20641d688770752 0x722000c0f90052 0x8bc22586df07fe) (w 0xa440c8b890002 0x3374050400181f2 0x3e4000886113be 0x624380291032)))))) (q (q (q (q (w 0x1dbc2238c1115a9 0xea40ab815f02ee 0xa440c80eb0756 0x2a7443b40f98232) (w 0x2c6c05f849d166a 0x9438b862310fe 0x23c3fe86df04ca 0x3e443080910112)) (q (w 0x1ac000801f1096 0x5dc3b7815f120a 0x2064075811902ae 0x18a443240918052) (w 0x21a40008091017f 0x3e631480008123 0x38c04980a70821 0x125448281570dea))) (q (q (w 0x283c082800d018a 0x7c1d38561008a 0x416380eb0122 0xa8a053c0291032) (w 0x29c43b88db16c6 0x218462b883306a2 0x21941d383ab0752 0x5ac311887f01f2)) (q (w 0x7c42580910f62 0x443480291032 0x3e443280eb158e 0x253a053c0291032) (w 0x1ff4035876f04ca 0x212c4b78a5108fa 0x71417482ef003e 0xa440c80eb05da)))) (q (q (w 0x10ac07e8876820b 0x1d4437089b511b6 0xc1c1118c571066 0x414430862310fe) (w 0xba417682ef03da 0x3e443280eb014e 0x5ac00083ab0752 0x7c42580910f62)) (q (w 0x24643480291032 0x1d4053c62310fd 0x99c3b7887708de 0x212c012825d04ca) (w 0x206400f80910002 0xfd8052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,933955),(1,14362820694),(2,1121528812863365295),(4,98967590600839),(7,1139547611097399374),(9,98967590600851),(11,67706930105748257946779681),(12,9335174021313803599986),(14,14362787926),(15,1581239),(16,119309226369078),(17,6490925728341436600939762757861424),(18,1072111387911702669827462397966),(20,548919),(21,12281446446),(22,58034195383254618657792033),(23,673463562802440916150704545799),(24,75567051172849114269892722),(25,557138306314228841378277933192),(26,6789163015433541066887),(27,9150422813657874776121),(28,12214255649),(29,136904298848457),(30,15100780658),(31,9150512881256066572303),(32,11142090152090762821673),(33,132506185113696),(34,136903627563161),(35,1135012671697158205),(37,927847637989056527),(38,14362001441),(43,118210453258393),(44,136352327458880),(45,8670933598224585375858),(46,41875550224953371713215537228148113440),(47,113812406771851),(48,6863017558368448749683),(49,34155991687204313848209440),(50,139104932995265),(51,8302012220953280618648),(52,616566683415326498249984049267),(54,279803768724034196522601160718),(56,9335047882586253582369),(57,819735406262214710),(58,136905372598448),(60,465519862336850895076083253387),(61,8781501456184088305830),(63,123709487775768),(66,1121528810648805542),(69,12987503185538090393632),(72,1835075),(74,8855301948774091194429),(76,127558516924462),(77,36271648728984866989113378),(78,869298643206905995),(79,1139534415615557826),(80,1261682),(81,75264487676546081145290905),(82,118209714733110),(83,16643940419),(84,139103053611202),(85,1013429227600052418),(86,9150666055327558467782),(87,5132068675008003069521575332610242),(88,1425454),(89,7121294492848293650486),(90,13893034119),(91,1121520016837673154),(92,9187487455640946892896),(93,4462655062553778140785109888090264),(95,14362239043),(97,118211393020051),(99,8265073695707928616993),(100,1286199),(101,123707273224246),(102,4462655056206179551408873255616652),(103,8338892204898954633331),(104,50180385222982426264936842372453842978),(105,132505111232681),(106,129205905178738),(107,84121834545185),(110,136901479833735),(111,869296444452053127),(113,1121515618656944322),(114,67707483715257492971192353),(118,124258102993071),(119,8892402627795620307104),(120,9187564045424062472386),(121,977381185167450166),(122,1414228693244788762),(123,911199133143421478429101522998),(124,712771),(125,878307490923741217),(126,15975555944613371183118),(127,1013431426623348930),(132,136904969740402),(135,71032693914591963844755650),(136,1008924524165546080),(139,128657223237738),(141,136904768463029),(142,837755852756664378),(143,14430101687),(144,121510599205058),(146,1121523863517569138),(148,75264192533143952200892568),(150,626473226929705890196754145474),(151,626472923665098192828168077426),(152,16712081603),(154,8701433523733667265032464413892622),(156,1138802),(157,75263934296742419026411665),(158,616566683452201953303437639734),(159,1008911880117485601),(160,1058459724369215602),(161,1008924524769583200),(162,968374535937212561),(163,1008911879848075288),(164,1013430876666085521),(165,9187491977934554128578),(166,1139547609687761010),(167,139101644275866),(168,15168061554),(169,9187352347652528423050),(170,9334921798840191492241),(183,58034084702790174990802991),(185,1139527267850444954),(191,100615851221127),(197,7464550728467797728579036809797680),(198,9150287701274698194977),(199,34156139369243294849949728),(200,123709555220637),(201,136905372442797),(207,113810192179339),(208,129758144053362),(209,873790146729820294),(210,76171514199766513588027566),(211,873796743799586950),(212,124804368777350),(213,1139534415279964305),(214,14497112150),(215,1139547611097399509),(216,614090803816393593364407206022),(217,873793445264703622),(218,139104932872306),(221,1013431426220679362),(222,134155586650226),(223,139101643948171),(224,121510464946326),(225,107214464712872),(227,131953878499383),(228,15771975794),(229,1324087979945549830),(230,36574175444396339576037408),(231,75263934269727417660989609),(235,1008924524231794712),(237,819750800968704134),(238,8781695138458473472206),(239,107212048482320),(240,1139547611097399465),(243,15101190289),(244,13577312604387052888081),(245,1204338),(247,4381495706021814894946548746158214),(248,8338896709048270700678),(250,626473226044140565922340946035),(251,118761685942476),(252,76473782584190414391574709),(253,1945599024791339022),(254,123709890822338),(255,1085484072456175761),(257,8302003221452083970208),(260,113809990828177),(261,98967926169768),(262,1013429227600052344),(263,9335137998013873119426),(264,136905372598445),(265,15938495839775165251601),(266,76473745654670719161221198),(267,75264524615085619342999709),(268,137454121533554),(269,132506252238926),(270,16846250098),(271,16980517071),(272,16980492402),(275,626473226634413850035565854877),(276,72846562326917117671702722),(277,76171514199759365017714803),(278,1121528810447405224),(279,15772442738),(280,132506252230809),(281,1121528813467484320),(283,15705333875),(285,134705409581170),(287,9187564039927376658592),(289,11142342363015744405542),(291,16980598898),(292,9150666048727602815144),(295,76473745650166568704155762),(296,139104932479090),(297,13893157006),(298,139104933027954),(299,1121514518608445634),(304,105563519238208),(305,139104664330354),(309,129205100003442),(314,1925234),(315,136904298913999),(317,309519165923789306371334471709),(318,8670938102375042629746),(319,871582330290318916059782643791),(322,100617327632498),(325,136352327688256),(328,9298280537014675341427),(330,1121524414749810838),(331,1139547610761887858),(332,1080969475564880016),(334,279807093454649707523289243680),(336,123707340333203),(337,96721223730091791860858912),(338,127556637737075),(339,155186539079191546771280519075977541050402),(340,123709823721629),(341,16175161458),(342,1139547609419489461),(343,1949810),(345,15101173874),(346,837769598330101906),(347,56826413423925238221193362),(349,52174511276858908223245567086349860904),(350,8855446079355061403737),(355,102266863411315),(356,1139543211977072800),(357,1139547609688113266),(361,1135044009322422387),(364,139104932946034),(365,16644751475),(368,1008911880117420065),(369,12282208409),(370,1950091627960090666),(376,8855365002463449587776),(377,1121515066753458290),(379,111225787599529898595065903),(380,4482863179733005035756951559389232),(381,136905372745894),(383,9335178538103476478066),(384,1080987069696835665),(388,12322825909438941618190),(390,465521978731857021866966466700),(400,136903694557337),(401,6863013045421294633075),(409,41210814262700928316155214492149743633),(411,869290946692645017),(412,76171477324280667835924640),(413,1085496714558021798),(414,8855364976076176875535),(415,1008911879848984609),(417,14362787895),(418,19647258394225192691089440),(419,130855843946574),(427,12322933991431280402446),(429,1135039612953567401),(430,1139534413736288416),(433,137454054645899),(434,1139547610761625714),(435,8265105217604838694970),(438,1135044008248418419),(440,100615851237521),(441,55314075418129009113047068),(447,23878683284360327426474001),(449,1135012671898730652),(450,11843296142911737389103),(451,13577366650333239771216),(452,111225344855148633803726895),(458,139103322112160),(460,1139547610493157490),(461,7158142938951252525190),(477,2434178864865653355518960026845218),(478,7600923335263932358715),(490,9335070417079615242354),(491,16174932169),(494,1121520016703488160),(497,963883583378350214),(500,279807093454708262015361998880),(502,279801350429790208583092281358),(505,10537345174),(506,8265136755452319170704),(507,124257297678391),(508,8781668110812925313198),(509,8634004010904221769771),(511,11476754546),(513,9150666052578712027296),(514,1139547609687883890),(515,1116981226327212048),(516,136903627710614),(517,1957934),(518,1328620169291456522),(520,136905372573872),(525,1925267),(528,136905372663992),(530,9150688560678224183411),(532,136353267212366),(537,1802354),(538,1076478522334298255),(539,15772016754),(542,10738704519),(545,124258706972807),(550,279805884528870633537433624608),(553,626473226745130338876258680988),(554,75263934278739563174346897),(555,5903660745403007025180),(556,1080969475833340048),(559,9150602993385151545458),(561,136904298913975),(564,279803768576604373966018437152),(571,1008923428546789520),(572,2031671),(575,1058470171139063982),(576,75264487699076176057335889),(579,1974386),(581,1121528812796248178),(587,8781668094868395991155),(591,8633913996085943459883),(594,1117015863091470423),(595,16644489331),(596,2056306),(600,1126007121710071922),(602,15235473615),(608,124808999649394),(612,483383),(613,91277847339953085911261201),(614,67707778719033190731882592),(615,343044507442738779007729504566237886537760),(616,1139547610493419634),(623,20771479611373918284407259527203119136),(624,2072622),(625,1433714),(626,124257297678450),(628,307039356319737415769300418588),(636,235),(639,9298280537012527595635),(641,623997346519066714172261089327),(643,123706803437713),(645,123707340308633),(651,100616455217266),(652,56826339632434347766923404),(653,7158165463546794827919),(658,138552827887740),(659,1695858),(672,1532061),(675,833266548525621398),(702,1080962878159519856),(715,1139516820207960209),(732,76171551088753261007356125),(760,873799495061864586),(763,96217536315537),(770,309521584070576447957808676896),(793,873799495061749898),(795,15238136625741238329386),(802,9150639005135377129515),(807,75566645434563578895384714),(824,100616052547719),(828,136905574195384),(829,8855491099955487432747),(837,12953297038),(839,41875550224941885146564326238527291406),(843,3547451),(847,3481873),(848,3514641),(852,1139516820744831129),(857,1837534626315943990),(860,932345738918305937),(862,3350823),(873,3383611),(876,6936768500368373817357),(879,80273610948675),(885,3547457),(887,136351924568119),(888,136351925583930),(892,136353804828750),(900,139101174431901),(901,1080944184179867760),(909,84672462856331),(911,1013428676904624273),(930,614090803816240464929762656390),(931,129204361674891),(932,1925340),(937,702645114417979425),(938,3416445),(940,139101174341777),(944,702645114417717281),(963,684627416971264024),(980,1080969473349263407),(990,118207634554904),(998,819735405792378934),(1000,837749804301860922),(1001,864771402066083904),(1004,927840490828922958),(1008,1008886590141939808),(1015,2048241),(1025,100615448510488),(1029,2072783),(1032,16979828890),(1039,9298239962829606887517),(1101,9298122867041077305433),(1121,132506319249577),(1126,100615851294873),(1139,3383599),(1140,10537345171),(1142,1058448728514674830),(1143,11584848044703789326362),(1145,8855301932278463569979),(1146,113810192146567),(1148,16711868569),(1149,16779018387),(1150,1135039612953829577),(1151,16644751542),(1152,11142315338119512449038),(1153,123706803404945),(1154,118209782169742),(1159,136904365957321),(1160,76473782561672416254984396),(1161,2072733),(1162,2629947),(1164,1139543212648366288),(1165,127558516924591),(1171,118208238657678),(1172,118208238665881),(1173,1121527164267323593),(1176,6715272446999947296814),(1177,3514721),(1179,29319845686888028321480733),(1180,13087727702),(1181,136353804419100),(1183,3416379),(1186,76169447916704787734986908),(1188,14430109903),(1189,9335178522163108225184),(1198,138555109851260),(1200,106115020226720),(1202,117660630564928),(1204,3547439),(1205,1139516820342284448),(1207,100617260753046),(1210,136354475982944),(1213,7121280982050149761170),(1215,136353804664890),(1224,2892079),(1226,29319845722916825407553568),(1230,14430003350),(1231,11585361481450796834863),(1236,136355549724784),(1239,2072814),(1240,19647258394225192422604814),(1241,14429716627),(1242,3383631),(1247,1139543209829310624),(1253,47153494062834282639663137),(1262,3481969),(1269,14497276099),(1272,118208037339289),(1276,2048147),(1277,74960559017599351705911430),(1283,968374537212289166),(1284,10537279627),(1286,19647258394225192691040270),(1287,1121523862846480534),(1289,123155705282656),(1291,19647258443765338347929626),(1295,113810192121991),(1296,14020088509751603503133),(1298,1532051),(1315,14020088508102268911676),(1318,13577366650333239574576),(1319,130856313806990),(1320,14430101646),(1330,7084387452663326171179),(1337,14430101679),(1344,14429577351),(1353,123709823721632),(1361,129206576603334),(1365,7932924206095166226566),(1368,130855911104678),(1369,136904298913942),(1370,1139548161054572717),(1372,13356005721448725102666),(1373,869298094524833945),(1379,14430101654),(1382,136349106462736),(1393,616566981956874076480680189984),(1394,14497276039),(1397,37783101309046414865981457),(1401,118208238592135),(1403,9298212957725321977899),(1409,136905574195416),(1413,118761685704851),(1417,1532043),(1421,14497276111),(1423,136355548913776),(1425,2535581007247017824929279593553934),(1430,2072751),(1436,14429634695),(1441,14497276051),(1442,113811735707783),(1446,1445724207648178236),(1455,130857454813223),(1458,8855121781696299016225),(1459,75566645434545984024690822),(1465,1085498367919333575),(1473,851282596369686674),(1476,14429905031),(1481,1974507),(1482,37783211944482009621430304),(1484,101167351988371),(1494,136353804320784),(1505,11806479192865622065184),(1506,1139547610493149365),(1514,136903694672041),(1516,123709823844545),(1521,7379494858986439647366),(1522,136905573720233),(1528,100616052621459),(1532,11745362059),(1533,10738606219),(1537,100616052613262),(1538,113810192122001),(1542,819741454247182390),(1543,4612122915974116933661),(1547,8855504605810728960144),(1548,309519165923712737481087778833),(1552,819754099772031030),(1557,30908242657111673064529238687224348704),(1562,106114684625049),(1566,6715258919705907961910),(1576,873796744135131270),(1578,71939720181062681064857742),(1579,187),(1582,101167352111254),(1583,1121528811319795872),(1584,1008890985369165867),(1585,11806208973588706598929),(1586,118210050654355),(1589,124259244040358),(1592,123709555286161),(1610,1925274),(1617,13577312602188029493265),(1618,12987070831177165439005),(1624,96218006102151),(1633,8892204438074592379026),(1634,8781668110263102259334),(1635,100616455323795),(1646,118209782177926),(1650,74961665934851357686300822),(1653,118208238690451),(1654,968374534997622918),(1655,968374534997680271),(1657,62266099870727869073277062),(1663,55617118610871343442477204),(1672,12987016787981905813536),(1673,8781704123665549222057),(1675,136905372827824),(1681,13577312602188029632529),(1685,12282232979),(1686,7158165463545855164550),(1689,10067493003),(1690,1925295),(1692,106663836344454),(1695,15101173914),(1696,8634085116382599127127),(1700,1071953480082833547),(1701,16980467887),(1705,76171514199768713148104873),(1708,2048175),(1709,8855364996965891448886),(1714,12987016787981637378080),(1717,1008925627905581208),(1731,309519165923789313519502458912),(1732,100616052646035),(1741,96218006134923),(1744,100616052621465),(1746,2072811),(1769,124806650757288),(1778,824254950486007947),(1783,9187577554575019221164),(1784,118209849516207),(1786,8633760842366491402264),(1790,1053941280395296874),(1796,9187564040474582171816),(1797,9187564040474582122543),(1798,16175194158),(1805,16779018379),(1809,11806425149670160719904),(1812,136903694753961),(1815,9187491965288492302489),(1828,91284746309640615218200616),(1842,136902151151773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c07e80eb017d 0x20641d583a90862 0x1b7a07ec0010052 0x56c33880c117f6) (w 0x1bc3b7818502b2 0x206404880fd00d6 0x12cc05340c18052 0x218407c88651636)) (q (w 0x30604880010182 0x59c07584550edd 0x12cc28e84f10f62 0xa440c801f1096) (w 0x29c048c09102be 0x1ff405f80c10002 0x29c00040bf8002 0x30659680be814f))) (q (q (w 0xa8c314809110c9 0x21dc55c872d0dd6 0xeac439823705f6 0x7c42583ad074e) (w 0x206405f81d50002 0x220c1a984f90052 0x29c00f884b0182 0x315c01488191066)) (q (w 0x5fc50487d28003 0xc4427f402986e2 0x1f40ae40918ad2 0x5dc675814480fb) (w 0x1c1b88cf2814f 0x2fe0708113001a 0xffc050839b02a1 0x170c59c858f133a)))) (q (q (q (w 0x293a060c21d045e 0x7d428e40f98d0a 0x19640c384ef072a 0x416250851481fb) (w 0x42e38383090a29 0x44e03a84770521 0xaea091c4a30a29 0x1a5c1c8838f03ca)) (q (w 0x17b417241458dd6 0x207c6528b950e2e 0x2c405f867b0f7e 0x127409e8353115a) (w 0x233c42c8ac71566 0x7c0758b0b046e 0x20a445086630cb2 0x18ac3148b1f13f2))) (q (q (w 0x4f6512884303d6 0x49c3158bf11051 0x49c050813d02be 0x22b415e827e827b) (w 0x626276851e82d7 0x145a0cac24705fd 0x19ec1bf41eb83aa 0x80c280851e83db)) (q (w 0x88e00084e883eb 0x137a11ac001054d 0x7c05940018002 0x8f63318e1a8167) (w 0xa2120c01f12f5 0x85c11f4029803e 0x8fe00f89fa842f 0x1d1209ac1690269))))) (q (q (q (q (w 0x3403c4169803e 0x189401d885c80f3 0x97631480028077 0x4e431489050005) (w 0x4e6589812b0112 0x20a213ccc190ed1 0x259408b85251856 0x20ba08bc01d0c5a)) (q (w 0x209c40b881504f2 0x48426a42799052 0x18a407c801c8243 0x22409c84db0952) (w 0x12a426b40898256 0x994037824a81f3 0x2160ea80848273 0x6ee28e81bb0a41))) (q (q (w 0x44e2b080050225 0x23b40038323086d 0x74e07381d3011a 0x193a13fca6510ad) (w 0x26a140c5c30cc6 0xe4c6b282bf07d6 0x26e370870d0722 0x34a146c54718b9)) (q (w 0x26cc22b40d3851e 0x32401c428f95e6 0x5940af828f003e 0x594064875282cb) (w 0x14340eb801f0072 0x1fe03f87968193 0x1f820b2cceb0999 0x33ac02f8111143e)))) (q (q (q (w 0x12428c807880bf 0x1c240ab81590222 0x2bac45641d786fa 0x10e41d88ab0086) (w 0xe4021862b0391 0x22cc0b28777003e 0x2c40ac805103ae 0x4640ab81111b36)) (q (w 0x3240af805f1112 0xda418682b68087 0x44402880490086 0x33ac08c815702b2) (w 0x10e064801f02be 0x1ee40b081430eed 0x32403f815f0086 0x1460d483f68087))) (q (q (w 0x7c01c815f1366 0x2fec62b815f15e6 0x624101405f82be 0x50e25984788223) (w 0x4440a180ff17b1 0x10c00f803902be 0x3fe07f85208223 0x4443b881610f65)) (q (w 0x17e02f80c900fe 0x117c0de83d50671 0x27ac259820d0c46 0x7c1d883c30782) (w 0x10c0af8ceb0482 0x64400f806680ff 0x315c021805f00fe 0x123410681ac8087)))))) (q (q (q (q (q (w 0x10d4493405f8782 0x2a04049406781b6 0x10c033822080ff 0x172c03f406782be) (w 0x57c493804f00ce 0x19e110804300ae 0x1fe00f81a903e1 0x4c61a831b19fd)) (q (w 0x23d403f4013817a 0x1fe02b8927009e 0x37c00487090069 0x36c009807f0126) (w 0xd602b8927009e 0xe8c2128c170d05 0x6dc1bd89bf0146 0x70201ac0db006a))) (q (q (w 0x36c01a80710a12 0x19c0af80430d52 0x272c07e8a12806b 0x32c400981c307e6) (w 0x19c01a896b066e 0x15c493804f01b6 0xd60af80430d52 0x6a415a862b02a1)) (q (w 0x2bcc0aa87590026 0x7c01c86a9006a 0x57c493804f01b6 0x54201ac04300ae) (w 0x13c00981a9034e 0x267457980570027 0x6ca033c0db124e 0x15c02780671366)))) (q (q (q (w 0x36c4938af3133a 0x1c6540892680cf 0x267402b8013124d 0x57c021807101b6) (w 0x9cc03d83a28027 0x15342a484b50126 0x251424d84bb08be 0x319447480c51686)) (q (w 0x19c03880130366 0x15c0af8927009e 0x10c06d899d006a 0x12e406b8be28027) (w 0xe8416881070206 0x36c0af892712c2 0x4c02183150372 0x4e00f80390c56))) (q (q (w 0x1eba01ac0e91671 0x10e3b0876d02c2 0x96412d81f30415 0x19e27884d480af) (w 0x3ec0af80ff0a39 0x34fc05540718026 0x36c03380fb00e2 0x1c6009815f02ae)) (q (w 0x33740d483f70071 0x26cc01a80710256 0x1ef40ab407182be 0x4c3f087d302e2) (w 0x1c40af89b3006a 0x1fe0af892880f7 0x1fc0af8bfb067d 0x1ee038801300f6))))) (q (q (q (q (w 0x4ac08c802d1425 0x57c4d9807100f6 0x4e62b80350026 0x33ac05380510f99) (w 0x1504504817715e6 0x315c2648840805b 0x7da01ac01f104e 0xc60718031078e)) (q (w 0x5e404e811500f1 0x1060f2804080a3 0xb2c26885670151 0x1e61a7839080e3) (w 0xe8a03dc4fb0f71 0x92203fc37b049e 0x24662409d892e 0x15e02b8c5c8147))) (q (q (w 0x1eac413827b1051 0x51205ec81d102a 0xa3402b40c584be 0x2c6c001405783aa) (w 0x35e24e84a10193 0x36e58d83db021d 0x26e222809b0bad 0x2c202bc5cb00ad)) (q (w 0x14c42e940df886e 0x137428940e98a5e 0x26e39a809a81fb 0x26a07fc09d0161) (w 0x285a03cc6e100f2 0x2a43a4409b821a 0x6a40298de48153 0x14e2e1809d03a6)))) (q (q (q (w 0x27621b822f0501 0x68a076c0ed0161 0x110c0448c6b0186 0x66c12187e88207) (w 0x43e05288fe820f 0x44647f86270149 0x19fc3d58263044d 0xe3a0a1c34b06a2)) (q (w 0x1ea0a8c591169a 0x18540ff407b89de 0x168432b8919025a 0xa0c5e28e08825b) (w 0x84403a80d3045a 0x12bc0d740758ac2 0x16f403a81ff03ba 0x26c203ac1310ac2))) (q (q (w 0x8dc48d40d386a6 0x38c24a41559a96 0x16e426c41598822 0x42e38b810a82c3) (w 0x137427d83bd1329 0x2f142ad818e82cb 0xa5c3ec834b0b22 0x99c0b2814d080a)) (q (w 0x2f946ac849d0162 0x596254825500e2 0x1d2030c31100c1 0x4c42b0812d046e) (w 0x345c2d78c2080eb 0x108400281290632 0x4b62b0802103c2 0x180c0a8c1511a2d))))))) (q (q (q (q (q (q (w 0x2c0c002835305de 0x16010882f0842 0x65c28e871f03f9 0x12a4159803082ef) (w 0xc7c0598aba8063 0x62627181408167 0x2c20c7cd590161 0x314410c41919a6a)) (q (w 0xefc1d780ac832f 0x8ac3a440ad8762 0x147a0d6c13107ae 0x52e0dd81fd0296) (w 0x5dc09d84c303f9 0x5de1e982a48277 0x328c1ab81c50ab6 0x2a4c23941af849a))) (q (q (w 0x106421941b78a3e 0x18ac00182571292 0x2a8a0dcc4790c5a 0x83c05485a116e6) (w 0x8431480c88153 0x6f600f85270193 0x46c1d041b98372 0x1584077822d062e)) (q (w 0x18ac13a40ef98be 0x7065fd870a8237 0x95429e807f1bdd 0x1fe1238687036a) (w 0x7c0e1c4c109c9 0x72431680028393 0x16f407741c98c56 0x24cc045894a81df)))) (q (q (q (w 0x12c48086c90cb2 0x1da41d180b104d2 0x30842cb837b12d6 0x20a425382ad1c52) (w 0xd440e8821102a 0x129a025c01f0042 0x13e4025801f00ca 0x6ca025c1b90392)) (q (w 0x33ac61080b300a2 0xc1b68e6515ca 0x208405e8629094e 0x20bc01081b909f2) (w 0x12e00f81c90096 0x7c02580ef094d 0x189405280028097 0x14600f807f105a))) (q (q (w 0x1cc032caeb0ed1 0x27e4345843d1262 0x2f400f881d0952 0x20544148051105e) (w 0x121c01a801f1042 0x6e40e484f90096 0x12c26488348097 0x18b4071800280a3)) (q (w 0xe5c0a68365083e 0x14f41cc84d11bde 0x95425881b50442 0x11e4028801f048e) (w 0x13243d640738c56 0x9b41b083ba814b 0x29345108a4704de 0x1c3c4ee8755070e))))) (q (q (q (q (w 0x139c22785130e22 0x1f3c424876b0b26 0x18c405284c9107a 0x1cc028818302f2) (w 0x18ac08d803508f2 0x132441d4035838e 0xa1c1164035806a 0x18ac00181250916)) (q (w 0xd6c23c85610c5a 0xd608d803500e6 0x52a028c11900cd 0x6c2033c1bb0986) (w 0x9140ed40738352 0x23604680b0814b 0x2c2049c2450125 0x75405840b384b2))) (q (q (w 0x21e04380b081c7 0x2c2040c0810161 0x91414c41258b9a 0x5363a380b08297) (w 0x2c20d8c24503e1 0x330c05841b39962 0x6ee68980b08373 0x2c20e3cd490161)) (q (w 0x37c405841d39206 0x75e122847e83ab 0x6920edc2451555 0x73c05841a5848a) (w 0x7764b780b0839f 0xfe20f2c4e30161 0x17dc05841f1848a 0x33e06780b083ef)))) (q (q (q (w 0x2c20ffc5070161 0x29cc05842038676 0x2e605c80b0841b 0x9f2107cc550161) (w 0x91405f4219848a 0x7ae0f580b0817f 0x2c2089c1130161 0xa340584085810a)) (q (w 0x5560aa80b0844f 0x2c20a0c2450281 0x15c058406180c2 0x14e02980b080af) (w 0x2c2096c12d0161 0x2fe40584005800a 0x136009804c8163 0x132051cdd30145))) (q (q (w 0xd601a82418c5a 0xd400f84f9104d 0x6f601a81bc848b 0x25c6888137065d) (w 0x24fc3508933026a 0x9a448086c50d92 0x16f424f806f1052 0x1eac32c868709c2)) (q (w 0x9142b8881502f2 0x1da40de881d088e 0xe440d804b0306 0x4d600f80351042) (w 0x3cc2538e0b0225 0x2f4243835b046e 0x15c40bc8135105e 0x12c0c181bd048a)))))) (q (q (q (q (q (w 0xd441080391036 0xc41a14035803e 0x188c00f810e8097 0x44e00f81c9105a) (w 0x7c156835d1841 0xb4c0fe41359c52 0x3cc5ec8521026a 0x7c0c380cb1036)) (q (w 0x44c40d80668197 0x7c0e48035030e 0x4ec03281e480cf 0x19c40e801f1036) (w 0x209c065807f105e 0x44c077882909f2 0xd40e48815030e 0x6cc08e401f803e))) (q (q (w 0x20da01ac17513e2 0x5da032c84308d2 0x4ac0b04067838a 0xb642e1850280ff) (w 0x2ba065c21d045e 0x119405540af878e 0x2ae0c281ab03ea 0x6d2077c19d020d)) (q (w 0x91c0c740f38c56 0x46407c41078c56 0x137427387ad01f3 0x1bac01141139b0e) (w 0x9c40f482f50e7e 0xb401a876b0f1a 0x83441b8113008e 0x7c418862b1076)))) (q (q (q (w 0x210c08388490b26 0x18b400e811b1082 0x1bc400e803105aa 0x20d431582d50c5a) (w 0x24cc04582968047 0x388c14e86e90b22 0x13742c883e8806b 0xd41a5840506ca)) (q (w 0x7425a8837006b 0xb5437780f30c5a 0x210c00f88310c56 0x7c2045c83b0046) (w 0x3e2079c5c9096a 0xa741f4804709ba 0x18b400e80f3106e 0x20ec04588490b26))) (q (q (w 0x46c420862b05aa 0x8c421801f1062 0x189c0258846803b 0x20d431582d5003a) (w 0x11242b9842c803b 0x8e09c81e900de 0x132a00ec2410039 0x132400e404b84d2)) (q (w 0x23240118782803b 0x3ce0bd82168117 0x72083c2310f45 0xaba00ec62b090e) (w 0x83412e4113824a 0x2be1e580ae8237 0xf7c0b981950f99 0x206c04480af04a6))))) (q (q (q (q (w 0x113c13c40af848e 0x74414801f0ed2 0x44e08d8112823b 0x9fa07fc23701fd) (w 0x28243dc411b803e 0x31a092c33f0fc2 0x57c5a287e101c2 0x4d61a98604818f)) (q (w 0x74064821911fd 0x84c3c041378226 0x1ac041849d004a 0x22c45288b1b01d6) (w 0x2c7c31182db04ce 0x7c09b81890516 0x137409a41378226 0x17240548749105e))) (q (q (w 0x206c40a801f102e 0x2a600e882d01ae 0x50206bc1450e2d 0x7441081130152) (w 0x106c11f40a9826e 0x44c0eb80890762 0x2a60c480a9058e 0x1f3209ac01d0191)) (q (w 0x4de04484a911f6 0x7441681350221 0xb6c44081028223 0x44405482370c46) (w 0x137431b40a98a4e 0x31606287168223 0x23c25a811f0361 0x44c312800314a2)))) (q (q (q (w 0x36c16d8140811f 0x23c44080a90226 0x8dc08182da8153 0x20b405485271102) (w 0x4fa054c01d011e 0x39404180291806 0x34ac0d440db82be 0x2d1408981d70112)) (q (w 0x74054803902be 0x36240cf807281cb 0x4fa039cb450b92 0x40e0af82e10d72) (w 0x5a411f8461068d 0x40c6c4819f002e 0x57c5a285c9084e 0x20c60187a2823f))) (q (q (w 0x21743e1818d02c6 0x7c0568073011e 0x2a401c815f0b92 0x7f428f4073803a) (w 0x117410d82c911fa 0xe408f80e500e6 0x7400f80a902be 0x2e0c0fc4073884e)) (q (w 0x8dc00781a48107 0xa14128408f8042 0x2b626787e08153 0x39621380f10429) (w 0x91c12880830569 0x204417c408380e6 0x20a40578137187a 0x3240418195000e)))))))) (q (q (q (q (q (q (q (w 0x209c1338001105e 0x205441188211052 0x1cc00e801f102e 0x1f42003c11309f2) (w 0x224041c01f015a 0x2d408984f91016 0x18a429340ad800e 0x1c05680c30006)) (q (w 0x206c0728072800f 0x6b415540ad803a 0xe12056c073015a 0xa5c0a1838f0b22) (w 0x158433c822905de 0x9540da852307ae 0x109c0078021048e 0x7c40b80730b7e))) (q (q (w 0x74413881b102a 0x3e43d5400f8226 0x23c57184dd09ce 0x2084056800f105e) (w 0x7400f8817102a 0x1cc0038113084e 0x23e5c98006801f 0x1352056c21f000d)) (q (w 0xbec4878d390456 0x3c05a82370262 0x2b40478073000e 0x1e00385bf055e) (w 0x1cc003827704b9 0x822003c5c9055e 0x5c0638c0506e6 0x36c0998d89033e)))) (q (q (q (w 0x3e0af8b450206 0x13200bc3131c5d 0x1362047c0070c52 0xec254826103fa) (w 0x57c5a2804d109a 0x7401c800f011e 0xbb201dc01f000e 0x6a40d181a7032e)) (q (w 0x2d1404484a91a56 0xc4c0f7408982be 0x5b43c38803098e 0x4400a81e703be) (w 0x23c01d8089077e 0xe4007815f168a 0x1c039801f003a 0x934033842e800f))) (q (q (w 0x102c0c880fe801f 0x2f2033c4a70077 0x74417811d005a 0x63c32c8073800e) (w 0xc8a044c25d0322 0x22407580e30836 0xa5404c408f84ba 0x19c04480eb03aa)) (q (w 0x7da033c08f046e 0x19c12e408981b2 0x3ac071832280cf 0x2e431188b0811f) (w 0x97400e8821011e 0x1964088406780ce 0xb43d58351126e 0x127c03981390ed2))))) (q (q (q (q (w 0x205403c88e709f2 0x734133881d0f96 0x205c00380671ab6 0x97400e8829003e) (w 0xc8c50382ec815b 0x90c12581c500d6 0x1e447384f90c8a 0xa2c42387f104ce)) (q (w 0x19c00f84290c46 0x2be05680eb000e 0x123449c8261029d 0x2d60758409003e) (w 0x7143b684dd00d9 0xc8c677806b047a 0x98420d89050fa6 0x1b616380eb003e))) (q (q (w 0x17457580290ed9 0x217c03688570173 0x213c17882c7016a 0x1c033801f1062) (w 0x3f2036c0af015a 0x2d9c677823d0602 0x24e42e1841b0cc6 0x2d666e8905091a)) (q (w 0x11ec20b866b0445 0x144c2ea83ed0266 0x1a3c0cc89b10a2a 0xc8c67781c50602) (w 0x1140748157003e 0x9439f8717016a 0x3374482814f00d6 0x24e416380eb0812)))) (q (q (q (w 0x1c0368267091a 0x2f60578067015a 0x11c3428b5f1361 0x156c05e80bf09b6) (w 0x53c05a82370316 0x1ac01287170e7e 0x24e400f8cdd120a 0x10241638267091a)) (q (w 0x2bc033800700da 0x20da036c0ad01d6 0x7ea057c00707f6 0x1b412e40b5804a) (w 0x233a05ecb1f00db 0x33bc0a787a901a6 0x21e466e890500d6 0x4f4421801f10b2))) (q (q (w 0xc8c0e282c70812 0x1b409e806701d6 0x1b612e80ad017a 0x22cc1a98c611419) (w 0x284c482806b029e 0x7c429886b1076 0xb1c204801d1042 0x208407586231162)) (q (w 0x7c4298267003a 0x974033806d115a 0x1b648a838e80cf 0x69a056c06703c9) (w 0x15c0ee808d010e 0x2845c48cdc80af 0x7400f8817017b 0xef404d80a08187)))))) (q (q (q (q (q (w 0x2bc0e68301014e 0x1c00f8837112a 0x70c07580c104ce 0x26e03380ad0186) (w 0x90c02081e300c5 0x1e435e88e71c92 0x211c3f886b30c8a 0x30404d8445039a)) (q (w 0x30c13381c301d6 0x12340568067003a 0x9ac01a80728083 0x104003801d103a) (w 0x2f403380ad0186 0x164001404180ce 0x1c6a02cc01f0082 0x3d2031c7d304c2))) (q (q (w 0x76403e82ed021a 0x1a5c025876d00c6 0x12746b2871712d2 0x42442b80a900e2) (w 0x2e442f4063909a 0x42442b811b00c6 0x213c41880ad00ce 0x1c178801d102e)) (q (w 0x942031c059003e 0x35ac488812f05be 0xa402e825500e2 0x1c5c4b4804b0eda) (w 0x215c06c878f0246 0x16408484a900c6 0x2134427881705e2 0x1c00e801f1062)))) (q (q (q (w 0x10400180ad00ce 0x356c0e6882c8097 0x2b40258007003a 0x17600386f880b3) (w 0x1bc0ad817d0ed5 0x41438b802500d6 0x211c1b38065006e 0x11141338003000e)) (q (w 0x104025805900ba 0x4344774063815a 0x1ac0ad815d080e 0x239c36989010272) (w 0x1fc432288c700f2 0x19c13a82670c4a 0x104025805d0006 0x231a031c063015a))) (q (q (w 0x80410381a10c4a 0xafc1a7859101a2 0x277471180ef0712 0x1c4429786eb12d2) (w 0x359422680370e2e 0x18c06c84a508d2 0x7402c805d088a 0x99c020800300ce)) (q (w 0x209a01bc0ad0096 0xd441780010196 0x7440a8823103a 0x2b40258067000e) (w 0x59444b4059806e 0x218c084888f0002 0x1c00f88371116 0xdc056804b00ce))))) (q (q (q (q (w 0x23343c6405d80b2 0x24cc02381230232 0xbdc2c9873d053a 0x7c42481091082) (w 0x1e2031c035088a 0x1c1c4da896901de 0x37d43d2406584ce 0x20c02380dd053a)) (q (w 0x574093812b0232 0x128c24780b500d6 0xd42228267003e 0xdc02c805d0212) (w 0x2b402080030096 0x2bdc121407380ce 0x1bac4b481c51786 0x3594177871705d6))) (q (q (w 0xd4133807308d2 0x16402e80630212 0x104001804b006e 0x2039c067015a) (w 0x128c44d8d410f32 0x22c50480468003 0x25a44ee8e231786 0x359438b87110dd6)) (q (w 0x38406c84cf0002 0xd4133801f01ce 0x18c403180650212 0x12c01b805900ba) (w 0x19c05680410006 0x3ac02b400180e6 0x7405e8828806b 0x10603b8d32806f)))) (q (q (q (w 0x403380371351 0xcf4012810a8097 0x7c42c83010f52 0x1c00e88291122) (w 0x405680370006 0x1b4197402580ce 0x5fc177810d11e6 0x104385863300fa)) (q (w 0x21e403381090cf6 0x4f4421801f10b2 0x2b400e80011052 0x35a012c0250096) (w 0x13742be816b044a 0x35ac2b38911178a 0x95403881bf17ca 0x210c00f8859116e))) (q (q (w 0x42433d80d91122 0x1c43c804b006e 0x4ac03384a9015a 0x20a401280e70e16) (w 0x166000813d003a 0x233c60780c51949 0x22dc47987bf00b2 0xaf4421801f10b2)) (q (w 0x94084867b01b2 0x74414804b006e 0x166056800100ce 0x1df409189910271) (w 0x16202ec8910602 0x42433d805d1412 0x39c06c870b0f3e 0x12c01b8003004a))))))) (q (q (q (q (q (q (w 0x20a442c813d015a 0x1c00e801f0002 0x2f44ba400180ce 0x19c000801d1042) (w 0x22cc03d8404804b 0xde1a5835306a2 0x714369899f05cd 0x8d41a286e105de)) (q (w 0x12e10382671c46 0x9408488ab006e 0x1f7c42988ad015a 0x19c00088211076) (w 0x1c2a000c01d003e 0x4f40e380b3011a 0xf2c1e080ba804b 0x6dc154851f0a16))) (q (q (w 0xde0bd84f10232 0xa84058843d047d 0x120413c405982f6 0x2fec338823e80bb) (w 0x16a031c1851a56 0x384075820f00a6 0x74c0ff808101ce 0x38c2058001000e)) (q (w 0x142c28d8c0280a7 0x1fc04e405b8302 0x1962e1822f0442 0x8e3b580231081) (w 0xcca033c4a703c9 0x2eb44ae86250892 0x3ac00186f912fe 0x37c0f5822100ae)))) (q (q (q (w 0x19c01580530076 0x26a201dc40b000e 0xec414813d006a 0x129c0874035803a) (w 0x2f4001403b803a 0x7c145885d0c4a 0xfc0d740538076 0x26d44ee8063159a)) (q (w 0x2f0c37086e711ce 0x10a4133803b11aa 0x19e3118847000e 0xdfc1a889130f85) (w 0x36940558645159a 0x10a416d884700ce 0x25fa033c0070c46 0x192036c03b017a))) (q (q (w 0xd40298067043a 0x18c01d40658002 0x66c1a240718002 0x1ce10382670096) (w 0x12c1a880371275 0xc31287f1118e 0x1b40328071017a 0x7401d805300ce)) (q (w 0xd601a8001000e 0x20a458f80bd1351 0x147201ac01d006a 0xee25983dd00d2) (w 0x7c1a58405008d 0x12e00f8047013e 0x4ac0fe81ff00b9 0x8dc04787cd1256))))) (q (q (q (q (w 0x7c0c88b430cb2 0x12cc5728007003a 0x401a818f0816 0x1472029c6290006) (w 0x1760c28c7103fa 0x26d44ee80f7001d 0x318c37086e711ce 0x1da43d5844900de)) (q (w 0x7c40b8815103a 0x5ec2318007003a 0x7c02e87a90076 0x18a400184b3000e) (w 0x3e0298001006a 0x12f426181fd0291 0x401a803b80ba 0x32c224811680a7))) (q (q (w 0x7400f881d0ed2 0x63c0188053000e 0x3c00080350952 0x215c575885e8063) (w 0x7c418884f0eda 0x8c41b405d800e 0x80436c4023800e 0x1bc1bf81e9012e)) (q (w 0x1dec4478dfd0892 0x277434f802300e6 0x1b8437388e7136a 0x424179805d1c46) (w 0x11c1c1803117aa 0xf4003801d0032 0x12a40c7814b0f52 0x7c0078001006a)))) (q (q (q (w 0x127c1bf401980a6 0x205c40e87690196 0x14c003801d003e 0x130c02584a9031e) (w 0xd4007803d0032 0x54c22940318002 0x12a400f82550152 0x78c20681ca808f)) (q (w 0xbc4d8842d040a 0x1124037837f1a46 0x1cc3bd888f0f3a 0x26d44ee869f0046) (w 0x388c37086e711ce 0xc4084804700ba 0x7f4025840f06c6 0x6426184c7016e))) (q (q (w 0xf4254818f0f52 0xd4003801d003e 0x3e029800f0002 0x82c11c820f00a9) (w 0x73c0518087029a 0x39c07584590e16 0x102c0718057004a 0x4f401a8007003e)) (q (w 0x7400788290002 0x2540f6401980a6 0x2164000803709f2 0x20a40038891003e) (w 0x3c029877d003a 0x189449c400f8032 0x74007881b1102 0x8e31482748033)))))) (q (q (q (q (q (w 0x960da83531109 0x8c43a862900e6 0x64318805f0006 0x213441a887901da) (w 0x3c1d883af1036 0x600e801f0002 0x3e1b88a09047d 0x13c00ccd2b047d)) (q (w 0x7c09f8da11806 0xe40af8671001e 0xe4031801d0002 0xcfa007c01d0002) (w 0xe400f82e105c6 0x8e007801d0002 0x331c3b080d900ad 0x57c071802b00b2))) (q (q (w 0x27c11d8ab4805f 0xcc20184c50aaa 0x2c8c4634031848e 0x2eb437c897f12ba) (w 0xbb406a80310c4a 0x764013801b0012 0x24c1878305058e 0x300c02d806b009e)) (q (w 0x4c0af80d90a16 0xbc3d48007009a 0x400e80390046 0x10a004c01f001e) (w 0x1c00f878f006e 0x6e00e80010072 0x18945d6816d0f45 0x3c01180090036)))) (q (q (q (w 0x26000804d0026 0x4f40af86710381 0x3e00e80010072 0x3640b383f30f7d) (w 0x21640078b650efa 0x740008039003e 0x13c69640098012 0xc4c6d08c031732)) (q (w 0x6e0b88124801f 0x4fc09983710052 0x57c338800f028e 0x45418985f08047) (w 0x8c170833f119a 0x7401c815f003e 0x4004803b0047 0x8c0038036804f))) (q (q (w 0x9c00e80390012 0x10c3c7402f8002 0x9c00b802f0ec2 0x57c00f80090046) (w 0x2600e80010072 0x13400bc6251101 0x1eca013c0010012 0x59c3c8880307e6)) (q (w 0x4400581df02da 0xcb43148024805f 0xa7c12686c5127e 0xba4086806b038a) (w 0x3684601816f05d6 0xec418980d90112 0x9642680150022 0x1e440b8805110d5))))) (q (q (q (q (w 0x21e40178027004a 0x13400e8039106a 0x400f884d02be 0x9c01280fb0012) (w 0x213441a8879005e 0x57c02680390012 0x600e801f0002 0x205a004c2031ba5)) (q (w 0x9600e801f0056 0x7400f81550259 0x8da013c0010ac2 0x21407180610012) (w 0x1440a40098132 0x9c0128001003a 0x1600085610012 0x198c0a689f9047d))) (q (q (w 0xc9a004c0e3058e 0x89c6638b430202 0x33c075808f03aa 0x38c00482371186) (w 0x4003801f094e 0x9600f828a8013 0x3640be80410031 0x8fc6728b428033)) (q (w 0x640758cdd0082 0x9e25382c705b6 0x71420d80eb0645 0xdfc4d8864505b6) (w 0x1e0401f835304ca 0x188c423889511aa 0x16f44d78025000e 0x2401384a70002)))) (q (q (q (w 0x14840318020804f 0x9c00e818508de 0x48428e402b8002 0x5ec27881190a3e) (w 0x89c0dd8326805f 0xb6c0c880eb03aa 0x8c4253801f1c1a 0x1912018c0270002)) (q (w 0xd441bf87ef0cc6 0x1e04018802f0f86 0x943118847112a 0x9c000802b000e) (w 0xbc466833e804b 0x57c00f843d04c2 0x9400e80390052 0x233400d8146804f))) (q (q (w 0x4cc0af843d0232 0x7401c8007017e 0x9c0128009003e 0x19c400c4009805e) (w 0xe40af813f05c2 0x2400f8025003a 0x1f0c0b181068033 0x2400c862310ba)) (q (w 0x26000801f004a 0x12007c175001d 0x2400080f30046 0x2ac447c83e28033) (w 0x8b40528211054a 0x16f42b080070642 0x842108b03059e 0x354a00dc001003a))))))))) (q (q (q (q (w 0x4a40f081f3192a 0x15842de84210036 0x2400c801f181a 0x9600e80210002) (w 0x740108ae50005 0x332012c0250c52 0x8440c9847707ea 0x5745078049045a)) (q (w 0x4542b0840903a2 0xb40758ced0646 0x97400380bf0002 0x2400080f3001e) (w 0x941638019004a 0x7401c8004801f 0x28c66381b88033 0x38c042815f0026))) (q (q (w 0x383400c8061000a 0x160048001000e 0x4e0af82330045 0x7840f98151105d) (w 0xc572801b0252 0x2c0c17786030c52 0x843d583510842 0x7400f8817102a)) (q (w 0x24a00cc0010ac2 0x6640ed815b001a 0x360758007003e 0x56404882890459) (w 0x3ac507800700ea 0x42b086290006 0x2400780050032 0x1c559800c800f)))) (q (q (w 0x18a400180eb008a 0x3c0048019058e 0x40048013000a 0x142438000800b) (w 0xc0988016800b 0x44005800119da 0x1400e881b002a 0x18ae)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2404526 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4022,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R u98 Z1840 98),(R (R Z2964 u105 105) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1217,(R u98 Z2154 98),(R Z3227 u128 128)⟩,⟨Z610,Z1418,Z2369,Z3680⟩,⟨(R u79 Z810 79),Z1547,Z2733,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,(R u98 Z1949 98),Z3017⟩,⟨⟨Z384,Z4120,Z384,Z384⟩,Z1236,Z2229,Z3397⟩,⟨(R u109 Z653 109),Z1440,(R (R Z2486 u111 111) u128 128),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1655 u95 95) u128 128),Z2781,Z3937⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,(R u82 Z1121 82),Z2011,Z3111⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2265,Z3521⟩,⟨Z718,(R Z1494 u95 95),(R u115 Z2624 115),Z3847⟩,⟨(R u82 Z914 82),(R u98 Z1731 98),(R u127 Z2841 127),Z3958⟩⟩,⟨⟨⟨Z289,Z4079,Z289,Z289⟩,Z1188,Z2047,(R u127 Z3163 127)⟩,⟨(R u79 Z550 79),Z1375,Z2342,Z3614⟩,⟨Z788,Z1519,(R u115 Z2678 115),Z3895⟩,⟨(R u18 Z973 18),(R u115 Z1792 115),Z2908,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,Z1868,Z2989⟩,⟨⟨(R u79 Z341 79),Z4105,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1224,(R u98 Z2161 98),Z3317⟩,⟨Z616,Z1425,Z2375,Z3745⟩,⟨Z814,Z1552,Z2748,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z1962,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z389,Z4134,Z389,Z389⟩,Z1262,Z2241,Z3456⟩,⟨(R u79 Z658 79),Z1447,Z2539,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),Z2788,Z3943⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1152 u55 55),Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4161,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),Z2269,Z3542⟩,⟨Z722,(R Z1499 u95 95),(R u115 Z2632 115),Z3856⟩,⟨Z934,(R u98 Z1737 98),(R u127 (R u115 Z2849 115) 127),Z3982⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4085,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2054,Z3177⟩,⟨(R u79 Z556 79),(R (R Z1390 u95 95) u123 123),(R Z2354 u45 45),Z3618⟩,⟨Z792,Z1529,(R u115 Z2682 115),Z3901⟩,⟨(R u18 Z985 18),(R u34 Z1810 34),Z2912,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1052,(R u34 Z1906 34),Z2997⟩,⟨⟨(R u79 Z346 79),Z4110,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1228,Z2205,Z3327⟩,⟨Z626,Z1429,(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨Z819,(R (R Z1630 u31 31) u64 64),Z2753,Z3927⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,(R u82 Z1107 82),(R (R Z1984 u47 47) u55 55),Z3071⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1274,Z2254,Z3493⟩,⟨(R u109 Z664 109),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1695 65) 98),Z2795,Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1158,Z2039,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z516,Z4165,Z516,Z516⟩,(R u82 Z1331 82),Z2275,Z3582⟩,⟨(R u79 Z755 79),Z1503,(R (R u115 Z2641 115) u123 123),Z3868⟩,⟨(R u115 Z952 115),(R u98 (R Z1745 u66 66) 98),(R (R Z2880 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z316,Z4090,Z316,Z316⟩,Z1202,Z2059,(R (R Z3200 u61 61) u64 64)⟩,⟨Z565,Z1395,(R u109 Z2359 109),Z3633⟩,⟨Z796,Z1534,Z2700,Z3905⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),Z2943,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u98 Z1942 98),Z3007⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,Z1232,(R (R Z2221 u111 111) u123 123),Z3373⟩,⟨(R u109 (R u79 Z648 79) 109),Z1436,Z2472,Z3773⟩,⟨Z829,Z1646,Z2762,Z3932⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,(R u82 Z1114 82),(R (R Z2006 u101 101) u111 111),(R u59 Z3079 59)⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,Z2258,Z3500⟩,⟨Z694,Z1490,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u82 Z907 82),(R u34 Z1719 34),Z2805,Z3952⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4075,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1180 u95 95),Z2043,(R u127 (R u109 Z3153 109) 127)⟩,⟨(R u79 Z544 79),(R u59 Z1350 59),(R (R u109 (R Z2326 u101 101) 109) u111 111),Z3595⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1510,(R (R u115 Z2646 115) u123 123),Z3877⟩,⟨(R u115 Z963 115),(R u115 Z1780 115),Z2898,Z3994⟩⟩,⟨⟨⟨Z329,Z4096,Z329,Z329⟩,Z1213,Z2063,Z3222⟩,⟨Z594,Z1407,(R u109 Z2364 109),Z3641⟩,⟨(R u79 Z806 79),Z1540,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z1010 82),(R u98 Z1836 98),(R (R Z2959 u105 105) u123 123),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4023,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R u98 Z1841 98),Z2965⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1218,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨Z612,Z1421,Z2370,Z3682⟩,⟨(R u79 Z811 79),Z1549,Z2735,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1075,(R u98 Z1950 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z385,Z4121,Z385,Z385⟩,Z1247,Z2230,Z3399⟩,⟨(R u109 Z654 109),Z1441,Z2488,Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1656 u95 95) u128 128),Z2782,Z3938⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4061,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1126,Z2016,Z3112⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),Z2266,Z3536⟩,⟨Z719,(R Z1495 u95 95),(R u115 Z2626 115),Z3848⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1732 98),(R u127 (R u115 Z2843 115) 127),Z3959⟩⟩,⟨⟨⟨Z293,Z4080,Z293,Z293⟩,Z1189,Z2051,(R u127 (R u109 Z3164 109) 127)⟩,⟨(R u79 Z551 79),Z1381,Z2343,Z3615⟩,⟨Z789,Z1526,(R u115 Z2679 115),Z3896⟩,⟨(R u18 Z974 18),Z1794,(R Z2909 u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R Z1874 u45 45),Z2992⟩,⟨⟨Z342,Z4106,Z342,Z342⟩,Z1225,(R u98 Z2163 98),Z3318⟩,⟨Z617,Z1426,Z2381,Z3756⟩,⟨Z815,Z1606,(R Z2749 u101 101),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z399,Z4136,Z399,Z399⟩,Z1264,Z2242,Z3488⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z1469 u31 31) u61 61),Z2541,Z3808⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1666 1) 34),Z2789,Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4065,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,(R u82 Z1325 82),Z2270,Z3543⟩,⟨Z723,Z1500,(R u115 Z2633 115),Z3857⟩,⟨(R Z941 u51 51),(R u98 Z1739 98),(R u127 (R u115 Z2850 115) 127),Z3983⟩⟩,⟨⟨⟨Z300,Z4086,Z300,Z300⟩,Z1197,Z2055,Z3197⟩,⟨(R u79 Z557 79),(R (R Z1392 u95 95) u123 123),(R u109 Z2356 109),Z3619⟩,⟨Z793,Z1530,Z2690,Z3902⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),(R u59 Z2914 59),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u34 Z1911 34),Z2998⟩,⟨⟨Z349,Z4111,Z349,Z349⟩,Z1229,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3328⟩,⟨(R u79 Z645 79),Z1430,(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z821,(R (R Z1631 u31 31) u64 64),Z2755,Z3928⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,(R u82 Z1108 82),Z1991,(R u59 Z3073 59)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1277,Z2255,Z3495⟩,⟨Z671,Z1478,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u82 Z902 82),(R u34 Z1714 34),Z2799,Z3948⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4070,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2040,(R Z3123 u128 128)⟩,⟨⟨(R u79 Z539 79),Z4166,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u82 Z1332 82),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),Z3589⟩,⟨(R (R u79 Z771 79) u95 95),Z1504,(R (R u115 Z2642 115) u123 123),Z3873⟩,⟨Z960,Z1746,(R (R Z2881 u55 55) u64 64),Z3988⟩⟩,⟨⟨⟨Z319,Z4093,Z319,Z319⟩,Z1210,Z2060,(R (R Z3201 u61 61) u64 64)⟩,⟨Z590,Z1399,(R u109 Z2361 109),Z3635⟩,⟨Z797,Z1535,Z2710,Z3906⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2945,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R u98 Z1943 98),Z3013⟩,⟨⟨Z379,Z4116,Z379,Z379⟩,Z1233,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3378⟩,⟨Z650,Z1437,(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1649,Z2768,Z3933⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4056,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1115 82),(R (R Z2008 u101 101) u111 111),(R u59 Z3080 59)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),Z2259,Z3505⟩,⟨Z703,Z1491,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z909 82),(R u34 Z1720 34),(R u127 Z2834 127),Z3954⟩⟩,⟨⟨⟨Z277,Z4076,Z277,Z277⟩,(R Z1181 u95 95),Z2044,(R u127 Z3154 127)⟩,⟨(R u79 Z545 79),(R u59 Z1356 59),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),Z3596⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1513,Z2647,Z3878⟩,⟨Z964,(R u115 Z1789 115),Z2904,Z3995⟩⟩,⟨⟨⟨Z330,Z4097,Z330,Z330⟩,Z1214,(R u34 Z2128 34),(R Z3224 u128 128)⟩,⟨Z595,Z1411,(R u109 Z2365 109),Z3661⟩,⟨(R u79 Z807 79),Z1541,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 Z1011 82),(R u98 Z1837 98),(R Z2960 u123 123),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4025,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z1850,Z2966⟩,⟨⟨Z336,Z4102,Z336,Z336⟩,Z1222,(R u98 Z2158 98),(R u127 Z3254 127)⟩,⟨Z613,Z1423,Z2371,Z3686⟩,⟨(R u79 Z812 79),Z1550,Z2744,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R Z1955 u101 101),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,Z1248,Z2233,Z3417⟩,⟨(R u79 Z656 79),Z1444,(R Z2512 u51 51),Z3801⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1657 u95 95) u128 128),Z2783,Z3939⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2019,Z3113⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2267,Z3538⟩,⟨Z720,(R Z1496 u95 95),(R u115 Z2627 115),Z3850⟩,⟨Z917,(R u98 Z1735 98),(R u127 Z2846 127),Z3960⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4081,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1190,Z2052,(R u127 Z3165 127)⟩,⟨Z554,(R Z1388 u95 95),Z2344,Z3616⟩,⟨Z790,Z1527,(R u115 Z2680 115),Z3899⟩,⟨(R u18 Z981 18),Z1799,(R Z2910 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R Z1877 u45 45),Z2994⟩,⟨⟨(R u79 Z343 79),Z4107,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1226,Z2170,Z3321⟩,⟨Z618,Z1427,Z2435,Z3758⟩,⟨Z817,(R (R Z1628 u31 31) u64 64),(R Z2750 u101 101),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,Z1265,Z2250,Z3489⟩,⟨(R u109 (R u79 Z660 79) 109),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),Z2793,Z3945⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4066,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),Z2271,Z3553⟩,⟨(R u79 Z751 79),Z1501,(R u115 Z2636 115),Z3861⟩,⟨Z948,(R u98 Z1740 98),(R u127 Z2852 127),Z3984⟩⟩,⟨⟨⟨Z307,Z4088,Z307,Z307⟩,Z1198,Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R u109 Z2357 109),Z3620⟩,⟨Z794,Z1532,Z2691,Z3903⟩,⟨(R u82 Z998 82),(R u34 Z1814 34),(R u59 Z2916 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u34 Z1917 34),Z3003⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,Z1230,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3335⟩,⟨(R u79 Z646 79),Z1432,(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨Z822,Z1643,Z2756,Z3929⟩⟩,⟨⟨⟨Z175,Z4052,Z175,Z175⟩,(R u82 Z1109 82),Z2003,(R u59 Z3074 59)⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1282,Z2256,Z3496⟩,⟨Z680,Z1480,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u82 Z903 82),(R u34 Z1715 34),Z2802,Z3949⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4072,(R Z244 u101 101),(R Z244 u101 101)⟩,(R Z1177 u95 95),Z2041,(R u127 Z3151 127)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1341,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3591⟩,⟨(R (R u79 Z772 79) u111 111),Z1506,(R (R u115 Z2644 115) u123 123),Z3874⟩,⟨(R u115 Z961 115),Z1777,(R (R Z2883 u55 55) u64 64),Z3991⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4094,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1211,Z2061,Z3210⟩,⟨Z591,Z1400,(R u109 Z2362 109),Z3637⟩,⟨(R u79 Z804 79),Z1538,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2947,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1070,(R u98 Z1944 98),Z3015⟩,⟨⟨Z382,Z4117,Z382,Z382⟩,Z1234,Z2223,Z3388⟩,⟨(R u109 Z651 109),Z1438,(R (R Z2484 u111 111) u128 128),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1653 u95 95),Z2778,Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4057,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R Z2009 u111 111),(R u59 Z3081 59)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2261,Z3506⟩,⟨Z704,Z1492,(R u115 Z2621 115),Z3831⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),(R u127 (R u115 Z2837 115) 127),Z3956⟩⟩,⟨⟨⟨Z282,Z4077,Z282,Z282⟩,Z1182,Z2045,(R u127 Z3161 127)⟩,⟨Z546,Z1369,Z2329,Z3602⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1514,Z2665,Z3879⟩,⟨Z970,Z1790,(R Z2906 u128 128),Z3996⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4098,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1215,(R u34 Z2135 34),(R Z3225 u128 128)⟩,⟨Z598,Z1412,Z2367,Z3663⟩,⟨(R u79 Z808 79),Z1542,Z2727,Z3914⟩,⟨(R u82 Z1012 82),(R u98 Z1838 98),(R (R Z2961 u105 105) u123 123),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z1855,Z2972⟩,⟨⟨(R u79 Z340 79),Z4103,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1223,(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z614,Z1424,Z2374,Z3688⟩,⟨(R u79 Z813 79),Z1551,(R Z2747 u101 101),Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z1958,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z387,Z4123,Z387,Z387⟩,Z1259,Z2235,Z3434⟩,⟨(R u109 (R u79 Z657 79) 109),Z1446,(R u115 Z2525 115),Z3803⟩,⟨(R u82 (R u65 Z864 65) 82),Z1659,Z2787,Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),Z2020,Z3117⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,(R u82 Z1322 82),Z2268,Z3540⟩,⟨Z721,(R Z1497 u95 95),(R u115 Z2630 115),Z3854⟩,⟨Z922,(R u98 Z1736 98),(R u127 Z2847 127),Z3981⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,Z2053,(R u127 (R u109 Z3166 109) 127)⟩,⟨(R u79 Z555 79),(R (R Z1389 u95 95) u123 123),Z2345,Z3617⟩,⟨Z791,Z1528,(R u115 Z2681 115),Z3900⟩,⟨(R u18 Z983 18),(R u34 Z1802 34),(R Z2911 u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z1905,Z2995⟩,⟨⟨(R u79 Z344 79),Z4109,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1227,(R u59 Z2178 59),Z3325⟩,⟨Z624,Z1428,(R (R Z2456 u47 47) u64 64),Z3759⟩,⟨Z818,(R (R Z1629 u31 31) u64 64),(R Z2752 u101 101),Z3925⟩⟩,⟨⟨⟨Z146,Z4049,Z146,Z146⟩,(R u82 Z1103 82),(R (R Z1983 u47 47) u55 55),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,Z1273,Z2252,Z3491⟩,⟨(R u109 Z663 109),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),Z2794,Z3946⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4067,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2031,(R Z3121 u123 123)⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),Z2273,Z3560⟩,⟨(R u79 Z752 79),Z1502,(R u115 Z2639 115),Z3866⟩,⟨(R u115 Z950 115),(R u98 Z1742 98),Z2859,Z3985⟩⟩,⟨⟨⟨Z310,Z4089,Z310,Z310⟩,Z1201,Z2057,(R (R Z3199 u61 61) u64 64)⟩,⟨Z562,Z1394,(R u109 Z2358 109),Z3632⟩,⟨Z795,Z1533,Z2699,Z3904⟩,⟨(R u82 Z999 82),(R u34 Z1815 34),(R u59 Z2927 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4035,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,(R u34 Z1922 34),Z3004⟩,⟨⟨Z377,Z4113,Z377,Z377⟩,Z1231,(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨(R u79 Z647 79),Z1433,(R Z2461 u64 64),Z3764⟩,⟨Z823,Z1644,Z2757,Z3931⟩⟩,⟨⟨⟨Z184,Z4053,Z184,Z184⟩,(R u82 Z1113 82),(R (R Z2005 u101 101) u111 111),(R u59 Z3075 59)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1285,Z2257,Z3498⟩,⟨Z691,Z1482,(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u82 Z906 82),(R u34 Z1716 34),Z2804,Z3950⟩⟩,⟨⟨⟨Z247,Z4074,Z247,Z247⟩,(R Z1179 u95 95),Z2042,(R u127 Z3152 127)⟩,⟨(R u79 Z543 79),(R u59 Z1345 59),(R (R u109 (R Z2325 u105 105) 109) u111 111),Z3594⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1507,(R (R u115 Z2645 115) u123 123),Z3875⟩,⟨(R u115 Z962 115),(R u115 Z1778 115),(R (R Z2884 u55 55) u64 64),Z3992⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4095,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1212,Z2062,Z3221⟩,⟨Z593,Z1406,(R u109 Z2363 109),Z3639⟩,⟨(R u79 Z805 79),Z1539,(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z2956,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1072,(R u98 Z1948 98),Z3016⟩,⟨⟨Z383,Z4119,Z383,Z383⟩,Z1235,Z2224,Z3395⟩,⟨Z652,Z1439,(R (R Z2485 u111 111) u128 128),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1654 u95 95) u128 128),Z2779,Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4058,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R (R Z2010 u101 101) u111 111),Z3091⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2262,Z3517⟩,⟨Z716,Z1493,(R u115 Z2623 115),Z3832⟩,⟨(R u82 Z912 82),(R u98 Z1730 98),(R u127 Z2840 127),Z3957⟩⟩,⟨⟨⟨Z288,Z4078,Z288,Z288⟩,Z1184,Z2046,(R u127 (R u109 Z3162 109) 127)⟩,⟨Z548,Z1370,Z2341,Z3613⟩,⟨Z777,Z1516,(R Z2671 u51 51),Z3881⟩,⟨(R u18 Z972 18),(R u115 Z1791 115),(R Z2907 u128 128),Z3999⟩⟩,⟨⟨⟨Z332,Z4099,Z332,Z332⟩,Z1216,(R u34 Z2137 34),(R Z3226 u128 128)⟩,⟨Z608,Z1413,Z2368,Z3665⟩,⟨(R u79 Z809 79),Z1546,Z2731,Z3915⟩,⟨Z1021,(R u98 Z1839 98),(R (R Z2962 u105 105) u123 123),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
