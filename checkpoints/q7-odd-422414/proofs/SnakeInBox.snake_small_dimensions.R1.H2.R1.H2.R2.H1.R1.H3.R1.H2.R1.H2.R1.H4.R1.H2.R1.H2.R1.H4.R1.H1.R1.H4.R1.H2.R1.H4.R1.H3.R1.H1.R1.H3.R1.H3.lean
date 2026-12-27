import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 90119) (lf 1400875) (lf 14832804051) (lf 3490065)) (node (lf 96217938927759) (lf 133603213598867) (lf 120410617757850) (lf 3424615)) (node (lf 119307817394325) (lf 139101174472885) (lf 132506789404873) (lf 128653464518686)) (node (lf 53328528793629) (lf 12175328519691929477130) (lf 139104933028083) (lf 136355548954736))) (node (node (lf 10134610055) (lf 7315267629) (lf 118211661586583) (lf 3326245)) (node (lf 97316510998665) (lf 16443154581) (lf 139103053766861) (lf 3449251)) (node (lf 50029859659795) (lf 35738222010417) (lf 130307900334283) (lf 1982578)) (node (lf 53330676293649) (lf 6241755211) (lf 1693419987324829752) (lf 53330676293649))) (node (node (lf 2885787659) (lf 1360112928808026126) (lf 136903762043093) (lf 3522881)) (node (lf 12013756563) (lf 864792845361676440) (lf 1585320401323098144) (lf 126453501706256)) (node (lf 120409073868947) (lf 14228750536) (lf 139104127639725) (lf 119859653066816)) (node (lf 7084274890716363292816) (lf 13893189830) (lf 876635) (lf 7084274890716363292816))) (node (node (lf 112711552966797) (lf 62126769446929) (lf 8265118743802991411352) (lf 3342675)) (node (lf 118207768879251) (lf 35738222026781) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 1035945575462789254) (lf 132506990739632) (lf 123159932829786)) (node (lf 1384489) (lf 120410953392339) (lf 139104060407996) (lf 1384489)))) (node (node (node (lf 1204363) (lf 58827026554891) (lf 14564368533) (lf 3522841)) (node (lf 113811198697611) (lf 7852204085) (lf 53332555816989) (lf 3211625)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 128108608430249) (lf 1425454)) (node (lf 35736342749201) (lf 129207314784459) (lf 139104664576181) (lf 35736342749201))) (node (node (lf 13355901063) (lf 15906218155) (lf 118211594469526) (lf 3359023)) (node (lf 792721505079378060) (lf 66524816023605) (lf 123709890928797) (lf 3277179)) (node (lf 85232590957988797898440714) (lf 12953559217) (lf 129758144512202) (lf 113262180548666)) (node (lf 123705863954585) (lf 6241755149) (lf 136905574121688) (lf 123705863954585))) (node (node (lf 5033385995) (lf 11879702695) (lf 123709622509721) (lf 3293509)) (node (lf 99516339658901) (lf 4094124059) (lf 15101296856) (lf 138548129792016)) (node (lf 1286173) (lf 118211393167559) (lf 132507057627309) (lf 131954281152576)) (node (lf 1417385) (lf 53331750412365) (lf 2072701) (lf 1417385))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 9150593986187708924056) (lf 3490135)) (node (lf 118208171532435) (lf 35738221912093) (lf 128108608643271) (lf 113260167282716)) (node (lf 17044242358287) (lf 7047159881) (lf 1990771) (lf 138553095848026)) (node (lf 7046832169) (lf 133604958691475) (lf 3195139) (lf 7046832169)))) (node (node (node (lf 2617319431) (lf 129205167038635) (lf 1761367) (lf 3473695)) (node (lf 82208726765350394861289480) (lf 12685058227) (lf 53332555702301) (lf 3457393)) (node (lf 7969822190145161576584) (lf 1581243) (lf 136904835670185) (lf 1572928)) (node (lf 35736342732825) (lf 120410416439435) (lf 1135043461982863540) (lf 35736342732825))) (node (node (lf 9740205152083657170950) (lf 12684992653) (lf 53332287348761) (lf 3522863)) (node (lf 1812111379) (lf 11511308765289616048152) (lf 139103053717661) (lf 86871082516496)) (node (lf 102814874558611) (lf 12953460897) (lf 129207784521898) (lf 126456320278586)) (node (lf 123705863938201) (lf 15906611405) (lf 1121530463204868280) (lf 123705863938201))) (node (node (lf 13624270987) (lf 1450033) (lf 136904298930389) (lf 3162443)) (node (lf 1237015) (lf 12685107355) (lf 123709823844512) (lf 102264782405656)) (node (lf 103914386186381) (lf 118210990497927) (lf 1135039063399170220) (lf 126457662455886)) (node (lf 1368103) (lf 53331750412305) (lf 8389369917) (lf 1368103))) (node (node (lf 43432789794827) (lf 106114751733905) (lf 6107586635) (lf 3440993)) (node (lf 963857191810515078) (lf 106115557187741) (lf 127558852591782) (lf 1294366)) (node (lf 1288047087694561294) (lf 13490512009) (lf 133605898215603) (lf 136354475212896)) (node (lf 11342766217) (lf 133605361344659) (lf 3326211) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 1053937981860438154) (lf 1540279456911376406) (lf 3195173)) (node (lf 97316511015053) (lf 12416622741) (lf 139103322218715) (lf 3309941)) (node (lf 17044376608779) (lf 1532063) (lf 1925227) (lf 1835104)) (node (lf 53330676293661) (lf 1053955576194228362) (lf 66527500640313) (lf 53330676293661))) (node (node (lf 110511187435657) (lf 1433647) (lf 66526963769417) (lf 3375425)) (node (lf 14161191059) (lf 106115288604825) (lf 9298167940976408625308) (lf 105562780467216)) (node (lf 120409073885339) (lf 178126521466952) (lf 139104396091627) (lf 136351925076026)) (node (lf 106113677861009) (lf 1504246261309063238) (lf 1024059) (lf 106113677861009))) (node (node (lf 1155085) (lf 62126769446959) (lf 123709622395033) (lf 3457359)) (node (lf 47830836371475) (lf 12550824091) (lf 15705358563) (lf 123155503644696)) (node (lf 121508719730837) (lf 127007486173319) (lf 1657386792527724592) (lf 123159664394326)) (node (lf 127004935774343) (lf 62128917192721) (lf 139104127525053) (lf 127004935774343))) (node (node (lf 87420906365067) (lf 7084346957107568115856) (lf 121510733373595) (lf 3539297)) (node (lf 84122774184073) (lf 103916399599773) (lf 66528037642313) (lf 117658348077086)) (node (lf 1318945) (lf 1044953874296258696) (lf 1099011914909499570) (lf 138553901154406)) (node (lf 15637815465) (lf 1744981) (lf 3547567) (lf 15637815465))))) (node (node (node (node (lf 141838208024582) (lf 25841543503883) (lf 16443416787) (lf 3522833)) (node (lf 113810124972175) (lf 102266662445202) (lf 1810525) (lf 3457383)) (node (lf 101715094446217) (lf 106115557073053) (lf 132506789404841) (lf 131951999451166)) (node (lf 18144022437905) (lf 120410416455883) (lf 136905641320661) (lf 138554572243056))) (node (node (lf 11208351879) (lf 7315365933) (lf 118761685926086) (lf 3162407)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 121510733389981) (lf 3539321)) (node (lf 32437673615371) (lf 1441187618913452064) (lf 130307900334251) (lf 2031736)) (node (lf 88521357631633) (lf 6241787981) (lf 136905641238745) (lf 88521357631633))) (node (node (lf 1812062219) (lf 97318524510375) (lf 119311441764505) (lf 3547567)) (node (lf 14161240211) (lf 1116998273120764072) (lf 1585320401323032608) (lf 128652524994576)) (node (lf 120409073868939) (lf 1630279) (lf 130307900154029) (lf 123158187999296)) (node (lf 8265006124671624773784) (lf 113813011087502) (lf 876603) (lf 8265006124671624773784))) (node (node (lf 918828891648401546) (lf 132503030849709) (lf 9150593986187843240088) (lf 3359063)) (node (lf 87421443301511) (lf 68723839311931) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 1646665) (lf 16175169712) (lf 128657491050586)) (node (lf 3825541159) (lf 133605092925651) (lf 1139544861982818492) (lf 3825541159)))) (node (node (node (lf 9799024774) (lf 10994736881380184383498) (lf 16443482325) (lf 3244315)) (node (lf 113810124955783) (lf 4094074901) (lf 68725987057749) (lf 3342697)) (node (lf 7969714099905612644488) (lf 139100905906333) (lf 136905372803273) (lf 105564793733166)) (node (lf 53328528793617) (lf 120410282221707) (lf 134706483601589) (lf 53328528793617))) (node (node (lf 13356032135) (lf 12685025453) (lf 1777753) (lf 3440943)) (node (lf 792721505079378056) (lf 35737953443865) (lf 139103322218701) (lf 3383707)) (node (lf 87421711769747) (lf 12953559201) (lf 129758144512170) (lf 117660227125306)) (node (lf 123705863954577) (lf 14832738507) (lf 136905574121656) (lf 123705863954577))) (node (node (lf 13624254603) (lf 11745452199) (lf 136903762043081) (lf 3342661)) (node (lf 117108525703317) (lf 3959775259) (lf 123709823844512) (lf 85772107743256)) (node (lf 33537051025429) (lf 127007486189767) (lf 139104127393965) (lf 136352327729216)) (node (lf 1482921) (lf 62127843434573) (lf 8389566573) (lf 1482921))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 1794139) (lf 3539287)) (node (lf 118208171532423) (lf 68723839311917) (lf 127558852821190) (lf 119857237147676)) (node (lf 10551681742394114621454) (lf 5973286921) (lf 134706483716307) (lf 126458870415456)) (node (lf 7046897705) (lf 133605361377491) (lf 3227907) (lf 7046897705)))) (node (node (node (lf 1543626759) (lf 129204361715851) (lf 48934106488855) (lf 3490079)) (node (lf 82209907429036952849072140) (lf 12148170901) (lf 68725987057693) (lf 3482023)) (node (lf 7969822190145161560200) (lf 1581231) (lf 1080992019110232232) (lf 1687630)) (node (lf 53328528777241) (lf 129206509461643) (lf 1117027414004367540) (lf 53328528777241))) (node (node (lf 84122371432583) (lf 15906349229) (lf 66526426882073) (lf 3211577)) (node (lf 1812127763) (lf 106115288703129) (lf 139103053652125) (lf 95667175669776)) (node (lf 120407060603027) (lf 106115557171361) (lf 1941613) (lf 128655343566906)) (node (lf 106113677893777) (lf 14832738445) (lf 1024115) (lf 106113677893777))) (node (node (lf 11476885643) (lf 35737416622125) (lf 123709622493337) (lf 3342667)) (node (lf 17044108140563) (lf 103916399648939) (lf 1859683) (lf 105563317338136)) (node (lf 121506572230797) (lf 127007083520135) (lf 1974385) (lf 131955220676686)) (node (lf 56628003282983) (lf 62127843434513) (lf 139104664527069) (lf 56628003282983))) (node (node (lf 25840603750407) (lf 132504104607913) (lf 6107586587) (lf 3473761)) (node (lf 1253401) (lf 139101174472891) (lf 127008761233574) (lf 102265185058846)) (node (lf 10805829783) (lf 15638143177) (lf 134156727894226) (lf 138553498501216)) (node (lf 15637749927) (lf 981902380739747986) (lf 3350935) (lf 15637749927)))) (node (node (node (lf 9597689991) (lf 1417261) (lf 1540278906820018198) (lf 3227941)) (node (lf 88520417992841) (lf 16443187381) (lf 123709890977949) (lf 3252619)) (node (lf 32437673631771) (lf 1433759) (lf 7315742763) (lf 1884262)) (node (lf 35736342700049) (lf 1053962173263995018) (lf 1693419988130267224) (lf 35736342700049))) (node (node (lf 900812294115631238) (lf 1360113478899417126) (lf 53332287234073) (lf 3440961)) (node (lf 10403111059) (lf 136902151184553) (lf 1843297) (lf 113259361976336)) (node (lf 120407194820755) (lf 1679561) (lf 132507057873101) (lf 138550948364346)) (node (lf 123705863905425) (lf 1504246261309063182) (lf 942187) (lf 123705863905425))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 136904298930329) (lf 3490127)) (node (lf 47830836371463) (lf 12550758555) (lf 16242229475) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 1657386792259289136) (lf 128657222615126)) (node (lf 127005338427527) (lf 1728595) (lf 139104597410012) (lf 127005338427527))) (node (node (lf 113809185431691) (lf 8855301943827497320616) (lf 120960977617098) (lf 3162467)) (node (lf 101715094462613) (lf 139100906021037) (lf 13282160193960348811304) (lf 119857371365406)) (node (lf 18144022470681) (lf 1663051) (lf 133605831098546) (lf 133056611369066)) (node (lf 12416524425) (lf 6241853525) (lf 3293449) (lf 12416524425))))) (node (node (node (node (lf 1138823) (lf 58827026571307) (lf 14832836821) (lf 3211543)) (node (lf 113811198713999) (lf 1482805) (lf 53332555817045) (lf 3506535)) (node (lf 119309428007061) (lf 139101174472877) (lf 136904835915977) (lf 136350046027806)) (node (lf 35736342749209) (lf 129206509478091) (lf 136905641320629) (lf 138554706460786))) (node (node (lf 13355835527) (lf 11879686315) (lf 118761685926038) (lf 3326247)) (node (lf 720655664502898824) (lf 1515577) (lf 139103053766813) (lf 3187075)) (node (lf 50029859659787) (lf 1441187618913386528) (lf 130307900137643) (lf 2064508)) (node (lf 123705863954589) (lf 7315529805) (lf 136905641238713) (lf 123705863954589))) (node (node (lf 5033287691) (lf 11879702699) (lf 123709622509769) (lf 3178821)) (node (lf 14161436819) (lf 1531963) (lf 1585320401054597152) (lf 131951059927056)) (node (lf 6862900449933387776138) (lf 56630687948871) (lf 139104396091597) (lf 126456722931776)) (node (lf 8265006124671624773776) (lf 13893189774) (lf 745531) (lf 8265006124671624773776))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 9150562459341049888920) (lf 3424599)) (node (lf 118208171548823) (lf 35738221977629) (lf 1612345848116068390) (lf 1277980)) (node (lf 8117414157133615890572) (lf 4899528713) (lf 16175136944) (lf 133055537627226)) (node (lf 2751782921) (lf 118211795902611) (lf 3162371) (lf 2751782921)))) (node (node (node (lf 1105927) (lf 129204361732267) (lf 14832803989) (lf 3359007)) (node (lf 113811198697607) (lf 7852171285) (lf 53332555767837) (lf 3244397)) (node (lf 7969822190145161576596) (lf 7084401006900703232156) (lf 136905372803241) (lf 131953073193006)) (node (lf 53330676293663) (lf 129206375243915) (lf 139104933028053) (lf 53330676293663))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 53332287348821) (lf 3457327)) (node (lf 792721505079361672) (lf 66524816023593) (lf 123709890863261) (lf 83572547584016)) (node (lf 87421711769739) (lf 12953526449) (lf 129758144315562) (lf 119859250413626)) (node (lf 123708011454623) (lf 15906480331) (lf 136905573990584) (lf 123708011454623))) (node (node (lf 10403045515) (lf 96218744414351) (lf 119311441666201) (lf 3162439)) (node (lf 954862087250813074) (lf 12685107379) (lf 15101296800) (lf 86871619387416)) (node (lf 121506840682651) (lf 113812943986823) (lf 1080994218401956012) (lf 138551351017536)) (node (lf 1482925) (lf 53331750412361) (lf 8389566557) (lf 1482925))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 6241869907) (lf 3318163)) (node (lf 711652314142883974) (lf 68723839311901) (lf 127558852821158) (lf 123155772080156)) (node (lf 1288047087694594070) (lf 14564270279) (lf 134706483716275) (lf 128657893703776)) (node (lf 11879653543) (lf 120410953375891) (lf 3285391) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 1540279456911474758) (lf 3522847)) (node (lf 82209907429036952849072136) (lf 16443154611) (lf 123709890978005) (lf 3506545)) (node (lf 1269787) (lf 1581215) (lf 1117020816129196200) (lf 1753174)) (node (lf 35736342732817) (lf 129207314768011) (lf 1135043461982617780) (lf 35736342732817))) (node (node (lf 110511187370119) (lf 15906218125) (lf 66526963769429) (lf 3277117)) (node (lf 5570224147) (lf 136902151184565) (lf 8265136760400524181660) (lf 1179664)) (node (lf 102814874558603) (lf 869298094524989600) (lf 68727060930667) (lf 131953878499386)) (node (lf 123705863938193) (lf 15906480269) (lf 1024107) (lf 123705863938193))) (node (node (lf 13624369291) (lf 35737416622121) (lf 136903762026649) (lf 3359055)) (node (lf 17044108140551) (lf 103916399648923) (lf 194621209395299) (lf 113259898847256)) (node (lf 103914386137229) (lf 127008023109831) (lf 1657386792527921232) (lf 136353267253326)) (node (lf 56628003266567) (lf 62128917192781) (lf 139104664527037) (lf 56628003266567))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 121510733439179) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 103916399665309) (lf 1908841) (lf 105563719991326)) (node (lf 10805829775) (lf 14564270217) (lf 134156727894194) (lf 131956831289446)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3482023) (lf 12416589993)))) (node (node (node (lf 11208302727) (lf 4094009387) (lf 119311441748167) (lf 3260709)) (node (lf 97316511015049) (lf 12685058197) (lf 139103053766869) (lf 3375481)) (node (lf 50029859676187) (lf 105565599940766) (lf 7181459531) (lf 1917034)) (node (lf 53328528744465) (lf 1679437) (lf 1693419988130267192) (lf 53328528744465))) (node (node (lf 900812294652502150) (lf 1360113478899417102) (lf 66526963769369) (lf 3473729)) (node (lf 12013723795) (lf 136902151184537) (lf 1585320401323098192) (lf 119856431841296)) (node (lf 120407194820747) (lf 1745097) (lf 132507057873069) (lf 113262583201856)) (node (lf 123708011454617) (lf 1504246261309030414) (lf 942171) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 136903761928345) (lf 3539279)) (node (lf 10256777027746147745798) (lf 846779546229620890) (lf 16242262243) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 132507057856689) (lf 131955757547606)) (node (lf 95668787273862) (lf 47834460741651) (lf 139104597409980) (lf 95668787273862))) (node (node (lf 87420906365063) (lf 8855234388183685070992) (lf 120960977617050) (lf 3342691)) (node (lf 101715631349911) (lf 139100906021021) (lf 13282196222757367775272) (lf 123155906297886)) (node (lf 18144022470673) (lf 58829979639883) (lf 2007157) (lf 136355146301546)) (node (lf 15637881001) (lf 7852499029) (lf 3326217) (lf 15637881001))))) (node (node (node (node (lf 1204359) (lf 58827831894059) (lf 16443449557) (lf 3424537)) (node (lf 113810124955787) (lf 4094107701) (lf 68725987057755) (lf 3539303)) (node (lf 101715631349897) (lf 139101174472861) (lf 136904835915945) (lf 138549069316126)) (node (lf 53328528793625) (lf 113813212455051) (lf 139104664576213) (lf 138555109113976))) (node (node (lf 11208417415) (lf 12684992683) (lf 118761685827734) (lf 3162411)) (node (lf 792713258540826760) (lf 35737953542169) (lf 139103322218709) (lf 3219847)) (node (lf 50031738740763) (lf 1441187618644951072) (lf 129207851638955) (lf 105565599039546)) (node (lf 88521357598865) (lf 7315628109) (lf 136905641107641) (lf 88521357598865))) (node (node (lf 2885902347) (lf 97318524510351) (lf 136904298930391) (lf 3227973)) (node (lf 86321931657363) (lf 4094124075) (lf 123709890961569) (lf 136349106503696)) (node (lf 8043492070650799079562) (lf 12027736550504451858438) (lf 139104396091565) (lf 128655746220096)) (node (lf 160532187676712) (lf 13893157006) (lf 13946297028757492023354) (lf 160532187676712))) (node (node (lf 1171471) (lf 132504104607919) (lf 9150593986187843141784) (lf 3473751)) (node (lf 118207768879239) (lf 68723839311925) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 1302559) (lf 7047094345) (lf 132506990739632) (lf 136354072559706)) (node (lf 3288670217) (lf 133605361361107) (lf 3187075) (lf 3288670217)))) (node (node (node (lf 1006706695) (lf 102815948431499) (lf 16443416725) (lf 3440927)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 68725987057741) (lf 3375473)) (node (lf 7969822186296669536392) (lf 9298023808194401697964) (lf 132506789159081) (lf 1523770)) (node (lf 18143888220177) (lf 129207314800843) (lf 139104933028021) (lf 18143888220177))) (node (node (lf 1122313) (lf 15906250925) (lf 66526963769431) (lf 3506479)) (node (lf 1204243) (lf 66524816023577) (lf 139103322218653) (lf 85771570872336)) (node (lf 120407194837147) (lf 12953526433) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 88521223381137) (lf 13758980237) (lf 136904768684216) (lf 88521223381137))) (node (node (lf 11476787339) (lf 11745419407) (lf 136903762043033) (lf 3293511)) (node (lf 954862087519248530) (lf 12685107371) (lf 15101264032) (lf 1245208)) (node (lf 86322065875085) (lf 127008023060679) (lf 1135037413930401964) (lf 123159127523406)) (node (lf 12081004712) (lf 62128917192783) (lf 8389566525) (lf 12081004712))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 6241869851) (lf 3375457)) (node (lf 963853893275631750) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 126454307012636)) (node (lf 1288047087694594062) (lf 15638012103) (lf 134706483585203) (lf 131956428636256)) (node (lf 12416524455) (lf 133605092909203) (lf 3293443) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 837765199746654346) (lf 1540279456911474710) (lf 3178789)) (node (lf 79724190736521) (lf 12685090997) (lf 123709890977997) (lf 3539313)) (node (lf 17044376608787) (lf 1532079) (lf 1117024664621220008) (lf 1785946)) (node (lf 53328528777233) (lf 981897982156300426) (lf 2039929) (lf 53328528777233))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 53332287332377) (lf 3350935)) (node (lf 12013707411) (lf 136901614280857) (lf 9298154428528259072156) (lf 102264245534736)) (node (lf 120407060603019) (lf 696397) (lf 13429788191944845393964) (lf 133053390143546)) (node (lf 123708011454621) (lf 1695823) (lf 1024091) (lf 123708011454621))) (node (node (lf 13624500363) (lf 35737416622097) (lf 136904298930377) (lf 3440975)) (node (lf 47830836387863) (lf 12550824107) (lf 133606435250403) (lf 117657945423896)) (node (lf 121506572181645) (lf 118211393151111) (lf 1657386792527921200) (lf 138552290541646)) (node (lf 1324114368224616454) (lf 62128917192777) (lf 139104664395965) (lf 1324114368224616454))) (node (node (lf 43433863667727) (lf 132504104607889) (lf 121510733439131) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 66528037642343) (lf 113260301500446)) (node (lf 720663361889681550) (lf 15638012041) (lf 134156727763122) (lf 136354877866086)) (node (lf 11879653513) (lf 1089990970819895442) (lf 3514795) (lf 11879653513)))) (node (node (node (lf 13355786375) (lf 4094042157) (lf 119311441748119) (lf 3309861)) (node (lf 97317584773263) (lf 16443220149) (lf 121510733455517) (lf 3424633)) (node (lf 32437673615379) (lf 1581121) (lf 7181262891) (lf 1966192)) (node (lf 53330676293657) (lf 5436448843) (lf 1693419988130136120) (lf 53330676293657))) (node (node (lf 1138699) (lf 1360113478899384334) (lf 123709622509781) (lf 3506497)) (node (lf 14161207443) (lf 136901614182553) (lf 12986944727638820388896) (lf 123154966773776)) (node (lf 120409073901723) (lf 1745101) (lf 139104127639757) (lf 117660629778496)) (node (lf 123708011454609) (lf 1504245711217672206) (lf 942139) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 9150593986187843240136) (lf 3162451)) (node (lf 87421443301523) (lf 1548349) (lf 1892455) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 16175169768) (lf 136353804124246)) (node (lf 126455515512999) (lf 12470512453668838203410) (lf 139104597278908) (lf 126455515512999))) (node (node (lf 113809185431687) (lf 133603213615283) (lf 120960977551514) (lf 3359079)) (node (lf 101715094462601) (lf 106115557138589) (lf 136905372803303) (lf 126454441230366)) (node (lf 35736342749213) (lf 58829174300683) (lf 13724936101522781667380) (lf 138554169589866)) (node (lf 15637749897) (lf 14564368595) (lf 3457297) (lf 15637749897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2e12d82610e15 0x1c2c35982590d71 0x1c2e1e783b88d67 0x19fa3c4c0690479) (w 0x1e3631c878b8d56 0x18e4306c6ab0c19 0x1e4627b871a8f1f 0x1e4e3b584f70ee1)) (q (w 0x13dc36dc43d0db5 0x1e5e35586388f2b 0x1daa320c5f90c81 0x18fa36dc7770db6) (w 0x1dde30983270bee 0x18ec3ccc6a10d3d 0x13aa3cec59d0f37 0x11341a0479f89ae))) (q (q (w 0x1e8e35586288f43 0x1a7e34f86a10ce1 0x63426247a5898a 0x1ea627b859a8f4f) (w 0x19ba3d5c60d0cdd 0x1e2c34e47ad8d56 0x1a0e2fa86828f5f 0x11ea314c7970c51)) (q (w 0x7cc28b4797871e 0x1ece01083c68f63 0xd023dac6ab0d1d 0x17e430a4387870e) (w 0x1a3634d868c8c2b 0x186e0e385370c36 0xce429b868d0c8d 0x180633b86008a6f)))) (q (q (q (w 0xc9a323c7a30d1d 0x1a4c308468d84b2 0x39c21347b78c5a 0x17042e1872c8f73) (w 0x1ef6093816e8f77 0x1efe0c681890d7d 0xc9c26285990ab5 0x166631c866f0d1e)) (q (w 0x16523e0c2810015 0x1ed433f47c38536 0x1f1e3db816e8f8b 0x17723e4c28f0505) (w 0x71a3e5c2270452 0x1d322f6c5ed0c3a 0x18763a087430932 0x15da3e6c5390abd))) (q (q (w 0x14e429447cf8b02 0xc943c781708fa3 0x1f5615981ce8fa7 0x16a23ebc459099d) (w 0x19dc33a47d98a16 0x19623eec63f0fb7 0x19dc32d46598d26 0xc0618081ce8cb7)) (q (w 0x5ac3efc7ab0985 0x4d609a800a82d7 0x16dc39d41318262 0x4b4005472d8e5a) (w 0xd541e047e18256 0x12ac25383408fc7 0x1f5615c87d48fcb 0x1f9e250838308fd))))) (q (q (q (q (w 0x108a3d0c4430f41 0x17d431647e987d6 0x1fae31e823f0c5b 0x167a3f6c0870015) (w 0x2ec07847ef8f36 0x1fce24c84cc8fe3 0x183c332c6a10cc9 0x198a3fbc4190feb)) (q (w 0x17e434b46638d56 0x17e431847f98ab6 0x1fee25083408bf3 0x1c6438a842f0e45) (w 0x1ffe331866e8ffb 0x18622fbc5f70c25 0x184e0e386330d4e 0x1882319c6450671))) (q (q (w 0x11fa2f9c1c70be6 0x16042d646218722 0x186630c81c69003 0xac2401c7dd0649) (w 0x30400542b18c26 0x20162c085748c27 0xc92403c4d70a55 0x1aac32a48098fd6)) (q (w 0xf1a405c66f0d57 0x16042d4480d8692 0x204632c8610901f 0x15142b14813877a) (w 0x205e3418666902b 0xa742068159019d 0xf04028808e82b3 0x1fdc0b8429d878e)))) (q (q (q (w 0x1ccc2e287629033 0xe4423d47bb8f76 0x20763bb81709037 0x5c240fc293019d) (w 0x1092410c23f0f6e 0x15921f2c44307ca 0x1592411c1ed03e6 0x17d4348482586e6)) (q (w 0x20a61ac83c6904f 0xb0a415c257064d 0xe62416c1c9039a 0x20be23e84810756) (w 0x77a418c1f504f1 0x22c3f6483383de 0x1fb611281ce8117 0xc30b86a50bc9))) (q (q (w 0x8141048835838e 0x20e61288562906f 0x20ee11e86290649 0x17962f385e50005) (w 0x179e002800901dd 0x12e241ec029078d 0x4fc23e483f8802 0x210e05d800a9083)) (q (w 0x14aa422c4f70b41 0x1ed432a48478a72 0x1a442fa863c8cab 0x15f416f85de8beb) (w 0x1ed629c85da8d23 0x11ec3fdc49d0ff5 0x5041f684809093 0x21360a0847c9097)))))) (q (q (q (q (q (w 0x213e2f0829f0bb5 0x17842ed829f0b25 0x214e148828290a3 0x215607180df0015) (w 0x215e16f85330bc1 0x8f242cc5010abd 0x102c2f046478c8e 0x197e352865e90b7)) (q (w 0x177a328c6a50ca1 0x95c362485d8b1a 0x8e412c870d8e1a 0x1c36359870c90bf) (w 0x109a430c0c30015 0x1202431c4450692 0x1a84340486587d6 0x219e1a483408d03))) (q (q (w 0x10a2434c4970681 0xd02435c0270056 0xd241e0486d880a 0x158c0fc851490df) (w 0x11141a045158abe 0x8ac1864871887e 0x21d61ab842890e7 0xd0243bc1a50999)) (q (w 0xdb41a0487988ae 0x21f6200834090f7 0x167a43fc49510d1 0xa3c16048818866) (w 0x16b40fe85129107 0x8cc2a648858b52 0x22262ed88878bbe 0x18c2323c6470ab1)))) (q (q (q (w 0xa7c2ca46318ff2 0x7d40e747f98bae 0x223620385da9117 0x1302447c36d06b9) (w 0xf6426248919006 0x225633b86949127 0x11fa44bc3eb0849 0x1ee244cc4a10712)) (q (w 0x102c2b947b98f42 0x22761f3847d1137 0xf0244fc0230015 0x10c426048a1871e) (w 0x229624c85de9147 0x229e288844b0b51 0x22a62d481fd0b59 0x22ae214836d0849))) (q (q (w 0x1c24456c0690d69 0x5b43fa8416915f 0x22ce3d584c09163 0x22d624083ab08f9) (w 0x22de06082d50289 0x133245cc0d702d9 0x135c2b948bb837e 0x11ec02a8398917b)) (q (w 0x8cc0e748bf88fa 0x230e17683229183 0xf2462c7ef0645 0x1592463c01f06e2) (w 0x1ffc26248c989fe 0x22bc0b848cb8832 0x11642298340919b 0x94427a8564919f))))) (q (q (q (q (w 0x234615783270b42 0x131243cc45110f1 0x23560b788d38f56 0x168246bc11b02d9) (w 0x1e9627b843d0f4a 0x2b4054801b0079 0xf1c011829c8037 0x15402683c4807b)) (q (w 0x236e0c6871091b3 0xe1446ec53f0a51 0x19d644a867491bf 0x13ac27981f303b9) (w 0x238640583b8912b 0x1fd40b848e3898a 0x234c0b648e5882e 0x23a61e7855491cf))) (q (q (w 0x13123fbc7f702d9 0x8a410b48eb879a 0x192e325833891db 0x1092334c6770cd1) (w 0xf0233bc4230052 0x12f2477c3c5004a 0x1552478c5550cea 0x23ce1e7870b0caa)) (q (w 0x23d633b835f0845 0x23de1e088ef06c1 0x132247cc3cf0ab1 0xa242bf48fb888e) (w 0x19ec35286448513 0x1a62322c4d50672 0xce42bf86490cda 0x19ee27b84e08aff)))) (q (q (q (w 0x23f63388665082d 0x141c27681ef0b5d 0x240614781ce91ff 0x240e276802b06b9) (w 0xd64279490589d6 0x13ac3d884f2920f 0xb4e16982828f63 0x176a484c4ff0b51)) (q (w 0x7e4289490b8b02 0x243e1c288f6921b 0x24461c4849708f5 0x165219cc6490671) (w 0x19262b9857b052a 0x166a110c2210a6d 0x14340e745378d3e 0xeec40584c29227))) (q (q (w 0x16b248bc06b122b 0x50c240491988aa 0x247627a84e09237 0xe5a48fc49d0bb5) (w 0x2486295852900ae 0x161c491c4a70bb5 0x19fe3d6867e924b 0x1eb613a826f039d)) (q (w 0x85a493c7e50bb5 0x2f40054929844e 0x24b61aa84229257 0x5ba497c4ff0abd) (w 0x204c0b7493180d6 0x2dc40f481380d6 0x1c3618f870c816f 0xf923fcc40b0ff1))))))) (q (q (q (q (q (q (w 0x17bc00143e581c2 0x17c62f880028bdf 0xa2f4c5e90005 0x185c0e340038bd6) (w 0x71e30f81c68bd7 0x181a2e3c6a90b8d 0x1a4c2ff46078d42 0x180e32186028bff)) (q (w 0x1932304c6430c11 0x1a9431146178d4a 0x188e35286268c3f 0x18622f4c6a70bd1) (w 0x1a6c00146198d4e 0x17ee33685fa8007 0x17ba313c66d0c9d 0x19b419c45ef8cda))) (q (q (w 0x17f631b85fc8673 0x17c2312c6370c49 0x205c27045f18c6e 0x2c1ad83f28c6f) (w 0xc842ce4643818a 0x193e17083228c9b 0x73a336c3b10ac5 0x23da349c26d04e6)) (q (w 0x151428a469b8706 0x1a96200889a8d43 0x1a9e2ba84030af5 0x5ba354c547039d) (w 0x207e1df88179022 0xf1c1e080510735 0x1594117854e9137 0x221c491454f8abe)))) (q (q (q (w 0x36c06c85f0910f 0xbac2f9492382e2 0xb8c2fa83249267 0x24de06283f2926b) (w 0x133233ec5f10cf9 0x24ee2568939836a 0xc9c3cdc79b0b41 0x157c12884f5127b)) (q (w 0x205c1dd493f8ac6 0x250603583d3102f 0x9e24a1c2f30bc1 0x158c2f085030456) (w 0x2a4a2c5450abe 0xe0c1e2494786b6 0x252e19885649293 0x73a4a6c0d71161))) (q (q (w 0xf1a4a7c2b50576 0xe6c028800506c2 0x100c2ef439b91ee 0x254617e85de8807) (w 0x14c44a9c2290aa1 0x109a4abc52912ab 0x1e4005495981a2 0x60c472495b80fa)) (q (w 0x24824aec43301ae 0x1a442cf495f8a72 0x190434e89618646 0x13ea4b1c66b0cc6) (w 0x2a27dc6190d12 0xbfc0e7461991de 0x2596138822b0d13 0x22224b3c297039d))))) (q (q (q (q (w 0x45423f49698b1a 0xe3c4ab496b86f6 0xc9c2fa855a92af 0x25be1a284e092db) (w 0x17824b8c0bb01d9 0x942144973853e 0x25de1d5852892eb 0xd1a4bcc1991121)) (q (w 0x12cc1a04017802e 0x1014446497b8962 0xc8a4bec851111b 0x2fc1fb497f833e) (w 0x13aa1fbc4270846 0x260e1a789818a02 0x260a4c2c02703b9 0xdbc2af498389ae))) (q (q (w 0xeec00b83b8930f 0x262613b8564802f 0x14a24c5c4d70c91 0xa242d0498d89ae) (w 0x161c1f185728513 0xa26144859a931f 0x17c24c8c5890ae9 0xef41dc80450026)) (q (w 0x106405a83de8027 0x4c3304993882a 0x105420c80b507be 0x26561d68398816b) (w 0x14a24cbc0bf0015 0x10a24ccc53b0712 0xe024cdc35b01ce 0x26761de83b9008a)))) (q (q (q (w 0x15542ad83a70441 0x17cc345422189ee 0x1a2e09b8864874f 0x50c4cfc39508fd) (w 0x268e14a81ce9343 0x13b24d2c2950505 0x17824d3c4f306de 0x23f426049a985a2)) (q (w 0x26ae02b821891fb 0xb844bc49ad8452 0x26341d58920935f 0xd6c21349b189ae) (w 0x26d64c384229367 0x1f324dbc7df02d9 0x14e44da89b986e6 0x26ee0f781ce936b))) (q (q (w 0x2a4dec56b0bb9 0x24824dfc0e701c2 0x30c1fa49bd937a 0xe2448889c188fe) (w 0x7724e1c33f092e 0xd3c1fb49c58056 0xdec23f49c7867a 0x272e28087cc9393)) (q (w 0xc8a4e6c2fb039d 0xbdc4e646918d22 0x128c24f8340939f 0x14c41d88952893f) (w 0x194431949538a52 0x15142ed49d1933a 0x13b44e284ea93a7 0xd024eac8ff138b)))))) (q (q (q (q (q (w 0x14ec2af49d78712 0x276e29d852893b3 0xd024eec50b0681 0x2412220c44b0882) (w 0xd02482c4eb06da 0x23d222ac45d08aa 0x270423d49df90fa 0x278615f81ce9383)) (q (w 0x11f2171c2e30645 0xc1c2f049e38266 0x23761c488dc93cb 0x279e2a082fb0bc1) (w 0x27a62c782f70bbd 0x27ae44c853f1351 0x17824f6c5f10ca5 0x7d42d749ef8616))) (q (q (w 0x27c629c850d0ac2 0x9e24f9c58f039d 0x24d42ad49f5844a 0x27de1f8857a926b) (w 0x130a4fcc7fb1215 0xeb423d49fb8cea 0x128448549fd8762 0x2806068842893ff)) (q (w 0x1102181c3030d11 0x15da344c3eb13fa 0x27fa501c58504fe 0xe02344c4410d12) (w 0xbf425a49ed93da 0x27fe2c0890b0bba 0x242a502c5470bb9 0x1fec503c3410a8a)))) (q (q (q (w 0x24dc2ba4a0987ce 0x135c4ea49378ae6 0x282e29d834093ab 0x23de1e0836d11ed) (w 0x2702506c3ff0f2d 0xe141a04a0f8706 0xd5c3d984269423 0xcf42c688849427)) (q (w 0x1fc03d800a942b 0x28662c68340942f 0x283a4b4c9690681 0x4644914a0f867e) (w 0x127c23f492382de 0xd0429f88509437 0x287e02783c4943b 0x288e1c98a218a62))) (q (q (w 0x14e44dc888d08bd 0x28362028a0c944b 0x276a513c34b0781 0x140ee49db870a) (w 0x1a7e34f84c09453 0x12d2180c3050601 0x16140e74a2b867a 0x105c239816c945b)) (q (w 0x28c61d5886c945f 0x285c00583930789 0x28d62c185729467 0x5042404a3787c6) (w 0xe141e24a3987e2 0x28f61c283c09477 0x275251fc8b30f79 0xcec48749d589fe))))) (q (q (q (q (w 0x290605e87c8921f 0x14e44dc888d0681 0x29160fa85649487 0x291e19d833f08bd) (w 0x15da524c37308bd 0xeac43e4a4b8afa 0x15e416a847c90fb 0x15e62c383e70bbe)) (q (w 0x1a62526ca190b59 0x19d426246998672 0xf1a528c555149f 0x13fc4e24a538686) (w 0x278e1f889e294ab 0xd5421380bf1259 0x109c0f9898494af 0x14dc26244eb89d6))) (q (q (w 0xcfc2a288508a6f 0x141c15f85ae90a3 0x29662b587b0930b 0x224c52dc6750ab5) (w 0xd341e34a5d87b2 0x29861c8800a94bf 0x298e1a48a130539 0xfac532c3490845)) (q (w 0x28763f28a1c94cf 0xcec1b689b91135 0x29ae2c785ac94d3 0xd0418083b10bb9) (w 0x10141b9850d0b46 0x177c2a28a1894db 0x142c28683010bc2 0x133422b87e49433)))) (q (q (q (w 0xcbc2d74a6f899e 0x29c62c485dc865f 0xd04539c3b10abd 0x29de2a3894e94eb) (w 0x157a53cc4990991 0x29ee2a285db0b46 0x73a50cca6d1431 0x210a536c27104d6)) (q (w 0xebc0314a7d91b2 0x1ec626b87b080c7 0x1c724cbc027132d 0x16d438b8a7f871e) (w 0x15cc3904a818b6e 0x2a161f587209507 0x2242543c5770e41 0x1c8a544c2ed0926))) (q (q (w 0x135c2984a8b855e 0x2a3e1e38712951b 0x73a314c6290479 0x17c217ac2f905ea) (w 0x17aa08fc11f0246 0x109a091c25304aa 0x4942f7486790ce 0x12a41a04a918242)) (q (w 0x2a4e26484a9895a 0x71a42ec4b110b9 0x15ca54ac25304aa 0x1ef254bc40707fe) (w 0xc6c3784a998f56 0x2a7618d87089537 0x42254fc4d7152d 0xffc1f94aa1838a)))))))) (q (q (q (q (q (q (q (w 0x2a9654b87209547 0x1c42553c2910bbd 0x684554c6f1062a 0x1ffc3d34aab8316) (w 0x2abe13086b4955b 0x11ea434c40510d1 0x177a558c47f0186 0xc543784ab38612)) (q (w 0x206606b8818956b 0xeea55bc265039d 0xcf42334ab99016 0x1a64144446388c6) (w 0x119e49d88ce8513 0x29405481f7118d 0x96427b893c83ef 0x16843d784e48d33))) (q (q (w 0x7fc1bb801a89cb 0x8bc2f0401b815a 0x1e643d447af8456 0x12f447886710b96) (w 0x135c4aa45cb89ee 0xdcc1a048f1931a 0x135c54f89051277 0x2c3e089f6927b)) (q (w 0x9fc2c2857492ab 0x2aee115856293ef 0x5ba55ec3b10a29 0xd2c1a04abf823a) (w 0x1340054ac18fce 0x2b161d8852c9587 0x2b1e1ab807f078d 0x109a564c7fb08f9)))) (q (q (q (w 0x8fa565c423132e 0x8456146318c62 0xd04202847c9587 0x15ec4d28572959b) (w 0x10941b6835e934b 0xfac2bd435f8852 0x15cc14a857a959f 0x87441a4ad187d6)) (q (w 0x2b44141857a95a7 0x22d45664ad587d6 0xb840ca8324959b 0x2b661a7889495af) (w 0x23b629888ed0a51 0x2b3256dc37309e1 0xd02566c4251156 0xd5444a4add869e))) (q (q (w 0x2b861c7853095bf 0x2b8e0ea81d31069 0x177c2ee83b10969 0x2b9e1aa83c695cb) (w 0x2ba61b9836f084d 0x22a414b83330581 0x9427943338b5a 0xd3c2134aeb8046)) (q (w 0x4bc252847e95db 0x2bc620083f495df 0x2bce1a083e71591 0xcf424e84031591) (w 0x2bd627f84ec8807 0x2b6a57bc3ab0789 0x152c2f04adb8696 0x2be649788f68a97))))) (q (q (q (q (w 0x16a257dc34b0fc9 0xdbc1b0491d923a 0xd861b6836095fb 0x73a57fc50b0abd) (w 0xa3c16b852b0a82 0x2c062d688a90f92 0x177c23a8441126d 0x15d416b82cd0a62)) (q (w 0x16aa581c5810ae6 0x2c0c49dc7c91276 0x15d42b980c51602 0xb4c2974b018b02) (w 0x176c2ee83ab0522 0xbec2ee42d38a7e 0x1f2414781cf0a82 0x2c02297c5ad1152))) (q (q (w 0x314169852f152e 0xb4e2c085750ae6 0x7240fa85650aa1 0xd041b985ab0582) (w 0x27dc188852b08aa 0x314169893b05ae 0x14be54b85750ae6 0x24ee29583ad0a61)) (q (w 0x1cd639a85b90f05 0x98440989350e0d 0x16e43ab478387a6 0x204e1e98812926b) (w 0x1bce39486b70de6 0x1c4438987830d69 0x1bce0bc87350de6 0x11fc05384cd022a)))) (q (q (q (w 0xd6c32188c708c2 0x76c18d84f30686 0x2c10b88ef15d6 0xb5c14181cd0396) (w 0x10741ae4735818a 0x141098a23112a 0x1cd437981088427 0xa41a182930f92)) (q (w 0x91400f80a711de 0x190c23f811515d6 0xc6c00581db09e6 0xb5c14181cd042e) (w 0x84c10b8313018a 0xeb41da853b0a26 0x7340e5833b0762 0x31449d82d70506))) (q (q (w 0x13cc289421389ea 0x1074122824b0ac6 0xe241c68937042e 0x7342d582130a52) (w 0xb5c14187c90396 0xb4c297833b1276 0x2a5c2ba8573018a 0x1b403b86b08427)) (q (w 0x1bdc03486ba8527 0xf3c35d42938526 0x156a1c6c55b07b2 0xf3c528452f87a6) (w 0x1bce1e787188c87 0x1cd61e78ab90989 0x1e0e38887bf0de1 0x1d0c37a818b0d71)))))) (q (q (q (q (q (w 0x2ae624984c094a3 0x2252580c53d0a55 0x2c0e1cb800506ba 0x2c1ac8aeb078d) (w 0xf9c18b8b030726 0x2c044428341146e 0x1f2410885311276 0x22a42d6828f039e)) (q (w 0x15d42b980c50426 0x23ce1a288f2910b 0x1c0c37f86f70dfa 0x1efc52846f98df2) (w 0x1c7a3dfc179015a 0xc9c31e88270aae 0x294612c871e946f 0x1efc38482a5146e))) (q (q (w 0x1cfc4798742946f 0x28dc3a487450e7a 0xc5c18884c90df2 0x24dc4ab84750632) (w 0x15d42b980c50f92 0xe3237cc53306f6 0xe363a487430d66 0x209c1c6870d1039)) (q (w 0x1bc43df81710c22 0x2b453187090526 0xb0406880fd099e 0xc6418b831115d2) (w 0x1be41bb84f5054a 0x221419e850506ee 0x14c42958235045e 0x2c0427a82d31276)))) (q (q (q (w 0xa3c0e787c90422 0x84c2d488a90b5a 0x84e2ba8573018a 0x1cf21c6c3cf0775) (w 0x15542ab83cf04b2 0x177420585928aab 0x15d435387c28df3 0x1f0e0f782c28f7f)) (q (w 0x13ca34fc69f0b3d 0xd1439f488589ae 0x135c27648f38e8a 0x150437c89e692af) (w 0x10041f946f985f6 0x216e42d8592946f 0x1642531c5410a55 0xf643a9459190b6))) (q (q (w 0x1aac1dd485b87a2 0x2c1625684cc9607 0x1772583c3ef06bd 0xd143894b098b02) (w 0x2c361d8854c9617 0x1c5a587c57b0e41 0xcf425b4b11890e 0xa0439044b78676)) (q (w 0x177458685de9627 0x109433b80ec961b 0x2c5e11481ce962b 0x9961328263039d) (w 0xc2106c20d1601 0x130a008c36b0022 0x1a942644b19879e 0x13dc2ab4b1b952e))))) (q (q (q (q (w 0x13b258fc259163b 0x73a590c50f1046 0x6fc2674b2384ea 0x14e44b987b4837f) (w 0x2c9602a814492e7 0x2c9e2c782f70bb9 0x17722b3c1f50acd 0x4e423e4b298a72)) (q (w 0x2cb62208aa29657 0x2cbe1b9836d0f3d 0xd761ae800707e5 0xd02598c4d705a5) (w 0xe3c1e24b338a0a 0x1c8c21986ce966b 0x10bc21986d8966f 0x1b8421887709673))) (q (q (w 0x10f436b46e19672 0x1b5e370875f0eb2 0x1d66211836f11e9 0x15923afc8cf099d) (w 0x16245594b398a1a 0x1c5c39084a51567 0x16e439285c50b7e 0x73c188870f1677)) (q (w 0x1fc259ec05d04e2 0xdd408480a50042 0x2c1446747f188be 0x2d064d88720967f) (w 0x9ac1388b3b039d 0x1c5a59dc3110e1e 0x120c24f84bf1532 0x24c2ff8610897f)))) (q (q (q (w 0x59408a805902de 0x2a660c584bf02be 0xed61d783b515f1 0x59451883b115f1) (w 0xf4438f8713076a 0x11742158a9907b2 0x116c38c8455089e 0x1c7c57c8712876b)) (q (w 0xec425f83d907a2 0x10ac188870f1462 0x62c22a844f08ba 0xc54378845b0e32) (w 0x45402c8160897f 0x1854301816f0126 0x1c7c1ec88930cf2 0xed406484bf0d26))) (q (q (w 0x2cec45786b50316 0xca4189833104a2 0xc4438783150de2 0xed622d87190856) (w 0x29438983af0789 0x1c240338077115e 0x2a6629f85e0897f 0x120c249871d0e4a)) (q (w 0x19bc11e84c1040e 0x5bc308860d0c5a 0x2be60c0811b0856 0x19c03b89490e25) (w 0x1b942e2871715f2 0x116c22a8719076a 0xc4c384832904a2 0xc4438783150de2))))))) (q (q (q (q (q (q (w 0x25262db8724876b 0x231c1e34b3b8e2e 0x22bc25f871304e2 0x1c24198806700ee) (w 0x12fe18a86f10626 0x1c642668a311589 0x804103871d15f2 0x5bc308862d047a)) (q (w 0xcc4128811b02f6 0x1bc418987090652 0x1b3c188870f062a 0x231e1da84bf0676) (w 0x120c24f8a3f0e2d 0x1c7c1e78712947f 0x2c29d88ef158b 0x11fc558852d026e))) (q (q (w 0x13142608b110712 0x81c38e8a990e4a 0x18b4337823d0402 0x4de21586110c1a) (w 0x1c5c23f83af02c1 0x4dc0b787bd022a 0x2c1438c8187147e 0xcec25f88c70dca)) (q (w 0x1c24194833104a2 0x1c3c18a86f10626 0xed4367842b0622 0x12fe4038720826f) (w 0x21743dec5b90e49 0xc4438783290682 0x231e2e2871690bb 0xd141ed87130f2e)))) (q (q (q (w 0x28fe38d8819082e 0x21741b9836d09e2 0x18b411e82070e3a 0x183c30881d10cca) (w 0x1c2412881711042 0x10ac188870f0626 0x61c220871501ae 0x1b3c09b88790e32)) (q (w 0x217618a86f1076a 0x144c06088290015 0x10242d5815f0546 0x7dc0258341080e) (w 0xf1c1e281cf06da 0x1c4c13b826b04e2 0x21740338077115e 0x1c24194832d0662))) (q (q (w 0xed418a86f10626 0x1dc5474409826e 0x1bc4189870900ce 0x22cc0b8485d862a) (w 0x10141a0836d10ba 0x10ac18a86f10906 0x19942158a3e90bb 0xc4438788d70c1e)) (q (w 0x1bc438a80d7030e 0x2ae439248b3862a 0x10ac2d185df147f 0x13c4203887a951f) (w 0x1c744598a8f0b56 0x208411e81d1040e 0x18b442e83130e12 0x235c306866f0c22))))) (q (q (q (q (w 0x1c640c383110e1e 0x110438a80d710f2 0x19243dc3150de2 0xf140fb80658096) (w 0x22bc389826b078e 0x1b9443d806700ee 0x35c0c3885d0812 0x110443c87150e32)) (q (w 0xcb41988251026e 0x1bc418987090652 0x4de1da86cf062a 0x46c0fbc1610dc9) (w 0x1a5c30a816f022a 0x62c1ec822d0ab6 0x94445786b504fa 0x16fc390422d8e3e))) (q (q (w 0x156a1dac58504fb 0x10261ec848313f6 0x9ac35a822d0316 0x21ee1da869290bb) (w 0xcb409b83b50b59 0x73a1dac3110e1e 0x21ec38f83b510ba 0x13d40fc84cf0e32)) (q (w 0x94409b85ad0b5e 0xc4c194832d0662 0xc4438783150de2 0x1ad4204822c826f) (w 0x1c7c12881cf04d6 0xfec325422d8d26 0x6408f83a906d6 0x24c04a88930986)))) (q (q (q (w 0x1f6c11f88cd02de 0x1a542fc86150c06 0x1ad41ec855b0d2e 0x9441168271115e) (w 0x8b638486930e3e 0x45408d848303ed 0x24c0b784c300b2 0x16630085f70fb6)) (q (w 0x14cc38e880704f9 0x8f42ac8201040e 0xf6402c862f0d2a 0x1e4438488af0d6a) (w 0x1a4c38f8251045a 0x126c266405994da 0x231c24c87bc8127 0x16438c84cd03ef))) (q (q (w 0xc4438783290662 0xc5437881370e46 0x12b43af40598626 0x1b3c3728207899a) (w 0x62c0c1817d0e32 0xc54378833100b2 0x133a02cca6d0d6a 0x7dc387422d90e2)) (q (w 0x32408941f78622 0x9c603b871284d7 0x46c38b84a50dc9 0x9dc35a436b824e) (w 0x130c58c83d10e3e 0xed62e2870e8753 0x1fec3de43fb8622 0xc4438783fb0e2e)))))) (q (q (q (q (q (w 0xa7405f8a168813 0x284c1e38423084e 0x10ac3fe87130692 0xc5418984c10752) (w 0x4dc0fb87190906 0x44406b86ce8753 0xd241b683710e2a 0x19c03b8713078e)) (q (w 0x18540b6816f01a2 0xcb420483a90cf2 0xc5437883130e12 0xdac3de43a98662) (w 0x1bc4188870f0752 0x11343f8436b862a 0x32419e803904d6 0x9ac24f88c684d7))) (q (q (w 0x1b940648b3d02b6 0x61c0c086b50d9e 0x7dc38c836b0316 0xc443878329065a) (w 0xc543788059026e 0x162413e41378662 0xca42dc87250bbe 0x4dc02c83110e1e)) (q (w 0x4de3cf872080b3 0x21a20fbc7b10e41 0xcfc230426b888a 0x12c031427d8676) (w 0x460f2801080c7 0x1be20f2c587123d 0x6645444329839a 0xea619d869a86d7)))) (q (q (q (w 0x27aa204c49d0af1 0x8a42a645798942 0x17de01089748a9b 0x240a300c37f0bc9) (w 0x1b22301c79f09ae 0x1de2349c75707a2 0x145a34ac757068a 0x85a34dc4ed134e)) (q (w 0x1be6295852900ae 0x3321d3c3a709f9 0xa7c2d540cd881e 0x1afc1e9874e881f) (w 0x14ac49d855089fb 0x1e4605d81468aa3 0x17823cfc5470bc1 0x17b431a47b18932))) (q (q (w 0x1fc659b87148c6b 0x15ca2cec4f70b39 0xfac33b480787d6 0x46408b85f090bb) (w 0x21ee06a85f0822f 0x246a457c13908fd 0x16442ee48b3872a 0x10a41b6886c8b23)) (q (w 0xd6c27848cd884a 0xd1405a490389b2 0x14c02b8864816b 0x247e52b800a9237) (w 0x15824bac2c10b59 0x2ce22eac5ab0baa 0x20541a049eb84e6 0x28642d649fb8b1a))))) (q (q (q (q (w 0x27ee2b2850b13f6 0x27ec2ee855d0b55 0x27ec13689eb13e6 0x16aa4fdc30113d7) (w 0x14342ea4a198b02 0x17564f589fb04e6 0xbcc2ee49eb94ee 0x253e4a785d485e7)) (q (w 0x15842d2c5a51409 0x253c182826d0baa 0x16ec39945d593d6 0x64c356494f8b7e) (w 0x35c38a4193832e 0x27ee37889eb8d9e 0x1fa2502c3eb1599 0x1d6252bc36f06e6))) (q (q (w 0x13a405e800b0722 0x1a9442e87e90aee 0x295c1a08a310816 0x11f445a8a0510ca) (w 0x1dc1df4a7787d6 0x1092547c3451513 0x9fc4c84ab99086 0x298e1088a62959b)) (q (w 0x3b257cc2590649 0x2c160048005056e 0x2082588c0770e9d 0x1a440e4b3d80ee) (w 0x1acc3a44b4384ae 0x7d413d46b390be 0x217e15b89e084f7 0x11924f0c0bd0849)))) (q (q (q (w 0xd141de4b45880e 0x2d260d487d6968f 0xce24bfc64112fd 0xb9c4994b4b8916) (w 0x123c245864a9267 0x10e621c88ea969b 0x241a475c48f1695 0x7ac1d3490783b6)) (q (w 0x8f400a81d6874f 0x16c0ad40158476 0x17ac30f80149697 0x2d3e1f8884c802b) (w 0x23ba5a8c07f1051 0xe441e24b53871e 0x16aa5abc07b16ab 0xe142964b5989fe))) (q (q (w 0x14b25aec53b16b7 0x2d8629d8b5f8712 0x14ba233c467099d 0xad42d6452f84c2) (w 0x142c2b24b638b0a 0x2d9e4b9830c96cb 0x177a3adc5c30eb5 0x174c2d44b698b02)) (q (w 0x20941d8834096d7 0x21e42674b6d8ac6 0xd025b7c4cd095a 0x1bc2f74b718a8a) (w 0x14e42b14b7380e6 0x2dde0d584cc96eb 0x13225b6c40516d9 0xfc41414b798856))))))))) (q (q (q (q (q (q (q (q (w 0x1edc11e4b7b8ae6 0x894117852c96fb 0x15942a489dc96ff 0xa5c2ee45498ac6) (w 0xdcc48649dd8536 0x25ea486c8011432 0x200450c8b6906e6 0x2e0e03683ba9703)) (q (w 0xd025c2c5010ac9 0x193458e4b878a1e 0x6ec266464d89ee 0x2e2e02e81649713) (w 0x2e362da85b70ec5 0x2e3e3a685b70e81 0x1d9a5c8c5b30ec9 0x13c25c9c787090e))) (q (q (w 0x140c2b24b958686 0x2e663e08720972f 0xe001860b0251 0x4a60b887b70481) (w 0xc9a305c5ef1529 0x16dc38b47b784be 0xbbe31a82ee9737 0x1f4a236c46d1161)) (q (w 0x150c296463580d2 0x2e7601c80a68a87 0x1dea5c8c5b71721 0x84a5cfc5b50b66) (w 0x16ba5d0c56f0ae2 0x15225d1c3410a22 0x8442a1454984de 0x18d612b86348a87)))) (q (q (q (w 0x2e9638d84ff0e3d 0x216c35d83cf0d89 0x1da42de87848d77 0x9fc39046c59722) (w 0x2a460398a9090b7 0x11825c8c5b50e49 0x16b42d5840506e6 0x143413a8564974f)) (q (w 0x9c613886f09753 0x2e52545ca8b0d9d 0x1dc0b84b9583a2 0x16b25d6c0d71757) (w 0x2d6a5d7c58f056e 0x22a40e74b5b8a7e 0x17043bd4bb18b02 0x28442944bb38b7a))) (q (q (w 0x2ede2a38562976b 0x37606e85e90c09 0xab415482e9038d 0x17a612c868d064a) (w 0x1e7a302c5c10ed9 0x14944ca479f85f6 0x96447c499580ae 0x23e433a8b1891f3)) (q (w 0x2c6433a88e89773 0xf3c52d8b188ceb 0x2c643ee868c91d3 0x1244246864a94b7) (w 0x2ef630a8abe9777 0x16ba5dfc5b90ed1 0x11bc2364bc189fe 0x2f0e17485ea88db))))) (q (q (q (q (w 0x2f162e885cd1189 0x19bc30a8663145d 0x11b42604a2f8cf2 0x16ec3b2446d945e) (w 0x5823b1cbb30ec6 0x1c0a3476580ba 0xbac1584147800a 0x49c38742b1850e)) (q (w 0xbae02f815c824f 0x16ba3b2c30b0ec9 0x57a517c3410a16 0x2efa5d9c0c90612) (w 0x9d45cb4bbf8b8a 0x9d42878564978f 0x84429e82369793 0x2c6438f4bcb80ba))) (q (q (w 0x147e28f83ba979b 0x2f3e0cc81a10d5d 0x2f4615b85850b59 0x2d635586630169) (w 0x2e343b485c10efd 0xafc28385aa8ed3 0x1ba60cc86e8971b 0x2ed61a0853f1769)) (q (w 0x16aa50aca151745 0x60437345ab8b0a 0x1fb60fc87ec9747 0x253c39b85c30ef5) (w 0x1dee2dd877e8e6f 0x25061be811d1281 0x253e38e85c30e1d 0x1f7e24487df157d)))) (q (q (q (w 0x2f4e39c85c30ef9 0x1d9e3be85c10ecd 0x1df638e85c10e2d 0x17e4355851f0479) (w 0x1cca28fc6790cde 0x16d439d47338b72 0x170c38e473b8b86 0x1c042da870697ab)) (q (w 0x1cb65df872c8e0f 0x1af25dfc7bd0e1d 0x191a35ec6c90b6e 0x1d22323c2010a66) (w 0x1b4a5ebc6df033e 0x1b325ecc18d030e 0x1c5a5edc18d033e 0x10c423643b5876a))) (q (q (w 0xd143ba446d81ae 0x1b5421e875497bb 0x1b2c0ce86ae97bf 0x1cec39941938326) (w 0x2a5c2888460833b 0x2062357ca191002 0x14e437c4733868a 0x1cce03b87328df3)) (q (w 0x1dee5cf877b0f09 0x67639d819d0efd 0xcd239dc33f08d1 0x2c0a0d9c2f10366) (w 0x1caa178c66f07a2 0xdb4234472b8eb6 0x29723adc4250852 0x1f1c11e477f84b6)))))) (q (q (q (q (q (w 0x1b7c218875c8f0b 0x1ace11c86b28ebb 0x221a3e3c26f1795 0x6bc2334887894e) (w 0x18d60c4863488cf 0x250252ec1891685 0x2ec561494182fa 0x1f1e17c87c6952f)) (q (w 0x1f7a443c587110d 0xd0c1bc47df8302 0x2c0e11282189587 0x2d0e39883450e51) (w 0x1b4636e85c30da1 0x25625cfc17d157d 0x91c1e249598686 0x111426742478a5a))) (q (q (w 0x244443888f49797 0xfac23d4be187d6 0x2f9608d881297c7 0x2f9e39785c30ed9) (w 0x1a625f4c3cf168d 0x2f6c37a4beb855e 0x17344484bd997b2 0xe3c55845cd8b9e)) (q (w 0xe3c4a98ab097b7 0x2fb62e087409563 0x23f25a5c1af1695 0x120423f83db0906) (w 0x293e527855a91fb 0x2fbe06381af0211 0x1bd25f8c38f11d9 0xf8c2bb4ba39746)))) (q (q (q (w 0x2fd60d7815a97e7 0x2e8c0cc818d0dc5 0x2fde252847c9747 0x1eda50fc057143d) (w 0x1a841a047b7855a 0x211c11386f897f3 0x2fee2ec85628df3 0x43a553c295154d)) (q (w 0x1cf25fec36d06e2 0x16e45a148f391e6 0x30c2bd46958d2a 0x65c35c4b438182) (w 0x13325e7cbcf0dce 0x300624d8bff836e 0x300e19d853f124d 0xf1a5f9c58717e5))) (q (q (w 0xe2c23d4c0580a2 0xcfc1d689c0980f 0xe2c0a1847e9813 0xe4446c847e9817) (w 0x1a3412c87ea981b 0x21361f6884c981f 0x21c2603cc07117d 0x2ae423e4c118706)) (q (w 0x92400e81dc9573 0x159427883791046 0x7ec16042498a02 0x16bc2d4829b020e) (w 0xd2c282832f06f2 0x287c10b4107899e 0x3f440084b6865f 0xfac48843798362))))) (q (q (q (q (w 0x12de21f8a1d10e2 0x304e19f83e7117d 0x1fa24cfc13d133d 0x220c2ba4c1595ba) (w 0xf0260bc5ad1152 0x14bc38f4c198a42 0x241260dc7130d6a 0x7b459c4c1d89fe)) (q (w 0x295652a84ff09da 0x2da259cc87f0999 0x2a60fc5810666 0xa640674c21842a) (w 0x109a067c10b0222 0x1ad2012c0250042 0x1c62611c71300d6 0x6343a348db91b6))) (q (q (w 0x6343a04c258eda 0x236e46d86f0984f 0x1c02613cc270df5 0x5fc3754c29984a) (w 0x5ec37a46eb8df6 0x1b2a37dc6e70da6 0x2e5411f46cb830a 0x30ae0d284ce972b)) (q (w 0xf4403682f10985 0x30b62c2890885e3 0x1d5c3498b830d91 0x1bc40c687188d27) (w 0xeac5bf866c8d93 0x16a427485728eaf 0x5fc3654b838846 0x30be1288b6c8d97)))) (q (q (q (w 0x1ee20ddc1bb099d 0x2e8c38c4c3186a2 0x2b6656c83409747 0x135c1d8898f0969) (w 0xcec51549b19362 0x30ce15485ea9457 0x13645378379182d 0x16a43f2850515d2)) (q (w 0x13f44b64c358b02 0x155261bc7430ede 0x1c622aac68d0bea 0x13ac4d34bd997b2) (w 0xd02275c4d7069e 0x26f629c89bd136a 0x1cf261cc4450fc9 0x26c455e46e98dd2))) (q (q (w 0x2a2c1934c3b9456 0x2f5e1e78bd6987b 0x1ba626084bd0dd2 0x1b2c37281910d99) (w 0x5fc37846cb8df6 0x277a37dc7110dca 0x25b24efcabd10e2 0xc5c3844abd87a6)) (q (w 0xbc61be82f0987f 0x2c5248bc3d1122d 0xc5c38749e193c2 0x26ca463c8c7162b) (w 0xbc435c4c4181ce 0xed2178c73d0e8e 0x76c2794c438632 0x86416e41db86b6))))))) (q (q (q (q (q (q (w 0x4d609a815a89e7 0xbc2622c25911d1 0x245a178c4c31006 0x134c47648038316) (w 0x100420288f491db 0x280c454897491eb 0x13aa48bc4010816 0x6ac26744eb965e)) (q (w 0x181e303863a8357 0x30fa4bac077187d 0x13ac1a04c4784b2 0x26c44c784ab062e) (w 0x26c61da8b3b09ae 0xbec3e6850f039d 0x12ac4ef89bd05ee 0x1ad24efcb3b094e))) (q (q (w 0x2d240d58a8b157a 0x306c0dd8c3c8357 0x184430688270c72 0x6ac3788077157e) (w 0x1f9461c84f704b2 0x1b9438d87110e3e 0x1c2438987170e46 0x26c41da89df062e)) (q (w 0x133a0d5cb3b0efa 0x6ac0bc8b3b1872 0x1c7c27b8c448357 0x1c4c39187190e36) (w 0x12d43848c3b13bf 0x2cec24188f5062e 0x28ac3be89b1076a 0xc645d14abd8356)))) (q (q (q (w 0x1c440d583b5157a 0x1c2427589de8357 0x120c3be89bd062e 0x25ec25784b10966) (w 0x2cec0d583b505fa 0x13ac18c86c889d7 0x2cec0d584af076a 0x6ae1da83110e22)) (q (w 0x30d2275c5390a29 0x7d448649bd888e 0x1afc4a086fc921b 0x1d84376876d0ede) (w 0x245e20289168edb 0x1aec44882f10e81 0x2862178c6b30326 0x159e0e7850d0ace))) (q (q (w 0x1c4c05682f10ed9 0x2864215827b03f6 0x1c242c085071152 0xb3440242f18386) (w 0x159c4e782f109b2 0xbdc17d83b31886 0x2b9425a82df0bb2 0x16041da8483122e)) (q (w 0x231c59d81ab137a 0x159e4e68ae485e3 0x6ac2c083b511ea 0x159a3b6ca2b1676) (w 0xadc3b68b830802 0xbc422788011152 0x6ac2c083b5137a 0x51c16e42f19676))))) (q (q (q (q (w 0x5cc58480ed0a46 0x2e8453783790666 0x16a43ac8ae907de 0x16041da84470fca) (w 0x6ac17882d31362 0x23a43a441479676 0x1acc38c81931122 0x157a0b9c42b0e26)) (q (w 0x6c0b941938a1a 0x2ef437a417389ea 0x224433c87410dce 0x1acc14987190dd2) (w 0x5cc50c81fb015a 0x2e8c0e18193121a 0x22a4215844f1886 0xbdc17d83b3039e))) (q (q (w 0x2b9425a82df0bb2 0x1c240a38a2b11ea 0x16041da8483062e 0x2cec0d582f11362) (w 0x4d20a3c3b50622 0x2ba461880fb01fa 0x8d44028c170502 0x142c5c08b0d09b2)) (q (w 0xbf422085a90a0a 0x5ac38140fd8b02 0x1c4461b86bb0aaa 0x3443c186b30526) (w 0x5340a98ae90036 0x1c2416e8319022a 0xc5c13f82b704f6 0xb4c2a08523039e)))) (q (q (q (w 0x229c299848301fa 0x12bc27a8b81054a 0x12cc22085a90a16 0xc4417e897b0b02) (w 0x12cc25884af13fe 0x2cec1da81ab028e 0x3f631b84148037 0x1bc209ac3190381)) (q (w 0x5c4378414782da 0x54e5168936829b 0x222a0b5cc2d039d 0x8bc2d485af0b0a) (w 0x5ce5b28aff0a16 0x6ae29e8b7f0ac5 0x10042d688830aed 0x21e40b941fb8b06))) (q (q (w 0x5c20b9c4ab0fca 0x9ee30a823580d6 0x192a178c9590779 0xb02199c4370876) (w 0x1e3c0b743798536 0x10ee08d8ad7086f 0xd02258c07b078d 0x1dc1de44b3875a)) (q (w 0x159e57485128aab 0x1a431bcb7d02e1 0x2eac1e788d28dcf 0x1db60f1823a8dd3) (w 0x181e346860701e9 0x11c00c81e315a5 0x5bc11f823d0166 0xa1c30a85f902e2)))))) (q (q (q (q (q (w 0x6402385f08f07 0x5bc11f823d0166 0x1dc30687a31756 0x1e3e2a38aba8033) (w 0x8be497822f1191 0xc9200ac76d0029 0x1db632083270f06 0x34c07a80b102d9)) (q (w 0x1e0e3ea83348163 0x1b12441c4af0999 0x572362c77b1386 0x2202096c05b025a) (w 0x18343cc86390d22 0x2582348c2af0c1e 0x183c30687990c72 0xa341ea857e8ef7))) (q (q (w 0x130427c85cd07fa 0x1f6c2d0859f098a 0x181c31d863f0f32 0xa3612c82af0d1a) (w 0xf3c262880b0779 0x15fe1b688a087fb 0x20ba2e6c25b0f11 0xeea303c141017e)) (q (w 0x140c5fc47898caa 0x202e19d833f13b2 0x2b2440cb870f99 0xe5a445c22b0462) (w 0x89c0e748a78756 0x231e2d682971152 0x243a474cafb1135 0x23d657f8341125e)))) (q (q (q (w 0xe6a486c50d1489 0x23242b285450a16 0x2daa1cdcb750ac6 0x245e3fd8aff0a16) (w 0x5b24a0c90d0b5d 0xbf409a495993f6 0x25865538282826b 0x158c4c3809f078d)) (q (w 0x26f654587109363 0x16a213dc27b0cb9 0x151c4f749c38eb2 0x23fc4f884dc939b) (w 0x250226ec50d101e 0x8bc0e749418a1a 0x1376484858f09ba 0x16a42a3890d13e5))) (q (q (w 0x1aa24ecc55f0b5e 0x27624efc9d90a1a 0x1f9c3b149139226 0x16b42c6834111b2) (w 0x2c2426d88470b4a 0x244c3c78563044a 0x16964ec850b13be 0x2a3b1c06902dd)) (q (w 0x211c39b45a58b4a 0x8943c78b0909b6 0x8964ef85631226 0xc641a0808f15ed) (w 0x8942ee85e10b1a 0x276428585a50012 0x1e3c2b1826304de 0x23ba112c9df1226))))) (q (q (q (q (w 0x17842c683410756 0x8944ec850b0bba 0x8964ef89130f1e 0xc64582879109e5) (w 0x100418b839b119a 0x151429c855d15ca 0x2c9c48b897b0fca 0x7344ec850b13d2)) (q (w 0x163c2d68297051e 0x14e439b4263844a 0x1fec2ef426384c6 0x16b413189dc8737) (w 0x2b92131c2250b1e 0x2da40fd897b0fca 0x16b414b839b04c6 0x1434112858f175e))) (q (q (w 0x7ee26e89d90a16 0x1d0c397864f0dd9 0x1d5c11385e0844b 0x1c4a131c547108e) (w 0x120c26144dd83f6 0x157612c896c89e7 0x12022d2c1851171 0x12b4175464f871e)) (q (w 0x121e24384c085d7 0xa6e2d3829b0585 0x280a207c297081d 0xad42d545a790c2) (w 0x16a41bc85ae856b 0x156428d85cc86f3 0x96c30888270c5a 0x1a3403b86288a37)))) (q (q (q (w 0x115440045ab84b2 0x1cde22c81ba8b9b 0x13123c7cb890fca 0x163c5864791879e) (w 0x14cc3264861839a 0x7a427d464d8afa 0x13ee202846083d3 0x2eea103c1b1040d)) (q (w 0xb6423e45fd8bfa 0x26ac23f48b98ade 0x30c1f948ef85ba 0x2dc2489c40108ee) (w 0x7d41ff8561104a 0x143450c880f0aee 0x306c38849178b02 0x26ae033816e92db))) (q (q (w 0x211639188450e35 0x234631c869d11a1 0x194a4ecc5bb0e39 0xcdc1ee899d0026) (w 0x1aac33180b5082a 0x131433785c50b86 0xa2c41a40b5868a 0x3d40f3800f043e)) (q (w 0x5c407b83270162 0x26f44fd881c83cf 0x97412f8c32843f 0x28c212ec3250646) (w 0x97e1e283c706da 0x11f2145c445096d 0x41a1eec47b164a 0x79c191410788ae)))))))) (q (q (q (q (q (q (q (w 0x1116375874083cf 0x133c5c4873710d1 0x1bae12c823a896f 0x23d241aca4309b9) (w 0x17d447c48698a76 0x1784113852a8beb 0x1e14164883a844f 0x10de21b832491eb)) (q (w 0x1dc47a82c70596 0x23d64b981ce8597 0x15624cec38f1441 0x17d457c47898f12) (w 0x277e01a810e8beb 0x27be5ba81f90f99 0x1c844f8c5bf0e1d 0x27fe3b6867893e7))) (q (q (w 0x288603b82591632 0x21b2516c5bd0e2d 0xdd6084810d06ea 0x26e087809b0219) (w 0x42087c3cb0701 0x130c26283650bfa 0x1f6c11f83bd012a 0x18fc3d186ab0bfe)) (q (w 0x461e886390c7a 0xd9622984591439 0x1d821e5c3cf0f49 0x5e42228c271106) (w 0x1a43f5882a888b 0x6e4056445384ae 0xf2432284e08373 0x196434183bd079a)))) (q (q (q (w 0x11fc41f84808bfb 0x1961d780648c8b 0x152e25582fb0a95 0x2a22341c75d0edd) (w 0x1dba3aecbab1022 0x1de227ec6bb09fa 0xef235dc7310b72 0xd9c1d3473187a6)) (q (w 0x133453487e486cf 0x1cfa3bcc4cf0fe6 0x1cfe37a86d3129a 0x13223cec79d0d19) (w 0xb723d2c341104a 0xe6a107c2fb041e 0x130217dc33d0b1a 0x1dc3b6439b885e))) (q (q (w 0x20464ec87208fd7 0x297a41fc44103f5 0xc5c4d6407f80fe 0x170c3a3486d85ba) (w 0x1264265494d8e4e 0x52c00149ad8352 0x3d41648043001e 0xc8c0b880b101ee)) (q (w 0x19ac32086150c12 0x35c0c288b1082e 0x3e28287fa8007 0x2c62c383e70aed) (w 0x132206bc4b10539 0x25ac1df40f788b2 0x199c30a865902de 0x11fa14ec4150cd6))))) (q (q (q (q (w 0x4e425285e110da 0xc445d142c985fa 0x5e43f982c90632 0x18143b044b1929e) (w 0x309c2e08c288c0b 0x12c44a784bb0632 0x1b743c786c28ccf 0xc6438081850312)) (q (w 0x199c3028747129e 0xc6422246058962 0x12c44a786050b82 0x253a222c94f0622) (w 0x6343b944b18622 0x170661285b50e9a 0x13722b9c5810ae5 0x84458044dd8baa))) (q (q (w 0x199e19f88868c0b 0x4b2361c4a110a1 0x6d4175412d8346 0xbae1d88c088347) (w 0x30c236ec81b180d 0xc4409a47018676 0x181e0048606826b 0x10ea229c18908a5)) (q (w 0x175441a417f82fe 0xd9622d83648877 0x11b206bc00501ad 0x634510446d830e) (w 0x460368010831b 0xa2a146c43d0519 0x65c008428b888e 0x21fc3eb86ca8023)))) (q (q (q (w 0x17040bc84cd0126 0x12c44a783190e0e 0x21720cbc4450ed2 0x95c21b44458892) (w 0x113c42e443780d2 0x1b2e5c8871c8b83 0x1d1a373c2570dcd 0x141c26c470797da)) (q (w 0x1d364b184168e8f 0x1a7a3b4c319129d 0x10cc001481b885e 0xec42a682dc8007) (w 0x273c2ef8b091226 0x203c45484d909fe 0x1b2c40888050b02 0x1c8c41ac94f0822))) (q (q (w 0x1da4378486d8856 0x177c1d88b08910f 0x14144e7834112d7 0x13c250ec5810a0e) (w 0xdb410c89171452 0xd0418b87cb0a9a 0x2c2448983b105ba 0x28742c084110bbe)) (q (w 0x201426c883507fe 0x153640886cb129e 0xeb4191847f0e0d 0x19ac25589270c82) (w 0x105c1a08461022a 0x13c44fd836d1162 0xb7c4e781ef057e 0x287450c82a50a9a)))))) (q (q (q (q (q (w 0x20d426c83ff110e 0x21b439188050b02 0x1b2c0cb881107b6 0x253c25887690822) (w 0x2c01183c68a9b 0xcec36e8b4f117e 0x15ec26c84f106da 0x1b761b683731022)) (q (w 0x1db43aa806704bd 0x1c2433c8259031a 0x1dc43c083170982 0x120c2e9849910b2) (w 0x1f3c3b381970dba 0x20442bd84d90d96 0x1f3c39147078856 0x153636588110a9a))) (q (q (w 0x1c7a3b3c9fd1351 0x1d9c45a47cb8f22 0x253c2bb85870682 0x22fa3b3c8110d96) (w 0x1d9e1db87670676 0x634154825303d1 0x1e642cd87110fd6 0x10bc1cd86790ce2)) (q (w 0x1c6241ac7190de2 0x1c2441a88599036 0x1fec24c8363062e 0x136426f87670906) (w 0x20442bb857d0af6 0x12c43b486cb032e 0x2e123b3c54d129e 0x1c7c33c87eb04a2)))) (q (q (q (w 0x1c4438c818d0736 0x7a241ac4990906 0xc9c2d082e505d2 0x19c432087990646) (w 0x10bc1cd8a5b0cf2 0x20d437a86fd0dc6 0xd8c25284990906 0x21620f4cc3f09be)) (q (w 0x7a426c85750afa 0x12c43b481971022 0x1264241854d129e 0x1fac61f41e98d96) (w 0x2e1438f46e38642 0x94418b8709031a 0xd1438d86e3064a 0x19043318711082a))) (q (q (w 0x10bc1cd86790cde 0x65c0f487190de2 0x15344a784b10ed2 0x1b2c24c848307b6) (w 0x1b2c25083410ece 0x7a6408876707ce 0x20d621584c90ff9 0x258c20a48598822)) (q (w 0x2962436c59710b2 0x11fc1d685db127e 0x20d43bd816f022a 0x1c6c18b870900ee) (w 0xd044368343068a 0x104436581970e22 0x15342cb894f0962 0x20443b383e707b6))))) (q (q (q (q (w 0x1424278486d83d2 0x15ac4e788891046 0x14107889511de 0x5bc08a847f0732) (w 0x65c18b870900ee 0x204419d83b70d96 0x10541a183450e36 0x1b2c0cb877b12c6)) (q (w 0x1d9c1ed854d129e 0x12c4388886d03d2 0x15342cb8411106a 0x273c2ef420f83d2) (w 0x1bc213ac2750ad6 0x2162107c769041e 0x27241dd43998b2e 0x1fac498865d022a))) (q (q (w 0x1ac18b87090a36 0x1802284c3d304c2 0x9741dd80db01b2 0x185437186ab046a) (w 0x1e9c33c866f0c82 0x251228dc06b07a2 0x1c7c26488cf062e 0xa741a2871b0a12)) (q (w 0xe6428d871900d6 0x14262cb89bd0d6a 0x117c41282751209 0x1ebc59142759492) (w 0xd044e988150b12 0xa741a182750492 0x104418b870900ee 0x9d61f383db076e)))) (q (q (q (w 0x1c6c1a289750539 0x147a13ac3db04ea 0xc5c384807704b2 0x9d438f83cf0f22) (w 0x1c74284878f0e32 0xf6c0f487690de2 0x26f44088197129e 0x1b2c3b384b10b2e)) (q (w 0x1e3c3fe854d041e 0x1b2c0cb871d0a12 0x1d9c1ed894f0822 0x1bc42cb89bd03d2) (w 0x1da4258854d041e 0x1c420f4c4b10e22 0xe642a6420f8962 0xa760f4871284eb))) (q (q (w 0x45c38482e9086d 0x2eec35a808d0be6 0x341b1807f14be 0x1b2c05888108733) (w 0x1426605861888bf 0xe0c408894f169e 0xab41cc451b853a 0x248c21b877b050e)) (q (w 0x19e41cd8bbb022e 0x23438482570eda 0x1fc52f86b500ce 0xd8c606800b001a) (w 0x83c2a681970dca 0xb244088b4f04ea 0x117c28d8341129e 0x2562006c29d0d96))))))) (q (q (q (q (q (q (w 0x11f41c18115119e 0x4544d5408d88f6 0x233c1c187e70786 0x105420b834313d6) (w 0x258c3bd808d07b6 0xe0c284408d8822 0x132404689bd119e 0xa745a7800d0e32)) (q (w 0x1b2c0cb881104ea 0x165c4a784b10ed2 0x1c7a006c20f0a9a 0x13c42b081d10dd6) (w 0x13d41008b030e12 0x166c16e83170696 0x15f42eb85d309b2 0xe4423c85770af6))) (q (q (w 0x83c4a7881108ea 0x1e6433c85f90ff6 0x120c38c839b0ce2 0x3424c87fd032e) (w 0x1c4c20885970d96 0x2f0a046c54d03d2 0x1edc2f2825d05ca 0x1ad406d80d90232)) (q (w 0x19c50b817102de 0x185404683c51472 0x1b941cd86790c82 0x65c40887130e32) (w 0x83c0f4854d129e 0x3425284990906 0x1df43b486f10d96 0x23141f58a4a801b)))) (q (q (q (w 0x65c16282e10f76 0x236408800d0e2a 0x10a40a18141128d 0x18540b680d1140a) (w 0x13642be859f0d46 0x1df41f58acf0aee 0x1c540cb808d0e1e 0x210a046c811001a)) (q (w 0x305456488490716 0x1fa421284d9069e 0x2fcc1f58acf10ba 0x204400687150d96) (w 0x234215877d022f 0x21344cd800a811b 0x11343d087fb1816 0xfac567811709b2))) (q (q (w 0x1b2c4de894f0efa 0x165c408800d0e2a 0xc643784141863e 0x504046888683d3) (w 0x253c16486e4811b 0x6a046c08d0d96 0x2343be4141878a 0x83e1888710811b)) (q (w 0x175c23e408d811a 0x12cc2f0425d85a2 0x45c5f98be30dba 0x2044006871507d6) (w 0x2344a742758d96 0x1c1c3fd8274811b 0x15dc08b83190e0a 0x1f3c5e983110e96))))) (q (q (q (q (w 0x1b2c006871507d6 0x15dc5e9825d1022 0x1c5436583eb0f9e 0x1df412ec811001a) (w 0x2bac573408d811a 0x52c191427595be 0x182418880f50e86 0x2f9c37686d90c82)) (q (w 0x65c2cf869f0d46 0x3442158bf704ba 0x11f424c8483140a 0x45445a87a10d96) (w 0x15dc2be8117011a 0x3438a877d07d6 0x12c44de40f59022 0x22d43e787a101ea))) (q (q (w 0x4543be83eb022e 0x1b2c0068715011a 0x16e4397408d9022 0x1a5427040f58ee6) (w 0x27bc0e741178f16 0x157a0cbc9730297 0x24ec29d85630fda 0xfbc140857a84bb)) (q (w 0x2da4460890a8503 0x97612e895e853b 0x1d2c36983cb0e91 0xb263a1873d0e8a) (w 0x1bf43a785ab0edd 0xe2e346871e85a3 0x8ce5b482331215 0x2faa1cccb110df9)))) (q (q (q (w 0x1d4c36a875517be 0xc9c38843cb8ea2 0x1dca22fc6790c82 0x1052258c7610b6e) (w 0x2bc424044b3868a 0x2c5c298450988fe 0x2f743a9451b8a52 0x1586494852c8a9b)) (q (w 0x19e43208c2f064d 0x1b44395819f1146 0x1174225894d17ce 0x5cc40782a51486) (w 0x120c4f98a190baa 0x15ee5df850b0676 0x12e22ebc40514e9 0x21fc24f858314e6))) (q (q (w 0x1cb44f985d70b52 0xd043ab81ce8bcb 0x6744f985830b0a 0x1b4a300c5e50a1a) (w 0x18e433783271146 0x1c540bb811702f2 0x246c2f38053009e 0x217c13c831d16ae)) (q (w 0xcb42698245042e 0x1d5c4cc8b6104a2 0x143427a84830cda 0x21fc07a84ff0d76) (w 0x1cb44f9819d0bca 0x1ada2f3c2a50af6 0x16e40bc87271056 0xb0401d86930216)))))) (q (q (q (q (q (w 0x2904152832d0f5a 0x1c243e48007051e 0x1a1432d856304ca 0x45c1bd84e10c72) (w 0x1c5432786450d2a 0x73c21280c10a7a 0x134c520828f0f92 0xf9c2068a350aee)) (q (w 0x13d42d685e70682 0x13fc35d849f0a1a 0x1cb42f2887f01ea 0x15ec4f9819d0c02) (w 0x1aec34a80fc8077 0x14c45a83db0e2a 0x91410b8a1f1236 0x2dfc4cc8b6109a6))) (q (q (w 0x10145b68a310682 0x13d427f803b0856 0x27cc396819d0bca 0x91c197403b8af6) (w 0x175441f8a3116ba 0x2db4594822b0a72 0x13742c087fb0036 0x1fec00d87bb076e)) (q (w 0x14e4f9803b0af6 0x21f400487c90f9d 0x231c1db852d114e 0x2ca429c84dd1002) (w 0x2455140f58b02 0xa441228577042e 0x25ec51888730a5a 0x2ca407a8b6d0456)))) (q (q (q (w 0x17542bd87bb0a72 0x14c4f9803b0b02 0xee2bd803b0ff6 0x144a029c7fb0769) (w 0x3d60e5840f1662 0x1c2207ec9010f9d 0x27ec2ab831b04b2 0x105420d86830e22)) (q (w 0x1a143c586690d1e 0x19d208bc34509c2 0x1d143b586ef0332 0xb4c26981170eea) (w 0x73c5b182b70e26 0x3f438a88a107b6 0x13d452b850506de 0x160440788011152))) (q (q (w 0x2f5c25e411793e6 0x64411242178982 0x85c37687430db2 0x19ac33186410cde) (w 0x85c259871a842f 0x3f410bc3db0e26 0x120c4f981cb056a 0x3f615284990076)) (q (w 0x1f3c24080c10f91 0xaec1698521042e 0x2e9c15280fd039e 0x112c1b9857f0e2a) (w 0x45c2158b2f08ba 0x160401d84830a82 0x1264299805313e6 0x27cc584894f076a))))) (q (q (q (q (w 0x45e25283b481fb 0x45c18640fd81fa 0x17644ee81cf0576 0x72418282c0822f) (w 0x2774029845d022e 0x138208bc0fd0bb2 0x1c4c4798b190cfe 0x1d1416988a109a6)) (q (w 0x120c3a4861d129a 0x27cc40784f50b92 0x19c2fe421788d6 0xf3c05387750a9a) (w 0x1464450871309fa 0x23426c8b7a844b 0x10b4112424593e6 0x1daa112c4c10986))) (q (q (w 0x1e2c3ed822512de 0xc8c31c863d0c7e 0x13d42418569042e 0x134c38a8499101e) (w 0x228438989f305a6 0x1d0c0ca86be842f 0x5e44458bcf0dda 0x126452b8245042e)) (q (w 0x141415282df0076 0xc2c407837706de 0x73c18282310456 0x27742c081171152) (w 0x3f44f980530bb2 0xdcc400403b876a 0x14c01d8a1901fb 0x1cf201dcbbf13e6)))) (q (q (q (w 0x1a2a029c749079e 0x24d43944117872a 0x8963ff8414842f 0x84a118c251135d) (w 0x61c39942478b0a 0x19dc1ca8ab884cb 0x42a147cbe307d6 0x146a0d3c033034e)) (q (w 0x141c1224247848e 0x23455381cf1432 0x160401d87bb0466 0xc32122c9f3177e) (w 0x91415d87c913c6 0x1eec0468aa7039e 0xec4f98b690466 0x25fc37e4245977e))) (q (q (w 0x22c439f866b0d9a 0x27ec08a83db082e 0x2bbc23f847b17b2 0xc341698521076a) (w 0xb7c11982a50576 0x115421581cb16d2 0x22a4220871510f2 0x160448582450a7e)) (q (w 0xa465df803b13e6 0xd041ff847b0769 0x1abc2908a1906e6 0x115422088790522) (w 0x242c122853f1152 0x2efc01d89f30b02 0x103c07e80f48523 0x14e414881cf052e)))))))))) (q (q (q (q (w 0x8cc4858b69048a 0xee4f9803b177e 0x3d620a8b0b0e35 0xf3c3a88b1d0ea9) (w 0x1f1433d40fd8ab2 0xf345a64245963a 0x21ba148c4c1098a 0x156a15dc349180a)) (q (w 0xc1627b8b470caa 0x2cca185c7f11089 0x1c82196c4ab094e 0xbc561432f9612) (w 0x14bc04a873109ea 0xf4c41385ff0cb2 0xa64085402f84c2 0x160445440958222))) (q (q (w 0x14e449288808533 0x1b1c27b86c0879b 0x49e0938716881b 0x247a207c42b090d) (w 0x284c3f183c700a2 0x129e432801a885b 0x26b2259c007160d 0x9fc04644bd919e)) (q (w 0x1504113427f9022 0x137619f8868844f 0x2da4400829912cd 0x143626b8b4289c3) (w 0x144e1f184430849 0xd3c5978acb134d 0x1b0c521452f89ae 0x28342bf83408a7b)))) (q (q (q (w 0x15ee25488768a9b 0x21fa1f5c3eb0bed 0xe7c4f645d98e6e 0x8cc270439f8092) (w 0x14e44bb895e89c3 0x200443c8ba68bcb 0x14c22e6c5810b9a 0x1bc22f3c5290c8e)) (q (w 0x17de38886b50312 0x17f654f8b2f0681 0x180603e80e302ed 0x1a612b80690ed9) (w 0xc3a30cc58112d5 0x8441e430f9116 0x8dc1d881608c3b 0x964527406180c2))) (q (q (w 0x10cc3cd868c846f 0x198c20a42af855e 0x2fc05d864e8867 0xddc0ff85168c8b) (w 0xdde488887083ff 0x145e34687dd0f21 0x15de42987f90aed 0x2fc2323c7d71671)) (w 0x655933a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,299608693548106155414811566105),(6,15704932439),(7,9335174025712856965339),(8,794786824587141553511416922129),(9,123624987840968476690931730),(10,747746613439932897057971732522),(11,827042477460455760500823244872),(12,124836680667673518697349151),(13,1094496220117393614),(18,118761685377159),(23,8620558932401622970072219443666958),(29,2039994),(30,7637843854910693818512),(41,8855365002463449587776),(44,1581233),(48,507612242114560930430376452250),(49,111611974123661),(50,111611974221965),(52,15975173127648921772049),(63,113812943544455),(69,113810124980367),(70,1917106),(73,123709756276893),(74,7969808679346279465096),(77,65288783350142316842197135),(88,1139544311086096562),(90,18943588268311194510422012578471608343),(91,116560246309013),(102,1103480874954039442),(103,534854175943384603354314457224),(107,932353986195079307),(110,3172948079714691530758),(122,12618608887587232473170),(123,123709823721625),(126,911198830801286066893874798640),(131,1121523315909451977),(135,817074581993870206836018864138),(139,8966176086146227085451),(143,1842004685268148230),(145,1747432393037717551),(147,119859249930267),(148,14206428078128464511811598),(150,8117283551094550700171),(152,102814874558598),(154,9334903784441749110928),(155,1058473471284658290),(160,8966113035201688453262),(163,1288116356994252822),(165,1139543212647940268),(166,1288116356994220046),(169,616567590146571189319584022696),(172,121508719665298),(181,75264598474125007253766312),(185,9335174031211086225629),(191,19647221500728248306376718),(198,34155733486838174628306975),(201,136905372827817),(203,1139543212648267948),(206,16913350842),(209,8301958157414907936913),(211,65287861012938631364616327),(213,132506923385005),(217,7121285486749087408273),(220,7121235930108675588232),(221,123709554892945),(223,123709555220625),(227,222104838832168),(237,1040455773166362759),(242,1139544312226996437),(243,435608955238943130092068502454892681674762),(244,1531934),(251,74962256311735308865028210),(253,9335174030109896728768),(255,136355549880457),(259,15100780697),(262,1085496717980590253),(263,1531968),(265,1121530463943221474),(267,138552291049550),(271,41210408780404306781052505768040062990),(272,61147003124512628533347499552801423432),(274,1589819052812550214),(275,1139539913509404845),(278,123709488201888),(279,136905372786861),(280,53498546600677189226029085),(281,1139547611231649965),(282,10551893412126692392977),(283,279805884528870633537433624608),(290,36574175493948582075613232),(291,9187573052624592257192),(292,1085494518286459078),(302,76473450479738995181469876),(303,121510599188622),(305,9335137998015013953709),(306,255044967790932804961032200217),(309,1013431426891849943),(312,113260301246479),(314,1040455773166624942),(317,12359674331350228451345),(318,1008925627905581208),(319,15705006261),(320,1094498968694907027),(324,7626493056676983223126425174900808),(325,9335110970919221928151),(326,2454453846526542553223684694417430),(327,8966176086696251818199),(328,123323420671523352985853984),(329,927828394320977935),(332,1139547611231617193),(333,1103501218603802792),(334,9335174031209676570792),(343,299615645498780756036223762457),(344,37783359374302366711218200),(346,1121529913448865973),(349,118211393167499),(356,41210936217157393979016444960349552672),(357,23878683279857277890461727),(360,39881383643377746458808254021031510048),(361,1139547611231772898),(369,11806479192865622130720),(373,1090001416650145997),(375,37478951172067865624117276),(376,100953275899579284265820174),(377,1139544861982597307),(378,103916399558813),(381,1139547609620979900),(384,139101174472872),(385,106115557032093),(386,299615645461887276137289482254),(389,113648177664781274600841272),(391,623979815212880189109231034504),(404,9335169527061300076717),(406,9335174025712856998109),(407,1139547610761625714),(409,1837521980254421017),(412,222656742391880),(430,65894353330339971014918343),(431,8486470663288824971398),(432,1035947225669755014),(434,9335142501614574313625),(435,36271648864106050285371436),(437,4612122915974116933661),(442,66800678634040638034854036),(443,8670983144970735247570),(444,9187523502581048737944),(451,954876934080757899),(453,11806997106822568337440),(454,12322934001327489499150),(460,8265069173412978876431),(461,12987052816778924843040),(463,32039854998553744164143110),(467,36271648864101102483046444),(468,1035948325181448397),(474,1786042),(485,41210936217151951820151936521968410656),(486,76473524293741836055969961),(494,66499000698567076326113426),(498,118211795427475),(501,1094495120403849351),(507,8929206035155875692742),(509,1581147),(510,34155733468823776454246414),(513,1139531116543705242),(516,9335147000265996673211),(518,9150620967646654177296),(519,12987485177736650776608),(534,1040450275608486086),(537,1860035030454779974),(539,19647258389713345988214801),(540,12987052816778052313120),(541,9335174030111171772494),(544,136903762043084),(546,8966131050149953347719),(553,2398328957002448101393),(554,136903761952921),(559,1589876225336541216),(561,1117015867454570648),(563,123705595469969),(566,436899197472727065),(579,12987070831177367224352),(591,121510733349021),(595,8966113033551817031834),(596,123709890822301),(600,138553499271264),(601,8966153565948462940307),(603,1013430323420274833),(606,9335065931623406231705),(607,1062978720179241074),(622,9187564045424532250829),(624,1139547611231650008),(626,36573843430029008950460454),(629,9335169526511544615112),(633,1585388571379499040),(637,8265136759850902552728),(638,1080987069696835665),(644,8929210537655118545042),(646,1094503917570711699),(649,1094492921246458006),(650,1117025214578606280),(651,279803768576604373966018437152),(653,1058470170803470504),(655,106691651544554202632413198),(663,8966176092743297212554),(667,36574286156395326617550880),(670,76473708765689471984951513),(673,1058458625931436205),(676,1121528812594897041),(677,1139534414541709485),(678,1058466323519627468),(679,1135039612953886924),(680,9298240006267967209642),(682,12322785372643577421855),(686,34155991687204313848209440),(688,71335294236808805858263178),(691,8855486620552029077654),(697,1139547611231699154),(699,74962366929137810728763538),(700,1139539913039519931),(701,123708481200285),(703,1058466323519627465),(712,9335169527061367193780),(716,1020099166546597742856454406176),(718,13872496542763753201720),(722,10551929459065653248025),(723,75264598230903135491145862),(725,279798327561762288056119066655),(736,9187573043827760636039),(739,14757953768000712294458),(741,309521583996816496009782427728),(742,76473745663670222505738424),(746,139104932995265),(747,1085495068377948360),(748,1013431426891325585),(754,76473450479738995382894798),(755,581900130225930512271197724686),(756,1000352270272777440785355505693),(757,213308745809960),(758,220455571390504),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,279807093454649707523289243680),(763,105563720646689),(764,3547439),(765,3318025),(766,1094503917571219660),(767,3481873),(768,5903674260600472608903),(769,73450914556265487358607560),(770,1085496717980688557),(771,8634062628076712550547),(772,3547417),(773,19646963250823611354791942),(774,3383583),(777,98416693690502),(778,3547423),(779,3187015),(780,1139547611231527100),(781,37480722275684918531293224),(782,13892771975),(783,3186983),(784,990912328437547147),(785,3186987),(786,3350823),(787,3318087),(788,1445681871819456526),(790,3481903),(792,34155991687194967395319822),(793,213310893555784),(794,2398346971400487747601),(795,14508844018487257410486286),(800,3547457),(801,34156139369260888915304480),(802,1058466322848080019),(803,123709756276889),(804,9298276039463033012434),(805,224306009833544),(806,7627097208897392872371151748735037),(807,1058466323049865370),(808,3187019),(810,8670987648569691291822),(812,3481935),(813,3514703),(815,3187027),(817,3383639),(818,3449175),(819,9335147007963584798933),(829,13208413754460270772294),(830,195164521971718),(832,3449191),(836,9335174031209609765079),(838,11806425149669892284448),(840,710654055225011278907630157849),(844,299615645461891771489036132384),(845,9150666051479267508390),(847,36574286124867380446691360),(848,9335169526511208865992),(850,133605831188693),(851,133605831123122),(852,1139543212782157992),(853,3383631),(855,5132066197314019215469570044534936),(857,1080969473349263407),(861,138553901662310),(862,138553096011792),(865,9335169527061702992077),(866,1135040162105573581),(868,123155906043937),(869,2064618),(875,1117015867252736089),(877,9150621011629736509529),(880,1117015863091470423),(883,19646778751849431402987537),(884,279803768576604364068803043350),(885,11142342363015744405542),(889,123152886276175),(892,76473450479738993235148974),(893,105563720744993),(896,118210990121095),(901,12322934001327489499206),(902,1080959577744744497),(918,16913219770),(922,34155733468823776722681870),(925,9150593986187239162008),(931,1121524965713928361),(934,42041297796418856933272514776873041942),(940,8597218685024632193230),(941,74961665925842512922214550),(942,23879015370789649801011222),(943,123708749643929),(945,10551749296938616569873),(946,76472675437228434505547921),(950,130868618266211813188427790),(955,1292568830941724704),(956,1139543211977072800),(957,710654055225011279457386168352),(958,1917146),(959,34155991763778151293124625),(961,7121289985950399856793),(962,14508844018487257410519054),(964,34156139261164601313984526),(965,3383655),(966,2941249),(967,139103321661585),(968,12987016787981637378080),(969,9150621011627119288416),(970,69518842983037269615321177),(971,1058466873409683663),(972,3449209),(974,299616552525263421529146122272),(975,1139543211641364653),(976,119311441690777),(977,3383599),(978,8892344074404670046384),(980,13872496542763753201752),(981,2892063),(982,132503232192657),(984,1139540463198101692),(985,113812742267015),(986,1139544862318485724),(988,968386083359498375),(989,15705260218),(990,2064443),(991,9298276039463032791218),(992,1094477525801844870),(993,1116998273120764071),(995,8892389092256384262289),(997,12987588745134313431072),(998,139104396075240),(999,1139547611231568050),(1000,1139543212648317130),(1001,19647258394216945615552526),(1002,106115288629401),(1004,1121530463808848073),(1005,3514721),(1007,3579078221848289452046),(1008,87421711769734),(1009,127008023109834),(1010,139103322218696),(1011,1139531116141191322),(1012,1094495120471548102),(1013,130869134851607621483626527),(1015,1445722008624758840),(1016,136353804386393),(1017,139103322202272),(1018,2810143),(1019,26599578080260235488083990),(1020,136355885326525),(1021,139103053766856),(1022,136354475982937),(1023,2892119),(1024,1139547611231617208),(1025,3579082724901046706193),(1026,1139547611231699122),(1027,1099011914909573335),(1028,19647258394225192422604814),(1029,9335169526511544410281),(1030,118211393167502),(1031,1139547611231748312),(1032,1982698),(1033,34155069304946488477171729),(1035,24181431311140196295327758),(1036,26599578080260235488075790),(1037,36574286124867380379582496),(1038,19647110820264355939139598),(1039,23879015370781403396653070),(1040,14508844000472858901004302),(1042,132505715417264),(1043,3481969),(1044,127007485706375),(1045,11806208971939372072977),(1046,136352328261805),(1047,8634062630277010899082),(1048,7084382987553988771984),(1049,126456253759655),(1051,32340684347767820887670790),(1052,16175169585),(1053,19647258394225192691040270),(1055,76473745654659724246352064),(1056,990912328639144095),(1058,13873068562588591915064),(1059,1139543212648317098),(1060,1139531116342493384),(1061,986406529451647123),(1062,990912328974688403),(1063,139104060407989),(1064,9335169527061703000269),(1065,103916332540050),(1066,87421443301514),(1067,139102985756733),(1069,102816485367922),(1070,1094495120471548039),(1072,9335174029561348718773),(1073,1013428127551529110),(1074,1094495120404332698),(1075,7969961830324536705174),(1077,118211594215559),(1079,118211393175753),(1080,123709622509772),(1082,968389382498336903),(1084,136904298930380),(1085,15089576277628300705802),(1087,123709890977992),(1089,139103321718941),(1090,1094503917571063974),(1092,9335151511563212128460),(1094,139104060383445),(1095,977398780709625990),(1096,29319845722916825407553568),(1097,12987016787981636993041),(1098,1040455772025503878),(1099,1094495120471548054),(1100,1139539913039519898),(1101,1053962173465329862),(1102,1094498968963555482),(1103,91819019985034),(1104,129207314800838),(1106,1139544861244612796),(1108,136905573990569),(1109,118211594494102),(1110,79167991570447),(1111,990912328102273181),(1112,26599578134303431016529942),(1113,1058466323049701515),(1114,120410617782426),(1115,6973675491067398676618),(1116,9039999091788108751027),(1117,123709823656081),(1118,1099011915513651410),(1119,8634067138824709456076),(1121,11806479192865420607517),(1124,136905372786864),(1125,29319698144468883111936022),(1126,995413729243398294),(1127,123709622419609),(1128,124528251295934270784405529),(1129,1292586425275514912),(1130,29319698112917294823981070),(1131,10551803340134145040406),(1132,13892804747),(1133,123158188507169),(1134,1139539913509396685),(1135,1139539913509298381),(1136,1589814654229102662),(1137,29319698112943136233275424),(1138,26599578134303431016497166),(1139,29319698112917294823981078),(1140,626468390562259068386314674380),(1141,1824026575072108616),(1142,8670879544034477555811),(1144,76171292834334579537576138),(1146,9335137998014611030184),(1147,1035947225669820618),(1148,111225344855148633803726895),(1149,136904298954967),(1150,542278793642921171429886263318),(1151,1121523315976634537),(1153,8634121186418619629703),(1154,8560329705974532849870),(1155,1040455772629491847),(1156,1121530463808970968),(1157,1139547611231781084),(1158,136905372410025),(1159,1058472370632253645),(1160,1058469622188753101),(1161,121510397894811),(1162,29319845686895725909377038),(1164,1121530461929537689),(1165,1094495120404078731),(1166,108208048433055081740124230),(1168,8707921672962785788108),(1170,1139544312227045589),(1171,1139544861982859464),(1173,98416425255046),(1174,1040450275608510671),(1175,136905372827879),(1177,1842040971433844776),(1179,9003105606939157643476),(1180,123709823361169),(1181,129207784546474),(1182,73450914551754191149842636),(1183,72846488039968136470396960),(1184,136905372663977),(1185,1139540462862344379),(1188,2064475),(1189,132506721984673),(1191,1917114),(1192,1139544860908806301),(1193,9298240006267967611082),(1194,8966135553747701547142),(1195,1094503917638443174),(1197,87420973490319),(1198,36573216146123571549315086),(1200,1139531664487506066),(1201,849303339624973870246088081440),(1202,869298643810885777),(1203,103916265373864),(1204,76473745650166570851860680),(1206,13577884615423382650984),(1208,711653963477475462),(1209,1139543212648267957),(1212,29319845722916825407553565),(1213,139103053611165),(1214,9335169527061367455961),(1216,1085494518957547718),(1217,8966203116541158547657),(1218,1121523315305160857),(1219,132506990485703),(1220,132506721984657),(1221,76171477315286115515269330),(1222,1094504467595583690),(1223,1139544311555875029),(1224,1139544311555596466),(1225,846853145309220565352855535686),(1226,130305953980587),(1227,116009685147786),(1228,1085496717980950733),(1230,1058470171944542347),(1231,1058466873409265803),(1232,1058466873409495179),(1233,134702188298408),(1234,1094498968359354514),(1235,127008761258150),(1236,1139540462862295195),(1240,8892393606853006991505),(1241,1040450275608019079),(1242,9335137998014275797193),(1243,29319845686869884500394006),(1244,1139543212648243401),(1245,101716906573991),(1246,136352327991353),(1247,118207768879242),(1248,8929215044004330766538),(1249,75264635318065312367788238),(1250,1044962122310992040),(1251,8929264583050610270409),(1253,1139543212648358089),(1254,1139543211641249949),(1255,139100906021032),(1256,6774587278111916776881606179225670),(1257,1139544862318362829),(1258,75264598474127207284015278),(1259,1058466323184050376),(1260,1917043),(1261,1085496717980852429),(1263,65289410679054060817121415),(1264,7969961829223145652376),(1265,1094495670428213395),(1266,1139540462862344349),(1267,1139539913106481325),(1268,1139547609687875765),(1269,117657944973335),(1271,139104396075177),(1272,1523827),(1274,7084346957107501006992),(1275,1121529913046163637),(1276,9335174031210750632136),(1277,117658348617751),(1278,130306826453197),(1279,106690101873919229694304270),(1280,118211594469399),(1281,1121529911972421813),(1282,1094495120403939478),(1283,76473745663681218024734920),(1284,76473745663681217957617864),(1285,1085497818096500936),(1287,8929215044004330725581),(1288,1058462474557808840),(1289,118761685901447),(1290,626472924366146531820909822121),(1291,113809252556943),(1292,1139547611231748280),(1293,986399382491603098),(1297,129207784562827),(1298,76473708761182573084483798),(1299,127007486197961),(1301,1008927827197239452),(1302,1785971),(1303,9187564034979037544632),(1304,121510599155912),(1305,1058459721684623494),(1306,1121529913046376658),(1307,995415378779332754),(1308,1094495119531794579),(1309,129206509478030),(1310,129206509478086),(1311,12987642788329841491997),(1313,1139543212648243404),(1315,1117015867454570701),(1318,9335174016365196017848),(1319,34155991763778153507848224),(1320,131945757810735),(1321,13892698183),(1322,1121528813870399662),(1323,1094502817254269129),(1325,279803768724178326555694850080),(1326,2398328957001978265617),(1327,113812943519879),(1328,986402131471908998),(1329,1139539913509134509),(1330,972895731106570441),(1331,8966104026902922125513),(1332,9335137988668561154249),(1333,1139547609419415733),(1334,106114953126033),(1336,1139544312226742453),(1339,1094502817254269082),(1340,139103322202328),(1341,9335174030110165246157),(1342,113809856585862),(1343,120410416439402),(1344,13893197949),(1345,134155586912370),(1346,120410953375858),(1347,134154512908402),(1348,12322780866295170981919),(1349,136349642924089),(1350,1094503917571096746),(1351,100949106358957323512569887),(1352,14942272553111431372815),(1353,123709555277981),(1354,1819489987075645487),(1355,10403111055),(1356,1139539913106628796),(1357,1433630),(1358,1302574),(1360,37222278560231238344995998789048336520),(1361,981904030141407378),(1362,124259378307186),(1363,139102986346675),(1364,524318),(1365,6509830161),(1366,12654903332112488210463),(1367,79172421034033),(1368,76171182131347190535807123),(1369,1139544311152943261),(1370,1581086),(1371,1085466478122492076),(1376,76473081472792229632860314),(1378,131955220553809),(1379,118211392708743),(1380,1139531116342476954),(1382,1139544311555645621),(1383,1094498968963571890),(1384,1094498968963571893),(1386,8966135553749580988562),(1388,69823804979456633365446790),(1389,1040450824827379878),(1390,1040449725651321031),(1392,1058470171944542378),(1393,31131758528153741401669642),(1394,76473561110659443088392348),(1395,127008023109774),(1396,128107534688406),(1397,127008760782983),(1398,1040450275608436886),(1399,1139531115805270173),(1401,9335146996416699236506),(1402,1121528813870399654),(1404,11806425149670160719904),(1406,1049465171377447046),(1415,124258908258418),(1417,102816350888050),(1418,1433658),(1420,12987016787981905813536),(1421,133605831221461),(1422,13577348635934797389872),(1423,111225640025577860217970735),(1424,1085494518957547689),(1427,1139547610761617589),(1428,1139544862318485692),(1429,990912328639144093),(1430,9187460452737296728210),(1432,1139547611231772903),(1433,1121524415823773900),(1434,129207314800782),(1435,136349643120727),(1437,2064602),(1438,23878056036510077672480790),(1439,1013429223908679833),(1440,71335294367430789385797746),(1441,133605830647955),(1442,9150688561780017922200),(1443,12322888959833724805134),(1444,123708548309145),(1445,56825306493165181198278795),(1447,1094495670428459155),(1448,127007485730951),(1449,129207314800775),(1450,120410415939723),(1452,1121530463808970936),(1453,1139539912234213546),(1454,1085496716705767594),(1455,1062978719374221482),(1456,1085496717511073962),(1459,5132046387855317505098096957554844),(1460,1139547611231649980),(1462,132505983983792),(1463,136904298463389),(1465,1823983689688825871),(1466,139104396075184),(1467,123709823377553),(1468,15101296729),(1476,123709823328401),(1477,66497856833787026402869393),(1478,1121530463137374361),(1479,138553096405056),(1481,9298276025712023183453),(1482,91282459710525253729247246),(1483,132506654736553),(1484,842271545871089778),(1485,1785981),(1486,7416383835288028430476),(1487,10551947454772330766350),(1488,1121529913650340019),(1490,136904834941030),(1491,75264635291046463315312792),(1492,136905372278929),(1493,10551893420373096783894),(1494,86441406191725022686732313),(1496,9335174031209408135340),(1497,76472675473257231524511897),(1498,9335110971468507898056),(1499,139104395591853),(1500,279807093454708262015361998880),(1503,2064570),(1504,1121528813870317752),(1506,37783396393906147640672288),(1507,132506654679185),(1508,132504641413265),(1509,123709488177312),(1510,12987588745134581866528),(1512,1121529912375025817),(1514,1916987),(1516,1008911880251703329),(1517,1058466873409659027),(1520,601709891971112877298493800648),(1521,1094495670428688586),(1522,279798327746243231345021263889),(1524,100949475365906288218857486),(1525,299615645461891771488432029721),(1527,55616380669045303061651592),(1529,1139544310817661106),(1530,56825306493165181198278796),(1531,1139531116342124698),(1532,9335169526511208923336),(1533,1139543211708489904),(1534,7416487435122425118868),(1535,123709823656093),(1536,123709756547229),(1537,1139544861915750605),(1543,34154552733070276633559054),(1544,8302021240799134081227),(1545,8966171583096624423118),(1546,73450766923757856256327884),(1548,1067482319538479302),(1550,75264524642109967430238414),(1551,76473745663669672883789976),(1552,1058448728246075526),(1553,113259361591311),(1557,123709554942109),(1558,9187573055923462799541),(1564,1139534415615697111),(1566,11807033183448947097632),(1567,1531950),(1568,1040450275608043655),(1569,1786015),(1571,102811921031217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b12334c4a5115d 0x2044467844906ca 0xc6018809086cb 0x1062048c1570225) (w 0x24520abc345085e 0x120423e837b0906 0x19bc279847a8cdb 0x5bc40b860d06f6)) (q (w 0x186a23dc66d022a 0x26542f043a5874a 0xa8e15b82a289e7 0xd1c00b80010701) (w 0x18cc4e886170ca2 0x10e421a84910442 0x209c3ed84c50986 0x18e431e863f0d56))) (q (q (w 0x294c20c4221879e 0x13c215bc60f0cca 0x1d7a0fcc1f903da 0xcec3504347837a) (w 0x185e16a85e0886b 0x10b230dc9bd1185 0xbf42f0442d86aa 0x1384196880e8ca3)) (q (w 0x1ac1788234865b 0x26e4446846485e3 0x266449e466d8a72 0x2214390467589ae) (w 0x186630c87208cef 0x1c82169c2d30e41 0x17f4147467f959e 0x1a1624c88e88d07)))) (q (q (q (w 0xa0c06080c508f9 0x1eec0468499154e 0x6c52b887e8d17 0x1a563e787208d27) (w 0x2852350c01b1215 0x1f0440846b78882 0x1afe0048007011a 0x1a12259c4b30e41)) (q (w 0x8bc0b544ab8956 0x1a16215841682d7 0x61635881850d59 0x6140cd81890d99) (w 0x262c2c588bc830b 0x66e2c287208313 0x1c822c2c5890e41 0x135c39045758aea))) (q (q (w 0x16262b4859289af 0x1c822b6c56d0e41 0x15ac39045718ae2 0x16062c087208ad7) (w 0x1c822c3c5870e41 0xf9c39043e387c6 0xfa61f4872087cf 0x1c821fac56907e9)) (q (w 0xfbc39043f187e2 0x15be2b7872087df 0x1c822c1c5830e41 0x15a426d458b90ca) (w 0x164e44e872089b7 0x1c82324c6490e41 0x249439046ad9216 0x199e33387208d63))))) (q (q (q (q (w 0xfda360c98b0e41 0x263c39043f78ad2 0x1b1e4c187208d8b 0x1c82352c6a50e41) (w 0x79439046a78d4e 0x1b364ea872083cb 0x271a368c98d0e41 0x1fa439046d98ad2)) (q (w 0x1a2634487208dbb 0x1c82371c5691381 0x24dc39046ed9412 0x1c1e51c87208ddf) (w 0x2142393c56912f9 0x299c39047298ad2 0x102620487208e57 0x1c82397c9e30e41))) (q (q (w 0x2b44390473195aa 0x84e10987208e67 0x1c8239bc8f10e41 0x2bcc390473f93ee) (w 0x1d264aa87208e8b 0x1c82194c5690651 0x1efc390474b9636 0x1d4640287208e9f)) (q (w 0x1c82301c6030e41 0x201c390475390ba 0x1d7e4c887208eaf 0x1c822c8c5690b21) (w 0x280c39047619432 0x1da64d287208ecf 0x1c823b5c91b0e41 0x29dc390476f93f2)))) (q (q (q (w 0x1e6e50287208ee7 0x1c823d3cacd0e41 0x2da439047af94ae 0x1efe40087208f6f) (w 0x1c823e0cb310e41 0x2d3c39047c5951a 0x1f3e45e87208f93 0x1c823ebcbe10e41)) (q (w 0x2fcc39046af8d5e 0xbae2b482ea8fbb 0x1c82361c5690d85 0x6c39047e99686) (w 0x1fb660987208037 0x1c82400cbe30e41 0x30543904805985a 0x204660f8720900f))) (q (q (w 0x1c8240acba10e41 0x15cc390415382a6 0x203e40787208ae7 0x1c820b9c1730e41) (w 0x169c3904817940e 0x208e4ab87208b4f 0x1c8215ac2b50e41 0x15a450748359172)) (q (w 0x17062e08720907b 0x1c82058c0b10e41 0x28d439041418282 0x14262b485089087) (w 0x1c82119c2330e41 0xa3c39048519762 0xf361e68720851f 0x1c82253c4a70e41)))))) (q (q (q (q (q (w 0xa7439048599566 0xa6614c8720853b 0x1c8208bc1170e41 0x91c39042818502) (w 0x14be2978720848f 0x1c822e6c5cd0e41 0x17f4390450d8a1a 0x15de2bb87208bfb)) (q (w 0xd92222c4450e41 0x138439043658ad2 0x217644b872089c3 0x14f2289c5130e41) (w 0xfac390453d8ad2 0xcb6196872087d7 0x1c822b4c6750e41 0x29c439046758d06))) (q (q (w 0x1a4e34987208d07 0x1c82350c6a10e41 0x2f44390416b82d6 0x6260c4872090bf) (w 0x25b22ecc5d91711 0x1c8615285af09ea 0x155a432ca85105d 0x1f521b3c55906ce)) (q (w 0x2aa2434c3071716 0x1c92436c1810332 0x128451648738b66 0x30fa43bc44110e6) (w 0xc4438889bd14b6 0x11342bf871f0e26 0x27643fd84a11486 0x30e438c8483145a)))) (q (q (q (w 0x7a60c081e890fb 0x21cc61c871910fa 0x276243bc6e510ee 0x110443eca2d0af2) (w 0x221602c87109103 0x2d7a440c88110e5 0x1e8410088878a7e 0xb941748c3d002a)) (q (w 0x1c4457c82590d1a 0x1c9429e83110e3e 0x16cc4ec86410bf2 0x10ac2608679145a) (w 0x220418b87090dca 0xf5c527401589be 0x228438944f989f2 0x13e419c85e90442))) (q (q (w 0x1c7c388835b04b2 0x268429e83110016 0x104421589d90b76 0x1c5c42687250e46) (w 0x124c2448491091a 0x1c2443b86e5002a 0x1b940f48881062e 0x1ad445d8710802b)) (q (w 0x1c920c7c18f0322 0x1c6443885b310fa 0x10d43924015802a 0x10ac5f585b30e3e) (w 0x220439183170e12 0x1b3c0c780150e36 0x1b9443b88710892 0x290c4ec418f841e))))) (q (q (q (q (w 0x1e843678beb0e3e 0x7a638887230856 0xf3c3898bb513b1 0x1c7c12c84f7149e) (w 0x7a419d833f0e52 0x1c440cc85b30e4a 0x136c0c787190622 0x220439180150e36)) (q (w 0x10ac43b83170e12 0xcec39d40158dca 0x7a60c08ab4831f 0x27c200ac01513e1) (w 0x28944ec42218622 0x276219cc4bb002a 0x290a246c83d0a9a 0x1c7c19c89d914f6))) (q (q (w 0x123438943398906 0x5421583390f22 0x1b9424487170906 0xc9442b85588673) (w 0x1532246c3cf188e 0xe243714491907a 0x123438f8a43067e 0xc4438884910e26)) (q (w 0x16fc413870f13b2 0xce433c86730c82 0x122438b8483002a 0xce6372886d0dca) (w 0xcfc1c484a10dc5 0x124612c87ea891b 0xc5c18c87090de2 0x290c2a6871f0e26)))) (q (q (q (w 0x544f889d9091a 0x1c440cc84c10cf2 0xce421586e50442 0x1e3c35a4221945a) (w 0xd9418c89fa8673 0x54110871913e2 0x210408a814686cb 0x1a443a683db08fa)) (q (w 0xc4438889bd0322 0x1c8c24c871513e2 0x1c9c17588cf0d9e 0x28b424c86e50856) (w 0xd9400a82210e32 0x21e424689d8828f 0x88438c8a2d028e 0x6a44de4015802a))) (q (q (w 0x544394147835a 0x6a602c8334802b 0x27c451682eb0ca1 0x54257844710f2) (w 0xb720d6c5b30e4a 0x149420183f5018a 0x4e4457828b1656 0x28b44ec872705fa)) (q (w 0x1c940d684af13e2 0x15ea062c0150b66 0x69404941ad88b2 0x61c3d086ce8443) (w 0x2e41bd873507ea 0x57c45780770e3e 0x290c38986f107fe 0x2fdc17e84a50e12))))))) (q (q (q (q (q (q (w 0xc5c44c854d0632 0x16cc4ec81390e4a 0x5421589f1145a 0x6e20afc0c50e32) (w 0xc0c01b845500be 0x6e2175c2bd066a 0xdc175811302aa 0x1bc40c086e50606)) (q (w 0x5e415e8335062a 0x2eb421888d2857b 0x61c0cf8aa885d7 0x6440bd8aa886cb) (w 0x1c64257848d8dca 0x1c6227cc6cf06ca 0x6640ca83398672 0x6040be83388af7))) (q (q (w 0x6062bd8711156a 0x2aac38c433989f2 0x15ee19c86e5095e 0x2152328c7010015) (w 0x1b8e0bb80a500b6 0x6e2380c4a51885 0x1f5453681b980ba 0x1c4418381a90566)) (q (w 0x1ad401c87010d92 0x1b944bd84af0af6 0xce60bc84f90672 0x1f5453681030371) (w 0xc1c0d482b310d2 0xce40bc86c90e22 0x7d414d41b98f1e 0x21540d381090bbe)))) (q (q (q (w 0x16c3f0814f02a2 0xc5405580a50dc6 0xf3c12c830482a3 0x1c54278871f0e36) (w 0x1e8444785650e46 0xafc0f781fd00be 0x73c0ae810b03ea 0x1d945d980c717de)) (q (w 0x1c4c42a87e10016 0x20c03c807d0e12 0x1c640a880670102 0x1f618a87110f1e) (w 0x1f843b28bb3039d 0x6e403e8033006e 0x1b9203ec33902f2 0x1b3a03ec07d0302))) (q (q (w 0x1c62040c07d091a 0xc54388819f16ee 0x54603e86cf0672 0x1bc40c388830e31) (w 0x1f4367808102a2 0x2cfc265407d82f2 0x60c0c586cf0e32 0x1ad419c81790de2)) (q (w 0x1c62040c31500fa 0x1c440d08151899a 0xce40bc80810303 0x2aa2040c07d0d6a) (w 0x204372817d032a 0x1c6203ec07d0d6a 0x2cea040c6e503d2 0x1b3c0be86b5096e))))) (q (q (q (q (w 0x1b9418a86f102f6 0x2060bc807d0102 0x64436785d91675 0x1c640ca86b500fa) (w 0x1b9404087110332 0x233c04884d08103 0x215436488848123 0x236a0bdc1790212)) (q (w 0x3240a78a6d0dc6 0x17c02d809102f6 0x2040bc80a50156 0x1c4430086c882f7) (w 0x53c06383350016 0x20402d817902aa 0x5f60d188ce82ab 0x5e4056896517e9))) (q (q (w 0x6cc5df41918102 0x1b2438881910132 0x215400580bb02fa 0x84089808100fa) (w 0x2660bd81790212 0x3c40ae815f094d 0x16c03d8051009a 0x8404c800900f2)) (q (w 0x2040bc81130212 0x119c364409982f6 0x20453687110227 0x17c048815482bf) (w 0x2640408179015a 0x204064815e8123 0x264063895b0122 0x2b2048c08102f6)))) (q (q (q (w 0x5e4159809994da 0x2fd414b830e82ab 0x4ae08283190256 0x20403e81790226) (w 0x259a0afc7110122 0x2b40b2817b83ea 0x5e45b784ad105a 0x256c052417d8102)) (q (w 0x57c0be86c90323 0x1c44048810502f2 0x1b240958190820b 0x1f40bc8105119e) (w 0x41638880910102 0x233c3648319177d 0x1f4388810500be 0x1740aa41058102))) (q (q (w 0x24404081050faa 0x53c300800a820b 0x5e442a810b018e 0x44c040805b020a) (w 0x20402e87d50e22 0x2a5c0ad41138122 0xae453683030146 0x3ec04081790566)) (q (w 0x20b40bd80ac8147 0x1b2405d8b6f17ea 0x2040bc88550016 0x44c051871101f6) (w 0x16cc25340a38122 0x14402680f102ba 0x28c004807900f6 0x1f439281790042)))))) (q (q (q (q (q (w 0x24408980fb0102 0x860898179014a 0x1e60bc81130149 0x2dbc16181f50159) (w 0xc7c03c895b0d92 0x31c04a81130122 0x4140bc80210216 0x26438840798102)) (q (w 0x44c010809500f2 0x572010c179020a 0x256c3cd80c70036 0x16cc38886c901ca) (w 0x1f439281790606 0x13c03040798102 0x32c06383410016 0x186040817902b6))) (q (q (w 0x1e61ba8079148d 0x31c041810d02ba 0xb0c364895b01be 0x73403083030e22) (w 0x432030c08102f2 0x256c04180df00f2 0xa5c17f87110d92 0x73c0648bf502ba)) (q (w 0x186040817900c2 0x16f4543840b0b29 0xcd40b287170566 0x30c09980c10606) (w 0x1b240058711018e 0x5e403087e1009a 0xcc01c808100fa 0x8404b809d006e)))) (q (q (q (w 0x57424f8b9a80c3 0x1b244ad87e1018e 0x1c6403082bd0e22 0x20403e872502f2) (w 0x25c04e80330072 0x18604084670042 0x2a203cc4670101 0x2a1c14f81cf0456)) (q (w 0x127c51b85b310a6 0x215406f812d00b6 0x1f840bb80f901ca 0xc0c17a87110d92) (w 0x20403e872502f2 0x8401b80330072 0x215201bc07900c2 0x1f840bb80f91696))) (q (q (w 0x84019808102f2 0x6a201cc03700c2 0xe4364871101fe 0x8401b817900f2) (w 0x18402c80a880b7 0xe4364871102f2 0x1f541ba405980f2 0x5e402c805f00ba)) (q (w 0xe436487110102 0xcd202cc05b00f2 0x5e4064810314da 0x2843c1405b8102) (w 0x16c02c816500ba 0xdc01c86c90e22 0x2040bc802100f2 0x1bc40c581508043))))) (q (q (q (q (w 0x8435a8179062a 0x8435a81790302 0x14d41be8788806f 0x1c645a484a88073) (w 0x20438885f70342 0x16601b80210d6a 0x16e38c818b1569 0x16402d84ad068d)) (q (w 0x8435a8081006e 0x841b286ce8043 0x5e404080930e32 0x8603e87251736) (w 0xde38889bd03cd 0x166257849b1675 0x1760da805b899a 0x1dec2d284730e99))) (q (q (w 0x12bc1888711137a 0x171438785b70e4a 0x1c8c01086f113f6 0x17e3f887150d9e) (w 0x8438889bd05c5 0x11ac621805e80c3 0xf6c00186f080bf 0x1a2c1c7879715de)) (q (w 0x1c8c5ff8711137a 0x1c5c24d87150d9e 0x1b2a001cbbf00be 0x24c0d289fb0e9a) (w 0xf6c1c78711137a 0xc59588af1802 0x1fc402f87170936 0xe39180210e2a)))) (q (q (q (w 0x126c4578c110991 0x1a2c145828e80bf 0x126c02f8bbf13e2 0x12b4116405f8006) (w 0x2a6203cc1b717fe 0x1df42db8725026a 0x132438b8871099a 0x20425789488103)) (q (w 0xc02f8717076a 0x297461f400380ba 0xb7c191405f93f6 0x2c52040c711137a) (w 0x206437840838b8a 0x1c22048c7150042 0x1ae036806b1536 0x12bc4a8857d0b3d))) (q (q (w 0xed431d87250f32 0x26f4384882b0b6e 0x1c5c1fd80830e22 0x1ad421587230042) (w 0x24442fe406d80ba 0x25741a283db0e36 0x31421587150122 0xe2440040838de2)) (q (w 0x20e062808310e2 0x126c5428b2b129d 0xf6c45f4091818a 0x1c54232895d0676) (w 0x1b3c04187ed0122 0x31424d87130e46 0x1ad403682210de2 0x1ad4035800300ba)))))))) (q (q (q (q (q (q (q (w 0x1ae001871300ba 0x6945b78c2b035a 0x21cc25784c880db 0x1aac1784083818a) (w 0xa9440e40918c1a 0xad44fd8b590e22 0x5ac0e7845b0336 0x13c42b2825103da)) (q (w 0xd1438d8ba5045e 0x154c37880210686 0x126c00d40938e2a 0x26622384c9012f) (w 0x2a4c4a0850b06f1 0x81c001409d840e 0x2862dc870e8007 0x28e05088830e49))) (q (q (w 0x28c0d8806b0991 0xec0508725095e 0x2a618b89c48147 0x28c041809700bd) (w 0x6dc4de87110d6a 0x174001805b0362 0x18e202fc06d0de2 0x17c26440978122)) (q (w 0x17e02d81b100d6 0x11c438b849b115d 0x28c1df841b06f6 0x183c30886650cb2) (w 0x24c38a89fb046a 0x843898c230132 0x17435a806d0de2 0x20c02f805b0362)))) (q (q (q (w 0x205c26e86ca8127 0x111c43c8451098e 0x17c049809d08ae 0x17e02d81b70106) (w 0x16dc54088af0e2d 0xaac153821d05de 0x27ec52e86e70c6a 0xc5c384805911f6)) (q (w 0x1bc40a480210006 0x1ad405182c500da 0x1b3c0db871100ba 0x9ea001c05b0362) (w 0xdec54283bb13f6 0x87a02cc8af1656 0x16040358c3d012e 0x20c051802112a2))) (q (q (w 0x6dc38882610362 0x1b43788c2300b6 0x1c7c001871307a6 0x24e02e86b500be) (w 0x8403580971879 0x9840d8806d0de2 0xf4c02d81b70e22 0x17c38f80030e26)) (q (w 0xc9a035c05d0d6a 0x24431c868f0e42 0x1bc4010806b088e 0x6dc388826100da) (w 0xc38983d300b6 0x17435a805f0e3e 0x1c5c049894880d7 0x28c041802100b2))))) (q (q (q (q (w 0x1c4c1e986f11846 0x1ad402f871f0006 0x16c0d8806d00ba 0x12a4263802e80b3) (w 0x27ec11a80590c22 0xc3898c2300d6 0x6c4388805f0e3e 0x17435a805b036e)) (q (w 0xe03686f10042 0xa0a017c389115d 0x16655385df059a 0x8cc197822b17f5) (w 0x261c4c0405b8a8e 0x17e0028ad880bb 0x96431e88270aad 0x15f43ab406b95f2))) (q (q (w 0x1c6c33d87a909a6 0x1b636e88070686 0xbcc2ee80bd0aed 0x190c2be8533150e) (w 0x1c4c4de84f70f52 0x15343d0871b108a 0x26d438f806d0bfa 0x12742508a85119a)) (q (w 0x1e64337878b0ff6 0x8424184c10ce2 0x2f43cd406d8e46 0x20e398867f0fd2) (w 0x1c6434f83111379 0x1e8422088710e46 0x1d5c2be80210856 0x120c45a84d90106)))) (q (q (q (w 0x29a048ca8508fa 0xf4438f86b50f5a 0x23842614093879e 0x1b2a049c0210126) (w 0x12c04987190932 0xd0c1b8871300a2 0x1d4c36e872b0016 0xd04241837b0122)) (q (w 0x164c23e858b116a 0x19fc5898733150a 0x22d2048c4d90106 0x192424b89fd0c2e) (w 0x19fc542844710e2 0x20d43ab4093954a 0x24204bc0830cfe 0x1d4c403800b1166))) (q (q (w 0x2c4c54288b50882 0x70a04cc0830cfe 0x308c05280a714da 0x19c2148875003e) (w 0x840b6816f01a2 0x19bc09f860d0de2 0x1d4c2e0842b0982 0x50c25c87490766)) (q (w 0x192404c81150272 0x20c3998a850042 0x7e35284830976 0x233430a80d102d9) (w 0x7c26084a10cf2 0x1d4c21580930e32 0x50c09f87490de2 0x120c0418a850042)))))) (q (q (q (q (q (w 0x13bc0368090803f 0x1d4c43580290856 0x126438c879b0ee6 0x2a1435280990c92) (w 0x22cc02f80908053 0x22d4014800b062e 0x20c33f8b13150a 0x45400f40298d4a)) (q (w 0x26da00fc0970052 0x1c9438f8493079e 0x12ec23486ad125e 0x1c42014c6f10042) (w 0x17e01083110c36 0x1c944a180810bc1 0x5b4306863900be 0xa438c84470042))) (q (q (w 0xd6c21480d101ce 0xe0c1c4871309b2 0x7c19d833f13fa 0x1d4c23e81151002) (w 0x21043788b2b0dca 0x20a445f4029950a 0x290c51f405f89ae 0x1ba4306871f0cde)) (q (w 0xc5c38987091756 0x34402f84d9071e 0xfac400801f0042 0x1bc459586e50856) (w 0x21c438c8a851082 0x207a014c7530052 0x1c4c18b870904e2 0xa421488750686)))) (q (q (q (w 0xdec01088410de2 0x2a1423e81151002 0xf3c28a871e8053 0x148438c844111c6) (w 0x1c4c26c87d70712 0x21d41a1835106b6 0x7c54280210852 0x1d4c215880106f6)) (q (w 0x1c7c5218bbe8103 0xe3c1c487130f22 0x1c643a9842b1002 0x19bc00383dd0006) (w 0x3ac378816d0c1a 0x20406880210052 0x246542847d022a 0x63c389892f0f95))) (q (q (w 0x136402f882913fa 0x183438c866f0122 0x1bc41ee816d0006 0x20406880e701d6) (w 0xfac3a9842b0052 0x45400f8021000e 0x253a014ca8508fa 0xdb420383410712)) (q (w 0x304214885d150e 0xa400587c90176 0x2a14400847d00aa 0x17e1388c3e8053) (w 0x1c4c010834307fa 0x4fc37889b71402 0x28c42538115177e 0xf3c2418a850ff6))))) (q (q (q (q (w 0x1c4c014826b0e32 0x240a040c0210856 0x2460a1800b10d6 0xc6c38885e90e11) (w 0x5c07683110c4e 0x162c432837b000a 0x136430384df0122 0x10440a484b900da)) (q (w 0x19041e78405003e 0x1e4433786ab0cf2 0x10ac389826b0e32 0x11343d783630042) (w 0xcec466844b0e46 0x5e54280290102 0x1c742fe85cb0e35 0x1b9425287250b6a))) (q (q (w 0x1c641e78483002e 0xcec215871304d6 0x20422587230052 0x2efc036894e802f) (w 0x112c215826b0e32 0x1c7c00b80290102 0x2db41188710802f 0x120c09783150dca)) (q (w 0xa413587190856 0x23342508bbe80db 0x1b4378816d01a2 0x19e430a8a85022a) (w 0x8413587190982 0x1c3c01484830856 0x2624030872480db 0x200c37286b5094a)))) (q (q (q (w 0x186241802111ae 0x2db438882511879 0x1e8403086f1062a 0x22d4068837b0882) (w 0x1b43b9879b0b16 0x18543208a850e1e 0x9ac38c84c10cf2 0xa4241842b0042)) (q (w 0xda030c0170e26 0x5c402186b51312 0x344367816d1006 0x1dcc3cd84410f42) (w 0x19041bd84790756 0x130433c86090c2a 0x10ac010826b0e32 0x1bc438980290906))) (q (q (w 0x5e00b80610632 0x129c08a805f02dd 0x18418c86f1002e 0x1c6426086790c2a) (w 0x120c215802104d6 0x3a40a640178052 0xe443cd800b01a2 0x130433c861508f2)) (q (w 0x10ac010826b0e32 0x19c00b80290906 0x4ec378403787d6 0x45446c816f0016) (w 0x19c1f580370b16 0x130433c861504be 0x10ac010826b0e32 0x5e00b80290906))))))) (q (q (q (q (q (q (w 0x24b426c8a7d0c9d 0x21743a9801f150a 0x2f3438c4037802e 0x16e439284990f9a) (w 0x1b9446b860d0cde 0x4f408b870f0de2 0x8405d800b1166 0x3443a980290906)) (q (w 0x135c3ac871310ba 0x2a1400b8037003e 0x1c42f883328087 0xefc26083c900ea) (w 0x183432c866f0772 0x12945df405f8c22 0xc5c38788d70dca 0x8402f8bab0e12))) (q (q (w 0x3441a180290906 0xdec01b86dd0e26 0x1bc407086cf015e 0x162c1ca800b01d2) (w 0x5c3a9885d0086 0x1c2418b8bbe80bf 0x17c38c84990eba 0xe5400580e90de2)) (q (w 0x84021858b06f6 0x1b741a187530052 0x1c4c00b885d01a2 0x1fec3654037806e) (w 0x1b7400f84d9069e 0x5e01b8029002e 0x17643728be50d69 0x1ff200fc0210006)))) (q (q (q (w 0x8405a80298076 0x12ec38780170e2a 0x1ff42194037879e 0xf7c58c82d30cde) (w 0xe7419b83a10e6e 0x11432986610702 0x1c2c1de801306f6 0x5c38a846b0042)) (q (w 0xf3c2a984bb0a32 0xa43c8401389ae 0x1c6c00986ab0cde 0x12ec00b8021006e) (w 0x8bc4dd8bc08027 0x5ba014c80515ea 0x197c03889930fea 0x192c319811f0be2))) (q (q (w 0x1c9201bc0d901b6 0xfe424583411396 0x10e426283a3006e 0x1c5423580210736) (w 0xde26b8999002e 0x14e40f2805d0681 0x180a021c4d71332 0x166c32484f5067a)) (q (w 0xf6c3e7857d0086 0x19c43318799082a 0x1c8c3fe80370cde 0x1c5426b85690052) (w 0xa625d83b7002e 0x1f6201bc4d31239 0x14e43b785811372 0x1c441658708808b))))) (q (q (q (q (w 0x1ad4128827704d2 0x1ff405a83d116ea 0xa438d8bbf008a 0x8425d80130e3e) (w 0x5c38a80d90e1e 0x17845db8b668027 0x9443de85390932 0x1ad4611871102fe)) (q (w 0xedc32385d9037a 0x1b9400b816713f6 0x1c7a014c70f0006 0x4c38c8029003e) (w 0x5c0b389fb0e1e 0x7e24c80f68027 0x11d41f888530bc5 0x15f436887cf0aea))) (q (q (w 0xf3c32185370a66 0x1c8c0fb801f0e32 0x8438f8bbf0f82 0x135c209816713f6) (w 0xd1438d813709ea 0x4c1a180170e2a 0x1c1068894803f 0x1a9c3e787691346)) (q (w 0x2664280834107ce 0x19dc09b81f3003e 0xd0c1a2871b09ae 0x4e00b87150026) (w 0x7e4ec854d1459 0x88c0f5828705dd 0x23e43468af9046e 0x209c33c8641079e)))) (q (q (q (w 0x83c014c7910ce6 0x290c18b871f0e12 0x16cc00f87250e26 0x10ac4f885bf13b2) (w 0x1c6400a81490042 0xe2450d4045818a 0x27c44ec8a2d0272 0x56022833b002a)) (q (w 0x1163558b950779 0x2c6202ecb930ee1 0x9842ac405f8906 0xe1c1e0406187b2) (w 0x1874078406d8576 0x2ab420b4071817e 0x2c1c983c080eb 0x1c421080e7017e))) (q (q (w 0x20450980ec8103 0x206038841f017e 0x24603884210781 0xe4405f861d0015) (w 0x20444d40918122 0x107c21083f7067e 0x1b2040c09100e2 0x204038842107c6)) (q (w 0x2fc3d9800a80db 0x1b6038806d0842 0x3ba038c475146d 0x21c1e340818c3a) (w 0x2fc07584210016 0x20605f808100da 0x1b4040839310a9 0x1b418c87ba8123)))))) (q (q (q (q (q (w 0x2040718a610122 0x22c1e2806d017e 0x672036c06d017e 0x2a040c08d12c2) (w 0x2992045c4d71446 0x1b4211409180da 0x25e20e83608127 0x2dd204cc7f9150d)) (q (w 0x276c2fe409d84a2 0x102c33a40ad89ae 0x1b1c4cc87570682 0x76433b40af89ae) (w 0x2f626b86548177 0x1caa061c4d704e9 0x2a141c788490afe 0x12644dc84c8818b))) (q (q (w 0x1b340568568818f 0x32625584c8815b 0x146c49d8829072d 0x2c3c3b4829505ae) (w 0x1409b81f31506 0x19dc26b8aeb000e 0x37e26b874a8197 0x14bc11388f503ed)) (q (w 0x37c1f98ae70036 0x2bac59d87c10196 0x7cc26b8005000e 0x1322065c677026e) (w 0x24ec57385fd0036 0x225433b824b049e 0xe5a071c0cb09ae 0x37c1f940e5878e)))) (q (q (q (w 0x24ec07280090ed2 0xc5c125824f0f8a 0x32c26b88950cee 0x6c406640cb81c6) (w 0x1322066c16102c6 0x23fc05440e38ba6 0xfcc3b480e30d82 0xd3c1cb86ef0012)) (q (w 0x12fc1a0834b06de 0x135c49d85fd0f8a 0x17f426440a98196 0x2a4352893b01c7) (w 0x6c37740a989ae 0x39626486a50ba6 0x161c3e783e90115 0x3941ac834b0682))) (q (q (w 0x32c29f85fd09ae 0x39620e835c8117 0xc32074c34b1421 0x1334167832b0146) (w 0x2d042f08227109e 0x22c35886d101d2 0x22e05480cb09ae 0x1b0447d85a30c05)) (q (w 0x32c26b80e51506 0xcec051c4c90116 0x135c07489211682 0x135c3a586d10196) (w 0xd041d880a281cb 0x2712051c0df01ca 0x1cdc2b281ed0486 0x135c19d89a706de))))) (q (q (q (q (w 0x394292808b0196 0x27ec09440e98152 0x13340ba81790de2 0x72c2ca88ff08b6) (w 0x744126870903ba 0xd641d8808b0402 0x135c1aa86ef0682 0x3a405183c500ce)) (q (w 0x2a407285250196 0x141c2ca40eb81be 0x54c34d40ef8396 0x3ac37784ed01de) (w 0xd0405189db06aa 0x39411480df01d2 0x135c06580a90116 0x28e069887a8117))) (q (q (w 0x28b2054c77702dd 0x162a065c9d9110e 0x10143ad40d3871e 0x60c37a40df884a) (w 0x3960c286d30d72 0x1d82074c2590fa5 0xa3a075c6af0e8e 0x672077ca8506ee)) (q (w 0x2c0a180551092 0x22ac21480c106b6 0x1df40468a850f36 0x217446e85fc80ab) (w 0x17f457640c189ae 0xa041da40f78682 0x3e602a84d70182 0x7dc281826311e9)))) (q (q (q (w 0x3e4005835b026e 0x15c1c283ab0d42 0xcec29f893b0da2 0x135c36280c101ee) (w 0x174260405580aa 0x18bc3cc87db0b36 0x95c35e40578c56 0x15c11d8251014e)) (q (w 0x5e41d784b1171e 0x15f415081090da2 0x15d43a7853b0622 0x1cfc42d818f03ee) (w 0x1c243968211039e 0x1429781db00aa 0x4dc27a8aeb0856 0x19dc0ec801d03a2))) (q (q (w 0x26cc2fe893b0402 0x10a4542808b09ae 0xf8c212401d86b6 0x19fa02bc5fd01ee) (w 0x1763b5879b0c26 0x15439682811841 0x7402b893b00ba 0x2a440b6405589ae)) (q (w 0x17944b9405782e2 0x6242c287ce80bb 0x3de21784c48183 0x19da02ec05d04b9) (w 0x7600e802706b6 0x1092013c2511075 0x8c1e140f981c2 0x175441f40238056))))))))) (q (q (q (q (q (q (q (q (w 0x3ee0c382ea8057 0x35a07fc43104c9 0x218c43f41038696 0x2260448b54820b) (w 0x40e044810310fd 0x11644fd88e50de1 0x4261ed87150856 0x1c8a086c3910781)) (q (w 0x14cc12d85a9048a 0x1ad438f84d30ad6 0x1b2c4ce852d0e36 0xfd424c804f00f6) (w 0xdbc1a18009092a 0x840818109021a 0x1c245aa8067010e 0x188443f83910112))) (q (q (w 0xb740ac8bfc8207 0xcc40e0831d1062 0x15944ce81ab0ae2 0x4341b781030a9e) (w 0xe441fa8109099e 0x13c03d80670112 0x125443f849b0042 0x3c43108499092e)) (q (w 0x2d5404380050012 0x21fc43783910902 0x2762044c3910c42 0xe442c584db133a) (w 0x1bf2081c3910fc6 0x27ec37088fd11ca 0xd841b8880f019e 0x840338ac115fa)))) (q (q (q (w 0x1407887150112 0x242848b55010e 0x120420083db0206 0xe4423f84a50ff6) (w 0x129418881c50782 0x2245aa808700f6 0x1b2c4a7839108fe 0x1ff4112839a80f7)) (q (w 0xd0c57e85a90e46 0xec42a687150782 0x14b43e2899d0ad6 0x11fc241807b009e) (w 0x24284848107b6 0x2d5401080890206 0x22438c80050722 0x263b186b4800b))) (q (q (w 0x16002804d16a9 0x1360028bdb0015 0x25ca027ca8508f9 0xa642b3407b8932) (w 0x2d4c0264087901e 0x33e1a582488113 0x1e441438369074d 0x18e43378325064e)) (q (w 0x2e944a0837881e3 0x1a5c2ad41038e3e 0x43626b89c48213 0xd02089c6190881) (w 0x24443141179156 0x38607084b28123 0xe6a08fc53f0d59 0x3c40741298906))))) (q (q (q (q (w 0x25040e7400f89c2 0x2d605a88ca8257 0x1bc2096c4d700b9 0x1c7a099c71708da) (w 0x190419141358a2e 0x4f61f388428277 0x4ce0b381330e31 0x4fe2c283091651)) (q (w 0xc920a6c0130e25 0xe6c3aa414f955e 0x14fc3b741519632 0x13520a9c45d08aa) (w 0xb7c01341558cfa 0x566241884e804f 0x3c61e780f10ab5 0x56e1e4848f0985))) (q (q (w 0x17cc0aec3330521 0x2efa0afc15b054e 0x5864f883b50086 0x45408d8bf70dc9) (w 0xf3c03a88e707b6 0x1c54391842f0e3e 0x2efc1da84d70106 0x27c41da8161029a)) (q (w 0x1d638987190e1e 0x222041c7fb0111 0x20c43941618906 0x1d41da838f144e) (w 0x5960338b3482c7 0x2c1f8850d0c9d 0x58c26b8655120e 0x1c441da8075000a)))) (q (q (q (w 0x126446e80e280eb 0x27c45df80e389ae 0x1d60108075076a 0x5461cd81510f01) (w 0x1b7a03ac075129d 0x1c2412c870d0f1e 0x2d4c002800a82c7 0x88c1d2416b9562)) (q (w 0xab41908b1d0ab6 0x24e20bac4f70552 0x153453c4177895e 0x31e06384ea82f7) (w 0x18ec3cc8b790b41 0xf320bec4f70646 0x19342ef417f9016 0xc38c41818bc2))) (q (q (w 0xff40b488ca8307 0x1be20b4c42f079e 0x14e43da85e10ad6 0x2045ba8ab7030b) (w 0x2fdc42c89cd0e5e 0x2b1407b4187894a 0x3d4331866f0313 0x1c8c0c18a7f085e)) (q (w 0x11fc02783db0e2a 0x2efc2528bf7030e 0x1c3c2e1811b0dca 0x27c403a8115024e) (w 0x49e16f8180809f 0x14520c0c80d0681 0x60e29c87cd06de 0x61e29c89b50a29)))))) (q (q (q (q (q (w 0x1c620c5c49901dd 0x53438d8157018e 0x1c543078665076e 0x253c03a89f1002e) (w 0x253c4f88012831f 0x13c391818f02da 0x60c450418f876a 0x63c03a894f0e26)) (q (w 0x1e443ba4183876a 0x53a0c7c42f02ae 0x1c7c36781271712 0x1c6424c86910e36) (w 0x18e43378723031e 0x18343cc8665104e 0x5340b6860f0c22 0x1d41db80170e2a))) (q (q (w 0x60c4f883b5009e 0x53e0b0839a824f 0x5ba0b0c3a902f5 0x53c33c861502ca) (w 0x1c5438981610e32 0x1d40938723002e 0x1c944f883b5009e 0xe7c1df404f929e)) (q (w 0x13a03ac0db168e 0x2a140c3404f8142 0x20c4c383c08143 0x219a041c38f0a72) (w 0x45447e41278f42 0x13c388416582da 0x214476404f8042 0xf041e283430cf6)))) (q (q (q (w 0x1ce42dc8786810b 0x60e01d804e82f7 0x63e08f844109c1 0x270a0c8c95308fd) (w 0x65654285810d12 0x1df20ccc0170769 0x6720cdca2d0116 0x38c4a7419d8d16)) (q (w 0x66e0cd89f1177e 0x2b720cfc7e511f5 0x686212842707c2 0x253a0d1c1d9039d) (w 0xed44f887130026 0x1c24374871e8027 0x2efc4a783130086 0x66c38c87fd0026))) (q (q (w 0xed44f880170e26 0x1eac0b240138076 0x6960de84ce82cb 0x13340d2845910fd) (w 0xc4c05e41a5837a 0x27c400983b5129e 0x69e2c189188027 0x5920d4cb510d69)) (q (w 0x5961c7814f085e 0x6ae2808b210219 0x6aa0d6ca470bf9 0x8400941ab89ae) (w 0x1b9425289e48027 0x55c0b282168363 0x59601d86bb02f6 0x19c0bdca3b0301))))) (q (q (q (q (w 0x19bc3c580848303 0x216002838f029e 0x214389814d0dd1 0x1c543fe877f0d6a) (w 0xed4391801709ee 0xec38d87190e3e 0x4c18987090b7e 0x282a0a7c02117aa)) (q (w 0x53438b41b38a16 0x6de0418bbe836b 0x14e40d841b98e2e 0x6c608d83b5177e) (w 0x6e42e285bf0369 0x16fc00b41b58b8a 0xc0434181ce8373 0x14e45ba827304da))) (q (q (w 0xed40dc871502ca 0x183c33285bf0026 0x2f540d881b502da 0x1c3c38c8021029e) (w 0x1e840498126829f 0x1b14049c3410692 0xd1c4fd412791be 0x53c00980170752)) (q (w 0x5361da814d02ce 0x1e40a286450209 0x59c0a780d301de 0x5845df4079800a) (w 0x1c3c2df801300f2 0x6fc35a4079829e 0xd143fb88130856 0x5c37287150236)))) (q (q (q (w 0x1c6c38f80030e26 0x5340a7801300f2 0x1e61da870f0b7e 0xdbc04782670ac9) (w 0x125c43f854d037e 0x2d4c59a88a10112 0x53c0b383b5000a 0x252c5e5408980f2)) (q (w 0x34e07787d70d26 0x2efc24c866d0991 0x53c00981a501a6 0x2244f8803b00f2) (w 0xea42a64013876a 0x4e010801280f3 0x2ad4009819d029d 0x2261f680f88027))) (q (q (w 0x34e215842d0db5 0x1e2077c3450169 0x8e40ef40798316 0x23e11c808e81f3) (w 0x9e2082c2390431 0x8e4419411b8472 0xf611c803c828b 0x27120a6c2390d99)) (q (w 0x8e444a414f8472 0x59611c8a5482c3 0x35a0b3c23913e9 0x8e406140d78472) (w 0x2b611c80ac8187 0x1582086c2390219 0x8e405e419d8472 0x61611c8184817b))))))) (q (q (q (q (q (q (w 0x6aa0b1c23902c5 0x141452641a58472 0x31404287148357 0x6c6217893e810b) (w 0x6a0dac5130125 0x84a0c7c18f032a 0xd5c3dc4037806e 0x11540d38a2e832b)) (q (w 0x158c0d985648373 0x208c0f8814e8367 0x1f0a0a7c4d703fe 0x16ba04ac111012a) (w 0x672088c4550356 0x12841c485e1133e 0x241447f419d8a7e 0x9642ab41ab8a0e))) (q (q (w 0x6fe0038508837b 0x1c420e1c53306cd 0x1f9c4b441cb8026 0x17c35641cd8ff6) (w 0x17d431f85330fb6 0x14cc5dc405f95f2 0xb7c3db832f0906 0x1c0c37b805f80be)) (q (w 0x1bc20edc6f50dfa 0xec54e8013009e 0x4c0c186f083bb 0x1ff43bf86b48307) (w 0x840ee8719010a 0x21600b872309ee 0xabc04284bd0d9d 0xed400b819d0e2a)))) (q (q (q (w 0x16e427b872513e2 0x1c7c39186f10e36 0x13c388870f0042 0x13e4a781dd0026) (w 0x13c1da81b7129d 0x27c405e83b4809f 0xec4a7804f03ba 0x21629088f6809f)) (q (w 0xe3c0268a270ff5 0x2a8c51b84e0809b 0xedc26e843a817b 0x6de04f811a833b) (w 0x1ff20ccc9f10331 0x1c6c0778bbf00be 0x1c443878713158a 0x7744f8804f0026))) (q (q (w 0x2efa077c1990e2a 0x77e027871300be 0x2be40e882c70dd5 0x253c3d186411046) (w 0x8dc2cc867909ea 0x2b143fe87230f22 0x13c4f8870f0e26 0x72c12c819901de)) (q (w 0x27c40ef40ef83ba 0x1c7c07781dd0396 0x51c0be40ef8e32 0xec24c87f30e46) (w 0xb8438d8183177e 0x1c4438780030dca 0xed4077871f0026 0x51c0cd80ee828f))))) (q (q (q (q (w 0x56c0ae40ef8042 0x1cbc0c28080828f 0x3bc09784a508fa 0xed45df89f10306) (w 0x5644bc408183ba 0x27bc128826f039e 0x1ad44a78b750a72 0x1ff41a280b507a2)) (q (w 0x1c4c07780170e2a 0x1b941708719009e 0x1c3c00987110102 0x4e1da8bbf13e2) (w 0x3bc5df80c7129d 0x4e1da871b0026 0x27c45df8043129d 0x841da80ef0026))) (q (q (w 0xee16280138076 0x1c44021c3110025 0x20661f8012809f 0x4a05ac85b0025) (w 0x84400940c785ee 0x4be10a801281df 0x4a0accb990025 0x4e400941438286)) (q (w 0x56e16a80128273 0x4a0aec2dd0025 0xec105417d85fa 0x61618c80128307) (w 0x4a0ccc2d70025 0xb6c009419b85b2 0x77616680128397 0x4a0efc2cf0025)))) (q (q (q (w 0xbe400941e59626 0x7ae01d85c683d3 0x4a0f8c5790025 0x279c00941f78e0e) (w 0x7fe4f4801283fb 0x4a103c9a90025 0x1cfc009420b8812 0x83e3a48012841b)) (q (w 0x4a108c3290025 0x2cac0094213964e 0x85e4598012842b 0x4a10cc7670025) (w 0x1f24009421f8f4e 0x89601d82ee8443 0x4a113c5430025 0x1f1c0094229939e))) (q (q (w 0x4c609880128457 0x4a116c8af0025 0x20d4009422f8b4e 0x8ce2a580128463) (w 0x4a11aca630025 0x9fc00942398c0a 0x90e14080128477 0x4a124c9510025)) (q (w 0x1afc009424b8f3e 0xa601d8028849b 0x4a017c02f0025 0x19a4009403b9096) (w 0x4c25284f28027 0x11dc3db424f82fa 0x1ff407a415b82b6 0x2d40e7425b8e2a)))))) (q (q (q (q (q (w 0x1c94176832484bb 0x97e38880030dca 0x17842b789fd117d 0x50c09c88b7114a) (w 0x56c2b941438932 0x111c42e415b8ea2 0x1b92130c0d113f6 0xc2c38f42639186)) (q (w 0xfc404c822084cb 0x99e47e87188133 0xec38a86d713f6 0x9ae328850884d3) (w 0xf2a136c66504b5 0x26f438882d11772 0xec005826b158e 0xee09782010102))) (q (q (w 0x1c4412c86290d19 0x1534033809b054a 0x18aa04dc081166a 0x9ae12c823d04da) (w 0xe640a887ff04b5 0x9a404d871104d6 0x1c5428480b9017e 0x120c03e83db0076)) (q (w 0x14942ef88a50902 0x16442c483410a66 0x226410080810806 0x28b438f804303be) (w 0x940df403b93b2 0x20459a801f011e 0x13f414985e6803f 0x162429288a5003e)))) (q (q (q (w 0x1acc26d84030b22 0x226409780810076 0x276438f804303be 0x5d200fc873145a) (w 0x29e438c40258d2e 0x1a5c2ad8ac50077 0x1c8c138876d09ee 0x28b4570871b002a)) (q (w 0x13c12c84db003e 0x276438f86f10102 0x22a200fc8730042 0xe3c294847f0ba6) (w 0x17ba03ec9d9145a 0x1adc0e3871501b6 0xa1c08c80b305d2 0x1e1431b86e5054a))) (q (q (w 0x9c412785ab1076 0x73c0f0807d0e26 0x7c26d820101de 0x9644ec8a2d1132) (w 0x1f600a8081009e 0x1444047c235039d 0xb7c20183410b5e 0x22642d5883b054a)) (q (w 0x2b84389808104b2 0xef40878a888137 0x6421386530686 0x2a431c80d1008e) (w 0xa9412c868d103a 0x6604087150d6e 0x23c00c8be90075 0x9c43f5865d0136))))) (q (q (q (q (w 0x5403e8ae10e26 0x16f400f84db0e36 0x276451688990b76 0x1bc4040804f04b2) (w 0x7e01088730e3e 0x8042c880270e21 0x204423853916ea 0x64c0e7402789b6)) (q (w 0x9c401382390a72 0x20439280430106 0x27642d984db145a 0x155a00fc021003e) (w 0x163c29985b109ea 0x17240ba87230426 0x1ff42cd4027854a 0x18ac27a87590f32))) (q (q (w 0x9c411e87230f9a 0x84c128857d08ea 0x1ec3e880830402 0x14e45ba8b2912e6) (w 0x11e0638081108e 0x2cc08c82e915c5 0x1e1441d86370dca 0x2b841c782010026)) (q (w 0x126447c87188027 0x1ee10981ff0a66 0x14cc56287b10e31 0x1c8c27b8b1f0ab6) (w 0x1c7c063871300f6 0x20240138c0e80fb 0x1db434b807d0026 0x9c2009c71f050a)))) (q (q (q (w 0x204013c067166a 0x10c009871080fb 0x16ec4ec8a2d0102 0x23e2d98725002a) (w 0x1f40478259009d 0x5439280470e3e 0x27642d9871b0de2 0x20400f84db145a)) (q (w 0x72c423401f8042 0x2a3c00c404789b6 0x14c439181cf06f6 0x2be43898175046a) (w 0x80431c80cb15c2 0x2a4306865d0d2e 0x5bc3b687850026 0x542e4851909b6))) (q (q (w 0x9642de8a2d0e36 0x1c4401380810e3e 0x1bc40238a2d0086 0x7c08a808110e6) (w 0x1e8c022401393b2 0x1a342ae863909ea 0x14f40d0401984b2 0x27440e401f8d86)) (q (w 0x1160f88a2c804f 0x11e5168b530099 0xb7c2d782fb1665 0x13640e87d3054a) (w 0x13e0f881a101a2 0x1c641a08233039d 0x16bc078858d0a0e 0xa9410e85ad14d6)))))))) (q (q (q (q (q (q (w 0x20743e986370c1a 0x165c00a84df1756 0x20412c876d0d2e 0xf3c0cf871880fb) (w 0x34421383430aaa 0x5402786d900fa 0x1c4412c876d0cba 0x1bca027c0810086)) (q (w 0xa940fe80190932 0x27ac4c28111039e 0x28b4022807b009a 0x9643b68697009e) (w 0x1c4c0218711002a 0x14e449740198102 0x20413880190e3e 0x11c00986f113b2))) (q (q (w 0x60a00cc01313b2 0x17ac0058623007e 0xaa410e8c410112 0x1f4c31b81e31516) (w 0x6840688b3d103a 0x28b412c8519008a 0x40c1403f8102 0x17ac30f862303ae)) (q (w 0x18dc0f182a9043a 0x659e881d0fa6 0xfc38a81890075 0x9643b68a2d0cf2) (w 0x10c38880150e3e 0xee04087130e46 0x1464040809d0001 0x17427487cc8003)))) (q (q (q (w 0x40688427003e 0x120c0cb400189be 0x5453c401f8736 0x84438a801f0e32) (w 0x1db433c8a2d0e46 0xec0008b7504a2 0x54040871304e2 0x276402187110de2)) (q (w 0x600c87230026 0x4c000804713b1 0x4e41b82408003 0xdec241822d0dc9) (w 0x19741c68b190926 0x443940158cf2 0xaa417283228003 0xee06388608033))) (q (q (w 0x9540af89330645 0x18e4337814704a6 0x75c1048240807f 0x11606a86250146) (w 0x48c30f81d70025 0xb9c191401384aa 0x19e43208013054e 0x35412a8045028e)) (q (w 0x18340b78bab0166 0xfc3d18077007e 0xfe3f783268027 0x1165d587f502ad) (w 0x11e059834500e9 0x572000c0210001 0x7a40ae404d8a4e 0x614000404f81de))))) (q (q (q (q (w 0x1760b280808003 0x1c4c38c805f0e3d 0x45ec87110102 0x1c6407f86ce80eb) (w 0x244c0ae407b8e36 0x177405a82190a46 0xa6427082290582 0x1f616985810f7e)) (q (w 0x1f403a827d1485 0x1d600087c1031e 0x1d4047cc0310f1 0x16043e0818f00fa) (w 0x26402640758002 0x85c076892b0486 0x4542858b0f36 0x135c1a78160809b))) (q (q (w 0x1c6204cc0010102 0x18f4413809b81fa 0x26416482590d1a 0x161c299853f0682) (w 0x26f404085df0bc2 0x3b2051c0010e3e 0x15626b80550486 0x96403580fd0f25)) (q (w 0x1e743ca803e80d7 0x14cc2ed857d0e32 0xfe16f872300d6 0x209c12c801b0146) (w 0x154164868d0c7a 0x1d44de80010e3e 0x134035c08117b2 0x400b404d80ea)))) (q (q (q (w 0x1784299809a8147 0x18f44138259007e 0x2f644de82c90d1a 0x74051801b0102) (w 0x1c7c03a804d007f 0x2a14035404d8002 0x402a897106be 0x438f803f009a)) (q (w 0x9c40b8403f80ea 0xd0c20c866b0c2a 0x20426b86f102c2 0xf2a026c7150002) (w 0x26f41648719026a 0x16843aa406b97b2 0x198c30a869d1756 0x13d41a184190cd6))) (q (q (w 0x73c0ec88230cee 0x1bc4026821f046a 0x27ec36b806b09ae 0x4040803f0e2a) (w 0xfe5ec8075137a 0x6c4b9824b0295 0x152026c0010142 0x40268055803a)) (q (w 0x9e03b802680d7 0x1bc4013893f0ea9 0x1ac4fd86d70e22 0x2045ec803f0a72) (w 0x22a013c075137a 0x211201fc00101c6 0x18ec3cc803f0856 0x132404080210d1a)))))) (q (q (q (q (q (w 0x1c44000818b0036 0x1ae03a89bd004e 0x14e40bf82290bc1 0x62c00d806b0e3e) (w 0x6e01380750002 0x1ae12c82711039 0x1a64382409b8e3e 0x2cdc04d87030dfe)) (q (w 0x39204dc9bd0e22 0x702050c6fb02ee 0x1a0c25781cf04de 0x8a42b184cf0992) (w 0x26c29c817f0cda 0x6c38a89fb0142 0x40408027007e 0x14c07d401b80ea))) (q (q (w 0x9e3a1873d0da6 0x14e38f89fb00d5 0xa1c41381c3097d 0x1f4c3088201043a) (w 0x403b8bab0c6e 0x1c7c040825909be 0x20401380530e26 0x1544fd87150de2)) (q (w 0x532035cbd90002 0x2042cb806b183a 0x1ae000805509ae 0x2f6438a8053004d) (w 0x73c2818602804f 0x8e432480c1067a 0x79c36a405389ae 0x1dc32086150c12)))) (q (q (q (w 0x105c472866b00de 0x9c388805307b6 0x2f6403589bd0dae 0x1c54378801b0102) (w 0x9e000805513f6 0x434123850513ad 0x20409e80538356 0x1ae000808b09ae)) (q (w 0x20403b8a511039 0x1bc4388871300eb 0xbc2fe84d08137 0x22c0bc86fb0936) (w 0x97435340a38002 0x69430183410a06 0x28c04d82391332 0x9c045806b137a))) (q (q (w 0x20426b805513f6 0x5c5cd40278002 0x1ae00080558e4a 0x2d8204dc2510365) (w 0x2a143cd81170396 0x1ae00d806a8147 0x1bc403dc07b0101 0x9c03587150e26)) (q (w 0x1c940018262804f 0x1ae5d5860d0c72 0x204035805513d5 0x1c4400d87130002) (w 0x132202ac6f1004e 0x1c7c04d8451092a 0x97c2db82590e2e 0x2eac30686390e4a))))) (w 0x2cea035ca8b0102 0x2a2c000806b04c2 0x1c4402a87130036 0x6e01086f1004e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115),(1,1843357),(2,14698537099),(4,10552186154348875866138),(6,15704932439),(7,9335174024612539990130),(8,794786824587141553511416922129),(9,170158963953958818800262373971996270911513),(10,1069646387243387436977055072270),(11,14698602610),(12,11806461178466709798941),(13,1058459175015923864),(14,1058472920454586482),(15,7140034650991717767830245546319904),(16,33),(17,113813010833543),(18,8762307994481439882394768144572473),(20,2515298594621383736943424573800476),(21,9335174030109829619916),(23,1058466873409642653),(24,370271081194294296269087961412092477669382),(27,886440332763672860131498713158),(28,309519165923762285324668370958),(29,1139547611030438069),(30,7637843851061799026735),(31,139103993389281),(33,193),(34,2454426607009606124568040807063574),(35,55497419014481076904617819201257791502),(38,76473708761182573487120590),(39,1058443780578058394),(41,41376988307058975225972327074143027247),(43,122414291183444772564230166),(44,1139544860908740754),(45,1139547611097047154),(46,136905372786914),(47,5132066158321991996705743103713312),(48,13577312604388260847633),(49,111611974123661),(50,111611974221965),(52,15975173127648921772049),(54,14161666199),(56,995413179554685074),(58,72538464055206160843923478),(60,626468692756820482796610510962),(61,8486511163791647563807),(62,626472924181616039588713922674),(63,113812943544455),(64,46),(65,1139543212648259791),(66,71637525817834145519943887),(67,626472924366146531821647741042),(68,986407080079597715),(69,1058472921126355058),(70,1917106),(71,9335174031760439386329),(72,1013428677844263113),(73,968390482010407065),(74,614083548564109719738837549192),(75,1035947225468428422),(76,1058472920455127174),(77,1121528814138720305),(78,139104396075057),(80,9335065916776912191521),(81,72846451587902581387739250),(84,19647110820264355939172366),(86,616566986015761324875837227055),(87,8892389116448727556210),(88,1139531116543623282),(90,12148170866),(91,116560246309013),(93,8671010155020405497970),(94,76473745551076383328977010),(97,8671010164368804298799),(98,9335110967620418527346),(100,9335106470618532085967),(102,4969747492410194540301355496652940),(103,1085494518286508233),(105,74961665925839760250421337),(107,932353985121181743),(110,3172948079714691530758),(111,74961665952865759953879190),(112,8486470661086244921458),(116,279794096136885655473190256654),(117,5132066194593862289307869608345714),(122,12618608887587232473170),(123,12987052816778589241376),(124,126455112851503),(129,9187451431790186463334),(130,1053936882281431087),(131,1121523315909451977),(132,1945617168411000880),(137,9335174016915689930866),(141,7084346956007787855919),(143,9335174026811630264434),(147,76473229078271665967931506),(148,12987503189936136970272),(149,1121528812863389868),(150,76473450479741743960539250),(151,15771984011),(152,10537361542),(153,1008926169137143833),(155,1058473471284658290),(156,14698127515),(157,1950094376806318112),(158,1121520566727778418),(159,9335137998011993661554),(160,8154442783509445722226),(161,5132029053672416130294423359807602),(162,126456253702191),(167,74962256311735304636481583),(169,76473745627640326176055410),(170,4206335084793312657414),(172,98415552807026),(173,9335174021863760420978),(174,103366039781530),(175,58488567355921001171205125268318715929),(176,1040455772025176111),(177,76473413541126329459925016),(179,7084346955458032042031),(180,2454451365810391832186183173267483),(181,9298240006267967594703),(185,9335174030110500823154),(186,7464233779847732975262144062267449),(189,1058464124160827534),(190,16980091037),(191,76473708761182573151199346),(192,1058464124160827407),(193,1342130966025822218),(194,159),(195,76473708761182573487120594),(196,106394327491050798160994336),(197,9335110970919221911666),(198,34155733486838174628306975),(200,76171182131347190535766170),(201,136905372827817),(202,968387733029593223),(204,1466539),(205,1466523),(206,9335174030111171854543),(209,1040430481513177223),(210,8892389116447518769199),(211,1121513417552896114),(212,127007485648912),(214,74962071826276326110314610),(216,596758430023459518457370312736),(218,7933032308978427805810),(219,58034970263615799257325615),(220,9187564028380088311922),(221,123709554892945),(222,13577312604388730609711),(227,222104838832168),(229,1400987),(230,626472924366164547868888203418),(237,344407132413691494812243957335319178903582),(238,1548467),(239,1548459),(242,12013690994),(245,1801508028320399450),(251,120410080436338),(252,127006882013353),(253,9335174030109896728768),(254,139103993299117),(259,139104060407963),(261,1139534965237260402),(262,136904365744242),(263,1017933921571094642),(266,120960977617053),(267,129207314825355),(271,139103388999794),(272,120960977100914),(274,4575067278447493840924),(275,129206375235757),(276,16980091048),(277,1085496714423672977),(279,9187293785461324038258),(280,1103502869683134578),(282,139103993348269),(283,279805884528870633537433624608),(285,1917109),(289,124259243548786),(290,36574175493948582075613232),(292,139104597278877),(293,139104395952301),(294,1917075),(301,103372308198062428335489106),(306,113648177709826071128637496),(307,554663333741652472607747080214),(310,127248593135451354535936082),(312,113260301246479),(318,1008925627905581208),(324,7626493056676983223126425174900808),(326,2454453846526542553223684694417430),(327,8670960626972531286130),(328,123323420671523352985853984),(329,927828394320977935),(332,1139547609419292786),(334,9335174018562608398450),(337,75264635128894884081246356),(344,37783359374302366711218200),(347,10589363421503380185110),(361,1139547610694828146),(386,299615645461887276137289482254),(406,9335174024612942643314),(407,1139547610761625714),(437,4612122915974116933661),(453,11806997106822568337440),(461,12987052816778924843040),(497,118211795902578),(498,118211795427475),(503,118211661160562),(504,120410684416114),(513,1139531116543705242),(518,9150620967646654177296),(519,12987485177736650776608),(538,1139547061341700301),(539,19647258389713345988214801),(540,12987052816778052313120),(546,8302021239695461113970),(553,2398328957002448101393),(554,136903761952921),(559,1589876225336541216),(561,1117015867454570648),(566,436899197472727065),(573,542281209391555010140188172302),(579,12987070831177367224352),(584,130870389293264374365159455),(597,9335106470618532126927),(619,129208120270962),(624,1139547609688113266),(626,36573843430029008950460454),(629,9335169526511544615112),(637,8265136759850902552728),(638,1080987069696835665),(649,968391028141899890),(650,1117025214578606280),(655,106691651544554202632413198),(676,1121528812594897041),(678,1058466323519627468),(680,9298240006267967209642),(694,134705409581170),(695,134704335839346),(696,124808731189362),(697,1139547610090717298),(698,134155586650226),(704,139104933027954),(705,136905641074802),(713,1017933926604423282),(718,13872496542763753201720),(742,76473745564587181741637746),(747,1085495068377948360),(748,123709756219537),(757,213308745809960),(758,220455571390504),(760,224851335921670),(761,224853617901608),(764,3547439),(765,3318025),(767,3481873),(773,19646963250823611354791942),(774,3383583),(778,3547423),(780,1139547608681250930),(782,13892771975),(785,3186987),(790,3481903),(792,34155991687194967395319822),(794,2398346971400487747601),(795,14508844018487257410486286),(800,3547457),(813,3514703),(818,3449175),(819,9335133493865563725938),(822,76473708761182572614697112),(831,1017933926738837618),(832,3449191),(834,1540350375411466262),(838,11806425149669892284448),(840,710654055225011278907630157849),(842,1139547609016713330),(844,299615645461891771489036132384),(845,9150666051479267508390),(851,124259109585010),(852,1139543212782157992),(853,3383631),(857,1080969473349263407),(864,76171477279255118197964914),(866,1139534964968824946),(869,2064618),(875,1117015867252736089),(886,76473745654661923538010226),(930,9335038901779036323954),(936,1139547610090455154),(937,986407080079450226),(943,1139534962686836850),(944,1139547610493157490),(950,130868618266211813188427790),(956,1139543211977072800),(958,1917146),(959,34155991763778151293124625),(962,14508844018487257410519054),(966,2941249),(967,139103321661585),(972,3449209),(977,3383599),(978,8892344074404670046384),(982,132503232192657),(987,1139547609687883890),(992,1139547610694869106),(998,139104396075240),(1001,19647258394216945615552526),(1006,1139528917520367730),(1007,3579078221848289452046),(1011,1139531116141191322),(1013,130869134851607621483626527),(1021,139103053766856),(1022,136354475982937),(1027,69823546729544850863652978),(1028,19647258394225192422604814),(1031,1139547610493419634),(1032,76473745560084678739951730),(1034,1121525513992953970),(1037,36574286124867380379582496),(1038,19647110820264355939139598),(1039,23879015370781403396653070),(1040,14508844000472858901004302),(1042,132505715417264),(1043,3481969),(1044,127007485706375),(1047,8634062630277010899082),(1051,32340684347767820887670790),(1052,16175169585),(1053,19647258394225192691040270),(1060,1139531116342493384),(1064,9335174016363585175666),(1068,1139531664151781490),(1070,986407080079573106),(1071,1121515066619011186),(1080,123709622509772),(1084,136904298930380),(1092,9335151511563212128460),(1096,29319845722916825407553568),(1097,12987016787981636993041),(1101,1053962173465329862),(1103,91819019985034),(1110,79167991570447),(1112,26599578134303431016529942),(1114,120410617782426),(1121,11806479192865420607517),(1124,136905372786864),(1128,124528251295934270784405529),(1130,29319698112917294823981070),(1134,1139539913509396685),(1138,26599578134303431016497166),(1141,1824026575072108616),(1147,1035947225669820618),(1156,1121530463808970968),(1158,136905372410025),(1159,1058472370632253645),(1171,1139544861982859464),(1181,129207784546474),(1183,72846488039968136470396960),(1193,9298240006267967611082),(1201,849303339624973870246088081440),(1204,76473745650166570851860680),(1212,29319845722916825407553565),(1227,116009685147786),(1228,1085496717980950733),(1235,127008761258150),(1240,8892393606853006991505),(1246,136352327991353),(1247,118207768879242),(1257,1139544862318362829),(1263,65289410679054060817121415),(1264,7969961829223145652376),(1271,139104396075177),(1277,117658348617751),(1279,106690101873919229694304270),(1291,113809252556943),(1297,129207784562827),(1301,1008927827197239452),(1305,1058459721684623494),(1309,129206509478030),(1310,129206509478086),(1326,2398328957001978265617),(1327,113812943519879),(1332,9335137988668561154249),(1340,139103322202328),(1346,120410953375858),(1347,134154512908402),(1351,100949106358957323512569887),(1354,1819489987075645487),(1360,37222278560231238344995998789048336520),(1376,76473081472792229632860314),(1378,131955220553809),(1379,118211392708743),(1380,1139531116342476954),(1389,1040450824827379878),(1393,31131758528153741401669642),(1394,76473561110659443088392348),(1396,128107534688406),(1404,11806425149670160719904),(1430,9187460452737296728210),(1437,2064602),(1442,9150688561780017922200),(1448,127007485730951),(1449,129207314800775),(1452,1121530463808970936),(1453,1139539912234213546),(1454,1085496716705767594),(1456,1085496717511073962),(1465,1823983689688825871),(1478,1121530463137374361),(1483,132506654736553),(1486,7416383835288028430476),(1487,10551947454772330766350),(1491,75264635291046463315312792),(1492,136905372278929),(1493,10551893420373096783894),(1498,9335110971468507898056),(1499,139104395591853),(1506,37783396393906147640672288),(1507,132506654679185),(1508,132504641413265),(1516,1008911880251703329),(1532,9335169526511208923336),(1548,1067482319538479302),(1566,11807033183448947097632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1df2013c23100b1 0xa7202ac001002e 0x1ae2c080eb174e 0xb041c581f5172d) (w 0x4040806b054a 0x1b3c46887228167 0x2cc4de86d700ea 0x2eac11d860d0c72)) (q (w 0x1544fd87130102 0x1d63888bd90036 0x5c56280390e2d 0x96438e87250e32) (w 0x20403b80010e3e 0x19e420781028073 0x1c6400b876d0e2e 0x137c46482510e4a))) (q (q (w 0x154c04080770002 0x10f422f848680ef 0x5c39180130e2e 0x1c6438e87250d9e) (w 0x401c8077137a 0x6c38984df0102 0xe603a871117b2 0x19bc155820502bd)) (q (w 0x4c306881d0c6e 0x1c4c367871902e2 0x27ec392871d04e2 0x6c26f80750072) (w 0x4e3888bd90102 0x1c5201cc01b00a9 0x4c01c871300f6 0x1a1440840138de2)))) (q (q (q (w 0x11f4266872307b6 0x1df424c81430d22 0x3430786650d9e 0x1b2c00080811756) (w 0x4c00d87110e26 0x8401c89fb0e2a 0x21e4270400d8de2 0x42c0817313a6)) (q (w 0x360c2800c8027 0x42c0808f00f9 0x107451e8b2c8037 0x30c03683ef010e) (w 0xe600080c50102 0x1a540ee811313c1 0x34a01cc0010072 0x306203ac59f0b3a))) (q (q (w 0x12d41a085db0692 0x15f457281df16b6 0x1f74062872300ea 0x19c0a040778002) (w 0x148c293823d0bc2 0x1dc0be815d0402 0x1ee00080c50102 0x15d42be80750e45)) (q (w 0x2437840758002 0x1ec08a8131158e 0x20438f807500ee 0x187407640098072) (w 0x15b42b885df01be 0x6f203ac00103ca 0x14cc5638061081a 0x1d4511852b02b2))))) (q (q (q (q (w 0x183400481dd0332 0x1c643cc86390f46 0x18f441380c30c76 0x1c7c12c8039187a) (w 0x26f438880810002 0xd02004c00d0072 0x8045ad88710122 0x2040bd8067047a)) (q (w 0x1f7421f89e080c3 0x18e43d1806107c6 0x2438882590d1a 0x20438f8039137a) (w 0x1c0a004c001001a 0x19c15288e50d1a 0xdcc32083c70ec2 0x1c230866b012e))) (q (q (w 0xf6c05e83ff082e 0x44fd87150102 0x21419740078856 0x1534003869503ba) (w 0x1f04169807d121e 0x24388800d0002 0x269c0d18160800f 0x1a9c11a8bb50696)) (q (w 0x404084d70ebe 0x18ec3cc82648073 0x2ea03ac38b00c3 0x8d40ac81cf06b2) (w 0x135c01c821f1446 0x26f403a40398002 0xe40408711000e 0x1a32003c009001a)))) (q (q (q (w 0x1c7c4de871100c2 0x24003801b00c3 0x1e00680390102 0xac19781df16b9) (w 0x2ba2004c0010a72 0x14543e6818700da 0x2601c80090a72 0x1b4c3a1846d0e81)) (q (w 0x24fc391401b8dea 0x1c5436b801b0a72 0x12bc0e0401b937a 0x1de426485151362) (w 0x240ce866d0036 0xe400380830a72 0x6e02a8007801a 0x2b6c13e84fb12d1))) (q (q (w 0x1ac16081ef0532 0xae000803b001a 0x1c4437880e90e3d 0xeb416f83c500ce) (w 0xcb443c89270c32 0x27ec2c0802b020e 0x1c04080010036 0xa34391402b801a)) (q (w 0x204367871f0e32 0xac4fd87110002 0x88444f40558036 0x2b6c44d80d7078e) (w 0x324232833b0696 0xac02a86670956 0x1c00680010102 0x10ac133402b8036)))))) (q (q (q (q (q (w 0x173403882c10532 0x56c3f388890932 0x1d442b981e5017a 0x27ec38a803b0b02) (w 0x34015800709b2 0xac030801b0002 0x572015c01b0102 0x8a45a880b5045e)) (q (w 0x297435a8ba90582 0x1402d81050e22 0x2d64152800d0102 0x1a5202ac0010b02) (w 0x175c1ff87b703ba 0x1bc402a8a6908c2 0x1c0fd801309fe 0xac000801b13f6))) (q (q (w 0x66c0584055801a 0x16e00083410e8a 0x16c2a282070fcd 0x4cc36740618ff6) (w 0x33c03080718de2 0x154015871508c6 0x6da03ac00d0036 0xd2c41283c703f2)) (q (w 0x177c0ee8a8680ef 0x1dc2328b4507fe 0x1de425580c90496 0x4040805500ea) (w 0xac006801b000e 0x1ac48682c080ab 0x6c0008013041a 0x1c02a84d90056)))) (q (q (q (w 0x2f2411d86a88027 0x297439186b5127e 0x2fe438886f10102 0x136401589fb0416) (w 0x44de8055000e 0x1c4009801b0dae 0x922035c01b0e2a 0x5f409c8859019a)) (q (w 0xf1c04f81c100c6 0x92c3d2822106da 0x82c24c88f708ca 0x1de426c801b14f2) (w 0x4003806b086a 0xac0098055001a 0x2f62003c0070efa 0x5aa003c0070142))) (q (q (w 0x2d4c005401389ae 0x6e1c7800503ee 0x1b2c006802b8002 0x1c59d400d800e) (w 0x1e0218185001a 0x2bc40383ab12a5 0x4f4003844f051e 0x14a006c00109ae)) (q (w 0x4f400680ad0026 0x426b80810f82 0x7410b8158801b 0x426b8a850cfe) (w 0x164c0cd86a680a7 0x2b140b488d480ab 0x1ff438f82710e26 0x4dc1a187190e46))))) (q (q (q (q (w 0x16c4d381cf03e6 0xe411a88dd043e 0x426b86f10102 0xdaa02dc0530e2a) (w 0x1c943fe871f04b2 0x16c38886e50e32 0xd02031c0530102 0x1540408999034a)) (q (w 0x1c7a035c00109ae 0xa4c35984fd0c62 0x265c27a8095035e 0xd4c4d3813703a2) (w 0xe541c4800b0682 0x1b0409c83f10322 0x53c02d80630026 0x14c0d6805500d6))) (q (q (w 0x404084d7001a 0x15041974053800e 0x217c14c88510452 0x54c02ac0070002) (w 0x26fa02dc0070002 0x113c542885d042e 0xba031c001000e 0x124400a402f8946)) (q (w 0x1c9438f82710e26 0x20437887110e32 0x56000801b00b6 0x8f2038c2170015) (w 0x19ac05285f900ce 0xcc15180f50202 0x59c2d183db0766 0x22d423f81cf04a2)))) (q (q (q (w 0x2c0c985630abe 0x4bc0cc81cb03be 0x2d8411381f70402 0x10ac22a853b0712) (w 0x2040158001000e 0x230a03ac0630e2a 0x160c15280370f1a 0xde0008007034e)) (q (w 0x1ad203bc5490255 0x26c19280770022 0x3cc04082ed006e 0x46000800710be) (w 0x205435a83d108f5 0xafc0e7804f0456 0x1b9409c802f0372 0x1c9413883450022))) (q (q (w 0x1c4438c87130e36 0x1c5403a885f0de2 0x16c00a802b00c6 0x14c00380010102) (w 0x2b1418287148023 0x1c4c38d827104b2 0x1c6400b87230e3e 0x14c00080810e22)) (q (w 0x56000801b0022 0x1d4c07384430145 0x2a1407082170016 0x7a015c0070002) (w 0x7ac33c85ed0436 0xab415488390fd6 0x2042e485390362 0x7e23585190002))))))) (q (q (q (q (q (q (w 0x206c33c85cf0275 0x5ba017cbc50982 0x19bc30a86ab008e 0x80c41d40378cf2) (w 0x17442f885f3152a 0x10e41cd829111d6 0xbc15682a9006e 0x36406d801f0e4a)) (q (w 0x1c4c38d8271008a 0x1c4438c87230ffa 0x20401587150de2 0x44029846b0a32) (w 0x46000801b002a 0x9c412c8ac50609 0x1c8c38f87130e36 0x2cea00ac7110e32))) (q (q (w 0x7e00080110f82 0x1c64389818d0e3d 0x47c0ed84830e22 0x1542278455121e) (w 0x7c00380010102 0x7c0088b3a803f 0x20740e982b0803f 0x3cc04088210fa6)) (q (w 0x4bc49d402b800e 0x1b1404c800b0682 0x426b801d0486 0x2b143ef8028803b) (w 0x1c4c38b82710ffa 0x1bc400880810e32 0x7401c85c90e22 0x4459d871f003e)))) (q (q (q (w 0x2b143f58108803b 0x1f4a014c2590e26 0x9643b6881d004a 0x24c1f28a32804b) (w 0x912017c007032a 0x22440aa80378446 0x11bc09081c70686 0xaa40b68057078e)) (q (w 0x1ff434c82b7055a 0x1bc51d802f0e2a 0x940338073115a 0x9642e485190002) (w 0x9639187190102 0x48427181d501b9 0x1db43c28687024a 0x60400380f30102))) (q (q (w 0x6d42698b5b0402 0x420881270a26 0xbe068871b000e 0x1a8c1cd84850511) (w 0xd0c01b404f8cf2 0x2dcc1e38155038e 0x1db457c806700de 0xf5c1ea804f0c82)) (q (w 0x1a6411b82ad0552 0x1c543fe80d901b6 0x13dc0148025005e 0x1c6438b871b0e46) (w 0x1464000871104b2 0x7c00e80810022 0x1c7c59d86f10b92 0x27bc114401d8022))))) (q (q (q (q (w 0x7e29c8001065e 0x9600080390259 0x19ac547847104b5 0x1c5404e876d0cba) (w 0x1c4c38d801f009a 0x9438b808104e2 0x73c10d82248053 0x27bc44882ad0552)) (q (w 0x5f42f08483127e 0x172400086e5027e 0x28ac2f0402f8a72 0x12244bc82df09d6) (w 0x9429c802f0292 0x243fe87170e32 0xa43918839003e 0x7c00885390e22))) (q (q (w 0x4459d86f1003a 0x4006808a8013 0x11c00d8712801b 0xbb4015865d086e) (w 0x22b4372825700d2 0x1c94001871b0d6a 0x146400080810e22 0x1764235800d0b2e)) (q (w 0x1c54004805b000e 0x6ec35a400d80c6 0x1b9408e82ed086e 0x1c4438b87250006) (w 0x20422d800d00aa 0x158a006c009000e 0x20429c817f0236 0x46003878f0002)))) (q (q (q (w 0x126400080790991 0xf4c182401d807e 0x1c6c35a871f0e26 0x58c00e82930e46) (w 0x7f401f87110022 0x1e3c0c584990e2a 0x1c07980010102 0x1542008c00d0012)) (q (w 0x744100869b0392 0x96417688091076 0xc38f82710dca 0x1ac00987110e4a) (w 0x24000808109ae 0x1c2009c011001a 0x11142248a850112 0x11a00ec0070002))) (q (q (w 0x1a431a84370cba 0x1b9417685d90d6a 0xc38d82710e26 0x11ac00380810e4a) (w 0x1c4400e87150036 0x146400080110026 0x10401840118012 0x13ac0ea818306c6)) (q (w 0x1c7c11f85fb0c46 0x17fc31681c70bd6 0xba417282ad02ea 0x2a43c286970c22) (w 0x95c0348b9f086e 0x17243c786b5115a 0x1c8c28c800701e6 0x1b9408e80810e36)))))) (q (q (q (q (q (w 0x1c4438b8b3b0006 0x400680110116 0xe01086f10012 0x11545c684a10539) (w 0x401d800f0b02 0x22d422a4009800e 0x15b42b8819b1212 0x1b2a006c001000e)) (q (w 0x3404640098012 0x712004c00900ba 0x514085802d142e 0x11744ef834d006a) (w 0x140e6806d041e 0x17c0f280b70e26 0x1c943a8857302b6 0x1c4400380810b6a))) (q (q (w 0x136409e871d0e32 0x3638f80010006 0x1b2c0be84a50f6d 0x360008003001a) (w 0x1bb422e850b101d 0x1b2c00380010ae6 0xc00484d9001a 0x622004c0030efa)) (q (w 0x1c7c12c827113fe 0x3e44981a8801b 0x19e43b680671051 0x964126800b001e) (w 0x1c5400680050e3e 0x2043918001002e 0xc00080170ffa 0x1df400487190e22)))) (q (q (q (w 0xf4278400b8006 0x1eb45db81ce801b 0x147c07b400f978e 0x46138871307a2) (w 0x18456085010019 0x3c35a82570022 0x8ec0cd81dd0806 0x1c5438e8081011a)) (q (w 0x1c440058001002e 0xc00487230e32 0x1b2a005c0030efa 0x4a2005c00b0006) (w 0x96c13689630ce2 0x64571400d8e2a 0x1834129837f0c72 0x5bc054881f0dca))) (q (q (w 0x2e72007c1150272 0x2b2424080510096 0x3c3d68011905e 0xf6c23d83d10d6a) (w 0x1c743888007001a 0x541a282710ffa 0x1c64389804501b2 0x2c38d80090e46)) (q (w 0x400b87150102 0x2b8a006c0030476 0x5bc1df82530092 0x19ac30786570eda) (w 0x1c541a2825b04da 0x1e141bf860a801f 0x4540084013903e 0xf4435a87ad0026))))) (q (q (q (q (w 0x20dc00783db08f6 0x1c0e9800d0552 0x54138871d0e22 0x11406c80db068a) (w 0x2439187190e26 0x1c54040800b0e36 0xc11d8001002e 0x13d43d68564801b)) (q (w 0x1c4422984e50d6a 0x1c4c1a287fd0e46 0x1c5400480150e36 0x40058081002e) (w 0x3e00680030476 0x196c273851d077d 0x904315862f0d02 0x3c15682a9106e))) (q (q (w 0xc38e8711001a 0x36406d834504e2 0x1c8c38c8713008a 0x204005871b0012) (w 0x3600080170e2a 0x4541a687e70e89 0xf6c03688b1005a 0x297c564400f8002)) (q (w 0x45415b816c8023 0x6bc03240118022 0x7b40e480a70156 0xcc04080f90046) (w 0x3c0084013800e 0x462b78058801f 0xd0200ac7fb0002 0x5442483830416)))) (q (q (q (w 0x3c068802d069a 0x1ad450b80330026 0x1c04084f70efe 0x1c6c391871909b2) (w 0x93400b87fd0e2a 0x14000808d02b2 0x85405b8aa0801f 0x143c2b281f50022)) (q (w 0xe6c241824b039e 0xd435a80690cf2 0x82c30e8bf900fe 0x9340ac800f0e3e) (w 0x1364003808d0476 0x1c4400180810016 0x1c5400487230e32 0x340028001002e))) (q (w 0x1df2002c0030d96 0x8437880050006 0x424c8026800b 0x14001824d011a) (w 0xc36580030efa 0x43030a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h61 h91 h95 h104 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1023,(R u98 Z2148 98),Z3397⟩,⟨Z334,Z1280,(R (R Z2328 u111 111) u125 125),Z3787⟩,⟨Z604,Z1539,Z2679,Z3976⟩,⟨Z781,(R Z1877 u33 33),Z2992,Z4163⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1089 18),Z2211,Z3496⟩,⟨Z391,(R u82 Z1334 82),Z2363,Z3861⟩,⟨Z631,Z1617,Z2732,(R (R Z4047 u27 27) u91 91)⟩,⟨Z797,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z797⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1155 u31 31) u55 55),Z2252,Z3619⟩,⟨(R u65 Z449 65),(R Z1441 u91 91),(R (R Z2458 u47 47) u64 64),Z3912⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z4069⟩,⟨Z824,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 (R u61 Z3138 61) 63),Z824⟩⟩,⟨⟨Z293,Z1202,Z2271,Z3706⟩,⟨Z542,Z1503,(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨Z721,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z4124⟩,⟨Z970,Z2091,(R (R Z3227 u125 125) u128 128),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1039,(R u98 Z2158 98),Z3439⟩,⟨Z342,(R u18 Z1303 18),Z2333,Z3794⟩,⟨Z612,Z1545,Z2683,(R (R Z4017 u27 27) u91 91)⟩,⟨Z785,Z1886,Z2998,Z785⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R Z403 u104 104),Z1407,Z2368,Z3870⟩,⟨Z643,(R u95 Z1634 95),(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨Z810,(R u34 Z1923 34),(R (R Z3118 u123 123) u128 128),Z810⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1160 95),Z2256,Z3639⟩,⟨Z497,(R u61 Z1457 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3917⟩,⟨Z671,Z1777,Z2795,Z4075⟩,⟨(R u82 Z906 82),Z2013,Z3177,(R u82 Z906 82)⟩⟩,⟨⟨Z308,Z1218,Z2275,Z3722⟩,⟨Z551,Z1514,Z2623,Z3949⟩,⟨Z735,(R u34 Z1813 34),Z2912,Z4132⟩,⟨(R u18 Z983 18),Z2100,Z3319,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1058,Z2170,Z3464⟩,⟨Z374,(R u82 Z1319 82),Z2344,Z3829⟩,⟨Z616,(R u127 (R u95 Z1583 95) 127),Z2693,(R (R Z4035 u27 27) u91 91)⟩,⟨Z789,Z1893,(R Z3013 u114 114),Z789⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1119 82),Z2230,Z3543⟩,⟨(R u1 Z411 1),(R Z1418 u27 27),Z2374,Z3897⟩,⟨Z650,(R u95 Z1640 95),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨Z816,(R u98 Z1948 98),(R Z3123 u128 128),Z816⟩⟩,⟨⟨(R u65 Z233 65),Z1182,Z2261,Z3661⟩,⟨Z512,(R u95 Z1476 95),(R (R Z2487 u104 104) u128 128),Z3924⟩,⟨Z705,Z1781,(R Z2805 u114 114),Z4108⟩,⟨Z917,Z2020,(R u61 Z3187 61),Z917⟩⟩,⟨⟨Z315,Z1225,(R u61 Z2293 61),Z3760⟩,⟨(R Z564 u91 91),Z1529,(R (R Z2645 u119 119) u123 123),(R (R Z3964 u27 27) u91 91)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),Z2958,Z4139⟩,⟨(R u82 Z999 82),Z2109,Z3327,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1072 u81 81),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z382,(R u82 Z1328 82),Z2358,Z3848⟩,⟨Z620,(R u127 (R u95 Z1595 95) 127),Z2700,(R (R Z4041 u27 27) u91 91)⟩,⟨Z793,(R Z1901 u97 97),Z3091,Z793⟩⟩,⟨⟨Z185,Z1129,Z2240,Z3614⟩,⟨(R u65 Z441 65),Z1437,Z2381,Z3903⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z4063⟩,⟨Z820,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z820⟩⟩,⟨⟨Z247,Z1191,Z2267,Z3684⟩,⟨Z525,(R u95 Z1485 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3931⟩,⟨Z716,Z1791,(R (R Z2883 u55 55) u64 64),Z4115⟩,⟨Z953,Z2031,Z3223,Z953⟩⟩,⟨⟨Z328,Z1229,Z2311,Z3764⟩,⟨Z593,Z1534,Z2664,Z3970⟩,⟨Z777,(R Z1850 u104 104),(R Z2963 u125 125),Z4157⟩,⟨(R u82 Z1009 82),Z2117,Z3339,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1026,(R u98 Z2151 98),Z3399⟩,⟨Z335,(R (R Z1282 u81 81) u91 91),Z2329,Z3789⟩,⟨Z605,Z1540,Z2680,Z3977⟩,⟨Z782,Z1880,Z2994,Z4164⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨Z400,Z1337,Z2364,Z3864⟩,⟨Z632,(R (R Z1629 u31 31) u64 64),Z2733,(R (R Z4048 u27 27) u91 91)⟩,⟨Z805,(R u34 Z1916 34),Z3111,Z805⟩⟩,⟨⟨(R u1 Z205 1),Z1156,Z2253,Z3620⟩,⟨(R u65 Z450 65),(R Z1442 u91 91),(R (R Z2459 u47 47) u64 64),Z3913⟩,⟨Z664,Z1746,Z2789,Z4070⟩,⟨Z826,(R (R Z2006 u104 104) u111 111),(R u63 (R u61 Z3139 61) 63),Z826⟩⟩,⟨⟨(R Z296 u66 66),Z1212,Z2272,Z3716⟩,⟨Z543,Z1504,(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨Z722,Z1799,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4128⟩,⟨(R u18 Z972 18),Z2093,(R Z3229 u128 128),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1048 u17 17),(R u98 Z2160 98),Z3445⟩,⟨Z344,(R u18 Z1305 18),Z2341,Z3800⟩,⟨Z613,Z1546,Z2690,Z4019⟩,⟨Z786,Z1887,Z3001,Z786⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2223,Z3539⟩,⟨(R Z404 u104 104),Z1411,Z2369,Z3881⟩,⟨Z645,(R u95 Z1635 95),(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨Z812,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z812⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1166 95),Z2257,Z3641⟩,⟨Z498,(R u61 Z1467 61),(R (R Z2484 u111 111) u128 128),Z3918⟩,⟨Z677,Z1778,Z2799,Z4077⟩,⟨(R u82 Z907 82),Z2014,(R u61 Z3182 61),(R u82 Z907 82)⟩⟩,⟨⟨Z309,Z1222,Z2276,Z3724⟩,⟨Z556,Z1515,(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨(R Z746 u47 47),(R u34 Z1814 34),Z2946,Z4135⟩,⟨(R u18 Z985 18),Z2102,Z3321,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1065,Z2179,Z3465⟩,⟨Z377,(R u82 Z1322 82),Z2345,Z3830⟩,⟨Z617,(R u127 (R u95 Z1588 95) 127),(R Z2696 u114 114),(R (R Z4038 u27 27) u91 91)⟩,⟨Z790,Z1894,(R Z3015 u114 114),Z790⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2233,Z3582⟩,⟨(R u1 Z417 1),Z1432,Z2375,Z3900⟩,⟨Z651,Z1644,Z2753,Z4060⟩,⟨Z817,(R u98 Z1949 98),(R u63 (R u61 Z3125 61) 63),Z817⟩⟩,⟨⟨(R u65 Z237 65),Z1184,Z2262,Z3670⟩,⟨Z513,Z1478,Z2488,Z3925⟩,⟨Z706,Z1782,Z2859,Z4110⟩,⟨Z924,Z2021,Z3220,Z924⟩⟩,⟨⟨Z317,Z1226,(R u61 Z2295 61),Z3761⟩,⟨Z565,Z1530,(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨(R u95 Z756 95),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4140⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3328,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1076,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z384,(R u82 Z1329 82),Z2359,Z3854⟩,⟨Z621,(R u127 (R u95 Z1599 95) 127),(R u61 Z2709 61),(R (R Z4044 u27 27) u91 91)⟩,⟨Z794,(R Z1903 u97 97),(R (R Z3092 u59 59) u64 64),Z794⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1151 u31 31) u55 55),Z2241,Z3616⟩,⟨(R u65 Z443 65),Z1438,Z2435,Z3906⟩,⟨Z657,(R u98 Z1735 98),Z2782,Z4064⟩,⟨Z821,(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z821⟩⟩,⟨⟨Z275,Z1192,Z2268,Z3686⟩,⟨Z530,(R u95 Z1487 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3934⟩,⟨Z718,Z1792,(R (R Z2884 u55 55) u64 64),Z4119⟩,⟨Z962,Z2064,(R (R Z3224 u125 125) u128 128),Z962⟩⟩,⟨⟨Z330,Z1230,(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z594,Z1535,(R Z2670 u50 50),Z3971⟩,⟨Z778,Z1852,(R (R Z2964 u123 123) u125 125),Z4159⟩,⟨(R u82 Z1010 82),(R u34 Z2128 34),Z3357,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1027,(R u98 Z2154 98),Z3424⟩,⟨Z336,Z1288,Z2330,Z3791⟩,⟨Z607,Z1541,Z2681,Z3979⟩,⟨Z783,Z1881,Z2995,Z4166⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3506⟩,⟨(R Z401 u104 104),Z1394,Z2365,Z3866⟩,⟨Z633,(R (R Z1630 u31 31) u64 64),Z2736,(R (R Z4049 u27 27) u91 91)⟩,⟨Z807,(R u34 Z1917 34),Z3112,Z807⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1157 95),Z2254,Z3632⟩,⟨(R u65 Z452 65),Z1447,(R (R Z2460 u47 47) u64 64),Z3914⟩,⟨Z665,Z1763,Z2793,Z4073⟩,⟨Z827,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R u61 Z3140 61) 63),Z827⟩⟩,⟨⟨(R Z298 u66 66),Z1215,Z2273,Z3719⟩,⟨Z545,Z1512,(R (R Z2619 u55 55) u59 59),(R (R Z3944 u27 27) u91 91)⟩,⟨Z723,(R u34 Z1803 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4130⟩,⟨(R u18 Z973 18),Z2094,Z3317,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨Z88,Z1053,(R u98 Z2161 98),Z3460⟩,⟨Z345,(R u18 Z1308 18),Z2342,Z3813⟩,⟨Z614,Z1547,Z2691,Z4030⟩,⟨Z787,Z1888,Z3003,Z787⟩⟩,⟨⟨Z139,(R u82 Z1114 82),Z2224,Z3540⟩,⟨(R Z405 u104 104),Z1412,Z2370,Z3895⟩,⟨Z646,(R u95 Z1637 95),(R (R Z2750 u119 119) u125 125),Z4055⟩,⟨Z813,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z813⟩⟩,⟨⟨(R u65 Z231 65),Z1167,Z2258,Z3642⟩,⟨(R Z509 u66 66),(R u95 Z1474 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3919⟩,⟨Z701,Z1779,(R Z2802 u114 114),Z4078⟩,⟨(R u82 Z910 82),Z2016,(R u61 Z3183 61),(R u82 Z910 82)⟩⟩,⟨⟨Z310,Z1223,(R u61 Z2282 61),Z3756⟩,⟨(R Z559 u91 91),Z1516,(R (R Z2642 u119 119) u123 123),Z3952⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),Z2947,Z4136⟩,⟨(R u82 Z997 82),Z2103,Z3324,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z378,(R u82 Z1323 82),Z2356,Z3831⟩,⟨Z618,(R u127 (R u95 Z1589 95) 127),(R Z2697 u114 114),(R (R Z4039 u27 27) u91 91)⟩,⟨Z791,Z1898,(R Z3017 u114 114),Z791⟩⟩,⟨⟨Z176,(R u82 Z1121 82),Z2235,Z3602⟩,⟨(R u1 Z421 1),Z1433,Z2377,(R (R Z3901 u27 27) u91 91)⟩,⟨Z652,(R Z1658 u128 128),Z2755,Z4061⟩,⟨Z818,(R u98 Z1950 98),(R u63 (R u61 Z3126 61) 63),Z818⟩⟩,⟨⟨(R u65 Z238 65),Z1187,Z2265,Z3680⟩,⟨Z517,Z1479,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3928⟩,⟨Z714,Z1789,(R (R Z2880 u55 55) u64 64),Z4112⟩,⟨Z936,Z2025,Z3221,Z936⟩⟩,⟨⟨Z318,Z1227,Z2307,Z3762⟩,⟨Z588,Z1532,Z2647,Z3966⟩,⟨(R u95 Z758 95),(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z4154⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3335,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1081 18),Z2198,Z3493⟩,⟨Z385,(R u82 Z1331 82),Z2361,Z3858⟩,⟨Z622,(R u95 (R Z1600 u91 91) 95),(R u61 Z2717 61),(R (R Z4045 u27 27) u91 91)⟩,⟨Z795,Z1905,(R (R Z3093 u59 59) u64 64),Z795⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1153 u31 31) u55 55),Z2242,Z3617⟩,⟨(R u65 Z446 65),Z1439,(R (R Z2456 u47 47) u64 64),Z3908⟩,⟨Z659,(R u98 Z1736 98),Z2783,Z4067⟩,⟨Z822,(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z822⟩⟩,⟨⟨Z287,Z1196,Z2269,Z3688⟩,⟨(R Z536 u27 27),(R Z1498 u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3935⟩,⟨Z719,(R Z1794 u97 97),Z2898,Z4120⟩,⟨(R (R Z964 u81 81) u91 91),Z2068,(R (R Z3225 u125 125) u128 128),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z331,Z1231,(R (R Z2325 u111 111) u125 125),Z3774⟩,⟨Z597,Z1536,(R Z2671 u50 50),Z3972⟩,⟨Z779,Z1866,Z2965,Z4160⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3359,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1038,(R u98 Z2157 98),Z3434⟩,⟨Z341,(R u18 Z1299 18),Z2332,Z3792⟩,⟨Z608,Z1542,Z2682,Z3980⟩,⟨Z784,Z1882,Z2997,Z4167⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨(R Z402 u104 104),Z1406,Z2367,Z3868⟩,⟨Z634,(R (R Z1631 u31 31) u64 64),Z2745,Z4050⟩,⟨Z808,(R u34 Z1922 34),Z3113,Z808⟩⟩,⟨⟨(R u1 Z211 1),Z1158,Z2255,Z3635⟩,⟨Z486,(R u61 Z1456 61),Z2474,Z3916⟩,⟨Z666,(R Z1770 u33 33),Z2794,Z4074⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u61 Z3149 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z300,Z1217,Z2274,Z3721⟩,⟨Z547,Z1513,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z724,(R u34 Z1811 34),(R (R Z2911 u104 104) u128 128),Z4131⟩,⟨(R u18 Z982 18),Z2096,Z3318,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1057,(R u98 Z2163 98),Z3463⟩,⟨Z347,(R u82 Z1316 82),Z2343,Z3826⟩,⟨Z615,Z1548,Z2692,(R (R Z4034 u27 27) u91 91)⟩,⟨Z788,Z1892,Z3004,Z788⟩⟩,⟨⟨Z141,(R u82 Z1115 82),Z2229,Z3542⟩,⟨Z406,Z1413,Z2371,Z3896⟩,⟨Z648,(R u95 Z1638 95),(R Z2751 u125 125),Z4056⟩,⟨Z814,(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),Z814⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1172 95),Z2259,Z3649⟩,⟨(R Z510 u66 66),(R u95 Z1475 95),(R (R (R Z2486 u104 104) u111 111) u128 128),(R (R Z3923 u27 27) u91 91)⟩,⟨Z702,Z1780,(R Z2804 u114 114),Z4105⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2019,(R u61 Z3184 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z314,Z1224,(R u61 Z2286 61),Z3758⟩,⟨(R Z562 u91 91),Z1525,(R Z2644 u123 123),Z3955⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),Z2948,Z4137⟩,⟨(R u82 Z998 82),Z2106,Z3325,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1070 u81 81),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z380,(R u82 Z1325 82),Z2357,Z3832⟩,⟨Z619,(R u127 (R u95 Z1594 95) 127),(R Z2699 u114 114),(R (R Z4040 u27 27) u91 91)⟩,⟨Z792,(R Z1900 u97 97),Z3071,Z792⟩⟩,⟨⟨Z184,Z1126,Z2236,Z3613⟩,⟨(R u65 Z440 65),Z1436,Z2380,Z3902⟩,⟨Z653,(R u34 Z1723 34),(R Z2778 u50 50),Z4062⟩,⟨Z819,Z1958,(R u63 (R u61 Z3127 61) 63),Z819⟩⟩,⟨⟨(R u65 Z239 65),Z1190,Z2266,Z3683⟩,⟨Z519,(R u95 Z1484 95),Z2525,Z3929⟩,⟨Z715,Z1790,(R (R Z2881 u55 55) u64 64),Z4113⟩,⟨(R (R Z941 u17 17) u27 27),Z2028,Z3222,(R (R Z941 u17 17) u27 27)⟩⟩,⟨⟨Z320,Z1228,Z2309,Z3763⟩,⟨Z590,Z1533,Z2652,Z3969⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),Z3337,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1087 18),Z2200,Z3495⟩,⟨Z387,(R u82 Z1332 82),Z2362,Z3860⟩,⟨Z630,Z1606,(R u61 Z2720 61),(R (R Z4046 u27 27) u91 91)⟩,⟨Z796,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z796⟩⟩,⟨⟨Z194,(R (R Z1154 u31 31) u55 55),Z2250,Z3618⟩,⟨(R u65 Z447 65),Z1440,(R Z2457 u47 47),Z3909⟩,⟨Z660,(R u98 Z1739 98),Z2787,Z4068⟩,⟨Z823,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z823⟩⟩,⟨⟨Z288,Z1199,Z2270,Z3697⟩,⟨Z539,Z1500,Z2594,Z3936⟩,⟨Z720,(R Z1795 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4122⟩,⟨(R (R Z965 u81 81) u91 91),(R Z2089 u33 33),(R (R Z3226 u125 125) u128 128),(R (R Z965 u81 81) u91 91)⟩⟩,⟨⟨Z333,Z1268,(R (R Z2326 u111 111) u125 125),Z3784⟩,⟨Z599,Z1538,Z2678,Z3975⟩,⟨Z780,Z1868,(R Z2990 u50 50),Z4161⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),Z3395,(R u82 Z1012 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
