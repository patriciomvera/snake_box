import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s878853 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1026937276964864194) (lf 3195139) (lf 9518817198302440800262)) (node (lf 88521223397517) (lf 132505178579089) (lf 3449251) (lf 88521223397517)) (node (lf 11879686315) (lf 123709890863261) (lf 15033810990) (lf 11879686315)) (node (lf 136901614297269) (lf 8855504637150434525356) (lf 1835222) (lf 136901614297269))) (node (node (lf 13355835527) (lf 15638012103) (lf 3522863) (lf 13355835527)) (node (lf 1466531) (lf 8929206032956583854226) (lf 14362476560) (lf 1466531)) (node (lf 62125695688749) (lf 8634112179769926238370) (lf 126456051843126) (lf 62125695688749)) (node (lf 102816351084699) (lf 1657386792527921232) (lf 16913219708) (lf 102816351084699))) (node (node (lf 113809185431691) (lf 8634004080183119200394) (lf 3211591) (lf 113809185431691)) (node (lf 56628003266567) (lf 136903762043093) (lf 126454038577176) (lf 56628003266567)) (node (lf 32439284424723) (lf 1044962122311188646) (lf 13087801408) (lf 32439284424723)) (node (lf 139100906021037) (lf 2007157) (lf 131956831289446) (lf 139100906021037))) (node (node (lf 450585) (lf 14027448519) (lf 3539307) (lf 450585)) (node (lf 15637881001) (lf 120960977617050) (lf 1597603) (lf 15637881001)) (node (lf 16443187381) (lf 59930565173291) (lf 1876163) (lf 16443187381)) (node (lf 106115489988768) (lf 136905641107641) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1597575) (lf 113812943986823) (lf 3416479) (lf 1597575)) (node (lf 8117414157133615890572) (lf 8855378520966094717072) (lf 3219847) (lf 8117414157133615890572)) (node (lf 11879686285) (lf 8265136760400524181660) (lf 128654538260526) (lf 11879686285)) (node (lf 136901614297241) (lf 1974503) (lf 15705227370) (lf 136901614297241))) (node (node (lf 900812294652502150) (lf 15638143177) (lf 3359035) (lf 900812294652502150)) (node (lf 1482921) (lf 14832836821) (lf 133050571571216) (lf 1482921)) (node (lf 62126769446929) (lf 860261) (lf 136351656640566) (lf 62126769446929)) (node (lf 102816283967642) (lf 16175145169) (lf 15705309290) (lf 102816283967642))) (node (node (lf 113811198697607) (lf 14027432139) (lf 3162467) (lf 113811198697607)) (node (lf 100617059360903) (lf 136903762043081) (lf 136349643374616) (lf 100617059360903)) (node (lf 102816619585683) (lf 62129454243881) (lf 15033958464) (lf 102816619585683)) (node (lf 106115557073053) (lf 136905641320661) (lf 131957099724906) (lf 106115557073053))) (node (node (lf 120407060603027) (lf 13893165199) (lf 3457393) (lf 120407060603027)) (node (lf 32438747488267) (lf 123709890978005) (lf 1786019) (lf 32438747488267)) (node (lf 31339772796967) (lf 1630361895557480490) (lf 16643981379) (lf 31339772796967)) (node (lf 811075) (lf 136905573990584) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 118211393151111) (lf 3391773) (lf 1335443)) (node (lf 123705863905425) (lf 118211795902611) (lf 3441021) (lf 123705863905425)) (node (lf 26941189349415) (lf 123709823844560) (lf 138550143057966) (lf 26941189349415)) (node (lf 1531963) (lf 1925327) (lf 16913186940) (lf 1531963))) (node (node (lf 10403029131) (lf 1486229663507824650) (lf 3350935) (lf 10403029131)) (node (lf 1876149) (lf 16443416725) (lf 102264782405656) (lf 1876149)) (node (lf 106114751733905) (lf 2007269) (lf 13825949754) (lf 106114751733905)) (node (lf 35738222026781) (lf 1666395641519816754) (lf 16913268860) (lf 35738222026781))) (node (node (lf 10403094675) (lf 15906513101) (lf 3424615) (lf 10403094675)) (node (lf 3825541159) (lf 136904298930377) (lf 14631010332) (lf 3825541159)) (node (lf 8929061900174174208146) (lf 136904835915945) (lf 131954281152576) (lf 8929061900174174208146)) (node (lf 1581121) (lf 139104933028021) (lf 133057014022256) (lf 1581121))) (node (node (lf 120409073868947) (lf 114912858316945) (lf 3391859) (lf 120409073868947)) (node (lf 102815948431499) (lf 139103053766869) (lf 15704809578) (lf 102815948431499)) (node (lf 12349530278) (lf 62129722712109) (lf 1876174) (lf 12349530278)) (node (lf 1859779) (lf 1711436585663037500) (lf 1859779) (lf 1859779)))) (node (node (node (lf 581639) (lf 1646665) (lf 3359023) (lf 581639)) (node (lf 352291) (lf 120410953375891) (lf 95667175669776) (lf 352291)) (node (lf 166029410254886) (lf 1859683) (lf 13825916982) (lf 166029410254886)) (node (lf 172627352576042) (lf 1695919) (lf 15705260138) (lf 172627352576042))) (node (node (lf 13624369291) (lf 120410282221707) (lf 3473729) (lf 13624369291)) (node (lf 56628003282983) (lf 14497276102) (lf 14362542104) (lf 56628003282983)) (node (lf 8855234388183685070992) (lf 1612345848116068390) (lf 131953878499386) (lf 8855234388183685070992)) (node (lf 106115557187765) (lf 134156727894226) (lf 16242221170) (lf 106115557187765))) (node (node (lf 46732801187861) (lf 15906480269) (lf 3359083) (lf 46732801187861)) (node (lf 15637749927) (lf 121510733439179) (lf 11678277678) (lf 15637749927)) (node (lf 12416622771) (lf 8855486620552901755048) (lf 1753283) (lf 12416622771)) (node (lf 175926222979120) (lf 1693419988130267224) (lf 138554706460786) (lf 175926222979120))) (node (node (lf 981886983818403986) (lf 132506252353743) (lf 3252619) (lf 981886983818403986)) (node (lf 6862972516324592599178) (lf 139103053766813) (lf 13087653934) (lf 6862972516324592599178)) (node (lf 66524816023607) (lf 139104396091597) (lf 16242032754) (lf 66524816023607)) (node (lf 1876169) (lf 139104597409980) (lf 1876169) (lf 1876169))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 3227907) (lf 1138823)) (node (lf 103914654638235) (lf 132506252353737) (lf 3473785) (lf 103914654638235)) (node (lf 12684992683) (lf 139103322218653) (lf 11677769774) (lf 12684992683)) (node (lf 106115288719529) (lf 9298226494919463764140) (lf 1753189) (lf 106115288719529))) (node (node (lf 13356032135) (lf 13490512009) (lf 3359031) (lf 13356032135)) (node (lf 1859747) (lf 14564368595) (lf 14630912016) (lf 1859747)) (node (lf 35737416622097) (lf 8929260084949279064226) (lf 128655075131446) (lf 35737416622097)) (node (lf 103366643826858) (lf 1657386792527921200) (lf 1835109) (lf 103366643826858))) (node (node (lf 113809185431687) (lf 8634058123378647646346) (lf 3342663) (lf 113809185431687)) (node (lf 100617059377319) (lf 123709622509769) (lf 128653061865496) (lf 100617059377319)) (node (lf 63225878470707) (lf 1908841) (lf 13825998912) (lf 63225878470707)) (node (lf 139100906021021) (lf 68727597867123) (lf 133056342933606) (lf 139100906021021))) (node (node (lf 119309428072601) (lf 13893198023) (lf 3375473) (lf 119309428072601)) (node (lf 1400875) (lf 120960977551514) (lf 1687715) (lf 1400875)) (node (lf 16443220149) (lf 1630362445917470794) (lf 15436636262) (lf 16443220149)) (node (lf 106115221553312) (lf 136904835801273) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1204363) (lf 127008023060679) (lf 3482023) (lf 1204363)) (node (lf 123705863938201) (lf 1728595) (lf 3375485) (lf 123705863938201)) (node (lf 15906349229) (lf 123709890961617) (lf 131953073193006) (lf 15906349229)) (node (lf 136902151184553) (lf 1974479) (lf 16107880560) (lf 136902151184553))) (node (node (lf 5033271307) (lf 14564270217) (lf 3391803) (lf 5033271307)) (node (lf 1876137) (lf 16443449557) (lf 136349106503696) (lf 1876137)) (node (lf 106114751766673) (lf 1876195) (lf 138550679928886) (lf 106114751766673)) (node (lf 1548349) (lf 1085497268139327664) (lf 16107962480) (lf 1548349))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 3342691) (lf 7674566190327676371080)) (node (lf 127005875298439) (lf 136903762043033) (lf 138548666662936) (lf 127005875298439)) (node (lf 133603213631667) (lf 66527500754985) (lf 15369502784) (lf 133603213631667)) (node (lf 139101174472877) (lf 139104664576213) (lf 133056611369066) (lf 139101174472877))) (node (node (lf 102814874558603) (lf 936862535504150670) (lf 3482023) (lf 102814874558603)) (node (lf 58827831894059) (lf 123709890977997) (lf 1835043) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 1062978719843958954) (lf 1753294) (lf 1396146674501828646)) (node (lf 1630403) (lf 136904768684216) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 127008023044231) (lf 3178789) (lf 1597587)) (node (lf 123708011454617) (lf 133605361361107) (lf 3473789) (lf 123708011454617)) (node (lf 1360113478899417126) (lf 123709823844512) (lf 102266795671606) (lf 1360113478899417126)) (node (lf 33539064487979) (lf 1925295) (lf 1835226) (lf 33539064487979))) (node (node (lf 10403045515) (lf 120410416455883) (lf 3375425) (lf 10403045515)) (node (lf 1026919682631073954) (lf 119311441748167) (lf 105563317338136) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 57731273482279) (lf 14362820666) (lf 132504104607913)) (node (lf 68723839311931) (lf 1666395641519685682) (lf 15436914790) (lf 68723839311931))) (node (node (lf 12013756563) (lf 14027432077) (lf 3457383) (lf 12013756563)) (node (lf 11879653543) (lf 123709622395033) (lf 15033663516) (lf 11879653543)) (node (lf 4094074931) (lf 136905372803273) (lf 136352327729216) (lf 4094074931)) (node (lf 1441187618913452080) (lf 9150688575524852891828) (lf 136355548954736) (lf 1441187618913452080))) (node (node (lf 120409073868939) (lf 123709085573321) (lf 3424627) (lf 120409073868939)) (node (lf 129205167038635) (lf 121510733455517) (lf 16107462768) (lf 129205167038635)) (node (lf 12282380454) (lf 139104396091627) (lf 15436726374) (lf 12282380454)) (node (lf 11953940565911115726914) (lf 1711436585662906428) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 11208302727) (lf 7047159881) (lf 3408175) (lf 11208302727)) (node (lf 811043) (lf 133605092909203) (lf 100065222246416) (lf 811043)) (node (lf 11879702695) (lf 63229100089443) (lf 14362787894) (lf 11879702695)) (node (lf 172627285393450) (lf 1080992568866095278) (lf 16107913328) (lf 172627285393450))) (node (node (lf 13624500363) (lf 129207314800843) (lf 3522881) (lf 13624500363)) (node (lf 56628540153895) (lf 14430126278) (lf 14630977560) (lf 56628540153895)) (node (lf 1466419) (lf 128108608413863) (lf 133053390143546) (lf 1466419)) (node (lf 106115557187757) (lf 134156727894194) (lf 16644874360) (lf 106115557187757))) (node (node (lf 954862087250813074) (lf 8707854109071898132620) (lf 3391851) (lf 954862087250813074)) (node (lf 12416589993) (lf 121510733439131) (lf 12215148598) (lf 12416589993)) (node (lf 12685058227) (lf 9150634525732254580904) (lf 1786051) (lf 12685058227)) (node (lf 106115288670369) (lf 1693419988130267192) (lf 138555109113976) (lf 106115288670369))) (node (node (lf 981886983818403978) (lf 123709085573265) (lf 3375481) (lf 981886983818403978)) (node (lf 8633913991695816810658) (lf 139103322218709) (lf 13825851438) (lf 8633913991695816810658)) (node (lf 66524279136281) (lf 132507057627309) (lf 16644685944) (lf 66524279136281)) (node (lf 1745101) (lf 139104597278908) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204359) (lf 1468213065706651654) (lf 3326211) (lf 1204359)) (node (lf 121506840682651) (lf 123709085524113) (lf 3539321) (lf 121506840682651)) (node (lf 15906218155) (lf 139103053717661) (lf 15369355310) (lf 15906218155)) (node (lf 136902151184567) (lf 9298240007367613317292) (lf 1876182) (lf 136902151184567))) (node (node (lf 891803995215036551) (lf 14564335817) (lf 3408183) (lf 891803995215036551)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 15033565200) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 8929278099347788546210) (lf 131953610063926) (lf 62126769446959)) (node (lf 103366643826842) (lf 1657386792527724592) (lf 1876192) (lf 103366643826842))) (node (node (lf 113811198713999) (lf 1679437) (lf 3195211) (lf 113811198713999)) (node (lf 100616656707719) (lf 136904298930391) (lf 131951596797976) (lf 100616656707719)) (node (lf 102816619602099) (lf 66528037642343) (lf 14362869824) (lf 102816619602099)) (node (lf 106115557138589) (lf 68727329415253) (lf 136354877866086) (lf 106115557138589))) (node (node (lf 972878684850651272) (lf 113813078204559) (lf 3408241) (lf 972878684850651272)) (node (lf 32438747504683) (lf 120410617757850) (lf 1753123) (lf 32438747504683)) (node (lf 16443154581) (lf 1630362445917470762) (lf 15705071722) (lf 16443154581)) (node (lf 581699) (lf 136905574121688) (lf 581699) (lf 581699)))) (node (node (node (lf 1335435) (lf 118210990497927) (lf 3547567) (lf 1335435)) (node (lf 123705863938193) (lf 120410953392339) (lf 3391869) (lf 123705863938193)) (node (lf 15906218125) (lf 123709890961569) (lf 133052584837166) (lf 15906218125)) (node (lf 136901614182553) (lf 1974447) (lf 16242098290) (lf 136901614182553))) (node (node (lf 5033517067) (lf 8560262142083443769480) (lf 3473723) (lf 5033517067)) (node (lf 1482925) (lf 14564368533) (lf 138548129792016) (lf 1482925)) (node (lf 132504104607917) (lf 1908965) (lf 105565599039546) (lf 132504104607917)) (node (lf 35738222026805) (lf 1990771) (lf 16242180210) (lf 35738222026805))) (node (node (lf 7674638247921714299016) (lf 15906480331) (lf 3359079) (lf 7674638247921714299016)) (node (lf 8486285992611741450374) (lf 136904298930389) (lf 13825703964) (lf 8486285992611741450374)) (node (lf 133602945163411) (lf 108807456308923179341512744) (lf 126456722931776) (lf 133602945163411)) (node (lf 139101174472861) (lf 139104664576181) (lf 136355146301546) (lf 139101174472861))) (node (node (lf 120407060603019) (lf 1712209) (lf 3539313) (lf 120407060603019)) (node (lf 58827026554891) (lf 139103322218715) (lf 1835171) (lf 58827026554891)) (node (lf 101167352135846) (lf 1941613) (lf 1786062) (lf 101167352135846)) (node (lf 1663171) (lf 2072701) (lf 1663171) (lf 1663171)))) (node (node (node (lf 873787397950750854) (lf 8486430125394151096454) (lf 3326245) (lf 873787397950750854)) (node (lf 123708011454609) (lf 120410819158163) (lf 3539325) (lf 123708011454609)) (node (lf 166029477404714) (lf 123709823778976) (lf 105565330604086) (lf 166029477404714)) (node (lf 1414163272303001642) (lf 1892559) (lf 1876186) (lf 1414163272303001642))) (node (node (lf 11476787339) (lf 113813212455051) (lf 3408193) (lf 11476787339)) (node (lf 1368103) (lf 118761685926086) (lf 13087473688) (lf 1368103)) (node (lf 132503030800529) (lf 1612345848116297798) (lf 14631256122) (lf 132503030800529)) (node (lf 68723570860061) (lf 1666395090623021106) (lf 15705350250) (lf 68723570860061))) (node (node (lf 14161240211) (lf 15906611405) (lf 3539303) (lf 14161240211)) (node (lf 12416524455) (lf 136904298930329) (lf 133051376877596) (lf 12416524455)) (node (lf 7852171315) (lf 132506789159081) (lf 1687747) (lf 7852171315)) (node (lf 175926223011896) (lf 9298262528114529304756) (lf 138554572243056) (lf 175926223011896))) (node (node (lf 837755303000948874) (lf 132505178595529) (lf 3473779) (lf 837755303000948874)) (node (lf 129205167055019) (lf 139103053766861) (lf 16643981347) (lf 129205167055019)) (node (lf 1515577) (lf 139104127639757) (lf 15705161834) (lf 1515577)) (node (lf 1679561) (lf 1711436585126035516) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355786375) (lf 14027399367) (lf 3440943) (lf 13355786375)) (node (lf 1368227) (lf 133605361344659) (lf 105562780467216) (lf 1368227)) (node (lf 792729753094504590) (lf 106994141352965631956762658) (lf 14631223350) (lf 792729753094504590)) (node (lf 103916399648923) (lf 1974385) (lf 16242131058) (lf 103916399648923))) (node (node (lf 95118293049483) (lf 120410416439435) (lf 3195205) (lf 95118293049483)) (node (lf 30239724199943) (lf 1777753) (lf 15033630744) (lf 30239724199943)) (node (lf 32439284441139) (lf 15504007367) (lf 136351925076026) (lf 32439284441139)) (node (lf 139101174472891) (lf 134156727763122) (lf 16913309820) (lf 139101174472891))) (node (node (lf 954862087519248530) (lf 114912858300615) (lf 3441003) (lf 954862087519248530)) (node (lf 11879653513) (lf 120410684874907) (lf 12483584058) (lf 11879653513)) (node (lf 16443154611) (lf 9150666052578913616040) (lf 1835075) (lf 16443154611)) (node (lf 106115490054320) (lf 1693419988130136120) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 981886983751221386) (lf 132506252353741) (lf 3408249) (lf 981886983751221386)) (node (lf 8633859947400709554314) (lf 123709890928797) (lf 14362722350) (lf 8633859947400709554314)) (node (lf 66524816023577) (lf 139104127393965) (lf 16913121404) (lf 66524816023577)) (node (lf 1876173) (lf 139104060407996) (lf 1876173) (lf 1876173))))) (node (node (node (node (lf 1335431) (lf 118211393167559) (lf 3350935) (lf 1335431)) (node (lf 8117414155484147122316) (lf 132506252353681) (lf 3187075) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 139103053652125) (lf 126455514972206) (lf 12685025453)) (node (lf 136901614297257) (lf 1974507) (lf 15436791910) (lf 136901614297257))) (node (node (lf 92919001325703) (lf 15638077641) (lf 3424567) (lf 92919001325703)) (node (lf 1417385) (lf 16443416787) (lf 131951059927056) (lf 1417385)) (node (lf 62125695688721) (lf 827491) (lf 133053121708086) (lf 62125695688721)) (node (lf 103366643761306) (lf 1657386792259289136) (lf 15436873830) (lf 103366643761306))) (node (node (lf 113811198697611) (lf 7315497035) (lf 3244363) (lf 113811198697611)) (node (lf 127005875314855) (lf 123709622509721) (lf 133051108442136) (lf 127005875314855)) (node (lf 133602945179827) (lf 62129454243913) (lf 14631305280) (lf 133602945179827)) (node (lf 139101174472885) (lf 139104933028083) (lf 138553901154406) (lf 139101174472885))) (node (node (lf 102814874558611) (lf 13893197967) (lf 3441009) (lf 102814874558611)) (node (lf 58827026571307) (lf 1810525) (lf 1753251) (lf 58827026571307)) (node (lf 1499191) (lf 1630362445917274154) (lf 16107724912) (lf 1499191)) (node (lf 614467) (lf 136905574121656) (lf 614467) (lf 614467)))) (node (node (node (lf 1597579) (lf 127008023109831) (lf 3383707) (lf 1597579)) (node (lf 123708011454621) (lf 133605092925651) (lf 3416479) (lf 123708011454621)) (node (lf 1433647) (lf 123709622460577) (lf 136351119769646) (lf 1433647)) (node (lf 9150449853405299277976) (lf 1925351) (lf 16644751480) (lf 9150449853405299277976))) (node (node (lf 9597722763) (lf 1663051) (lf 3522875) (lf 9597722763)) (node (lf 1876141) (lf 16443482325) (lf 10939990040) (lf 1876141)) (node (lf 132503030833297) (lf 1941733) (lf 13087752250) (lf 132503030833297)) (node (lf 35738222026797) (lf 1666395641519816786) (lf 16644833400) (lf 35738222026797))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 3408231) (lf 7674638256168252850316)) (node (lf 3288670247) (lf 123709622493337) (lf 14362574876) (lf 3288670247)) (node (lf 8929043885775664726162) (lf 136904835915977) (lf 128655746220096) (lf 8929043885775664726162)) (node (lf 139100905906333) (lf 139104933028053) (lf 138554169589866) (lf 139100905906333))) (node (node (lf 120409073885339) (lf 123709085573325) (lf 3359091) (lf 120409073885339)) (node (lf 90067113590792198824411146) (lf 123709890977949) (lf 15436374118) (lf 90067113590792198824411146)) (node (lf 12349530290) (lf 68727060930667) (lf 1835214) (lf 12349530290)) (node (lf 1728707) (lf 1711436585663037532) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1105927) (lf 8486466154191170060422) (lf 3162411) (lf 1105927)) (node (lf 864779649611399312) (lf 133605361377491) (lf 3383707) (lf 864779649611399312)) (node (lf 166029477404710) (lf 123709555343520) (lf 13087719478) (lf 166029477404710)) (node (lf 172627352576050) (lf 1892527) (lf 15436824678) (lf 172627352576050))) (node (node (lf 11476885643) (lf 129207314784459) (lf 3440961) (lf 11476885643)) (node (lf 30239724216359) (lf 14497276114) (lf 13825671192) (lf 30239724216359)) (node (lf 7084346957107568115856) (lf 1612345848116297766) (lf 15033909306) (lf 7084346957107568115856)) (node (lf 68723839311901) (lf 134706483585203) (lf 16108003440) (lf 68723839311901))) (node (node (lf 14161436819) (lf 14832738445) (lf 3342697) (lf 14161436819)) (node (lf 11342766217) (lf 9150562459341049888920) (lf 138548935098396) (lf 11342766217)) (node (lf 4094107701) (lf 136904835670185) (lf 1753155) (lf 4094107701)) (node (lf 175926223011888) (lf 9298276040562678857908) (lf 136355683172466) (lf 175926223011888))) (node (node (lf 981870491076804746) (lf 114912858284177) (lf 3539315) (lf 981870491076804746)) (node (lf 129205167022219) (lf 121510733389981) (lf 105564793733166) (lf 129205167022219)) (node (lf 35737953558553) (lf 130307900154029) (lf 16107815024) (lf 35737953558553)) (node (lf 1745097) (lf 139104597410012) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208351879) (lf 14564270279) (lf 3457327) (lf 11208351879)) (node (lf 1400995) (lf 8929188018558074372242) (lf 13825605648) (lf 1400995)) (node (lf 1450033) (lf 106994141370980030466244642) (lf 15033876534) (lf 1450033)) (node (lf 103916399583387) (lf 62129722695729) (lf 16644784248) (lf 103916399583387))) (node (node (lf 112711552835723) (lf 129207314768011) (lf 3342661) (lf 112711552835723)) (node (lf 56628540203047) (lf 123709622509781) (lf 15369175064) (lf 56628540203047)) (node (lf 63225475784723) (lf 15504007335) (lf 138550948364346) (lf 63225475784723)) (node (lf 139100906021045) (lf 133605831098546) (lf 128658296356966) (lf 139100906021045))) (node (node (lf 204819) (lf 14027448523) (lf 3457387) (lf 204819)) (node (lf 15637815465) (lf 120960977617098) (lf 12886237248) (lf 15637815465)) (node (lf 12685090997) (lf 1925227) (lf 1835203) (lf 12685090997)) (node (lf 106115490054304) (lf 1693419987324829752) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1279072873654419468) (lf 123709085556881) (lf 3424633) (lf 1279072873654419468)) (node (lf 4094009387) (lf 139103322218701) (lf 14631157806) (lf 4094009387)) (node (lf 106115288719541) (lf 9298240007368016167084) (lf 1786070) (lf 106115288719541)) (node (lf 1876181) (lf 3162371) (lf 1876181) (lf 1876181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14022eec2970569 0x13da2efc4a5024e 0x12722f0c1270252 0x12662f08499024a) (w 0xad224ec2250401 0x12641d345e18406 0x113624b844c8bc7 0x16ba2f2c4810839)) (q (w 0x10ca2f3c5a7068a 0x103421d45e9892e 0x11fa2f5c1d90877 0x17be21b85ed8902) (w 0x11fe23f848108cd 0x10622f8c12903b1 0x17d623d85f3892e 0x11ea2fbc34507b1))) (q (q (w 0xd142fb8335089a 0x17ee24b84288bf3 0x1062229c40b08a5 0x4640ec85e98bd2) (w 0x17fe11d82de8bfb 0x52300c2490939 0x81c1088201046a 0x181624b84628c07)) (q (w 0x68a303c5f308c5 0xd142f146098296 0x182e07581148bc7 0xf5a306c17902d5) (w 0x6c014460f82c2 0x87411282b88037 0xf7c23f83a28c23 0x18561b783450c27)))) (q (q (q (w 0x65430bc5fb0865 0xa8c300461983aa 0xb8c1708313062a 0x187616583ea8c37) (w 0x187e2ac84e70029 0x52310c40f0915 0x10aa311c06900da 0x188c29a4625891e)) (q (w 0x5226ec52f09ba 0x1ac274c55b09d2 0x19e26e806f00ce 0x1ae2a084df0029) (w 0x1376276855f0029 0xbec276c2730401 0x14be189831705fe 0xc52276c2eb09d9))) (q (q (w 0xb3c10082ff04de 0x8022adc52f05a6 0xb8a17fc2ff05f6 0x107a311c2f50466) (w 0x10e408b841f8816 0x103c20c81168c4f 0x1ec00580788c53 0x150c1cc84f680f3)) (q (w 0x13de137820080f7 0xb7a315c54b0a86 0x108a316c1ed03de 0x17bc1ee4423892e) (w 0xcbc19883f68c5f 0xc5416f86010c63 0x136c00a463385da 0x103421044db8a2e))))) (q (q (q (q (w 0x163a28bc1170843 0x18d62a2851b02f2 0x123231bc2f50401 0x139c059448d891e) (w 0xcc41fc44e78b0a 0x101c20a4639865e 0xf1c1f44407814a 0xa6415b441585aa)) (q (w 0x27405081728c77 0x7ac0f782ba8c7b 0x190631284248c7f 0xc52213c5e5084d) (w 0x7ac10b45e58496 0x190e11e82de842f 0x135e0d981b109ad 0x52322c3450671))) (q (q (w 0x5226cc4d909f2 0x5231ec63f0c7a 0x16a2271c55509c6 0xee22aac5ad0636) (w 0x332323c32b0662 0x5140d1409d813a 0xcc41f340cd8372 0x102c2344649865a)) (q (w 0x193624b84588c97 0x11fc1ef464f88f6 0x3ac0cc46518742 0x76232ac1b50ca7) (w 0x196609186578c4e 0x11ca32dc6070745 0x181422c465d8902 0x125e24b846e88b3)))) (q (q (q (w 0x9209bc0db026d 0x2fc32c46058422 0x1986326848a8cbf 0x68a331c49708c5) (w 0x19960d580e30276 0xfcc237c62108dd 0xdbc1a286508c43 0xfbc246847c8ca3)) (q (w 0x10cc0ea466787b6 0x19ae30b81968cd3 0x4209848707fd 0x123c23843ff814a) (w 0x19b624b847a88e3 0x6cc08a85e903ad 0x1234232466f8246 0x19ce1e183b28ce3))) (q (q (w 0x10ac33ac48f0835 0x5dc0bc84c88cef 0x185e30b81988cf3 0x14f629e80eb0a1d) (w 0x10ba33dc0bf0231 0x6d4268440d881a 0x28c1958322885f 0x19f62fd848a8647)) (q (w 0xf7a33fc1a90a6d 0x102c21c4681868a 0x164c11d856e8d07 0x1a1e1e083f68d0b) (w 0x764234c68308d1 0x1a262fa83de8d07 0xb7c178c2f10c6d 0x177c32d81148c6f)))))) (q (q (q (q (q (w 0xaac1e9468b8a02 0x1a3e03882e08d1b 0x117a320c6410329 0x1a46216846b88d6) (w 0xff41fb816307a5 0x1a560a181968d27 0xd9234bc48f08b5 0xa7a348c1990d22)) (q (w 0x60c0ee4699854e 0x1a7618d83688d37 0x10240d5842b0331 0x11cc240845c8d3f) (w 0x181e303811488e7 0x45422dc67508b5 0xf0c2be467586d2 0x13b617484ec8d43))) (q (q (w 0xc42351c313062e 0x48c25346a584f2 0x43c09286a78a16 0x1a9e24c86a68d53) (w 0x154a1fac36f07e9 0xafc10046ab82f6 0x1ab615d82b7040e 0x8f411980150532)) (q (w 0x137c2a585410a8e 0xae2357c5430a8a 0x1ace16186b1840e 0x151a357c6af0a91) (w 0xa8c16182010466 0x8c35ac2b90576 0x152c2a086af0a8a 0x1522357c5430a92)))) (q (q (q (w 0x150413586110c56 0xaec151801f0d5e 0x150c2a280230572 0x1ae61b783a48d6f) (w 0x45a228c48108a1 0x9cc31544818cb6 0xb8a315c5430a82 0x81c100865b85d6)) (q (w 0xb0c11646bb851a 0xbac06c80d70402 0x11c1ca82e3013a 0x11e14686bb04d6) (w 0xcc13582b30621 0x1ac315804705b6 0x152c2a08299051a 0xbac10040478a86))) (q (q (w 0x1aee17582de845b 0x15242a380470d5a 0x150435786b70a86 0xaea023c5450a96) (w 0xaa410046af8046 0x7c011826a8d6f 0x1afe35985428d7b 0x1b0615f82c30401)) (q (w 0x5d40bd81710a29 0x1b0e10882ba8a2b 0x802362c6ad0a91 0xc4415c8249043a) (w 0xae411586048d8f 0xa64301820100d6 0x137c2a58541051a 0x15043628233047a))))) (q (q (q (q (w 0x150c11980470a96 0x109e213811289bf 0x1512168c2d10401 0xf7226fc54709be) (w 0x4ec0b946038cda 0x150435a85448c0b 0x152426f82650a96 0x137e053818e84cb)) (q (w 0xeca132c2650a85 0x1ad61e183dd0cda 0x994315826b0a85 0x454075852c8d8b) (w 0x25c24c841900de 0x1ac23d8043081e 0x15442a780330d02 0xe2c1c882e30a2a))) (q (q (w 0xe542a6807b0732 0xa6402383150a86 0x1b142a984b3057a 0x99415c82c7058a) (w 0xb7c146862b051a 0x151c2a4854504ca 0x1ee1528200808f 0x152436082eb0a8d)) (q (w 0x11c2a585410572 0x5841ea40478a8a 0x15120b0c3e507d6 0xba417582010d7e) (w 0x10662a3854b0a82 0xe8c089833306c9 0x102c231841b08be 0x10ac216840f0812)))) (q (q (q (w 0x6d41b781990852 0xacc2a2433381d6 0x99420c831105be 0x1212023c547008e) (w 0xa3435642658a2e 0x151c2a1862b04de 0x11c2a585410a8a 0x4ec0d440478a92)) (q (w 0x97612e82b48813 0xf92205c42308c5 0xfbc207c3430782 0x1066231848b0746) (w 0xf941f480e106b1 0x10ae09383328853 0x1a0222fc27309ed 0x27227bc0bf04ca))) (q (q (w 0x5cc28ac16f01aa 0x12d425780148a2f 0x14b613082b4895f 0x15061cb83930641) (w 0x4f609e814107fd 0x1a42141c2830401 0x52c0b943ff81d6 0xc5c12783128a87)) (q (w 0x90c12f85e48a8f 0x52c0d442438722 0x15360dd81a68a97 0x153e18a82250625) (w 0xc822a9c2ab07ed 0x8dc17143218656 0xabc1dc45e585ea 0x75a315c29305c2))))))) (q (q (q (q (q (q (w 0xbb41fd46bf8cd6 0xb9412582e08d8b 0x14c0ce80748d93 0x1b360a583be8d97) (w 0x1b3e04a827f0629 0xb8416f80390481 0x1b4e0db81d48da3 0x1b560ae83b707a5)) (q (w 0xe0a317c62f03a9 0xdbc1b1438384aa 0x7411180288daf 0xb4c1678200803b) (w 0x88e16682d08053 0x272141c27d0505 0x10fc0f942cd81a6 0x4360868088859f))) (q (q (w 0xe82168c0930ab5 0x1b4a169c5f708fe 0xaf415a443f8876 0x1b6616284288da7) (w 0xc4236dc2c50621 0x13ea36ec25504a2 0xa3c27e46df8722 0x1b8e1a283348dc3)) (q (w 0xd6235dc2370d75 0x1b960b880d981b2 0xee41df815d07ad 0x1ba603982e48dcf) (w 0xad2375c2fb07ed 0x6141f4420f841e 0xc8e0f883228ddb 0xc8200dc0d70035)))) (q (q (q (w 0x2840a840d78146 0xc8619883d282a3 0xc921e9c33107a9 0x2840a743258146) (w 0xa860f782a0829f 0x3ea07cc09f01f1 0x27c07e40fb813e 0xa7e0f7829e81fb)) (q (w 0x183a10ac1eb0429 0xcc41eb43d58662 0xe06197838087af 0x1802120c1ed0481) (w 0xcb41ac460183da 0xd76196835c86b3 0xdfa1c2c32f0709 0xcb41ad437f865e))) (q (q (w 0x7460e886a686b7 0x1a32307c1ef0d31 0x28c2a0468d8662 0x150619886d48147) (w 0x8c2194c3290699 0x26407741e783ce 0x7960f2820481df 0xc7a102c09b0639)) (q (w 0x18fc356409b8136 0xc7620280008463 0x218fc4010001 0x104c05240018806) (w 0x7ce21e81f2814b 0x11221a6c48f0821 0x121c20b4401890e 0x101624484448807))))) (q (q (q (q (w 0x7ca18fc489063d 0x11e400041f38912 0xc76218831c8003 0x5204fc09f0029) (w 0x13bc00a40a18142 0x104e27980148823 0x2ca00ac4f10029 0x340594007800e)) (q (w 0x4600880b2801b 0x812059c4e10165 0x7a404d420583d2 0x7a619382048137) (w 0x35a04dc3270135 0xcac192420583e2 0x28e19580a2864b 0x2ca193c2a70a81))) (q (q (w 0x158c20840b38ac2 0x10462b384128657 0x90a00ac5650029 0xea41f2424383da) (w 0x104e12f83108753 0xee416f86d10556 0x80427f829305d2 0x1b7c27c80d70a0a)) (q (w 0x3400380a0882f 0x10f601b80fc8863 0x3f2222c0050a2d 0x75a081c1a50206) (w 0x20c03a44498876 0x141437383fd033a 0x13f223cc3bf00a6 0x92418a84790db6)))) (q (q (q (w 0x1b2416f8239049a 0xbac0fd84f901ae 0x35c14b84fc81af 0x35e20b84ff0dbe) (w 0x105e1dd82a7077d 0x11e61fd810b0701 0x83c27e44878dd6 0x123e15f84fc8913)) (q (w 0x35c27d86e10912 0x35e27c85050402 0x9fc244c08d0629 0x17bc1ef44e18602) (w 0x6f41fe44ef83b2 0x52c081854a89e3 0x13ce12482de8207 0x13ea2a0c2130575))) (q (q (w 0x13f414b82df0466 0x35e06b84ff05d6 0xff22a5c2a707f5 0xf041d7456186da) (w 0x159612f82de8ac7 0xc6c2fb864f0dad 0xa3415b45678786 0x193e13683148bdf)) (q (w 0x123c27f85ef09f9 0x123e27c85050402 0xb7a23cc47907ed 0xe9a27cc28b045e) (w 0x1112282c1d908d2 0x58c190444580ae 0x80234cc3f707fa 0x154a182c305060e)))))) (q (q (q (q (q (w 0xfba183c6990552 0xf341dd455386de 0x154e1e18552879b 0x1a9e039823f05c5) (w 0x1ab60d481c101f9 0xae236ac1bd034d 0x56c0a746df8426 0x802370c1a9034e)) (q (w 0x15414f46eb841a 0xa0c18a46ef85c6 0xbdc17982008de3 0x1bce0c281dc85e7) (w 0x5cc0b8815902a1 0xb2416082008deb 0x1bde15781608583 0x1276154824f0939))) (q (q (w 0xd4e0fb835302c1 0xb7a37cc3d307d1 0xcec0b846ef8dde 0x6cc0eb433b8572) (w 0xf440c083e68df7 0xf440df83fa8303 0xff40cf836a87a3 0x67e11b85e506ea)) (q (w 0x67c1bac38f0645 0x7dc1138160833f 0x29420180ee8bcb 0x100e0a4817281df) (w 0xd4437ec18707d5 0x92412586da86a3 0xd6405483d28dff 0xa7614e83be8e03)))) (q (q (q (w 0x4be1bd812f0755 0x1c0e12a824d05bd 0x1bba382c1bb03b9 0x17fa383c5ff0546) (w 0x8cc37747098546 0x7dc1e784288e17 0x10c02084d88e1b 0x1c26154870889b3)) (q (w 0xb821f9c3c307e5 0x2ec19b406780ce 0x5a41ed40bb8696 0xd2e14d82b682d3) (w 0xeca03dc24b00f5 0xde434c424b8782 0x1b941f3437983f6 0x7ec1c046e5830e))) (q (q (w 0x1c4613782228e1f 0x1c4e1f382ab07a5 0x1ae238ac2c70571 0x17a408a446988d2) (w 0x6cc30b86fa8e2f 0xc0417e82008e33 0xa8c1dc42fd8622 0x8ec383471b8556)) (q (w 0x8b6154822c8e0f 0xaa6171805505bd 0x77a38ec27b0629 0x37400e41c5838a) (w 0x13ba00ec04b009e 0x136a025c125068a 0x452027c0430082 0x181428f40dd824e))))) (q (q (q (q (w 0x13be0b9851e89b7 0x45c1da80bf09b5 0x11b42318421092e 0xffe0da83fe89b7) (w 0x6d432a867d07e9 0xfec32e85628c0b 0x9aa2b1c1ab08ba 0x45a32ec2110086)) (q (w 0x114419b467d816a 0x1bdc1f2471f88ba 0x58438084288def 0x198e33183a08e03) (w 0x15ba33ec4210cf9 0x10241da47218722 0x19be075866e8813 0x14dc039807109b9))) (q (q (w 0xb9c17984d30c0a 0x18dc17282df0b62 0xaec361820704c6 0x157c2c985810b4a) (w 0xe64280838b0b56 0xbce2b783910b52 0x16c231bc04109b9 0x1c8e1b6836f060e)) (q (w 0x1c962fb866d075d 0x19742ef84db0745 0x42c1c082510d7a 0xf0c2d8869907f6) (w 0x179c39187250782 0x16b4146828b0b5e 0x140416e839d057a 0xe442aa85a90732)))) (q (q (q (w 0x16042c982f3052e 0x1c962b783950b4e 0x62c28f865f008d 0x5d40af8007030e) (w 0x136c1d1834307ce 0x1af432e84a50bbe 0xfec1b6825106fa 0xb742d6828b07ee)) (q (w 0xe442aa83990a02 0x169c2c982f3052e 0x1694160856f072a 0x61e2c087250abe) (w 0x79c223805f0001 0xd8c1b2800181da 0xe6428084eb0aba 0xa5c1c885550b52))) (q (q (w 0x169c2c0859305e6 0x11d4235856f072a 0x6f40eb804680bf 0x194c29b418b8356) (w 0xe7c1fe81ab0316 0xe64280805f06da 0x10ec2b783910b52 0x147a0c5c477081a)) (q (w 0xcdc05a80bf02e2 0xebc23a84530316 0xa2c0c383c107c2 0x15541cc85010b5a) (w 0x164c17982970722 0x5c2b783950b4e 0x157c2d282c1048a 0x160439282cb097a)))))))) (q (q (q (q (q (q (q (w 0xcdc0888364830f 0x192c229846b0746 0x2d405f84ee8317 0xe6428083950b4e) (w 0x9b432e439f8ade 0x118c1d183a10bbe 0x4ec1cf8337089a 0xa2c0c58475076a)) (q (w 0x16a41cc85010b5a 0xbcc14b83910aaa 0xe542d385810b26 0x116c08943e18ade) (w 0x101c09080e706ca 0x5541e2839f059e 0x17c1da83af0276 0xdbc1f08349068e))) (q (q (w 0x91425e81870b62 0x5c39282c10596 0x168c2af855d0b4a 0xb742d6828b09d6) (w 0x15542d483990a02 0x164c17982970722 0x15bc1ca85a70b02 0x106c34f83fc80bf)) (q (w 0x177c19981150b62 0x3ac100825104e2 0x9ac29b84d3044a 0x1374019807300da) (w 0x169c28085a900be 0x16941ca83990722 0xa3414c855f0ade 0xbcc16e85810566)))) (q (q (q (w 0x1a14171405f8b26 0xe542b741218b26 0x15bc13382e282ab 0x1c7a0c3c05f0b26) (w 0x1c8c0128363016a 0xb0426e822b0bce 0x8bc119823d0402 0x169c2aa818705c6)) (q (w 0x17c09085a902aa 0xa642af856f0b4a 0xacc2c9828d052e 0x16aa012c2f30b02) (w 0x15bc012805f8716 0x1ae40758606804b 0x1604358856e8243 0x1a442b185b082ab))) (q (q (w 0xdb407583ff06ca 0x1b412d853709a6 0x84426e803100e6 0x16b414c828b0572) (w 0x15540aa82010a02 0x169c1c885a9052e 0x15bc1cc82e3072a 0x1604179828d004a)) (q (w 0xc62af85a50b26 0x15bc01882610571 0x802018c0250b02 0x9401882330d62) (w 0xa342af856f0b4a 0x962c0859305e6 0x140407586e10a6d 0xa5c14c856f0732))))) (q (q (q (q (w 0xbcc01282db0b02 0xf92018c0e30b26 0xf041a185e70582 0x11c422883af066e) (w 0x188c33d841b083a 0x16b4145855f0b4a 0xe2c2d582db052e 0x169c1cc8501017e)) (q (w 0xbcc012856f072a 0x4620aac5810b26 0xdbc1b284610842 0x59c01881550b62) (w 0x140405f838b0b56 0x15bc1ca85a70732 0x5541c885a882ab 0xb0415c41558ade))) (q (q (w 0xbcc16d86230bce 0x16942c982f1040e 0x16042b780250abe 0x4ec33f41678b56) (w 0x61e1da80e301d6 0x113c21084710232 0x16b4145833708aa 0x15542d4802505b6)) (q (w 0x164c17982970e42 0xe7a08cc5a70b02 0x113c23883b50276 0x1c842aa85ad0516) (w 0x16042c982f3052e 0x112423b422b8b4e 0x6ac0de83b5008e 0x101c18f81a7027e)))) (q (q (q (w 0x39c07681110a6e 0x168c2ae80e301d6 0xb6c2d6828b09d6 0xa5c39085550b52) (w 0x942c9858105e6 0x39e2d380c10172 0xa642b780430c6d 0x10e2c0859305e6)) (q (w 0xd34015805900fd 0x106c0f381f3080e 0x45433a824706e2 0x39c02185df0d16) (w 0x7942208443080a 0x2e4060822b066a 0x16ac28081670232 0x134c135838b0732))) (q (q (w 0xbc417c8219040e 0x13ac2d1855d0b4a 0x1c842aa85a905ce 0xe542d382970abe) (w 0xbcc01282d90ade 0x14da015c5810b26 0x38c07584750812 0x16b4145868b0316)) (q (w 0x15542d4802505b6 0x164c17982970e42 0x10c28085a70b02 0x11c21f84768087) (w 0x4ec0ba8185076a 0x1b9202cc17302e2 0x1af404e80a907a6 0xb2417b84d300b2)))))) (q (q (q (q (q (w 0xd0c2f386f70582 0xa3414585a50086 0x15540aa851f0b5a 0xdbc1ce85a7052e) (w 0x1c842d4802b0b62 0x9416c856f072a 0x157c17985810b26 0x124a021c56f00be)) (q (w 0xdbc2a980598316 0x1c042d585af0bce 0x9ac10382b30716 0xa342d285010086) (w 0x15542d482e70b5a 0xe542d382970e42 0xbcc01282d90ade 0xac2d885810b26))) (q (q (w 0xc2015c56f0732 0x17c408a8549030a 0xebc23b843b0842 0xfac1f281750782) (w 0x16b414583a70bce 0x177c113849d04da 0x129428082750b56 0xe442aa85a904ee)) (q (w 0x8041ca85a7052e 0xa34012802b049e 0x157c2d2859305e6 0x452018c56f0b02) (w 0x118c2108497030e 0x16a42aa803108da 0x177c1ca83910b4e 0xa5c2d6828b0a02)))) (q (q (q (w 0x9dc13a85ab05b6 0xa34012824f0402 0x16942c9858105e6 0xe642b7802b0abe) (w 0x185c0eb40258ade 0xadc10f82148057 0x10e14c80318576 0xefa02fc297077d)) (q (w 0x1fe14b83b902ba 0x2e609484690df5 0xae2060c6770331 0x39e10886c30546) (w 0x3b608a86770329 0x5ba088c0bf022d 0x27405480d502a2 0xc6c1d740d58dea))) (q (q (w 0x4fe1ca85b28233 0x1c120aac5e90225 0x88415c412d825a 0x108c0b5415d8452) (w 0x9541b541678866 0xe120c3c23705c6 0x7c37a41958216 0x19bc2ea41e581aa)) (q (w 0x14e4253850b0b92 0x7ce35681a483cf 0x1ba414f82a505c5 0x86617382e2840f) (w 0xc52115c17d0971 0x91e01283130e22 0x85a133c36f07e1 0xc6c1d84217843e))))) (q (q (q (q (w 0x94162856a84e3 0x9de11b865a84eb 0xa820cac195034d 0xc82160c2db054a) (w 0xb3e1fe83f9055e 0xb661dd841707a9 0x5660ac815f0345 0xc2179c15d06b5)) (q (w 0x94c04442f7872e 0x902044c301062a 0x5ca120c2e50d92 0xa4410042538192) (w 0xbe635085788523 0xc7e25683c30951 0x81219ac3c30b39 0xe021a3c3870712))) (q (q (w 0x9561fc83fb04aa 0x8020b3c16703a5 0xc2213fc27f050a 0xc1412782ff05e2) (w 0x8a406c424f855e 0xfaa178c3e707d2 0xf4c15581f701b2 0xd141d140d985e2)) (q (w 0x772178c1250557 0x93c1fe4305837a 0xe403a424f87f2 0xeac1c4835a8613) (w 0xd3614183108693 0xf8c070822906b9 0xd7638b81d286b7 0xfaa1b8c0eb06c9)))) (q (q (q (w 0x18f430f4385830a 0xebe23783f0873f 0x88615a822107d5 0x28a192c1f10649) (w 0x15416040a383e2 0xe0e19783828583 0x1ea022c04509b1 0xa04097407b83de)) (q (w 0xa060088430825f 0x8821a9c1f906a5 0x18b436842218592 0xf1632386e68593) (w 0x1b1a0ffc1ff0e19 0x2cc14043d38c7e 0xbde1cc82f68503 0xe020cfc2f5033d))) (q (q (w 0xf5c1dd42f5820a 0x32437a43d5882e 0xc002807487c3 0xf9e0bf81dc87c7) (w 0x26a1fcc2230dd9 0x56c0b7409b8896 0x544002809c82b7 0xffe173864e82a3)) (q (w 0x10162c683c30b21 0x692204c2a7056d 0x6e405680cd087a 0x6e6099869a819b) (w 0x16f220ec14b05b1 0x108e2dd85b90786 0x1742218c1450501 0x3ba21ec5d50786))))))) (q (q (q (q (q (q (w 0x88c18840ef81fe 0xf0c29440ff8466 0xa5c1dc443f8a4e 0x110e14b82b68883) (w 0xdaa223c6710d71 0x52c0b7437586ea 0x314218816e8893 0xc9c16083fa8897)) (q (w 0x18fc10f86b688a3 0xc8210fc2b70576 0x114e12a82cf0e1e 0xfaa22ac01f02e1) (w 0x9aa22dc227044a 0x1c4c1c242098412 0xd1402c83f088d3 0xec202cc36f0786))) (q (q (w 0x6fc0d243af875e 0x80435984b8837f 0x12d425f82e905d6 0x124e25b84bb004a) (w 0x66a24ec62703a5 0xa2c1d98477081a 0x1c00a44a585be 0x562da8011001a)) (q (w 0x129e0088007013d 0xc6c1b884730761 0x6f40d144738286 0x12d603084b88347) (w 0x34008800709b9 0x12d625a851a8023 0x1772008c5a50021 0xbc210ec21d044a)))) (q (q (q (w 0x74a25ec1250d06 0x48c24e415582aa 0x134e2258170897f 0xf741ed821b0651) (w 0xcc419683e48437 0x1aa424c85508653 0x6ec0788608865b 0x4ae09581e08377)) (q (w 0x1a5226cc0ad09bd 0x19841f844db8bf6 0xe642b544dd86ca 0x136e26d866889bf) (w 0x1282275c27b062d 0xbac38541298252 0x117c18844ef83f6 0x15ac045855a8a03))) (q (q (w 0x147e2ac8585004a 0x1a9404881290b15 0x9431a82d50ab6 0x16142b581d503ae) (w 0x65c2fd84330ab2 0x6c428d858d0286 0xbb42bf41298a8a 0x105431a41d5804a)) (q (w 0xf1c1fd441582ea 0x149e0e584e6878f 0x161a29bc3890b15 0x45c05f8539872a) (w 0x152637d84330be6 0x1524092838b0b15 0x13f428d85330ad6 0x15262a2859109be))))) (q (q (q (q (w 0x16222a8c64102d5 0x19ec29c455581d6 0x10b420f84fd0a36 0x14cc0cc84df0ad6) (w 0x49c09085888333 0x117c2c584a10e12 0xc4c136827904f6 0x15ac2bf82ef062a)) (q (w 0x6640da84cf011e 0x13f429985590b0a 0x942a4859109be 0x107e1c8856a8333) (w 0x664075842d8b12 0x66629984df09fa 0x13ac12382eb0445 0xbbc1234539812a))) (q (q (w 0x2dc09e4247811e 0x2f607280e9017a 0x161a2a4c3870b15 0x26c05d455d871e) (w 0x26e0a0813d063a 0x14da05dc1270d71 0x102c306413d824a 0x18320a0c0bf05e2)) (q (w 0xd142a4431d884e 0x6604d80190672 0x152204dc1c70a4d 0x113400c4339824a) (w 0x55421980e901ca 0x155c2c4833903a6 0x6605f84e50b06 0x6407580c10cf5)))) (q (q (q (w 0x154419c85548033 0x50c00c40e582ce 0x1bc200cc0bf01ca 0x48c2c584a1011a) (w 0x3962ac8585024a 0xfec1e580e98bfa 0x2fc0a181930b1a 0x6c426783030356)) (q (w 0x5042c541678032 0x5061fe836d06e6 0x5042c480eb0335 0x59c30684250c4a) (w 0x6ac0d884cf0606 0x127200cc0bf0032 0x4f40aa41418672 0x161c0a0858901d6))) (q (q (w 0x163c2a286350032 0x137c27e8199004a 0xd720a0c5330a36 0x155c0a080bd027a) (w 0x642c384e50b06 0x942c785450c6a 0x146c26f84fd0332 0x19ac0e940bd8a66)) (q (w 0x186209ec5890672 0x18d405e813d01d6 0x14cc26f84fd0a8a 0x18d400c855c817b) (w 0x151426f84fd0b1e 0x664299851b004a 0x10ec07281d8827b 0x10040f4837108c2)))))) (q (q (q (q (q (w 0x162407480b7014a 0xfec1b683cb027a 0x50c0c9858d07fa 0x18d400c84e50b06) (w 0x146c26f84fd0b1e 0xc0c0d681af0356 0x14cc05e81b1099e 0x3a601281990a8a)) (q (w 0x4f600c855d0b11 0x162c25082870911 0x48e18e81250246 0xdb41b885eb08c1) (w 0x5061d681e907fa 0xd9c22e85ed0435 0xf041b684a5045e 0xc0c2bf86c507fa))) (q (q (w 0x59e18183fc82ab 0xe020c9c08b0969 0xa416b82ad021a 0xc542a7831304a2) (w 0x5541ce81670326 0x15642c281410b1a 0x48c05b835f0032 0x146c2c7830301d6)) (q (w 0x16341e586c4821b 0x39409281550afe 0x101c2008457021a 0x3ac09180b7014a) (w 0x133c18180e9027a 0x6ac0d781b1035a 0x151431a8019017a 0x146c29984e50b06)))) (q (q (q (w 0x940cc84df09fa 0x25438e40198b1e 0x15ac16884b4814b 0x2f615e8310816f) (w 0x2de2ac8585016d 0x6600c80250332 0xb5404884eb0ad5 0x24625f84a1096a)) (q (w 0x6c41e38303099d 0xe542b540e58356 0x24405f858701d3 0x12e2048c0e50a36) (w 0x151428d8177082a 0x12d2048c5450122 0x136c0d884cf0a3e 0x754094410d8a36))) (q (q (w 0x15ac2ad808b099e 0x5dc25c85590b0a 0x14cc048858d021a 0x66426f84fd0a36) (w 0x2dc2a28019004a 0xf3200cc0250332 0x22c25c4091828e 0x103c1f840b782fa)) (q (w 0x22c0d884ce821b 0x10ec25c81d70ab6 0xbc425e846d02fa 0x22e09285590b0a) (w 0x13bc1e782230a01 0x4a60ff85008247 0x10b209ec38b0ad5 0x17cc26f84fd0c16))))) (q (q (q (q (w 0x13f20a0c6fb0866 0x5040aac12509be 0x14cc2c8813d0b16 0x6ac01541418a8a) (w 0x161c045836d07fa 0x137c27e80eb072a 0x4f42c5857f05da 0x940a0841f0b12)) (q (w 0x22e2b585330a8a 0x1b12015c0eb0055 0xac0d580e50246 0xe641c884fd0b12) (w 0x15ac17685590b0a 0x14cc2bf808b0b1e 0xae0a080250a8a 0xac09e81550b15))) (q (q (w 0x304305402b8a8a 0x26c095408b81d6 0xac0bf818309ce 0x4c404d40198032) (w 0xac00c81df03c6 0x19e435584b28033 0x2cc00684a68137 0x144158805c8167)) (q (w 0x17633e817080a3 0x1da060c0c702e1 0x6fa072c003000a 0x1f2091c00d0862) (w 0x138a03ec003000a 0x1732034c06d00d2 0x4cc140412b8a7a 0x4c60de863908a6)))) (q (q (q (w 0x4ce05480ad0271 0x4e62bb8127093d 0x81201ec03d010d 0x61420e8141867e) (w 0x5560a5816f0a86 0x59e29f80eb0b9d 0x111437a802301a9 0x3360a280cc82ef)) (q (w 0xd640fb82290df1 0x6140b7814508d2 0xa0400385168327 0x21416d80e48333) (w 0xdf415382c8810b 0x66e1fd83fd0642 0x6b634684090641 0x13c40f08085013d))) (q (q (w 0x6b410f83fa810b 0x41402a8084813f 0x182436681a50202 0x1560de814b0376) (w 0x21609981630de5 0x40632480d902e1 0x5460b7815102e1 0x17442e4843d04e1)) (q (w 0x16fc1e1826682c7 0x6b62e085c70b86 0x6be165833b0c39 0xb6205dc64b0175) (w 0x1420d8c173067e 0x43c196405182ca 0x59617d8486821f 0x56a0ddc1f90bc9))))))))) (q (q (q (q (q (q (q (q (w 0x264077415b82be 0x3be0c481ae8133 0x920afc2470049 0x61423441898a72) (w 0x36632480d8835f 0x59202cc31b00b1 0x8940dd41658796 0x174c0b185c08377)) (q (w 0x2ce08280b282c7 0x4ce0e3813307cd 0x16242c581270c15 0x4c40c18304837f) (w 0x1b540d280b3020a 0x4c60de82cf0c72 0xc4416f825f0591 0x1b14346860f0dba))) (q (q (w 0x6f416782ed00e2 0x5ca0e9c0cd0262 0x1dc00980550282 0x3f408284f105da) (w 0x52c30481a5006e 0x5341844037837a 0x1561df82e105be 0x1de1fc80850201)) (q (w 0x22a042c1b50115 0x111c2a94101824e 0x2a406f81ae820b 0xc4c34683fa8153) (w 0xaac23f85f681bf 0xdbc18d84dc8283 0x16342c585890b0e 0xfc20d7c4050b22)))) (q (q (q (w 0xffc1d041df866a 0x123432581ab07ea 0x47c23e848303c2 0xd141b7861507be) (w 0xb40ab809883c3 0xd941f883db01a2 0x12342f6833706c6 0x1194233844d0c9a)) (q (w 0xc6c1e183a308c6 0x1434284834506de 0x140c28785110a0e 0x3341ea40d18a16) (w 0x77a0abc14b040a 0x77e1b783f50432 0x7a61e1831b075d 0x5420fbc2030571))) (q (q (w 0x1c520a8c17101a6 0x34c04e80110046 0x60c060401182e2 0x3060da8196813b) (w 0x135429d86550b95 0x65e0bf81c481a7 0x2cc0d18451013d 0x114c16780a706fa)) (q (w 0x6f431c80cd0262 0xad41308310813f 0x1a3419082a705f6 0xae40f582fe814f) (w 0x29c1fd830d0d62 0x5440f140b38736 0x15617680548263 0x2bc0a8c6b305fd))))) (q (q (q (q (w 0xee412a83fb03de 0x15614b8054838b 0x98c1be803f04b5 0x8c422f82ff0c7a) (w 0x18fc35986c30576 0xcc40a683b70502 0x71e0e383e6807f 0xaea0f1c36d0281)) (q (w 0x15614b8055067a 0x37e18181cd01bd 0xb40a980cf0131 0xfc41d8833706ca) (w 0x14241b7831b0ace 0x11341a2850301a2 0x123423d84970c9a 0xf0c28385f708fa))) (q (q (w 0xb6285850f0a1a 0x12a04cc14d02dd 0x104425780cf82fa 0x150a035c32b00d6) (w 0xe6a068c14b0a2a 0x6520a9c23f047a 0x54c07b8375030e 0x1bd207bc32300e6)) (q (w 0x100a0a9c17300ae 0x70409141878a2a 0x3c40914195834e 0x184410a4123832a) (w 0x7360a6829c832b 0xefa0a4c149030d 0x173a0c3c14d088a 0x171c2ec81670d3a)))) (q (q (q (w 0x7e622280d482cf 0x1b7a10ac38d01a9 0x8660748025058a 0x105c16e845f0d79) (w 0x81400483bf02e6 0xcc410c80250722 0x8641c882050776 0xf8c0af802a8437)) (q (w 0x57e2b580090b0a 0x57c2b5814b0435 0x1234086818a8437 0xdbc0eb84350872) (w 0x4a2086c125036e 0x15ac2c2802503aa 0x163418d810c8253 0x161c267858b0b12))) (q (q (w 0x8963518024821b 0x2a40b6819d03b9 0x614066819301b2 0x4a42c8810d008e) (w 0xe2c10d84ef0446 0x15ac1cc839109fa 0x240af806f0b0a 0x93a054c219004a)) (q (w 0xd3410087010dba 0x6740b940d9804a 0xca406c808307c6 0x8c10686db0626) (w 0x110c15c82db051a 0x2405482c5056e 0x15fc054c219004a 0xa9c1d486d882bf)))))) (q (q (q (q (q (w 0x150c16082a10db6 0xca4011820d00fa 0x57c16282b70572 0x9400282190152) (w 0x9407f82e280fb 0x162c30284ce8153 0xbbc07fc5910a66 0x2a40afc2e705da)) (q (w 0x94004862b08be 0x1da054c56b0b0a 0x1de01281850312 0xbbc0b6c41305c5) (w 0x164403b8047021a 0x2a427782230252 0xe44102838b0b12 0x13f42c2807d0012))) (q (q (w 0xe54012856b0732 0x5b401240778ad6 0xd5c0c980468153 0xbbc37b8201021a) (w 0x4a42c880a905d2 0x13f408184ef0446 0xe541cc83910716 0xc03b85850ad6)) (q (w 0x1de03e80250012 0x83410086ff0cb5 0xadc15c8329051a 0x940048077058a) (w 0x1f62bf807780fa 0xb1415c82110ad9 0x1de012807700fa 0x89418a871b08bd)))) (q (q (q (w 0xf040f1407d804a 0x1f2086c3fb07fa 0x4a601282ef011e 0x118c0ea85610555) (w 0xccc2f981ab0b22 0x162409381bf0116 0xb9c07f408b8b16 0x128404a80a50032)) (q (w 0x161c29984cf0116 0xe2c1ca82050252 0x1dc2c785850012 0xac1c8858909fa) (w 0xa7a00cc56b004a 0x75405482e10546 0x6d40d7408b8ad6 0xf8c267808b0b22))) (q (q (w 0x14cc2b58391000a 0x16440ba86508117 0x37c09882bd04da 0x23c0cb8225062a) (w 0x162c075808b05de 0x241c585870a66 0x13f403b858f0b0a 0x9401583910b12)) (q (w 0x15ac1ca80190ad6 0x9200cc56b0732 0x4a401b402b83a6 0x161403b800902ae) (w 0x941ca82050732 0x5ba01bc0190ad6 0xf6c13881750276 0xc6c0c5848308ea))))) (q (q (q (q (w 0x16342c5836f068a 0xac2c884050b0e 0xe641ca84fd006e 0xe2c2c480770b1e) (w 0xb5a015c56b0032 0x1f4104831100c6 0x105c16d82dd08be 0x11240a586cd0206)) (q (w 0x1dc0048003004a 0xde00c856b0b0a 0xaf4014822b0095 0x11b40ba805c80c7) (w 0x9b413d85e30a0a 0x4941a281d50622 0x11c27e84ef00c6 0x15ac01280770b1e))) (q (q (w 0x133a02ec0090b0a 0xdbc0db84bd016e 0x89402e859100b2 0x161c2c6858b00c6) (w 0x24012803709de 0x162403b858f0b0a 0xac023856b0716 0x112201bc20509fa)) (q (w 0xe6401b4059883a 0x164201bc56b072a 0x162c02e84bd06de 0x162403b858f0b0e) (w 0x5d401580470716 0x6400f854308aa 0x15ac01b804909fa 0x50200cc56b072a)))) (q (q (q (w 0xe4400c401f86de 0x20c1f140198ad6 0x90438183fd0c66 0xb0c360822d07ae) (w 0x1b0c3668647057e 0xa5c221807f0882 0x1dc0048003004a 0x794135402b8032)) (q (w 0x117c10080378466 0x1acc10880e70732 0x18c400c8009000a 0xa22024c02505da) (w 0xc44146820d04fe 0x9436082c90572 0x94c1cd405d8012 0xb8c1f1808308a2))) (q (q (w 0x1c0c128824d062a 0x12402e81fb0d32 0x1dc01282ed0c62 0x126102802b0032) (w 0xc6c1b7818b0905 0x16f421183450bee 0x16cc2da85b90b6e 0x94360848f0b76)) (q (w 0x9bc01b405d857a 0x1dc004800500ba 0x9435982050056 0xe6400c82110572) (w 0xae414686ea806f 0x2401286c1056e 0xdbc092814080c7 0x15d42bb82f90afa))))))) (q (q (q (q (q (q (w 0x4e400f407d857a 0x15d42bb82f90afa 0xaf403e80470d9e 0x5dc15c401f804a) (w 0x1dc2bd801f056e 0xbac1f084fb0ae6 0x12401b857100c6 0xac00c8005004a)) (q (w 0x27c04b401f840a 0x114201bc3990cba 0xdc1cd8253033a 0xb1c18a82e300de) (w 0x1c0c36e8251049a 0x18c403181fb0d32 0x6403b802505da 0xde00f82050056))) (q (q (w 0x4542ec83610769 0x10841a286150c26 0x1a0423d8497090a 0x12a418f82708093) (w 0x11ec24b8049024e 0x19cc2e740498d02 0x11ec24b80490b96 0x180c0b140498d02)) (q (w 0xb4288407d887a 0x170c35a85c6805b 0x1b5a024c07d0092 0x108423581150002) (w 0xc6c1da847708ea 0x17342eb84c9024e 0x12ac2e285db0ba6 0xb402484f50ad2)))) (q (q (q (w 0x11540b981750276 0x8cc32e826b0d7a 0x2402e824504de 0x8140158077002e) (w 0x1acc01b801f0322 0x1b0c14580250e2a 0x6410882b9057a 0xbe413840018732)) (q (w 0x11ec24b85750af2 0x4ec0ba807d0d02 0xe6c064825302e2 0x15cc03b857b057a) (w 0x76c2828046802f 0x9b40d0811d023e 0x151c1e9831105c6 0x5d42bb83450736))) (q (q (w 0x8c010817302e2 0x7ec17580170572 0x15ec2b8857300c6 0x9400f80370002) (w 0x814015801900ee 0x59c33980d28003 0x4ec312869708e2 0x76c08b816f0836)) (q (w 0x8bc12683ab023e 0x15ec04783e305c6 0x7ec00486f104fa 0x18c01282eb06f2) (w 0x2d4000838b0ae2 0xa2c03b80c505e6 0x81401586f50d5e 0x195a00bc019000a))))) (q (q (q (q (w 0x9f412683ab023e 0x196424f401f804a 0x7c17183e3011a 0x7ec00482eb0de2) (w 0x11c0be80250ae2 0xb1c25b857b002e 0x18c17581fb069a 0xe2c01280090ae2)) (q (w 0x31417980b50002 0x14102802b0dea 0xe2c27d801900ee 0xdec0cc40178002) (w 0x7d40ed81830692 0x7c09684d2803f 0x6dc0f4401f819a 0x15d42bc857d099a))) (q (q (w 0xdb412682e300de 0x63c07080db0756 0x5cc0b8813b028a 0x94175837904fa) (w 0x21a010c57b008e 0x25c083810900de 0xdec097805b0756 0x140b7844b028a)) (q (w 0x3f40ac403783f6 0xbcc01b84d9031e 0x5c00f8021018a 0x81401580770006) (w 0xd34163827d0ae6 0x7ec00482eb0de2 0xe2c2b8801900c6 0x41c68001004a)))) (q (q (q (w 0xe241ad81708003 0x84c14b83250682 0x406585410dbe 0x191c03140018032) (w 0x5e01282970d76 0x15c407c823b06d5 0x22200fc0af065e 0x65c0cc805b0392)) (q (w 0x860fd8025011e 0x43c0be8689022d 0x12dc15e8021008e 0x31438a82b9068a) (w 0x15dc2bd84fb016a 0x1bd40bb84e10ae6 0x9dc35d83e30722 0xc012801f00c6))) (q (q (w 0x5c1918077000a 0x15c200fc0190002 0xdd2015c0630722 0x6840cc803786ee) (w 0x5c40b9817f0306 0x68401b404983fa 0x1f60fe816f0896 0x66201bc0f3006d)) (q (w 0x124062807d02fe 0xdc012827703fa 0x400c8017046e 0x1b7415e86128093) (w 0x6840ba837506da 0x1fe012817302e2 0x38c1ef85f50225 0xae40ba8159057a)))))) (q (q (q (q (q (w 0x314011807d0332 0x11c092807f016a 0x13ec1a280370092 0xe442b985770af6) (w 0xac0fe8277046e 0x5c03b8025003e 0x41c980190002 0x6626b86be802f)) (q (w 0xe3c0008387002d 0x5e2bf80018002 0xadc15c828f0dd5 0x7e00480250d82) (w 0x128a011c1cb0389 0x14d426885a10856 0x1972015c59b0b32 0x8c01580950486))) (q (q (w 0xc9c0c181990042 0xc0b98171028e 0x165c03b8205000a 0x1c5413786c30002) (w 0x7c0fa80d70422 0x662011c025002e 0xac04883fd0396 0x90c126807b012a)) (q (w 0x8c06286bd0042 0x165c10280050006 0x1c5413786c30002 0x7d401280d70422) (w 0x12ea010c017003e 0x84023859b019e 0x165c03b859f01ae 0x1c5400f81f50002)))) (q (q (q (w 0x84415c82bd004a 0x63a00fc399002e 0x31418a80e5011e 0x94c1e681f305fe) (w 0x11240a580590a86 0x81403b8003003e 0xa8410887150d66 0x9422f80050d86)) (q (w 0x42b680e70012 0xe0008595002e 0x4002c3910ad9 0xe2c2b640038006) (w 0xe0018001002f 0x400fc3950ad9 0x85c18840018006 0xa4c019845f04d6))) (q (q (w 0x1564012864305c6 0x2840af823d0b0a 0x13f406881870a2e 0xe642ac8001004a) (w 0xe442b582050b12 0xbac32140038ad6 0x9431f82310142 0xefc0e686470002)) (q (w 0xa5c0008031052e 0x1aec36082b68043 0x9401081f1040a 0xe00182970c8e) (w 0x13fc29a81010945 0xde0d580238b32 0x6609280190a69 0x14d2024c3910409))))) (q (q (q (q (w 0x23c04a8023085e 0x640234059804a 0x80c2fc859e80ef 0xaf416283c10632) (w 0xd2c1de83bf0576 0x1ee012814d0536 0x11a011c0230b35 0x6ac011407d819e)) (q (w 0x165401282ff07f6 0xc54180802a8047 0x13fc2cd802500b2 0x8c03e802b8b42) (w 0x34428b84ff076e 0x12ec13583990082 0xb1416382b30b3e 0xa3c1008235057a))) (q (q (w 0x165401286b30c7e 0x165c2cd807b09d2 0x10600080030afe 0x1ee01282ff0621) (w 0x16841cc815500b1 0x13fc09d801880fb 0x41cc80d10a2e 0x151c17e807d008e)) (q (w 0x1ec2cd828f0402 0x9435985950082 0x66001857f0c7e 0xfc0258183008d) (w 0xbdc0b884ff02ea 0xafc0a383d70002 0x11ec2268645016a 0x80c1e082bd0bee)))) (q (q (q (w 0xadc162859f0576 0x641df83b9004a 0x15fc2cb859b0722 0xa3c11840198006) (w 0x6201fc26f08be 0x18fc2ca803f0092 0x15b401280030afe 0x159c2c640038006)) (q (w 0x1061b784bc8033 0xb82024c04702fa 0x11140a4805302be 0x9400084fd0a2e) (w 0x15ac1cc85890afe 0x15ac1c880010c3e 0x2c039820680fb 0x21e1cc80d480ff))) (q (q (w 0x8f403f800b0002 0xc2bf807d0ad6 0x1fe000839e80fb 0xaa401882330461) (w 0xbb4318807f0532 0x226012807d0002 0x29c0a4803707f5 0x405283990266)) (q (w 0x15b435982ff0006 0x942ca801300fa 0x5f425e40378b36 0xb1c18384bb06da) (w 0xe6427f8445056e 0x15b435982ff0b2e 0x167c01285950026 0x4c14882308117)))))))) (q (q (q (q (q (q (q (w 0x22c023408d8d66 0x1f42cd8003006e 0xbfc046826f0db6 0x165427480130d66) (w 0x401280890ada 0xa2c369403780fa 0x1b8c08c83d90406 0x124422684970bda)) (q (w 0x2261a2831b0916 0xa34045c25d05bd 0x18b436d809188be 0x16ea050c025058a) (w 0x16e42da85bd0ace 0x8cc04685b30b6e 0xe6402e40a9845e 0x2a415482eb016f))) (q (q (w 0xc415e82c50586 0x1fc00982990c76 0x1f40018001004a 0xe6428b407f806e) (w 0x164024405780ae 0x165c00084ff0292 0xc4416384bb0732 0x1654046826f062a)) (q (w 0x1f42d080250ada 0xac03b40498b36 0x145c0a4801d0276 0x165c1cc826909fe) (w 0xb1c12b83010b36 0x12402b82bb061a 0x1654046826f0b32 0x1f4000856d004a)))) (q (q (q (w 0xadc1cc8444803b 0x42748037003a 0x7603e807f0ada 0x742cf82c50e01) (w 0x13a4359808d03f6 0xdc03f856d0b2a 0x1f40018001004a 0xae1c884e2803b)) (q (w 0xac14c83910061 0x1400e807d0002 0x1cc043401d803a 0x411e802b85c6) (w 0xde01282ed0016 0xe04056810b0335 0xbb4368828d0d32 0x73c01e4049804a))) (q (q (w 0x25c02d800d00da 0x2c1c281810dfa 0x1340e38096807b 0x30c08d801b001a) (w 0xc5400081f902a6 0xcc036802505da 0x94417182c700e6 0x8e41be82590dba)) (q (w 0x3c024869903ea 0xa3401282ed0c62 0x7401b80010062 0xae200dc07d0006) (w 0x6c13a86db032a 0x401282ed006e 0x6e00e807d0006 0x2c00180010055))))) (q (q (q (q (w 0x154a015c01d047a 0x108c2dd80378112 0x16dc2dc85b50b7a 0x2241f7404d8b66) (w 0xdbc2dc84230b76 0xb1419440578b7a 0x16cc2db85b500ae 0xbac17486b30402)) (q (w 0xc012802b05ce 0x6c00e800f00fa 0x16e11c82de8057 0x193436b831b0af1) (w 0x1b61b783a108c6 0x125c03bc28b0231 0xe84117846305be 0xdbc1a283c300da))) (q (q (w 0x1c02036c5790aea 0x1b42bd81bb0bde 0x15c4012831104da 0x1b62be85770ae6) (w 0xf0c08c866d0bed 0x9415e82c50af6 0xc4145806d00ff 0x15f42bb807d0002)) (q (w 0x15d400185790036 0xda018c02b0ae6 0x11bc08c40378786 0x57437b408787de) (w 0x3c17582010d82 0x15c401282e9003a 0xc417380370af6 0x15f42ba80030af2)))) (q (q (q (w 0x1f42b985770036 0xe4c0fc401b8056 0x9417686a705be 0x6c11f80030002) (w 0x3dc06a402b803a 0xac00e83930016 0x2e000801b0006 0x1b54099868d0045)) (q (w 0x27c03c80fb012e 0x33c02380a5011e 0x12ec22f837d062a 0xafc16186c1060e) (w 0x3c00182bd058e 0x16542cd8597003a 0x1f42b6839909fe 0x6e005859f004a))) (q (q (w 0x29c0e5838107ed 0xe6400181330166 0x6ac2a54023804a 0x11b421d81d70462) (w 0x8c02384990bc6 0x9b413d826f08be 0x3c00d852f0622 0x16542cd8597003a)) (q (w 0x9403e856d0732 0x3c17f800b0b3e 0x15b43598595003a 0x6e012807d0016) (w 0xbc2a6837f04b5 0x128a011c033006a 0x166c30a802b824e 0xbe27f85a10b32)))))) (q (q (q (q (q (w 0x6ac0ce848d03bd 0xb3432281dd089e 0xbc0ba8171016a 0x8c13582030a2e) (w 0x33c02380a500b2 0x8d41cc831509fe 0xafc36084bb08be 0x401282bd058e)) (q (w 0x74007807d0006 0x16542cd856d0b2e 0x6c2d0859f0b32 0x1dc15a40238016) (w 0x15b42ce82610786 0x9b41d08463092e 0xdbc1a280250622 0x167c001807d0046))) (q (q (w 0x166c00d85a10b2e 0xda011c00b0b32 0x6c01185a105ce 0x166c2cb807d0b3e) (w 0x2c2cc80030b3a 0x7fc22f807a8037 0x14b436d4023804a 0x8c38082af054e)) (q (w 0x3c00d82c50db2 0x15b43598595003a 0xc005802500fa 0xe005856d0722) (w 0x16f4211836f05a5 0xad2005c3450b6a 0x13a200dc1ef03d6 0xe8200ec00f0026)))) (q (q (q (w 0x462017c36308b2 0x166a018c36f0cc6 0x1a34362402b8056 0xbb418380ad0216) (w 0xd43838380806b 0x9427782ed060e 0x1de0dd828880b3 0x15ac03cc38b0005)) (q (w 0x8e403982e280f7 0xc4436080d500fb 0x138c0078571004a 0x841c680010086) (w 0x1e42b68003068e 0x10c10a408980f6 0xc1a380210002 0x23603c807b0ada))) (q (q (w 0x4ec0d5862104e1 0x25a04fc1a9034e 0xeac09a81370022 0x51414083550372) (w 0x122c1f981ab034a 0xe0c1458119092e 0x27c01d80f105ca 0x15ec1e1808d00e6)) (q (w 0x1b04100831706a6 0xbac17482ef0afa 0x15e404482e705da 0xe341a385750042) (w 0x15c40128003070e 0x10c271800f0ae6 0x403c807b0ada 0xa0c36085ee8023))))) (q (q (q (q (w 0x15b402184e3001e 0x1ec03c80010ae2 0x94001801104fa 0x15ac008c3950007) (w 0x26402a81b08043 0xe4271807100a6 0x9414b82e105be 0x4401080030002)) (q (w 0xaa400684e28077 0xd4099824d013a 0xc1cb80010d26 0x18b418886c1057e) (w 0x25400885710042 0x9418a808f0076 0x4e404285308087 0x1562be8575099a))) (q (q (w 0x1f427182990d1d 0x254021805480e3 0xe5c27d838f011e 0x1b0403883150006) (w 0x15c4012862d0622 0x10e00080210022 0x138c0ad80c70019 0xdf4154829702a6)) (q (w 0xfdc362824d0e06 0xc4436080710006 0x442b880250c5a 0xea006c0010042) (w 0x15e4305829700ce 0xf04006857d0786 0x10dc2f985ed07ba 0x4940be81d90866)))) (q (q (q (w 0xb1c25b8043008e 0x40128311057a 0x13ec2bd85770042 0xc1c78575072e) (w 0x82c15c400d8022 0x6c021c2010077 0x15c40108003061a 0x4401282e905d6)) (q (w 0x3c00984e280cf 0x4e02d82c8801f 0xbac3608067062d 0x940108001001e) (w 0x3600680110ae2 0x82c1a785dd0ded 0xbb417582e90402 0xb1419486db0036))) (q (q (w 0x840018025001a 0x14c2006c0110ada 0xa010c4cd0182 0x36006805b8712) (w 0x19e2b6806900a9 0x2d410582270681 0x108403e81170512 0xe94090846d0a62)) (q (w 0xa3413f849f024e 0x15d4192801306de 0xe5c271838f09f6 0xc012830f0c76) (w 0x15c42b5800d04da 0x15dc000800f0ada 0x19a034c57d00b6 0xafc360827f00e2))))))) (q (q (w 0x186c189838f09f6 0x340018025072e 0x15b42b8856b00b6 0x19e0348001001e) (w 0xdb434980ef0079 0x9b41d383a50686 0xa3413f849f024e 0xc3c31d84e30026)) (w 0x3c0068571071e 0x13ec02d85770002 0x15b40338025072e 0x1ec0030ad6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499271),(1,1884343),(2,1925338),(3,1026919682631073927),(5,41875712504040265234460353618252595280),(6,1704119),(7,13826023558),(8,1695927),(9,8634067138824709456011),(10,1053941280395296874),(11,1974490),(12,4908873000203914869341479735328842),(13,14497276099),(14,14631329926),(15,1892570),(16,11585483122077888127026),(17,5132066196407472442726687404785858),(18,224),(20,8412728726838417309849),(21,1080983767000424495),(22,41875712504042078808148142192591323182),(23,34156139382775536759210058),(24,2535588437306359771240771785211984),(26,76473708765680674818171053),(27,532352000289206517292780544092),(29,127008090284233),(30,13577893630320158630049),(31,73450656270314461604733122),(32,309521583996834513705014591535),(33,69823878770938177635582146),(34,932325396946477102),(35,1572928),(36,42041866003515193292211601027133702338),(37,36574175471422335386845231),(38,5111781311528574073260274955771996),(39,7637771781922016583734),(40,134700644655253),(42,623994323983012606584001003567),(43,5111781311528168159257930807173212),(44,626472622208523642104868159695),(45,1974455),(46,2810231495336859317013297353247300681383559342),(47,1094498968963571890),(49,1026941125993791623),(51,1135040161769963703),(53,39881505303171235725113941093274812463),(54,41875590804630883204635691627377778894),(56,66499000721096072733614214),(59,623997044361407779714067169424),(62,990912328303599755),(63,4401815260473597109662676773822546),(67,309520072913351477514585473106),(69,66499000725604620499034319),(72,4624946529149260003388298331021506),(77,1116998270905163831),(80,9187505490383374835919),(81,1859759),(91,2810231495336859317013297353247302330919485634),(92,37783101309046965024546833),(93,128452980529038364334481425),(94,123709823778905),(108,338961451265645979311364807201316941611196),(110,1360149213027319825),(116,1892566),(118,2213875028714173358122),(126,1053937981860438154),(130,309521584070648513798452412464),(134,626464157735001993102588837936),(136,1360143716006101039),(140,13651113095330943262802),(145,76472970648196653763477643),(149,9150639005139001606187),(158,1974486),(159,15369625702),(160,36574286196933771584536624),(167,1089971177462849682),(168,76472970819354333479035074),(174,15638126793),(176,76171514204269013838266580),(178,76473524289237686672859340),(180,113643491678315715204898855),(197,1052283189531956009201350492207),(207,9335142501614171562171),(209,1139516821147631786),(214,7707939644316302170567715064692796),(221,1135044011537080521),(232,1080959577744744497),(240,37388452282682859665617071945701589048),(243,623994323982922527993578258497),(244,309521584070625995801053593650),(251,14497275975),(258,15705358563),(263,1040450275608510671),(270,1094495120404390089),(271,1026942225505468620),(272,1121514518809747640),(273,9187505493132019597506),(293,1666466560019677234),(306,207261163446310),(312,13651113095330943262770),(319,8412728724089973784721),(321,8892357587952331268290),(340,120960977551507),(341,13577348635934797389872),(356,8634067138824709456076),(378,1080994218401956011),(383,9335079445721964413122),(387,9335169527061367455961),(404,16711983320),(424,1121523315305275561),(425,9298280542513911234761),(442,1090000867967975594),(471,37783212025555599678210098),(482,9298276039463033012434),(488,1139547609687875765),(514,1135040161366614133),(517,3023159),(518,3547451),(524,1020137855972980809108606910512),(527,1925334),(528,3547439),(529,1135043461781430389),(532,75264635363109006095352008),(541,3547457),(543,9150675031733708955702),(550,3383655),(552,76473708765672976156090523),(557,136903225057464),(559,8412728724089973891266),(568,3416435),(569,287236849716500806075570118703),(572,9335151511563212128460),(576,4169450606595940933670),(582,3416445),(585,14832304152),(587,3383667),(594,544759813427198308464242081834),(602,14362787992),(606,36574175493948579860906031),(624,123708816728209),(625,113259496685702),(630,68917073748282960456048834),(631,8929237562002467578061),(632,1139540462862344379),(633,990912328639324365),(635,299615645461891766541166706735),(636,120960976576587),(662,972895731106586831),(663,76472970819351584162988192),(672,127008023134343),(690,990912328639324367),(752,118761685925959),(758,3449209),(759,120411020517589),(760,1441214007528062993),(763,13872496542763753201752),(767,1058466873409683663),(768,1026940026280878283),(773,1360145915297792047),(775,1103514963975757970),(776,14430118089),(777,36574175493949131160223792),(778,309521583996834513706558095408),(788,227052372746278),(790,14765744323),(791,4464634531777360658488),(792,16980418780),(797,120411020517523),(799,1761475),(802,13208413754460270542886),(803,16309330130),(805,3481969),(806,3383659),(814,7933036814230610911367),(815,3800322043949963665425),(818,102808431255595),(819,37783396497499936804012088),(832,13872496541113814548536),(835,139104060407925),(842,1414193508939948087),(844,9335169527061367455956),(850,1085491220020134095),(851,1058466873409495179),(856,118761685901513),(857,123709488226505),(858,37783396492985340583673906),(860,13577366650333239574576),(861,1058469622188753101),(864,8412728726839155589314),(866,1139544861244612796),(869,851278746333962378),(872,70730278001252019864174786),(875,13356005721448725102666),(876,616567892894588977933727752392),(877,1121520017039089872),(878,130307229155533),(879,127008090284167),(881,13208413754460270772294),(887,8929215044004330766538),(893,1441220604597854256),(896,5111783787408652626005325860470984),(897,130306826453197),(899,73148683047312037668110543),(904,75264044999737504878420162),(908,562985691509030954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s878853,get4 s878853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s878853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1cc02483510245 0x1084305853100fa 0x127c093803d08da 0x138c009828d04fe) (w 0x15c4006830f0c76 0x16c2bb8001001e 0xe5c27d838f0aea 0x15ac2b68067004a)) (q (w 0x94418340138006 0xc4c01ec2c50d82 0x3401280670026 0x400785710ad6) (w 0x138c360863a8027 0xb8416f80390492 0x340128013052e 0x3c2b685710ad6))) (q (q (w 0xe3c2ba40138002 0x15ec27d8127020a 0x8740dd83970af2 0x15f413f8201093e) (w 0xb9c17682eb05d2 0x15b400785770026 0x4012856b0ae2 0x16c006826d0006)) (q (w 0x162c09384a08003 0x600880008007 0x24007400d8a32 0x4615b856a801f) (w 0xed423b840d0041 0x50c04780110516 0x15d418d8531001a 0x1b62009c025061e)))) (q (q (q (w 0x127c2bd83c1050a 0x6cc05c81e9075e 0x15ac0128013008e 0x14c400681430ae2) (w 0xc6c2bb836f04da 0x11a009c5750ae6 0x1840064021812a 0x6f422881a280b7)) (q (w 0xb1c02d84b680cf 0x16e2b580250622 0xc1c14586b50af9 0x1804128817b05be) (w 0xafc360857b096e 0x9415e82c5058e 0x342bc85710ad6 0x13cc3684069801e))) (q (q (w 0x1541cb84fa80e7 0x4c05c8047011e 0x15dc2ba826d07da 0xa3413f849f0506) (w 0x3c2b8856b00e6 0x122009c191004a 0x12601286990dba 0x6ac238824b0d89)) (q (w 0x49c30580ed0836 0x50c24f802501d6 0x6ac34a4055801a 0x80203cc1f501b2) (w 0x103403c807b8c22 0x15cc18d83b508ee 0x12402a84fb072e 0x1a418980130afa))))) (q (q (q (q (w 0x15d400685790286 0xa0c2bb827f0516 0x942b58073051a 0x4e2b8805b001e) (w 0xf7427d80bb0905 0x15cc1e1817b072e 0xb1c03f857b096e 0x15ac01282bd058a)) (q (w 0x1562bb828b001a 0x4541d9866507e1 0x11942108497091a 0x49c35c846d08c6) (w 0x15ec1e1839709f6 0xdbc13f849f04da 0x3c01282830aee 0x1b7c03840798ae2))) (q (q (w 0x1b403c807700fb 0x9b42bc83ed00aa 0x127c141828b0aea 0x15ac039828d04fe) (w 0x94007805b0ae2 0x15aa02ac0130a62 0x15c42b5804300fa 0x9c0324043801e)) (q (w 0x14404b8007031a 0xb8c27881c30382 0x1b7403880d90db2 0x9fc14181f50492) (w 0x3c02d803d0626 0xf44012856b0ae2 0x13c417a81a2800f 0x11dc21d85f1008e)))) (q (q (q (w 0xf940ba83c10232 0x1c100822708b6 0xf440a780430ae6 0x1542be803d0092) (w 0x15e400080130a62 0x15dc14c828b0aea 0xa3413f849f0506 0x16c2b8856b00e6)) (q (w 0x372003c025001e 0x3d424284fb0842 0xdd429883dd01c6 0xf0c0bd8577093e) (w 0xa0c13f82510286 0x1a4300857b096e 0xb1416382bf0d82 0x15c42b58025057a))) (q (q (w 0x16c007800d0af2 0x17bc1414013800e 0x3c2b8856b004a 0x12940718374804f) (w 0x10e01282490dba 0x12dc024c093008d 0x34012817b02f2 0x2fc13283da80a3)) (q (w 0x13ec2b98127068a 0xf0c0288393071e 0xc4c00685790af6 0x9fc24f80270aee) (w 0x1c0098011051a 0x3c02d85710ad6 0xe3c3804055804a 0x4414680550376)))))) (q (q (q (q (q (w 0x15c42b58013004e 0x4e1f6800700b6 0x9436e86870085 0x342bc814300f6) (w 0x15f401e8011051a 0x15c4007805b0026 0x9e2b58007004a 0x1a9c0cf806309c5)) (q (w 0x4414c80270a62 0x1c009857d007a 0x15c42b5802500b6 0x8cc3604007801e) (w 0x184260401383da 0x10e03084c2804f 0x15629480610991 0x2e2d9800b0b6d))) (q (q (w 0x941618233016d 0xaac0d6405b872a 0x10e4095848d0c96 0x6cc37d8719086a) (w 0x26c32f40638322 0x14ac2e384ad0a22 0x7440f3836d00c6 0x23c040804704b6)) (q (w 0x40c8807509c2 0x12c2031c025062a 0x196000851300c2 0x429280610989) (w 0xdbc093814080d3 0x10fc290804f0936 0x464021404f8a46 0xf0c2fb847b092e)))) (q (q (q (w 0x1842634043804e 0x4034804f0086 0x402a4043872a 0x14ac03084ca809f) (w 0x18c016804f0086 0x9ac1cc803300ba 0xb7c171828b0566 0x18b4000805b0552)) (q (w 0xe5416182c7057a 0x1c1c580250db6 0x142c2398524805b 0x10e2e085c90ba2) (w 0x408680270a41 0x1b140e883c10086 0x13840478083008e 0x94000819100ea))) (q (q (w 0x1bc0338096804f 0x11432e806a8087 0x9c03280670086 0xe6401980fd009e) (w 0xb7c17182b304d6 0x4c360836d0552 0x18c401a8307062a 0x1b6c3168395005a)) (q (w 0xe2c01282c7057a 0xc440038391000e 0x428d4027804a 0xe5400c8586805b) (w 0xaf400cc38b0b16 0x13bc31682230b1e 0x9c2c485910b0a 0xb7c1178007004a))))) (q (q (q (q (w 0x1bbc11780188067 0x163c15e80330546 0x1c277862d0446 0x16242c88585004a) (w 0x1c1c0034019804e 0x641c580588067 0x13bc31682230066 0x1c0138585004a)) (q (w 0x2a00cc0250622 0x1b042dd8391072a 0x2e01282bd058a 0x9e1b7831b005d) (w 0x9b4137800b0115 0x9400c82790c5a 0xd14018402f800e 0x16ec21185b50b66))) (q (q (w 0x117c2db85bd0b72 0xe54017828b051a 0x6413c826d0c5a 0x282017c007004a) (w 0x9bc005802f0652 0x641c8826d04f2 0x2e01280070c5a 0x2c318803d0121)) (q (w 0x9400380190c5a 0xbe1ca80068017 0x163401384f90061 0x9e42c5826d068a) (w 0x164400380250032 0x2c2c4858f080a 0x9c0178586804f 0xe4400340278016)))) (q (q (q (w 0x159400c4027804e 0x183c2144031800e 0x9cc0178031052a 0x64388845f04f2) (w 0x2c2c280070c5a 0x1592013c025004e 0x117c1378479054e 0x18b4013801904f2)) (q (w 0x1c012800b0b0a 0x1472003c0070722 0x1c00b400b8002 0x9e1cc84fe8033) (w 0x15b42fb84830316 0x166c1a2836f0786 0x2f42ce85970636 0x15b40128019072a))) (q (q (w 0x6600385990b3e 0x17b419b816904e1 0x118c233844d092e 0x165c1a2831b0742) (w 0x9e42cd839506de 0x942cc801904da 0x167c1e1800b0ada 0x168400280070b3a)) (q (w 0x12425d4005800e 0x2c012817b02f2 0x10a4153852c8033 0x6c22f81bb003e) (w 0x942ca857f058a 0xb1436d86a50ada 0x15b42bf8025000a 0x2fc0134005800e))))))) (q (q (q (q (q (q (w 0xd1423d844d066e 0xc6c1c5859b0d02 0xaf400c83950b2e 0x15b42ce8311062a) (w 0x167c2cc80250016 0x2400e4027800e 0x9436d80268013 0x1b8a00ec0070afe)) (q (w 0xf6c23d844d0bc2 0x117c23c83c1054e 0x9bc360852f0032 0xc6c2ca8009000a) (w 0x165c1a2859d0b32 0x166c2cf857f072a 0x15b4012801d04f2 0x7c0114027800e))) (q (q (w 0x9cc13786c1004e 0x15b42bf801d04f2 0x2401280050b2a 0x1c2b68391000e) (w 0x14c2a084e2800b 0x17b41ee83c1077a 0x12dc0bd82bd08ba 0x1e0068025058e)) (q (w 0x1c36b83890aed 0xb8416f8039045e 0x81415b8005052e 0xb240fd83c50632) (w 0xa5c2ba857b0afa 0x4c1884007800a 0xb7c3238025000e 0x22a003c005052e)))) (q (q (q (w 0xb7c00380730026 0x18b401282970c8e 0x24c25c4007800a 0x940bd8179008e) (w 0x1c074401d805a 0xc25e8020803f 0x8e2c5801d004a 0x1854011839909f9)) (q (w 0x161c1c5858b06de 0x9418a801d003e 0x16442c785890ad6 0x159200fc2bd000e) (w 0x7c013c45f0526 0x15ac002862d004a 0xc4200fc0070b0a 0x1614002862d004e))) (q (q (w 0x1c012856b003e 0x13ec0758368800f 0x13c405183190a62 0x11ec023805f0c9a) (w 0x20c1ee862f0d96 0xaf402883c10356 0xc4418a83f707fa 0x15ec16480730e06)) (q (w 0x94003862d0aea 0xb8416f8039045e 0xc4200fc005052e 0xb7c00f80130116) (w 0x1c0028631052e 0x7e09e8013804a 0x11c04a800309ed 0xe642c384fd0096))))) (q (q (q (q (w 0xb42b58025072a 0xaf400f858b003a 0x163c01283150622 0x59422f401d8026) (w 0x15ac00e827904de 0x9400386310026 0x1ca003c0050c5a 0xa5c16286db0116)) (q (w 0x12d2009c62d004a 0x4c18882d50002 0x760128007000a 0x1c441e483950851) (w 0x7413c827308be 0x1c009856b0b0a 0x1e002862d004a 0x17fc35d86c10021))) (q (q (w 0x18b401282970c8e 0x1c20f8007000a 0xb1c03084ba800f 0x1c005857f004a) (w 0x9401f80250622 0x15fc00485950ada 0x15ca002c005000e 0xf041a7836f010e)) (q (w 0xfa41f585770516 0x1442bd83530442 0x141738025062e 0x1e0ba857d0af2) (w 0x141758571043d 0x44427d4011804a 0xd0c1d5838d023e 0xdb4210847b07b6)))) (q (q (q (w 0x4640438477092e 0xdc2bb80110516 0x15f41e1800d05ce 0x15cc002802505da) (w 0xba4100803b0aea 0xbac00785710d82 0x582008c025000a 0x44009c57b02ba)) (q (w 0x8042ba80070af2 0x3c2b886c105d2 0x1401282ed05d6 0x15ec0ae83ea800f) (w 0x804360831700a2 0x1417482eb001e 0x460ba8571004a 0x13ec05f81f70c89))) (q (q (w 0xf6c23d844d0726 0x15cc1c38577068a 0x3c360800d071e 0x44003857105d6) (w 0x94176857d0786 0xbb40098579000a 0xbac00782010d82 0x15c4012800505d2)) (q (w 0x3631f86c0800f 0x462da80570b65 0x32009c6b30401 0xbac17682e7009a) (w 0xe4401282c5000a 0x36003838b072a 0x4c2db83290021 0xe2c00d83950722)))))) (q (q (q (q (q (w 0xba417582ed05ce 0x940028007001a 0x14175821e800f 0x1c14b8647004a) (w 0xbac007807a800f 0x15c4012800505d2 0x15c00a400d800e 0x16dc194813f0722)) (q (w 0x13b405880ab015e 0xc2c17682e70036 0x14006802504f2 0x191c100400d800e) (w 0x3414b821d0036 0xba417580070616 0x4f4003c025000a 0x401484b4801b))) (q (q (w 0x9400282eb0b0a 0x3a2000c0070ab2 0x2fc240400f800e 0xe6418b84fd0046) (w 0xdbc0078587068a 0xbb42c8802d0b12 0x1564002858509da 0x42c780250ad6)) (q (w 0xe44003800d0b16 0x1062000c0070ad6 0x494010400d8c52 0x88c18b8003001f) (w 0x16141c5858b09da 0x1417580010ab2 0x15ac1cc84fd004a 0x13f405f800d000e)))) (q (q (q (w 0xe2c2c5836f0732 0x164401682e70b12 0x88c1ca858705da 0x142c282eb0002) (w 0x1c2b580250ab2 0x6003856b0722 0xdc2cb4003802e 0x1664001859b072a)) (q (w 0x16842ce859f05ce 0x15fc2b686b305fe 0x9400285950012 0x42b683910002) (w 0xe8c205816a800f 0x2541dd802b0276 0x10433380470782 0x1417380250032))) (q (q (w 0x2fc2cf8345000e 0x42cd836f0016 0x7840928046801b 0xb1c249817b0c26) (w 0xdbc0068317057a 0x2c2bf8005004a 0x42cf859b068a 0x340a885a0801b)) (q (w 0xe642cb820509fe 0x140128003072a 0x15fc00485950ada 0x9401f80010b32) (w 0x1c00485950ada 0x15b41c880010afe 0x3c01540038002 0x2c01280bf022e))))) (q (q (q (w 0x125421080010b36 0x13fc1b783c107de 0xe642cd84290b2e 0xb9c2cc838b072a) (w 0x15fc16283170ada 0x2417f85a10006 0x401280050b2a 0x1ac4000856d0722)) (q (w 0x9400182c50ada 0x10a2003c0010afe 0x117c15282af041e 0xb14003827904e6) (w 0x15b42ca80090006 0x9400280010afe 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h7 h13 h15 h16 h31 h95 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u11 := (R (R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u47 := (R (R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u111 := (R u47 Z2382 47)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u47 Z3235 47) 63)
  have u61 := (R u63 (R u47 Z3239 47) 63)
  have u59 := (R u63 (R u47 Z3242 47) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u75 := (R u11 Z512 11)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have good : Claims4 f s878853 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R Z1745 u66 66) 98),Z3319,(R (R u1 Z18 1) u2 2)⟩,⟨Z699,Z2053,Z3861,Z699⟩,⟨(R u82 Z1103 82),Z2370,(R Z4025 u48 48),(R u82 Z1103 82)⟩,⟨Z1424,Z2802,(R (R Z4115 u43 43) u48 48),Z1424⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1828 98),Z3543,(R u65 Z127 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2115,(R Z3907 u43 43),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1186,Z2537,Z4044,Z1186⟩,⟨Z1490,(R (R Z2880 u55 55) u64 64),(R Z4132 u45 45),Z1490⟩⟩,⟨⟨Z330,Z1901,Z3644,Z330⟩,⟨Z936,Z2252,Z3934,Z936⟩,⟨Z1247,(R Z2644 u123 123),Z4066,Z1247⟩,⟨Z1535,Z2965,Z4154,Z1535⟩⟩,⟨⟨(R u15 (R u11 Z518 11) 15),(R u119 Z1990 119),Z3809,(R u15 (R u11 Z518 11) 15)⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),Z3992,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2707,Z4090,(R u82 Z1329 82)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3113,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1779,Z3331,(R u65 Z27 65)⟩,⟨Z723,Z2060,Z3868,Z723⟩,⟨(R u82 Z1114 82),Z2377,Z4029,(R u82 Z1114 82)⟩,⟨Z1430,(R u127 (R u119 Z2837 119) 127),(R Z4119 u43 43),Z1430⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1839 98),Z3589,(R Z191 u66 66)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3915,(R u82 Z907 82)⟩,⟨Z1202,(R u34 (R u18 Z2557 18) 34),Z4048,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R u119 Z2891 119),(R Z4136 u48 48),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z345,(R u98 Z1932 98),Z3765,Z345⟩,⟨Z960,Z2257,Z3938,Z960⟩,⟨Z1273,Z2654,(R Z4070 u48 48),Z1273⟩,⟨Z1540,Z2994,Z4158,Z1540⟩⟩,⟨⟨Z651,(R u119 Z2003 119),Z3829,Z651⟩,⟨Z1037,Z2356,(R Z3998 u45 45),Z1037⟩,⟨Z1343,(R (R Z2726 u55 55) u61 61),Z4099,Z1343⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3120 u123 123) u128 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1790,Z3452,(R u65 Z31 65)⟩,⟨Z821,Z2094,Z3876,Z821⟩,⟨Z1130,(R (R Z2482 u111 111) u128 128),Z4033,Z1130⟩,⟨Z1447,(R u127 (R u119 Z2846 119) 127),(R Z4123 u43 43),Z1447⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1874 u39 39) u45 45),Z3613,(R u65 Z225 65)⟩,⟨(R u82 Z914 82),(R u98 Z2163 98),Z3924,(R u82 Z914 82)⟩,⟨Z1225,(R u98 (R u82 Z2587 82) 98),(R Z4053 u39 39),Z1225⟩,⟨Z1503,(R (R Z2934 u59 59) u61 61),(R Z4140 u48 48),Z1503⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1943 98),Z3787,(R u65 Z437 65)⟩,⟨(R u18 Z972 18),Z2266,(R Z3951 u45 45),(R u18 Z972 18)⟩,⟨Z1286,Z2682,Z4075,Z1286⟩,⟨Z1606,Z3004,Z4162,Z1606⟩⟩,⟨⟨Z663,Z2041,Z3835,Z663⟩,⟨Z1057,Z2361,Z4008,Z1057⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2757,(R Z4107 u39 39),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3199 u61 61) u64 64),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z1799,Z3536,(R u11 (R u1 Z103 1) 11)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2103,Z3900,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2488,(R Z4038 u39 39),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R u127 (R u119 Z2852 119) 127),(R Z4128 u45 45),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),Z1887,Z3617,(R u65 Z238 65)⟩,⟨Z924,(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3929 u43 43),Z924⟩,⟨Z1231,(R (R Z2619 u55 55) u59 59),Z4061,Z1231⟩,⟨Z1527,(R (R Z2959 u123 123) u125 125),Z4148,Z1527⟩⟩,⟨⟨Z478,(R u98 Z1950 98),Z3801,Z478⟩,⟨(R u82 Z1000 82),Z2307,Z3982,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2696,(R Z4082 u43 43),(R u82 Z1316 82)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4166,(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z667 u79 79),Z2045,Z3854,(R Z667 u79 79)⟩,⟨Z1070,Z2365,Z4021,Z1070⟩,⟨Z1401,Z2793,(R Z4111 u39 39),Z1401⟩,⟨(R u98 Z1737 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,Z3321,(R u65 Z24 65)⟩,⟨Z700,Z2054,Z3862,Z700⟩,⟨(R u82 Z1107 82),Z2371,Z4026,(R u82 Z1107 82)⟩,⟨Z1425,Z2804,(R Z4116 u43 43),Z1425⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1829 98),Z3572,(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),(R Z3908 u45 45),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,Z2538,Z4045,Z1190⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),(R Z4133 u48 48),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z333,Z1903,Z3651,Z333⟩,⟨Z948,Z2254,Z3935,Z948⟩,⟨Z1248,Z2647,(R Z4067 u39 39),Z1248⟩,⟨Z1536,Z2966,Z4155,Z1536⟩⟩,⟨⟨Z610,(R u119 Z1996 119),Z3826,Z610⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),(R Z3994 u39 39),Z1023⟩,⟨(R u82 Z1332 82),(R (R Z2721 u55 55) u61 61),Z4092,(R u82 Z1332 82)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3117,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1780,Z3335,(R u65 Z28 65)⟩,⟨Z816,Z2064,Z3873,Z816⟩,⟨(R u82 Z1120 82),Z2472,Z4030,(R u82 Z1120 82)⟩,⟨Z1438,(R u127 (R u119 Z2840 119) 127),(R Z4120 u43 43),Z1438⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1840 98),Z3591,(R u1 Z201 1)⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3916,(R u82 Z909 82)⟩,⟨Z1222,(R u98 (R u82 Z2577 82) 98),Z4049,Z1222⟩,⟨Z1500,(R Z2911 u128 128),(R Z4137 u48 48),Z1500⟩⟩,⟨⟨Z401,(R u98 Z1936 98),Z3774,Z401⟩,⟨Z963,Z2259,Z3939,Z963⟩,⟨Z1274,Z2656,Z4072,Z1274⟩,⟨Z1541,Z2997,Z4159,Z1541⟩⟩,⟨⟨Z652,(R Z2006 u111 111),Z3830,Z652⟩,⟨Z1038,Z2357,(R Z3999 u48 48),Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2751 u125 125),(R (R Z4103 u39 39) u43 43),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3122 u123 123) u128 128),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1792,Z3488,(R u65 Z32 65)⟩,⟨Z822,Z2096,Z3877,Z822⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2484 u111 111) u128 128),Z4034,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1452,(R u127 (R u119 Z2847 119) 127),(R (R Z4124 u45 45) u48 48),Z1452⟩⟩,⟨⟨(R u65 Z231 65),Z1880,Z3614,(R u65 Z231 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2198,Z3925,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,Z2598,(R Z4054 u43 43),Z1226⟩,⟨Z1504,(R (R Z2935 u59 59) u61 61),Z4142,Z1504⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1944 98),Z3789,(R u65 Z449 65)⟩,⟨(R u82 Z997 82),Z2267,(R Z3952 u48 48),(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),Z2690,Z4077,(R u18 Z1293 18)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3015,Z4163,(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨Z664,Z2042,Z3837,Z664⟩,⟨Z1058,Z2362,Z4010,Z1058⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2781,(R Z4108 u39 39),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z3200 u61 61) u64 64),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1813 34),Z3538,(R u65 Z117 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,Z3901,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1162 119),Z2499,(R Z4039 u43 43),(R u119 Z1162 119)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),(R u119 Z2855 119),(R Z4129 u45 45),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z1892,Z3619,(R u65 Z239 65)⟩,⟨Z926,(R (R (R Z2222 u75 75) u111 111) u123 123),(R Z3930 u45 45),Z926⟩,⟨Z1235,Z2630,Z4062,Z1235⟩,⟨Z1528,(R (R Z2960 u123 123) u125 125),Z4150,Z1528⟩⟩,⟨⟨(R Z509 u66 66),Z1955,Z3803,(R Z509 u66 66)⟩,⟨(R u82 Z1007 82),Z2309,Z3984,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2697,(R Z4084 u45 45),(R u82 Z1319 82)⟩,⟨Z1649,(R (R Z3093 u59 59) u64 64),Z4167,Z1649⟩⟩,⟨⟨(R Z668 u79 79),Z2046,Z3858,(R Z668 u79 79)⟩,⟨Z1071,Z2367,(R Z4022 u39 39),Z1071⟩,⟨Z1404,Z2795,(R Z4112 u39 39),Z1404⟩,⟨(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1768 u39 39) u43 43),Z3327,(R u65 Z25 65)⟩,⟨Z701,Z2055,Z3864,Z701⟩,⟨(R u82 Z1109 82),Z2374,Z4027,(R u82 Z1109 82)⟩,⟨Z1427,Z2805,(R Z4117 u43 43),Z1427⟩⟩,⟨⟨(R Z139 u75 75),(R u98 Z1836 98),Z3574,(R Z139 u75 75)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),(R Z3909 u48 48),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,Z2539,Z4046,Z1191⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R Z4134 u48 48),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z336,Z1905,Z3663,Z336⟩,⟨Z951,Z2255,Z3936,Z951⟩,⟨Z1262,Z2652,(R Z4068 u43 43),Z1262⟩,⟨Z1538,Z2971,Z4156,Z1538⟩⟩,⟨⟨(R Z615 u75 75),Z1997,Z3827,(R Z615 u75 75)⟩,⟨Z1025,(R (R Z2328 u111 111) u125 125),(R Z3995 u43 43),Z1025⟩,⟨(R u82 Z1334 82),(R (R Z2722 u55 55) u61 61),Z4094,(R u82 Z1334 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1781,Z3339,(R u65 Z29 65)⟩,⟨Z818,Z2091,Z3874,Z818⟩,⟨(R u82 Z1121 82),Z2474,Z4031,(R u82 Z1121 82)⟩,⟨Z1440,(R u127 (R u119 Z2841 119) 127),(R Z4121 u43 43),Z1440⟩⟩,⟨⟨(R u1 Z213 1),Z1850,Z3594,(R u1 Z213 1)⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3917,(R u82 Z910 82)⟩,⟨Z1223,(R u98 (R u82 Z2583 82) 98),Z4050,Z1223⟩,⟨Z1501,Z2912,(R Z4138 u48 48),Z1501⟩⟩,⟨⟨Z402,(R u98 Z1937 98),Z3784,Z402⟩,⟨Z966,Z2261,(R Z3949 u39 39),Z966⟩,⟨Z1277,Z2670,Z4073,Z1277⟩,⟨Z1542,Z2998,Z4160,Z1542⟩⟩,⟨⟨Z653,Z2011,Z3832,Z653⟩,⟨Z1039,Z2358,(R Z4000 u48 48),Z1039⟩,⟨(R (R Z1389 u95 95) u123 123),Z2753,(R (R Z4104 u39 39) u45 45),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3177,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1795,Z3496,(R (R u65 Z34 65) u66 66)⟩,⟨Z823,Z2097,Z3879,Z823⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R Z2485 u111 111) u128 128),Z4035,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2849 119) 127),(R Z4126 u45 45),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z1882,Z3615,(R u65 Z232 65)⟩,⟨Z917,(R (R Z2217 u111 111) u123 123),Z3927,Z917⟩,⟨Z1227,(R (R Z2615 u55 55) u59 59),(R Z4055 u45 45),Z1227⟩,⟨Z1510,(R (R Z2938 u59 59) u61 61),Z4144,Z1510⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),Z3792,(R u65 Z450 65)⟩,⟨(R u82 Z998 82),Z2268,Z3958,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),Z2692,(R Z4080 u39 39),(R u18 Z1297 18)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3016,Z4164,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z665 u79 79),Z2043,Z3839,(R Z665 u79 79)⟩,⟨Z1064,Z2363,Z4013,Z1064⟩,⟨Z1394,Z2787,(R Z4109 u39 39),Z1394⟩,⟨(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1826 98),Z3539,(R u65 Z118 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2109,Z3903,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2512,(R Z4040 u45 45),(R Z1176 u95 95)⟩,⟨Z1479,Z2859,(R Z4130 u45 45),Z1479⟩⟩,⟨⟨Z281,Z1893,Z3633,Z281⟩,⟨Z934,Z2223,(R Z3931 u48 48),Z934⟩,⟨Z1236,(R u119 Z2632 119),Z4063,Z1236⟩,⟨Z1530,(R (R Z2961 u123 123) u125 125),Z4152,Z1530⟩⟩,⟨⟨(R Z510 u66 66),Z1985,Z3805,(R Z510 u66 66)⟩,⟨(R u82 Z1008 82),Z2320,Z3986,(R u82 Z1008 82)⟩,⟨(R u82 Z1323 82),Z2699,(R Z4085 u48 48),(R u82 Z1323 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R Z670 u79 79),Z2051,Z3859,(R Z670 u79 79)⟩,⟨Z1072,Z2368,(R Z4023 u43 43),Z1072⟩,⟨Z1413,Z2799,(R Z4113 u39 39),Z1413⟩,⟨(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1777,Z3328,(R u65 Z26 65)⟩,⟨Z722,Z2057,Z3866,Z722⟩,⟨(R u82 Z1113 82),Z2375,Z4028,(R u82 Z1113 82)⟩,⟨Z1429,(R u127 (R u119 Z2834 119) 127),(R Z4118 u43 43),Z1429⟩⟩,⟨⟨Z175,(R u98 Z1837 98),Z3575,Z175⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3914,(R u82 Z906 82)⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),Z4047,Z1192⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R Z4135 u48 48),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z342,(R u34 Z1911 34),Z3665,Z342⟩,⟨Z952,Z2256,Z3937,Z952⟩,⟨Z1265,Z2653,(R Z4069 u45 45),Z1265⟩,⟨Z1539,Z2992,Z4157,Z1539⟩⟩,⟨⟨Z650,(R u119 Z2000 119),Z3828,Z650⟩,⟨Z1027,Z2329,(R Z3996 u43 43),Z1027⟩,⟨Z1341,(R (R Z2724 u55 55) u61 61),Z4096,Z1341⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1789,Z3341,(R u65 Z30 65)⟩,⟨Z819,Z2093,Z3875,Z819⟩,⟨Z1129,Z2479,Z4032,Z1129⟩,⟨Z1446,(R u127 (R u119 Z2843 119) 127),(R Z4122 u43 43),Z1446⟩⟩,⟨⟨(R u65 Z221 65),Z1852,Z3596,(R u65 Z221 65)⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3921,(R u82 Z912 82)⟩,⟨Z1224,(R u98 (R u82 Z2586 82) 98),Z4052,Z1224⟩,⟨Z1502,(R (R Z2933 u59 59) u61 61),(R Z4139 u48 48),Z1502⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z3786,Z403⟩,⟨(R u18 Z971 18),Z2262,(R Z3950 u43 43),(R u18 Z971 18)⟩,⟨Z1285,Z2681,Z4074,Z1285⟩,⟨Z1546,Z3003,Z4161,Z1546⟩⟩,⟨⟨Z654,Z2039,Z3833,Z654⟩,⟨Z1044,Z2359,Z4006,Z1044⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2755,(R (R Z4105 u39 39) u48 48),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3198 u61 61) u64 64),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨Z88,Z1796,Z3517,Z88⟩,⟨(R Z824 u79 79),Z2102,Z3881,(R Z824 u79 79)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R Z2486 u111 111) u128 128),Z4037,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R u127 (R u119 Z2850 119) 127),(R Z4127 u45 45),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),Z1886,Z3616,(R u65 Z237 65)⟩,⟨Z922,(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3928 u39 39),Z922⟩,⟨Z1229,(R (R Z2616 u55 55) u59 59),(R Z4056 u48 48),Z1229⟩,⟨Z1516,Z2948,Z4146,Z1516⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1949 98),Z3800,(R u65 Z452 65)⟩,⟨(R u82 Z999 82),Z2273,Z3960,(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),Z2693,(R Z4081 u43 43),(R u18 Z1299 18)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3017,Z4165,(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z666 u79 79),Z2044,Z3841,(R Z666 u79 79)⟩,⟨Z1069,Z2364,Z4019,Z1069⟩,⟨Z1400,Z2789,(R Z4110 u39 39),Z1400⟩,⟨(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1827 98),Z3540,(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2114,(R Z3906 u39 39),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z2513,(R Z4041 u48 48),Z1182⟩,⟨Z1481,Z2872,(R Z4131 u45 45),Z1481⟩⟩,⟨⟨Z283,Z1898,Z3641,Z283⟩,⟨Z935,Z2250,Z3933,Z935⟩,⟨Z1245,(R u119 Z2633 119),Z4064,Z1245⟩,⟨Z1533,(R (R Z2964 u123 123) u125 125),Z4153,Z1533⟩⟩,⟨⟨(R u15 (R u11 Z513 11) 15),(R u119 Z1987 119),Z3806,(R u15 (R u11 Z513 11) 15)⟩,⟨(R u82 Z1009 82),(R (R Z2323 u111 111) u125 125),Z3988,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z2700,(R Z4086 u48 48),(R u82 Z1325 82)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z2052,Z3860,(R (R Z693 u13 13) u16 16)⟩,⟨(R u18 Z1081 18),Z2369,(R Z4024 u45 45),(R u18 Z1081 18)⟩,⟨Z1421,Z2801,(R (R Z4114 u43 43) u45 45),Z1421⟩,⟨(R u98 Z1742 98),Z3317,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
