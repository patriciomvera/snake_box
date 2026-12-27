import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 47834058006599) (lf 1062978719843958954) (lf 11678220334)) (node (lf 1286289) (lf 12322848423588720623686) (lf 16711884985) (lf 16912859182)) (node (lf 102815948431499) (lf 14497276114) (lf 3440961) (lf 16644595832)) (node (lf 101167352135846) (lf 1585320401457348688) (lf 3391859) (lf 101167352135846))) (node (node (lf 4765048839) (lf 127008023044231) (lf 62129722695729) (lf 16644276344)) (node (lf 811043) (lf 62128917192777) (lf 1974497) (lf 16912924726)) (node (lf 1360121175480811558) (lf 136903762043093) (lf 3342667) (lf 14362124374)) (node (lf 101717107875993) (lf 860261) (lf 3416479) (lf 101717107875993))) (node (node (lf 1695889) (lf 15638143177) (lf 134706483716275) (lf 14631067738)) (node (lf 1368103) (lf 133605092925651) (lf 3514795) (lf 12885450816)) (node (lf 132504104607919) (lf 14765744330) (lf 3408225) (lf 15033213024)) (node (lf 4362592315) (lf 127558852821190) (lf 9664225296) (lf 4362592315))) (node (node (lf 14161436819) (lf 8043708269824413548682) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 6715398561535624495238) (lf 7852466261) (lf 3408175) (lf 14362001475)) (node (lf 6863008549520194945170) (lf 139103053717661) (lf 3342697) (lf 16644874360)) (node (lf 1663171) (lf 8855486620552901755048) (lf 100065759117336) (lf 1663171)))) (node (node (node (lf 1597575) (lf 56630151012359) (lf 62129722712141) (lf 1278019)) (node (lf 1581209) (lf 14027448523) (lf 16980549853) (lf 13087719478)) (node (lf 129205167022219) (lf 53332287348821) (lf 3547567) (lf 119860592590926)) (node (lf 12282380454) (lf 1843417) (lf 3178869) (lf 12282380454))) (node (node (lf 1122313) (lf 1646665) (lf 1657386792527724592) (lf 12214255651)) (node (lf 1859747) (lf 132505178595533) (lf 3162371) (lf 113262180548666)) (node (lf 1450033) (lf 136903762043081) (lf 3490127) (lf 131955757547606)) (node (lf 9150449853405433495704) (lf 1908965) (lf 3441023) (lf 9150449853405433495704))) (node (node (lf 13892968587) (lf 58829979639883) (lf 134156727894194) (lf 1876131)) (node (lf 56628540137479) (lf 133604958691475) (lf 3522833) (lf 119859653066816)) (node (lf 1466419) (lf 53332555817037) (lf 3514795) (lf 131956428636256)) (node (lf 4228341807) (lf 1908841) (lf 119856431841296) (lf 4228341807))) (node (node (lf 954862087519248530) (lf 6241755211) (lf 66528306077785) (lf 13087653934)) (node (lf 12416524455) (lf 16443416787) (lf 3211569) (lf 15033983072)) (node (lf 16443154611) (lf 9298167940976811344028) (lf 3506539) (lf 131956831289446)) (node (lf 11953940565911115726914) (lf 59930565173323) (lf 13087473688) (lf 11953940565911115726914)))) (node (node (node (lf 1335443) (lf 118211393167559) (lf 132507057873069) (lf 14631010394)) (node (lf 1843393) (lf 1712209) (lf 25636356158) (lf 123157516910646)) (node (lf 11879686315) (lf 66526426882073) (lf 3293509) (lf 126457662455886)) (node (lf 66524279136281) (lf 106994141352965631956762658) (lf 3375481) (lf 66524279136281))) (node (node (lf 13624500363) (lf 7047094345) (lf 1990771) (lf 12885426211)) (node (lf 1482915) (lf 114912858284177) (lf 3260675) (lf 12483076154)) (node (lf 62126769446929) (lf 1794139) (lf 3473751) (lf 123159932829786)) (node (lf 483379) (lf 57731273252903) (lf 83572547584016) (lf 483379))) (node (node (lf 927837190414745734) (lf 129206509478091) (lf 66528306159701) (lf 15704809578)) (node (lf 127005338443943) (lf 133605361344659) (lf 3195173) (lf 126456722931776)) (node (lf 100617462112403) (lf 139103053766869) (lf 3342691) (lf 15435874405)) (node (lf 4362543153) (lf 66528037642313) (lf 128652524994576) (lf 4362543153))) (node (node (lf 1253401) (lf 7315628109) (lf 1693419988130267224) (lf 123156980039726)) (node (lf 15637815465) (lf 16443482325) (lf 3424567) (lf 15436636262)) (node (lf 1499191) (lf 6510338127) (lf 3285391) (lf 136355146301546)) (node (lf 1679561) (lf 1630362445917274154) (lf 123155503644696) (lf 1679561)))) (node (node (node (lf 2617319431) (lf 127007083520135) (lf 9298226494919463764140) (lf 15436316774)) (node (lf 1008911880117485712) (lf 53331750412305) (lf 2072769) (lf 128655075131446)) (node (lf 1433647) (lf 53332287234073) (lf 3260743) (lf 136353267253326)) (node (lf 101717107974297) (lf 8929260084949279064226) (lf 3506553) (lf 101717107974297))) (node (node (lf 1187975) (lf 14564270279) (lf 1666395641519816754) (lf 13825064995)) (node (lf 1482925) (lf 50033618231379) (lf 3326211) (lf 131953878499386)) (node (lf 132503030849709) (lf 121510733439179) (lf 3391835) (lf 131956025983066)) (node (lf 1532082) (lf 1612345848116068390) (lf 95667175669776) (lf 1532082))) (node (node (lf 3422740499) (lf 129207314800843) (lf 136905641320629) (lf 16643981347)) (node (lf 100617059360903) (lf 1744981) (lf 3162407) (lf 136352327729216)) (node (lf 102816619585683) (lf 139103053766813) (lf 3457383) (lf 16107044965)) (node (lf 581699) (lf 132506789404841) (lf 16912613392) (lf 581699))) (node (node (lf 6107389971) (lf 15906513101) (lf 13872496542763149099064) (lf 128654538260526)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 3326265) (lf 16107724912)) (node (lf 11437260579666835947542) (lf 1843297) (lf 3482023) (lf 16913399920)) (node (lf 1876173) (lf 130307900137643) (lf 136349643374616) (lf 1876173))))) (node (node (node (node (lf 1138823) (lf 56630151028807) (lf 129758144315562) (lf 12215091254)) (node (lf 1581213) (lf 1504253957957607498) (lf 136904835801273) (lf 102266795671606)) (node (lf 129205167038635) (lf 14497276102) (lf 3473729) (lf 2064451)) (node (lf 101167352135846) (lf 1585320401457315920) (lf 3424627) (lf 101167352135846))) (node (node (lf 1368199) (lf 7896134315035445444742) (lf 62129454063665) (lf 2064540)) (node (lf 1368227) (lf 53331750363153) (lf 1974465) (lf 105565599039546)) (node (lf 11879702695) (lf 119311441764505) (lf 3359055) (lf 15369683030)) (node (lf 136901614297257) (lf 893029) (lf 3359103) (lf 136901614297257))) (node (node (lf 13892968593) (lf 8560262142083443769480) (lf 134706483585203) (lf 15033172003)) (node (lf 30239724199943) (lf 118211795902611) (lf 3547567) (lf 13087801408)) (node (lf 8855301943827497320592) (lf 14698561738) (lf 3440993) (lf 15369764960)) (node (lf 4362592311) (lf 127558852821158) (lf 13087408144) (lf 4362592311))) (node (node (lf 115460667506835) (lf 8634004080183119200394) (lf 9298262528114529304756) (lf 102266258800686)) (node (lf 8486285992611741450374) (lf 7852499029) (lf 3457327) (lf 14362894422)) (node (lf 8929061900174174208146) (lf 139103053652125) (lf 3359083) (lf 2064485)) (node (lf 1728707) (lf 9150634525732254580904) (lf 102264782405656) (lf 1728707)))) (node (node (node (lf 1204363) (lf 98530627489893313900199942) (lf 1639370194860933196) (lf 1597596)) (node (lf 1843353) (lf 14027448519) (lf 16980484317) (lf 113261912113206)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3178821) (lf 123159127523406)) (node (lf 1515577) (lf 1859683) (lf 3309941) (lf 1515577))) (node (node (lf 900803498022609030) (lf 5436416071) (lf 1657386792259289136) (lf 12215148598)) (node (lf 19596607522) (lf 114912858316945) (lf 3187075) (lf 117660227125306)) (node (lf 35737416622097) (lf 119311441666201) (lf 3539279) (lf 133055269191766)) (node (lf 9150449853405299277976) (lf 1941733) (lf 3473791) (lf 9150449853405299277976))) (node (node (lf 1433735) (lf 12175256455500821782594) (lf 134156727763122) (lf 15435874339)) (node (lf 10846928735012479320070) (lf 133605361377491) (lf 3277079) (lf 123158187999296)) (node (lf 63225878470707) (lf 123709890978005) (lf 3539297) (lf 133055940280416)) (node (lf 4228309039) (lf 66528037642343) (lf 123154966773776) (lf 4228309039))) (node (node (lf 954862087519273109) (lf 7315497035) (lf 66528306077753) (lf 113261375242286)) (node (lf 11342766217) (lf 14832836821) (lf 3309875) (lf 1876035)) (node (lf 12416622741) (lf 9298167940976811278492) (lf 3178861) (lf 136354877866086)) (node (lf 1646787) (lf 59930564976683) (lf 113259898847256) (lf 1646787)))) (node (node (node (lf 1597587) (lf 127007486189767) (lf 139104127639757) (lf 15033663584)) (node (lf 10537345169) (lf 53331750412365) (lf 2072825) (lf 12214640694)) (node (lf 15906218155) (lf 66526963769429) (lf 3342661) (lf 128656685744206)) (node (lf 66524816023577) (lf 106994141370980030466244642) (lf 3424633) (lf 66524816023577))) (node (node (lf 1187979) (lf 7047159881) (lf 64329148555315) (lf 12886237248)) (node (lf 1417385) (lf 132506252353743) (lf 3285391) (lf 15369453626)) (node (lf 1369155862660497424) (lf 51133398278219) (lf 3490135) (lf 15369715802)) (node (lf 3959840811) (lf 56631493189671) (lf 10470162448) (lf 3959840811))) (node (node (lf 1225023082331250696) (lf 113813212455051) (lf 1675403390463279188) (lf 16107044899)) (node (lf 100616656707719) (lf 8043744303020015894674) (lf 3227941) (lf 128655746220096)) (node (lf 133602945179827) (lf 121510733455517) (lf 3359079) (lf 15436914790)) (node (lf 1441187619047669808) (lf 13282160193960349040712) (lf 131951059927056) (lf 1441187619047669808))) (node (node (lf 119309428007061) (lf 14832738507) (lf 1693419988130267192) (lf 11677769774)) (node (lf 15637881001) (lf 1761367) (lf 3473719) (lf 15704342595)) (node (lf 31339772796951) (lf 6376087639) (lf 3375473) (lf 16913350762)) (node (lf 1745097) (lf 1630361895557480490) (lf 126454038577176) (lf 1745097)))) (node (node (node (lf 4764803079) (lf 127008023109831) (lf 9298240007367613317292) (lf 15704752234)) (node (lf 319523) (lf 62127843434513) (lf 2040049) (lf 131953610063926)) (node (lf 11142112670088899674150) (lf 66526963769369) (lf 3293511) (lf 16913121358)) (node (lf 136901614297269) (lf 8929278099347788546210) (lf 3539321) (lf 136901614297269))) (node (node (lf 11745239175) (lf 15638012103) (lf 1666395641519685682) (lf 13825761358)) (node (lf 1876141) (lf 63228026200147) (lf 3350935) (lf 133053390143546)) (node (lf 106114751783081) (lf 120960977617098) (lf 3490139) (lf 133055537627226)) (node (lf 1532074) (lf 1612345298024710182) (lf 100065222246416) (lf 1532074))) (node (node (lf 5570224147) (lf 120410416439435) (lf 139104664576213) (lf 16644333688)) (node (lf 127005875364007) (lf 6241820755) (lf 3211559) (lf 16913006656)) (node (lf 133603213631667) (lf 123709890928797) (lf 3506535) (lf 16108003440)) (node (lf 614467) (lf 136904835915977) (lf 10470227992) (lf 614467))) (node (node (lf 18925174802) (lf 15906611405) (lf 16712114393) (lf 131953073193006)) (node (lf 102816082665643) (lf 12617996333166656798742) (lf 3244349) (lf 16241279043)) (node (lf 11437260579666835849238) (lf 53332555800657) (lf 3506545) (lf 136355683172466)) (node (lf 1876181) (lf 129207851638955) (lf 16912678936) (lf 1876181))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 129207784521898) (lf 12483526714)) (node (lf 1843357) (lf 1504253957957607494) (lf 1121530463204868280) (lf 105565330604086)) (node (lf 102816082649227) (lf 14430126278) (lf 3506497) (lf 2064579)) (node (lf 12349530290) (lf 1585320401323098192) (lf 3473779) (lf 12349530290))) (node (node (lf 1630343) (lf 8486430125394151096454) (lf 1657386792527921232) (lf 11677319203)) (node (lf 1400995) (lf 62128917192721) (lf 1843393) (lf 12482797626)) (node (lf 11745452199) (lf 123709622509769) (lf 3440975) (lf 126458199326806)) (node (lf 136901614297241) (lf 958565) (lf 3383707) (lf 136901614297241))) (node (node (lf 1433739) (lf 1663051) (lf 133605898215603) (lf 15033720928)) (node (lf 56628540203047) (lf 133605361361107) (lf 3383707) (lf 113262583201856)) (node (lf 8855301943827497287824) (lf 1810525) (lf 3473761) (lf 126458870415456)) (node (lf 4362592303) (lf 127558852591782) (lf 113259361976336) (lf 4362592303))) (node (node (lf 99516339626131) (lf 8634058123378647646346) (lf 9298276040562678857908) (lf 105564793733166)) (node (lf 8486322024707295297670) (lf 14564368595) (lf 3506479) (lf 14631329882)) (node (lf 12416622771) (lf 9298167940976811344076) (lf 3391851) (lf 2064613)) (node (lf 1859779) (lf 9150666052578913616040) (lf 105563317338136) (lf 1859779)))) (node (node (node (lf 1335435) (lf 98531217785703672605851654) (lf 139104396091627) (lf 13825704014)) (node (lf 1581201) (lf 13893198023) (lf 139104597410012) (lf 117659958689846)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 3195205) (lf 13825253454)) (node (lf 35737953558553) (lf 63229100089443) (lf 3342709) (lf 35737953558553))) (node (node (lf 1400971) (lf 5973286983) (lf 16175177937) (lf 12482723875)) (node (lf 1384611) (lf 123709085573321) (lf 3219847) (lf 119859250413626)) (node (lf 62126769446959) (lf 136903762043033) (lf 3359063) (lf 136353804124246)) (node (lf 1531963) (lf 2007269) (lf 3506559) (lf 1531963))) (node (node (lf 1695879) (lf 12175328513094859710530) (lf 133605831098546) (lf 15436374118)) (node (lf 10847144907794593103878) (lf 120410953375891) (lf 3277083) (lf 12885729344)) (node (lf 11289668611578869858322) (lf 123709890977997) (lf 3162467) (lf 136354475212896)) (node (lf 1581121) (lf 62129454243913) (lf 9664503824) (lf 1581121))) (node (node (lf 47832447000599) (lf 6241787981) (lf 66528305946681) (lf 117659421818926)) (node (lf 15637749927) (lf 16443449557) (lf 3326259) (lf 1597541)) (node (lf 16443187381) (lf 6510338139) (lf 3244397) (lf 16913317990)) (node (lf 1679555) (lf 1630362445917470794) (lf 117657945423896) (lf 1679555)))) (node (node (node (lf 873787397950750854) (lf 127008023060679) (lf 139104127639725) (lf 1278053)) (node (lf 12953297049) (lf 53331750412361) (lf 2072817) (lf 15369420854)) (node (lf 15906250925) (lf 53332287332377) (lf 3162439) (lf 131955220676686)) (node (lf 1405189058262908952) (lf 133606435250403) (lf 3449251) (lf 1405189058262908952))) (node (node (lf 11745239179) (lf 7047028745) (lf 63228563054643) (lf 1597475)) (node (lf 1482921) (lf 8855446076609772716176) (lf 3293443) (lf 126456320278586)) (node (lf 106114751783085) (lf 6107586635) (lf 3211609) (lf 126458467762266)) (node (lf 12550815914) (lf 1612345848116297798) (lf 9663963152) (lf 12550815914))) (node (node (lf 1204243) (lf 129207314784459) (lf 1675405039932047444) (lf 16107462768)) (node (lf 127005875314855) (lf 8929188018558074372242) (lf 3309861) (lf 131954281152576)) (node (lf 102816485367955) (lf 139103053766861) (lf 3408231) (lf 15704342629)) (node (lf 1581241) (lf 13282196222757368004680) (lf 133050571571216) (lf 1581241))) (node (node (lf 14564139161) (lf 15906480331) (lf 1693419988130136120) (lf 15369355310)) (node (lf 8560118009301034123400) (lf 48934106488855) (lf 3522871) (lf 15705071722)) (node (lf 30239992635415) (lf 6376087631) (lf 3441009) (lf 133057014022256)) (node (lf 1876169) (lf 130307900334283) (lf 128653061865496) (lf 1876169)))) (node (node (node (lf 2617434119) (lf 118211393151111) (lf 1974385) (lf 16107405424)) (node (lf 352291) (lf 62128917192781) (lf 2040033) (lf 133053121708086)) (node (lf 1360121175547961386) (lf 103972048106303450790821912) (lf 3342663) (lf 119861129461846)) (node (lf 106115288719529) (lf 1876069) (lf 3187075) (lf 106115288719529))) (node (node (lf 13892722823) (lf 14564335817) (lf 1666395090623021106) (lf 14362001443)) (node (lf 1876149) (lf 63228026216531) (lf 3449251) (lf 136351925076026)) (node (lf 132503030849705) (lf 120960977617098) (lf 3318163) (lf 136354072559706)) (node (lf 12550815914) (lf 128108608413863) (lf 102264245534736) (lf 12550815914))) (node (node (lf 12013707411) (lf 129206509461643) (lf 139104664576181) (lf 2064419)) (node (lf 127005338427527) (lf 7852433491) (lf 3309863) (lf 13825065027)) (node (lf 133602945163411) (lf 123709890863261) (lf 3539303) (lf 16242221170)) (node (lf 811075) (lf 136904835915945) (lf 10939990040) (lf 811075))) (node (node (lf 14765236372) (lf 1062970472298815690) (lf 16712016089) (lf 133052584837166)) (node (lf 96218878664843) (lf 12617996332616565440534) (lf 3350935) (lf 16241942642)) (node (lf 11437260579116744491030) (lf 12986944728738600517712) (lf 3539313) (lf 16913416306)) (node (lf 1026937276964864194) (lf 129758144512202) (lf 1277987) (lf 1026937276964864194))))) (node (node (node (node (lf 1335431) (lf 47834057990151) (lf 1941613) (lf 12886179904)) (node (lf 1253521) (lf 1504253957890457670) (lf 16980549869) (lf 12214362166)) (node (lf 129205167055019) (lf 1777753) (lf 3522881) (lf 117661569302606)) (node (lf 12349530278) (lf 1843421) (lf 3539315) (lf 12349530278))) (node (node (lf 13356032135) (lf 8486466154191170060422) (lf 1657386792527921200) (lf 11678277678)) (node (lf 1466531) (lf 123709085573325) (lf 1135043461647171776) (lf 13087752250)) (node (lf 96768768688294) (lf 136904298930391) (lf 3457359) (lf 128657222615126)) (node (lf 9150449853405433594008) (lf 1876195) (lf 3408255) (lf 9150449853405433594008))) (node (node (lf 1695883) (lf 50033081294923) (lf 134156727894226) (lf 1876003)) (node (lf 56628003266567) (lf 120410819158163) (lf 3490065) (lf 117660629778496)) (node (lf 8855301943827363070096) (lf 53332555817045) (lf 3490145) (lf 128657893703776)) (node (lf 4228341815) (lf 127008761233574) (lf 117657408552976) (lf 4228341815))) (node (node (lf 954862087250813074) (lf 1679437) (lf 2039929) (lf 11677491246)) (node (lf 11879653543) (lf 14832804051) (lf 3522863) (lf 15033172035)) (node (lf 12148170901) (lf 8265136760400524181660) (lf 3457387) (lf 128658296356966)) (node (lf 630857) (lf 1925227) (lf 10201096216) (lf 630857)))) (node (node (node (lf 1597579) (lf 98531217821732469624815622) (lf 132507057873101) (lf 14362574934)) (node (lf 1843345) (lf 114363102478534) (lf 778303) (lf 119858981978166)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 3227973) (lf 15369617486)) (node (lf 66524816023607) (lf 106993846205060452603936802) (lf 3252619) (lf 66524816023607))) (node (node (lf 1663115) (lf 4899528713) (lf 1085497268139327664) (lf 12483584058)) (node (lf 1417379) (lf 132505178595529) (lf 3252619) (lf 123157785346106)) (node (lf 62125695688721) (lf 9150593986187708924056) (lf 3424599) (lf 16913186902)) (node (lf 3959840811) (lf 1892455) (lf 3539327) (lf 3959840811))) (node (node (lf 1695919) (lf 120410416455883) (lf 2007157) (lf 15704342563)) (node (lf 100617059377319) (lf 133605092909203) (lf 3178789) (lf 15369502784)) (node (lf 102816619602099) (lf 139103322218715) (lf 3195235) (lf 16913268832)) (node (lf 35738356228145) (lf 66527500755017) (lf 126453501706256) (lf 35738356228145))) (node (node (lf 10256632912558071889926) (lf 7315529805) (lf 66527500640313) (lf 119858445107246)) (node (lf 12416589993) (lf 14564368533) (lf 3359031) (lf 1876163)) (node (lf 16443154581) (lf 6510338135) (lf 3342701) (lf 131957099724906)) (node (lf 1745091) (lf 1630362445917470762) (lf 119856968712216) (lf 1745091)))) (node (node (node (lf 1105927) (lf 118210990497927) (lf 130307900154029) (lf 1876124)) (node (lf 15100747921) (lf 62128917192783) (lf 2072801) (lf 126456051843126)) (node (lf 129754184655018) (lf 66526963769417) (lf 3211591) (lf 133054732320846)) (node (lf 106115288719541) (lf 8634112179769926238370) (lf 3473785) (lf 106115288719541))) (node (node (lf 13892722827) (lf 14027399367) (lf 1666395641519816786) (lf 1597603)) (node (lf 1876137) (lf 1728595) (lf 3318163) (lf 128655343566906)) (node (lf 97318524526737) (lf 12765570287955625001034) (lf 3359067) (lf 128657491050586)) (node (lf 12550815914) (lf 1612345848116297766) (lf 10939924496) (lf 12550815914))) (node (node (lf 188435) (lf 129206375243915) (lf 139104933028083) (lf 16241680498)) (node (lf 127004935774343) (lf 8929206032956583854226) (lf 3326245) (lf 133053792796736)) (node (lf 133603213615283) (lf 121510733389981) (lf 3424615) (lf 15705350250)) (node (lf 1581233) (lf 132506789404873) (lf 136349106503696) (lf 1581233))) (node (node (lf 972878684850651272) (lf 14832771277) (lf 1693419987324829752) (lf 126455514972206)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3211577) (lf 16107044931)) (node (lf 11437260579666835947558) (lf 6376054863) (lf 3457393) (lf 136355548954736)) (node (lf 1745101) (lf 130307900334251) (lf 131951596797976) (lf 1745101)))) (node (node (node (lf 4764917767) (lf 127007486173319) (lf 62129722695761) (lf 16241623154)) (node (lf 417827) (lf 53331750395921) (lf 2040001) (lf 136351656640566)) (node (lf 1360121175547961382) (lf 123709622509781) (lf 3244363) (lf 123159664394326)) (node (lf 136902151184567) (lf 827491) (lf 3219847) (lf 136902151184567))) (node (node (lf 1433745) (lf 15638077641) (lf 134706483716307) (lf 14362632278)) (node (lf 1026919682631073954) (lf 120410953392339) (lf 3482023) (lf 16912957498)) (node (lf 106114751783057) (lf 14765744338) (lf 3375457) (lf 16913219674)) (node (lf 2588730) (lf 127008828350631) (lf 105562780467216) (lf 2588730))) (node (node (lf 14161191059) (lf 129207314768011) (lf 134706483601589) (lf 2064547)) (node (lf 127005875298439) (lf 6241853525) (lf 3359023) (lf 13826023502)) (node (lf 133603213598867) (lf 139103322218653) (lf 3211625) (lf 16643981413)) (node (lf 1630403) (lf 128108608430249) (lf 95667712540696) (lf 1630403))) (node (node (lf 1286297) (lf 1695823) (lf 16712016057) (lf 136351119769646)) (node (lf 129204361732267) (lf 118761685926086) (lf 3375425) (lf 16643981379)) (node (lf 101717107957927) (lf 1585320401457348696) (lf 3359091) (lf 16913465464)) (node (lf 1630279) (lf 129758144512170) (lf 1335452) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e062e5812f0ce1 0x19923c1c3a30815 0x16fa3c2c12f0262 0x1e1e3c285b9025a) (w 0xa023c4c40b0849 0x1e223c5c29706e2 0xed23c4c4250746 0xeda3c6c1d903ba)) (q (w 0x7f23c7c09b0142 0x8441814791847a 0x1e5612881fd0f27 0x154a3cbc7870855) (w 0xf2c3a647998b4a 0xc6c2f9479b8e8a 0x1e7e2d284fe8f3b 0x1ddc3a4831b0bed))) (q (q (w 0x141e26185068f43 0x1e763b5879d0e89 0x14043d1c5950b25 0x164c2ca85748f4b) (w 0xcba3d4c42b0f4f 0x10fc17f87ab847a 0x125c24983fd051e 0x166a3d6c45b090e)) (q (w 0xe541e0459b8986 0x1ec612083028f5f 0x70433881070d5d 0x1e1c08e47b3838a) (w 0x1ede19581fc8f6b 0x10fc1fe82510f2a 0x116c24383ad060a 0x1ee62d284de8f2b)))) (q (q (q (w 0x1eee0e281c30cc1 0x1ef62c985950a85 0xf2c23847bf8706 0x1f0e02680148f83) (w 0x1e543d6825d059e 0x16b424847ad860a 0x1f1e2d184908f8b 0x1f2e2c887c9898a)) (q (w 0xc123e6c5a50b21 0x169429f47cf887e 0x14fc2d285a28fa3 0x1f561c187d38922) (w 0xed43ebc7990b21 0x173a3ecc3cb0f82 0x9f23edc769054a 0x14f426a428b8516))) (q (q (w 0x1f760f480ab0a22 0x94424484870515 0xa2e1d6821103fa 0xeec3efc4bf0ab1) (w 0x2fc07f80e28fc3 0x1f8e0c4818501d2 0xa2e22d828b0f59 0x1eb605280a907fd)) (q (w 0x1a343f2c1c30921 0x41c33647e782ba 0x1fa63468161018a 0x5c406581c50921) (w 0x12b426d80cb8fd2 0x1f641dc83930a9e 0x1c84370863d0862 0x168c3f385530796))))) (q (q (q (q (w 0x1fa63e08591098a 0x13741c980cb076d 0x146c25684b70a9e 0x5c3f4820b0a2e) (w 0x154c2d187e7002a 0xf2c3e08591098a 0x1c84370863d0862 0x3840ae80148197)) (q (w 0x3b405f80ff0046 0x12b610983c70782 0x9fc22780cb0e4a 0x1ca4249872d08ba) (w 0xdb412e83ff092a 0xa2c38f82590e3a 0x7f411484970f5a 0x116c24383fd04a2))) (q (q (w 0x166c23c40cb875a 0x614090818b09ce 0x2fc07f866d01c2 0xf0406080ed0792) (w 0x113c1d68213078e 0x1f2c3e0447981ee 0x70423c8725096f 0xb4c00281b90d56)) (q (w 0x117422780cb089a 0x125439484930e5a 0x116c12881fd07fe 0x96438e836d075a) (w 0x1eb4145871f07fa 0x137a065c497090e 0x4b409081d30f3e 0x13763e684ee88f3)))) (q (q (q (w 0xc6c2f6807f0c1d 0x124c39680cb0a37 0x1eb414584970e3e 0x62c0c240cb890e) (w 0x6222a7c3cb08e6 0x13142a983b70182 0xf2c1c5854f0b22 0x166e12c833a8a9f)) (q (w 0x11ca3cfc107036d 0x1f360e1818f0f96 0xdb43e6854f0d19 0x1c941e5859b0e3a) (w 0x32c1ca843f0882 0xa2c396871f0e52 0x125c24a8493089e 0x32e24387ad0912))) (q (q (w 0xa2e0f081e507f9 0x38a065c4870196 0x3a40118015008a 0x19441d78189030a) (w 0x8fc1f2454f8dea 0xf1c1e0828f01aa 0xeb42a787670436 0xf922a7c493092a)) (q (w 0xa3c11f87e781da 0x124c10d83c70782 0x1f3434c47e9892a 0x113c22682cf0a9e) (w 0x1d9c24987710796 0x1dbc1d687270fd2 0x32c3a3836d092a 0xc1c180454f892e)))))) (q (q (q (q (q (w 0x17423f5c7c10f9b 0x1fbe15287ed8082 0x1534255856b0f12 0x154c2ba83b50726) (w 0x16442c984c5097a 0x8440fe82670fd6 0x153c221830503fe 0x193c22d8431089e)) (q (w 0x1d1c3aa86f50de6 0x124c3b883cb092e 0xeb439387e90ece 0x12ae24a80cb0ede) (w 0x12ac39b82cb0675 0x12ae06587270912 0x5742d187e50d31 0x94c2c88015098a))) (q (q (w 0x8743b381fd0fd6 0xdb4182821b0422 0xeb4226833f0e6e 0x194422d8489089e) (w 0x1dc424a876f0dea 0x1c9c24b87470926 0x1f0a2a7c4ab0196 0x94e37a865104a6)) (q (w 0x168c3c4c5a50ae5 0x1f961e584910856 0xb3c129802f04c9 0x1bd4255854f0596) (w 0xc12129c0cb0e4e 0xe5c21f84ab8436 0x194437a872704a6 0x47a065c3ad0196)))) (q (q (q (w 0x30406d8679038a 0x63c1e48699078a 0x1f0423a84710ece 0x131425e84df0b26) (w 0x4c41c1853f0a86 0xaac15881fc84a7 0xa4412985d10a9f 0x1bd422783ad051e)) (q (w 0x135626a80aa8fd3 0x11c415c83d10fb9 0x12f4296859305ee 0xe0c29f8543098a) (w 0xa4411b81fd04ce 0x1bcc327844f075a 0xdbc18687550dea 0x9f40fe42b983fe))) (q (q (w 0x164c3e087670426 0xeb41c18543097a 0xdbc18686f5089e 0x1bce0ae818484fb) (w 0x1fae0c5818f0d32 0x1fa415c87ef04f9 0x1224243833b0e6e 0xc3424a876f08b6)) (q (w 0x1d1c1b784930ee2 0x9f614680cb092e 0xf42e882a504a5 0x94c3f642b9889e) (w 0x1dbc227827d0fde 0x124c3b8830d092a 0x32c24b874706de 0x13140e087c684a7))))) (q (q (q (q (w 0x11d40dc85910d6e 0x1dc4186844f0fd6 0x125c3a3836f0926 0x9f612984430196) (w 0x14cc3e084c10b31 0x7fc10f82f70ece 0xdbc186844f0572 0x5412d83408573)) (q (w 0xadc13e82d30572 0x1dbc3b8874704a6 0x125424986510dea 0xbcc22d8489092e) (w 0xb420142538196 0x964169427d84ba 0x15b215cc3fd089a 0x102c26984c18b1e))) (q (q (w 0x130428747c78156 0x131a260c1e90816 0x13ec0df44c78a92 0x6fe05584d3095e) (w 0x6ea257c0c50235 0x9f43e144fb81ee 0x1fa612984870f5a 0x4c415287a90f81)) (q (w 0x56c0c247a98796 0xcec21f83fc8fd7 0x1fb6244848704b2 0x6da3f7c023030d) (w 0x132c03747f182b6 0x7c10685190966 0xc3417b82f903b2 0x4b40e9406f86de)))) (q (q (q (w 0x1d243d986710967 0x1466152861c8997 0x14b4280806f0995 0x16442c984c5097a) (w 0x70423c406f88e6 0x1bc3bb86bd0cfe 0x6140c581ab00e2 0x6e407f80e102e2)) (q (w 0x3b406082b7017e 0xf041e3844d0792 0x7f41148213095a 0xebc1ca83fd04a2) (w 0x124c13f844f075a 0x116c24c8497092a 0x121c13e87ad08ba 0x1be07b8055000a))) (q (q (w 0xeb4114c15d0fc5 0x137c08e427d800a 0x63c23a8591098a 0x714096827d0d2e) (w 0x1eb422e844f0cee 0x12543b480f7090e 0x11d213ec4930ed6 0x8a434b44798f96)) (q (w 0x1ad40e08479031e 0xdbc186827d020e 0x113c1d6876b0e8a 0x1eb422e84970926) (w 0x9f60378005090e 0x12da265c15f0371 0x8a434d47b3889e 0xeb4186818f0f66))))))) (q (q (q (q (q (q (w 0x121c3d6845d092a 0xdbc13e806f000a 0x1043da867e84fb 0x16ac25f84e3009e) (w 0x1ddc1b784990922 0x1ece07b8493092a 0xdbc248427d84fa 0x11d42c884c50b46)) (q (w 0x113c13e87b3061a 0x63c114869084fb 0x168c262859108e6 0x117422783ad0922) (w 0x1d3400284870f5a 0x125c3a484930f36 0x9f43988373092a 0x9f603787ed092e))) (q (q (w 0x70c26582290d05 0xeb4037827d0382 0x1424387ad08ba 0x8a602085bc80df) (w 0x1af435c830d0f52 0x125424986af0d6a 0x70425b427d892e 0x63c0c286968f53)) (q (w 0xc343d484790316 0x38a3d4c36f0382 0x6140c480e9009e 0x4b4062811e8f67) (w 0x1ed4027867e8f6b 0x138c3d9876b0d3e 0x1ea424885ab097e 0xdbc0e08005089e)))) (q (q (q (w 0x1ece00287b28f53 0x1ecc34d818f08f1 0xdbc3d48777061a 0x1a423d4c1c1089e) (w 0x62c0c780c10306 0x16442ab8473076e 0x168c2d484c5097a 0x1e6c39883730922)) (q (w 0x1ea43a4874d0e8a 0x124c227827d0382 0xe2c3d68497092a 0x11040db848707fe) (w 0x1fa403783ff072a 0x94c3f684870196 0x1be24382530516 0x1a8c065c1c70921))) (q (q (w 0x1f8c0dc82538d0a 0x18cc36182b9000a 0x57c129427d87fe 0xa941c1425382ba) (w 0x5401e85bf0517 0x168c2a1827d04a6 0x16442c984c5097a 0x117422786d10f82)) (q (w 0xdb431984950daa 0xff412e87ed0d92 0x116c36186d3090e 0x1b6418682f3075a) (w 0x126403786cb0926 0x724090427d892e 0x1a8c262866509be 0x2fc0dc859101fe))))) (q (q (q (q (w 0xf2407680c108e2 0x84c25683c1078e 0x1174227830d04fa 0x124c36c84970d96) (w 0xffc07b825d0c66 0x121c1fe825103fa 0x126403786c30da6 0x113213ec3ad08b6)) (q (w 0xf400a82cf04a6 0x168c2a1828b0b7e 0x16442c984c5097a 0x1794368831b0f82) (w 0x8443d887950782 0x9440fe827d0d8e 0x113c1d683fd04ba 0x1b54361845b090e))) (q (q (w 0x18cc24986d9092a 0x1b4c3f686c906da 0x125c24c806f0d96 0x9f60e4866484a7) (w 0x6dc35180430922 0x153c14742b987f6 0x1e1215cc6c30572 0x16fc152842b009e)) (q (w 0x12f42d185750572 0x16442c981ff098a 0x113c1d687c10fb2 0xae61e5838b06da) (w 0xc1c18683010d8d 0x10fc22086d10572 0x1fb43648253072a 0x1b2c36986d50db2)))) (q (q (q (w 0x125c24a849300de 0x1a0a037c45b0932 0x1c72129c1c10386 0x1cc215cc36d06de) (w 0x110615c871f06e6 0x472256c3cb0f2d 0x70433144c581f2 0xc3428d44df838a)) (q (w 0x11bc215451b8706 0x15cc0e983830aeb 0xf122c9c4ff0a7e 0x57c00a478581ba) (w 0x63c0bb4795814e 0x8ec1de83e28f2f 0x5b60b68464877b 0xf8e11b823d0605))) (q (q (w 0x1ea621287890aa5 0x8dc11282a903f9 0x1b2c1a786da8f5b 0x36c1e147b18d92) (w 0x1b8c31f80148f67 0x1984027868a8f6b 0x1f8e02280148fb3 0x1fa633086890c56)) (q (w 0x197c38287e30d01 0x1fb62a485468fc7 0x15e429347f38a0a 0x14a62a485288a4f) (w 0x12f427847f589ca 0x13c62d28536897b 0x190400a45378a7e 0x1c1400a46418dca)))))) (q (q (q (q (q (w 0x18cc00a47f78cbe 0x1ba400a47f98d86 0x18bc00a46458c8a 0x86c147462f8d4e) (w 0x16a62d484908d4f 0x1fee1aa824f0681 0x1c223dbc3230f6d 0x138a3fec641008e)) (q (w 0x140c08f87ff897e 0x1914023870a9003 0x201602380149007 0xdbc371863f0e0e) (w 0xddc38f48079006 0x201e403880986e2 0x202e385804f0ce1 0x2036365836f0d8d))) (q (q (w 0xdbc383804f0cd9 0xa9c0fe480f9016 0x204636786c5054f 0x19260fe86490029) (w 0x204e3a1836d0e65 0x20563a7836d0e7d 0x13be27f85a509dd 0x1654297481782f6)) (q (w 0x14b62d2852c8a5f 0x15f621584c30af9 0x2066344862b0029 0x138c40dc5790b55) (w 0x207608f84e38922 0x1492261c4c309cd 0x63c396481f8a5e 0x622410c6c70d1a)))) (q (q (q (w 0xd540fe482381b6 0x1a34186869e904b 0x63c3a648278d22 0x1342414c6910d96) (w 0x13de05584f70b3e 0x2fa415c4970d41 0x7a231fc7230c7e 0x197c05f482d8a16)) (q (w 0x12ec26b465f8eca 0xeb422444bb8156 0xdbc35544d7874e 0xb34180482f8d5e) (w 0x20ce02387f89063 0x20d602380450cd5 0x20de05180a70311 0xc12419c8330d89))) (q (q (w 0x199241cc1df03c6 0x1a14027883b8396 0x70c3ec483d8d8a 0x100a41ec83d038a) (w 0xe541ff483f820e 0xd3e1a7833e9083 0x14fc421c5a50a45 0x14e2423c285108b)) (q (w 0x165429245398b42 0x212e06d83c49093 0x21360ef81e5078d 0x652427c3cb0771) (w 0x6ea27bc75f09ee 0x19a400a4851820a 0x20dc00a48538c4e 0x5242ac839106f))))) (q (q (q (q (w 0x1d1a31dc6df0c76 0x59c0344857871a 0xe9c1d6844680d3 0xc8c161830082cf) (w 0x38e05180e290b3 0x6122d6c5490b59 0x12fc2bb485b82b2 0x19b4186867e897f)) (q (w 0x7cc0fb82b490bb 0x158e2d2856290bf 0x69a430c7a708ed 0x74a0d3c1a9016a) (w 0x20040e941a98256 0xd0a400c48f0256 0x1d3a431c245056e 0x16542c1486586de))) (q (q (w 0x15fe2d2857e8b07 0x2002433c1590371 0x78c1a14869818a 0x164423b486b83c2) (w 0x10661d5841890db 0x1cc2437c1650371 0x12a2438c70b06ea 0x426784a98b3a)) (q (w 0x114423a48738156 0x21de18d847490eb 0x5da43cc5a10b01 0x3e4090487b89ba) (w 0x2240c885f090fb 0x16042d0855490ff 0x20a22aac43d0776 0x16060b8874d10fe)))) (q (q (q (w 0x21fe36280890bd5 0x22063b8818f0da5 0x13760bd84dd08ed 0x220e0c6818f0bf1) (w 0x221635e80f90cfd 0x221e330818f0cc9 0x22263a583710e2d 0x222e34883710d15)) (q (w 0x22363a683710e31 0x223e38d83710e9d 0x21c41b683710e11 0x224615781fc90e3) (w 0x21da449c0c50241 0x1840dc48778322 0x225e06283ba912b 0xe6605483a70731))) (q (q (w 0x2266016802f0809 0x226e385836f0e0d 0x2276404844104b2 0x10aa44fc18f03a5) (w 0x11da450c2a5025e 0x10341ff48a38796 0x1e263c48522914b 0x2092430c8610855)) (q (w 0x229e19d882586a2 0x19261a883550c91 0x1b7e37483710dbd 0xd0a44dc8091135) (w 0x123c44948a9859a 0x22ae17684609127 0xcfa277c4ef02f1 0xd4419f48ad86b2)))))))) (q (q (q (q (q (q (q (w 0x159e2bc856686a3 0x18ea2b2c5a10ac9 0xfca2d0c64506e2 0xd6430748af871a) (w 0x222c02387c29163 0x1aba315c6890c56 0x1ff23e1c6a906e2 0x9fc026880306da)) (q (w 0x3140bb47fd90e2 0x1ab41b686ae9167 0x1d141b68734916b 0x1d1c1b68736916f) (w 0x1d141b887109173 0x6441b8887e9177 0x21fe4468581031e 0x214a45ec06d0be1))) (q (q (w 0xd0a45fc04d009e 0x4ac2e948c184b2 0x46409688c38cf6 0x230e3c388c2918b) (w 0x1ec2463c52d0ae5 0x125c36d48c986de 0x23360c886d89197 0x18c0b582ef00d5)) (q (w 0x84418f81fc80d7 0x155a177c3050602 0xe2418045958b2a 0x1b0c1568810919f) (w 0xd341a048118d8a 0x234617581fc869b 0x20ce362804d1065 0x1b2a469c273067d)))) (q (q (q (w 0xc940fe48d59196 0x61c3424325863e 0xc1246bc18b0322 0xbac19f48d9843a) (w 0xb3441948db83fa 0xc1446ec36d0d92 0xa34465880d0d96 0x2cc0d548df84fe)) (q (w 0x1b2c1c4830291c3 0x1b141bb86c706e2 0xb3446748e391be 0x1b0c4718025002a) (w 0xdc4365802f0c66 0xddc36383750d92 0xd04319c8df0d8a 0xb0c408828e919f))) (q (q (w 0x1b1c1b686cb1066 0xdd4362863306e6 0x1b1c18288cf0d92 0x204646786c906e6) (w 0xc141f182e703f9 0x204436786c304ee 0x233e31986c5051e 0x233c1b883750f61)) (q (w 0xdcc46447b19022 0x1ec640887b10d8e 0x50a408c1b90d45 0x1b6a0a1c1450166) (w 0x1b0c3678211104a 0xdc4362836d0d92 0x232c40687b10d96 0xdc436488dd067a))))) (q (q (q (q (w 0x232c40686cb06da 0xe3436941458c66 0xb2c19f46338da2 0x203624e86ca8f63) (w 0xa9a464c25f0685 0xacc14742a7855a 0xace2be84e6855b 0x38a273c8390dc5)) (q (w 0x6242bec18501d2 0x17a42ee8014919f 0x4254850a8bbb 0x2b400a44a983d2) (w 0x142e1c58448815b 0x19b22f4c15b0311 0x19ba46ec66b06ee 0xe5a46fc66d06e6))) (q (q (w 0xdc43384397874e 0x7dc1b548e38cd6 0x15242bd436986d2 0x15ee0ad81b886d7) (w 0x23961aa82550681 0x111a473c7b70605 0xb1419f88e985e2 0x23b608481ba91d7)) (q (w 0xd0a477c259051d 0x56c22648d391a6 0x23ce3e9837e91e3 0x124419b85390b4d) (w 0x91e12384a891eb 0x12a60b4844308c1 0x6ce1f981b30879 0x11da47bc4930d41)))) (q (q (q (w 0x1efe1e5831b0f7e 0x1d3c47cc4930e99 0x23f6037844a91f7 0x93425c84fd0a41) (w 0x104c1fe424d8002 0xdac2a3452184a2 0xa9414584ad06d7 0x56c22445478b72)) (q (w 0x240622d868091ff 0x240e1c188450501 0x19ec482c40d0d01 0x242614b8424920f) (w 0x242e06a83d90785 0xdfa486c2950705 0x2404223490f8636 0x14ca489c3f51223))) (q (q (w 0x12422d6c4910b5a 0x6840c345a78b4e 0x144c0f440d381a6 0x245601383c28a27) (w 0x1fc248bc3210601 0xbb418049198212 0x124440d85589237 0x206e33d83cb076a)) (q (w 0x246c225815d1009 0x1a02402c6690c4e 0x1f5c23b491b8926 0x19dc33d83cb076a) (w 0x247602387948faf 0xc140ff89050fad 0xc1c19185df0322 0x2404223838b0cc2)))))) (q (q (q (q (q (w 0x247e24c86808647 0x245c33f83230601 0x125c3404323900a 0x1ea63d483b4900b) (w 0x5248bc8050ce1 0x10b415a4835906a 0x20d2490c3790082 0x7dc490483582ba)) (q (w 0x24863348227051e 0x198448e80cb0cc5 0x240422588350cd2 0x16ac13f86690c4e) (w 0xf2c21285770af2 0x248433882ad0cf6 0xa3c148891b0cfe 0x19a419188df044e))) (q (q (w 0xdf2065c677080e 0x1ea2156c5a30fa2 0x14ca191c3cb052e 0xc8c48345338a92) (w 0x1f022d1c407040a 0x16742cb858908a6 0xe4c2bb854d0af2 0xf2c14b8323084a)) (q (w 0x19cc31286670cf6 0xb6616c840707ce 0xb622c4c1090f29 0x814218885d120a) (w 0x199216cc67f0cda 0x109c24881cf094a 0x16942bc85730b56 0xf2c1da85530ab2)))) (q (q (q (w 0x241433b867b0fae 0x101c48084470716 0x19c433f820506ea 0xc14336891b05b2) (w 0x32c3358669044a 0x16e20e7c6770cde 0x15cc212829b012e 0xf2c1da85530b4a)) (q (w 0x2404223838b120e 0x101c0e783110bbe 0xb64338867f040a 0x894182866d1236) (w 0x19dc065866b0cd2 0x109204bc9130686 0x19ec1e587c10f4e 0x142427a40cb8cee))) (q (q (w 0x12440bc85af039f 0xd461a8868085b3 0xc1227ac025051d 0x19fc191859783fe) (w 0xc94190866b0ce2 0x19a433a830111b2 0xf415a432383ee 0x1ea620681f709ea)) (q (w 0x168c3e8c4930cfd 0x19c433b87a90cd6 0x111c1c583230cda 0x25c206867b08b6) (w 0x217204bc4070cee 0x125c04b43238926 0x32a04bc9130d02 0x2442065c67b052e))))) (q (q (q (q (w 0x25e04b85a3872a 0x89e14784f5044d 0x1ea601685890215 0x7f43ebc4130d01) (w 0x19d43348097106b 0x109446382f6812f 0xe0a463c297040a 0x241e2bb85790a8a)) (q (w 0x89c1488911884a 0x19b442e88c70cd6 0xf2c3eb81fd0582 0x19d433d891b0cfe) (w 0x25c15b84070cd2 0x2414338836d0cee 0xa9401e85b88faf 0x97400a89110cf6))) (q (q (w 0x21741e588c70cd6 0x189c33d891b0cfe 0xb241b682b7080e 0x9d40fe82c10cda) (w 0x19dc04b86750cd2 0x1f5e33887d7120a 0x1f5c33782c51069 0x201433a8669012e)) (q (w 0x19d416088348faf 0x61a463c0970cd2 0x9ec1a0491381de 0xb1616281fd04ea) (w 0x112248ec0d50785 0x7a2490c45902a6 0x16240b0450f8a1e 0x19d441a492381aa)))) (q (q (q (w 0x97411148358cd2 0xf041e18027002a 0x2cc08983e5080a 0x54c10f80e0924b) (w 0xf9405f83c10786 0xf0c10f8922924f 0x248e05a83950782 0xf041e180270445)) (q (w 0x24ae10f83c69253 0x24b612e801501ae 0x3b41e3821f0f51 0x24b41ca84051246) (w 0xbda3d4c395124e 0x15dc0ff85790a62 0xf940768425078e 0x19ac14b89290792))) (q (q (w 0x217422489250f52 0xb2416082e90cda 0x19a433a8627106a 0xe5404b82b7080e) (w 0xdb448d867b0fae 0xf043f383c68a63 0x14c4162866e8aef 0xb1633a80970cd2)) (q (w 0xb2449284970835 0x19a4313883503ee 0xb1433888c7012e 0x246c3eb8675072a) (w 0x115c3404097920a 0x115e07683e0858b 0x1192288c51103d1 0x14c6223844d02d2))))))) (q (q (q (q (q (q (w 0xf9c334858911f9 0x137c24c86648b13 0x15e42d585890922 0x165c1da45598ab2) (w 0x100c1fe838b0ab2 0x7f404b825111b2 0x19c41b686750cd2 0x32c2b5840a8ab3)) (q (w 0x111c2a6844f0b3a 0x1894333838b0726 0x32e1f384310ce6 0x154c2d2853f0705) (w 0xdb433b83cb076a 0x165c205c67b052e 0x19ac18083070196 0x7f413386710ab2))) (q (q (w 0x19fc1e586750cd2 0x1a0433b867b1236 0x229a2a9c681092e 0x12642a3455984aa) (w 0x19a412882270556 0x32c20542278cee 0x2174113866b040a 0x19fc33d82670cee)) (q (w 0x156446f866d0cde 0x32e33a86690d02 0x32c113c4970ce1 0x1a042ac866f0aa6) (w 0x246c33a866903fa 0x99e15684908197 0x32c155c4950d01 0xab642383828197)))) (q (q (q (w 0x19ea29dc5490a75 0x206c33b4549896e 0x15262a486768aa7 0x238c46e831f0601) (w 0x156602082b4863f 0x102a2bcc53f06fd 0x151a205c677040a 0x19ec24b86710082)) (q (w 0x19ac24a86770932 0x125c338885d0816 0x111c1c58681092a 0x102e336891b0cfe) (w 0xffc1fe803104c1 0x32c480840a8a8f 0xbac246440b8602 0x25c340845b0816))) (q (q (w 0xd44337440b8196 0x155a1a8c0cb0816 0xd2c338440b9092 0x19b446f836f0b36) (w 0xdb4460866e8aaf 0xc7c2ab82ef0ce2 0x7dc334867506a2 0x81414040cb8196)) (q (w 0xc7e102878a85df 0x21741a8c3c908e1 0x155e33f86691252 0x32a2c4c21b05fd) (w 0x1f430045978b46 0x155c110801500ba 0x1e2c29185a50b22 0x19d4313857703fe))))) (q (q (q (q (w 0xb14335867b0cd2 0xaac2268447089e 0x165c0fe827304a2 0x19a433a88050ce2) (w 0xe541fe8031048a 0x32e04b80cb1082 0x74a162c1ff0509 0x9541a64523831a)) (q (w 0xe660f28398869b 0xe5a034c05d00d1 0x29c0b143978152 0x38605180e082c7) (w 0xb4a072c0a301c9 0xeb423042d383c6 0x118e1d6846288c3 0x88a1cdc0a90735))) (q (q (w 0x78c16b422383be 0x42e052810a85af 0x432087c0a5021d 0x784130410d814a) (w 0xb560f182d484c3 0x8921dec3a90779 0x29c0b0422583be 0x5b61d6816c82c3)) (q (w 0x992232c3ad08c9 0x784131426583c2 0xf861d483e084c7 0x106a1f2c3a907c9) (w 0x734461441b8756 0x165e02388be8aaf 0x12a22cdc3ad1155 0xe841e944a9875a)))) (q (q (q (w 0x114e1d2845287a7 0x92a107c1d9041d 0xe841ea424b83b6 0x11561d2845487ab) (w 0x33204fc09f0299 0x76410640cd8136 0x82e0ec820a829b 0xe3a106c0a10721)) (q (w 0x2841c9438f8142 0xe4e0ef87ac8723 0x13da2d1c1c30f2d 0x64c46b44f78cb2) (w 0x9360ed824c8b4b 0x21ca15cc2b90a35 0x76c123451b813a 0x189e1b88902848f))) (q (q (w 0x225ac4b50001 0x12c400044b98972 0x12c626780aa8003 0x2aa267c4d10155) (w 0x14340f440ab89a6 0x13462d7849083d3 0x1322248c5ab0921 0x16742a644c98a12)) (q (w 0x14262ce851489a7 0x133a26cc59d09b1 0x167c0f444cf8b3e 0x2ae2c780aa83d3) (w 0x2286c58f0a1d 0x14f425a40018ae2 0x143e29e8510896b 0x13e2276c4fd09d9)))))) (q (q (q (q (q (w 0x13f425c44f989fa 0x28e05180148973 0x52058c0b10029 0x29400a40a98152) (w 0x29e0538014814b 0x52057c0af0029 0x195c00a44fd8c9a 0x145632a80148a23)) (q (w 0x5229ec5ff0029 0x194400a454d8cb6 0x562db80148ae3 0x2fa003c007017d) (w 0x4405f400d801a 0x2fe31b80be8023 0xe3a106c1dd0419 0x7741c8438f83ba))) (q (q (w 0x8361cf820c8723 0xe421c7c39f071d 0x7941cb4391873e 0xe6e1d3839a872f) (w 0x12a21dec0ed0779 0x79405444a985d2 0x2fe37780be8153 0x13f22c7c809101d)) (q (w 0x1bf428844fd8de2 0x145637c85148a23 0x153229ec60b0a79 0x1bd42b8454d8e02) (w 0x562e180148ae3 0xb4a2cec1ff051d 0x167e03080a70442 0x622177c24905dd)))) (q (q (q (w 0x1c05345ab8046 0xf3c3ee45af801a 0x16de00288ce879f 0x23a22e1c7c909fd) (w 0xba422645ff85ce 0xbc13246378892 0xb4a326c28f04cb 0x3cc1f2465180c2)) (q (w 0x195e016810c8cab 0x11da32dc5c303a5 0x214a377c1d30f4a 0x1be60068011000e) (w 0xcfa285c1490a15 0xb3c1824797856e 0x1ea6089841a8f4b 0x1b417c47ad880a))) (q (q (w 0x133c2af83d28faf 0x157e12c834087a7 0xc122dbc0610b6d 0x19d437c47e7804a) (w 0x144c02b84b88df3 0x206e12488f4901f 0x99a41ac2970505 0xd8c0fe4267852e)) (q (w 0xadc19b484786c2 0x229e18b87dc9093 0x24c33287870b25 0xc6c30085df012a) (w 0xadc17f40958706 0x1e2c19b81ff1157 0x1f143f68094917f 0x25633f82970f92))))) (q (q (q (q (w 0x19ea461c07f0c01 0xf0204ac0950556 0x247c33248c7842a 0x23763e9838091af) (w 0xe5429848df852e 0x23d61ca83fc91d3 0x111a480c2970fa9 0x11c222dc45b0582)) (q (w 0x1174224490388a6 0x27a491c153120b 0x9541fe417382e6 0x9c42604925881e) (w 0x249e1e584250983 0xfb2496c1ff0605 0x1802497c27104d2 0x12ec2b0493186b2))) (q (q (w 0x24ce10a82fe8ac3 0xcfa49ac7f306fd 0x90417f4937904a 0x24e606582150f5e) (w 0xd0a49dc345067d 0x97c1a0493d848a 0x11860b48460927f 0x6e2034c06900ed)) (q (w 0x86432a4077829e 0x37c1e383c3030e 0xf1c11d83c28433 0x250624484468cab) (w 0x6124a1c0310375 0x9cc2a3494582da 0xc0a2a3c39511ea 0x85c18149478442)))) (q (q (q (w 0x252e27f81d29293 0xbda424c2451091 0x40c0dd494d840a 0x254610a8302929f) (w 0xd0204ac095122d 0x12ec2c6491784c6 0xd5c1a981fc92a7 0x101413d87a886a7)) (q (w 0x124c04a47a987fa 0x9c07040958d02 0x255e3cb843c92ab 0x25561e189550781) (w 0x6240c3816502c5 0x1f724adc0df12b3 0xb14181495d8466 0x257e20783fc858b))) (q (q (w 0x2586194832103f9 0x1e421edc3db118d 0x10da3c8c2eb04ee 0x622463c5a90b06) (w 0xaf44a6496382b2 0xb4422645ad8b5a 0x25961b58380929b 0x22fe42184f1117d)) (q (w 0x11224b3c27703f9 0xf6a328c4470ca2 0x134c25843db872a 0x9142ce49698722) (w 0x13c417b83370b3b 0x1ea41a0496b8a5a 0x25be10d83c092db 0xbdc19b82910b39))))))))) (q (q (q (q (q (q (q (q (w 0x14fc299853b06fa 0x25433587c90f8a 0x79c0a6459d857a 0x15c25c824d0a3a) (w 0xbe417b8337003e 0x936089810a83cf 0x12e60fe885910a5 0x4ce09984cf09d1)) (q (w 0x214a274c21d0605 0x10da01ec03d006e 0xc3c3eb451d88aa 0x22a645488528faf) (w 0x25c6336892d0769 0x25b2498c9310681 0x22541a1497384b2 0x25de1b5842892eb))) (q (q (w 0xc124bcc3530681 0x14fc2788337056e 0x86c353824506fe 0x25ee18380950cd6) (w 0xbe417b801f0299 0x25f610d8302829b 0x10120f3c2bd03cd 0x18024bfc25d005a)) (q (w 0x24c4340498186a6 0x25ec4be493184b2 0x12324bdc0950cd6 0x221c0c283050952) (w 0x1e1c20981d30316 0x12643328041056a 0xdf42a586810a0e 0x25f41838791047a)))) (q (q (q (w 0x246c33f86750cd2 0x254335821b0cf6 0x19c4337897b0522 0x1e4618383028953) (w 0x1e4c27484b90bbd 0x14841bf83070636 0x19d4334897f0d02 0x1fb41cc80950cd6)) (q (w 0x19fc33884a90f8a 0x9444af44a99236 0x25fc27488528973 0x12a615584a88f27) (w 0x19a42af83e31049 0x19ac12c86a70cea 0x221e2548681012a 0x9644bf84f51151))) (q (q (w 0xf2c4b2842489eb 0xa4420386770cf6 0xe641fe84f5085a 0x19c42548259110e) (w 0x254335891b0cfe 0xaf44b58578885b 0x157a254c0950cd6 0x96414782131302)) (q (w 0x19d433484a90cde 0x19b404a866b0cfa 0x79c498866e8953 0xdf429f852d09e2) (w 0x18941f383af0522 0x12a404a866b0cce 0xbda254c66d0cfa 0xaac4b944f58a5a))))) (q (q (q (q (w 0x9641fe855f0916 0x12a41cc859d0cde 0x19ac216866d10ba 0x246c33e8671012a) (w 0x7f415f84aa885b 0x25f43538241049e 0x15da127c6750cd2 0x19d44be82410556)) (q (w 0xdfa254c21b12de 0x217447945798f7a 0x19c404a866b0952 0x10b4334839b1236) (w 0x8428b820a8953 0xa7422883b703d2 0x154c2a483cb0542 0x25433386730cf6))) (q (q (w 0x16762d485950cee 0xa8414e84510fb9 0x199c339867b0a92 0xaac2ce45498c4a) (w 0x16763e4853f06fa 0x25c228bc1e90a2d 0x165433b867b0796 0x167415583070b52)) (q (w 0xaac2a4459d85e6 0x14fc2ce885d06fa 0x12a433b838d0f92 0x19fc338842d0cf2) (w 0xd9a216c67d1236 0xa743ee44a983e6 0x32c16481fc8b3b 0x19a410f821310a6)))) (q (q (q (w 0x7fc1da40cb8cea 0x221e01180e08f7b 0x25c0fe825111e9 0x19d433483db08b6) (w 0x1fec0fe43db872a 0x24c648d867e9153 0x15dc16782410f25 0x19d41ca89390f5e)) (q (w 0x32c2bb47938436 0xe5433a81f303ee 0x24e61e483c48197 0xc024afc8f30ce1) (w 0xb3c01e4965859e 0x237415285b90602 0xc1c233885d0cf6 0x257c49880950cd6))) (q (q (w 0xa3a216c42d0ce2 0xaa4448493184a2 0x162421f896e8553 0x99613286a6887f) (w 0x10b22c4c15f0379 0x13c40f3442d8556 0x79e1bf853f0a5a 0xe0a278c50f0b15)) (q (w 0xa3419e4891861a 0x86c3c8433d860a 0x25ae1a2855e92bf 0x25c604a866b085a) (w 0xcfa495c0df1255 0xac43c3497385a2 0x25ee17282d68563 0x12324c0c2d711b1)))))) (q (q (q (q (q (w 0xe2c1fa8437089e 0xb940fe824112de 0x25f412884ab056e 0xd1433a86690d4e) (w 0x19ac33e8681085a 0x1fc19743f5812a 0x8f4020885f1307 0x15fc1fa849312fa)) (q (w 0x19ac33686010a7e 0x16e21fac681012a 0x19ec1fa828b0082 0xfd633880950cd6) (w 0x25f412084930aed 0x19a41fa839b0782 0x19ac10d86810cea 0x1a0424a866d012a))) (q (q (w 0x19c42a487d087eb 0x1a043e4853f0706 0xfd42a4c4950ce2 0x249a1fac6810cfa) (w 0x15cc3e8837b062e 0x19dc24a867b0f92 0x199c33983e712be 0x10b4338866f068e)) (q (w 0x1f421bdc0950cd6 0x19dc1c686810aa6 0xf2c455851c8fa3 0x162c1058021076e) (w 0x8b4416850f0a12 0x19cc33d87d103fe 0x10b41a383490cce 0xc1c04a866d0ce2)))) (q (q (q (w 0x16542d38879071a 0x257c24a86770b52 0x19b41fa837b0cf2 0x19f434080950cd6) (w 0x9042bb422d8cde 0x14240a6437b8782 0x7c40743f5905a 0xe0c17c82f70542)) (q (w 0x1f243e2853f0a66 0x199c33984950cf6 0xd1c1a486810c4a 0x8b415e8671085a) (w 0xfd200fc66f0cfa 0x14fc29983830542 0x19cc33d87c90f8a 0x21721fac0950cce))) (q (q (w 0x8b4179801f1236 0xafc454401f8ce2 0x8fc33a8669067e 0x25c41cd896f049e) (w 0x7c21683450cd2 0x8b604a866b0d02 0x1e5a127c971003d 0x7c216851d868a)) (q (w 0xf0422883508f2f 0xbdc13681ff07ea 0x14fc2c885330706 0x125433f87c90f8a) (w 0x10b433887970926 0x8b433683af0d02 0x19f412786690736 0x1a04338822d0646))))) (q (q (q (q (w 0x8b42a48680845b 0x25ac335424f8cfa 0x7fc3c84351812a 0x19e41c685530a93) (w 0x125433f885d06a2 0x1a0400f867d0926 0x93c338822d0cee 0xf6c3c9401f885a)) (q (w 0x9e413a86a6845b 0xac4214424f891a 0x1234160840703fa 0xe0c2a284bf0956) (w 0x19a412782650522 0x19c421683450cea 0x7c116867b0932 0x1a0424a80950cd6))) (q (q (w 0x9e63e78576849f 0x99411e823f087d 0x19d4127827903e2 0x1254116821b0926) (w 0x2543358681003e 0x11dc21181d2845b 0x1fb43d184ff0706 0x8f63e285a90f92)) (q (w 0x19ac10d87910459 0x97447a422d812a 0x19440f980cb012e 0x124c1f3839500de) (w 0x107c1f64097892a 0x134c2c5820d1206 0xe0c150882d0a1e 0xccc3f687a30aca)))) (q (q (q (w 0xfd43e285a90b4e 0x19b442e80970cf2 0x199c33983af045a 0x7c21880950cd6) (w 0x10b433783470692 0x19ec249867f0ce2 0x240a04bc681092a 0xa84287858b0f96)) (q (w 0x229a065c7d30706 0xf2c06583470692 0x19fc33d80970cee 0xd241a38493092a) (w 0x189433386730cde 0x7c218842d0ce2 0xd143d840978d02 0x32e04b801f085a))) (q (q (w 0xa2c2dc89730079 0x10b41a286710fa6 0x2543358097003e 0xc8c34084950cf6) (w 0x7e06586810ce2 0xa2c01ec36b0855 0x16e43c38095854a 0x32e15e82f8812f)) (q (w 0x6e2116c2bd05ed 0x9441cd423f8f2a 0x93e0f88577051e 0x27e04f84ed0a25) (w 0x15a200fc805003d 0x25dc14542658a52 0xe542bb4279854a 0x119405c841a8563))))))) (q (q (q (q (q (q (w 0xf1434b4323890e 0x10ac1e483518796 0x209c1c18545097e 0x1a34348836f0d3e) (w 0xf6e24a86a086d7 0xfd63dd885104a5 0x2062216c0810c05 0x1f4c14543f587ea)) (q (w 0x125434d80330b76 0xfd640c83f50d42 0xfd61fa83790c55 0x1a8221fc8f70d3d) (w 0x13b634284878932 0x1a122a9c82b0d21 0x4bc095869b0946 0x12541b5869a8ad3))) (q (q (w 0xa642b486a10926 0x19842dd882b0d22 0xe401180250d16 0xdae179804d0096) (w 0xa942c5c7c90b25 0x124c24a869f0d36 0xdbc2b481c50d42 0x16ea312c82b0d22)) (q (w 0x209a312c625085a 0x21ca339c493092e 0x210c02982850036 0xa2c2a5853f0992) (w 0x1a6c34882a50262 0x1a8424a84970ce6 0xfc02a83770b76 0x189433087e90fb2)))) (q (q (q (w 0xbcc34986290d0e 0xd0a00dc4ed06d6 0xdae1668305051a 0x21ca312c1930d3d) (w 0x210c08f82850042 0x222c14b85930f72 0x1a4c31486870d16 0x19ce0e2812d06f2)) (q (w 0x1324029801910e5 0xa2c3dc854b023e 0xa940e2812d0b26 0xc1411c88248033) (w 0x1a3c166833d0602 0x1042dd801906da 0x1a7c34d86850ce6 0x1a8424984950932))) (q (q (w 0x18a434386950d12 0x6c34680550d26 0x1a7c18d85e08033 0x146a19ec49f0112) (w 0x130c08e811f018e 0x25f434b883d09a2 0x16ec028856904fe 0x1408c86930d0e)) (q (w 0x1a3c1b680550016 0xc1c180833d059a 0x10b400c801b0d1a 0xc1c16240198aa6) (w 0x164c1fa8843067b 0x124c24a869f0d36 0x6c34681c50d42 0x1a2c14c85690c56))))) (q (q (q (q (w 0x16ec4158691008e 0x13b400c88190066 0x10ac120835087eb 0x22434f869b065e) (w 0x83a1a8c49f0946 0x1a7c34d8509095a 0x1a8424984950962 0x14c142822f06a2)) (q (w 0x15142648843097e 0x18a41c1854b0a7e 0x6431581190d26 0xb941838023002e) (w 0x6c34683050606 0x1343458299004a 0x16ec2b4882b0d22 0xab200bc3f50072))) (q (q (w 0xc04182830703fe 0x94c3e2401986e2 0xa0c12486990f3e 0xdc429f87ed1086) (w 0x1a3c30180830d0a 0xa6400c8061059a 0x1fa43ec803f0b76 0x1a3400b86610096)) (q (w 0xc6c21f401b8036 0x1fc2f0801b0706 0x1f641b882990c06 0x5c330803f0b76) (w 0xe5420240178aa6 0x4400688188037 0x111a107c0070d2a 0x6ea117c2ed05ca)))) (q (q (q (w 0xe541174351820e 0x10b603e809887eb 0xf0a21fc19308e9 0xa64313447581a2) (w 0xdfc29b8336895b 0x13b603f86028993 0x98228dc95308a5 0x101429bc3ff04ea)) (q (w 0x13c627889028a8b 0x1bba107c695041d 0x1eb22a9c12d0796 0x11222b4c8f5072a) (w 0x49a315c15708b2 0xa24121467381a2 0xd541a18263051a 0x7f2121c33f104a))) (q (q (w 0x17c2144c7fb0426 0x1a260c68829065a 0x147a157c2af051d 0x1d3a055c24b0156) (w 0x147e3a4824b892a 0x47a377c4c30239 0xd6430942b38566 0x8e449b888e8f23)) (q (w 0x1e4e16683050602 0x13c2c785a110e2 0x1d0c08c80450096 0x205c0e947978dd2) (w 0x1ec64bd83028f5b 0xd0c1a082e712cd 0x1f3e059810e8f97 0x1134223816902c1)))))) (q (q (q (q (q (w 0x1f6611c82248fa3 0xb34402c3050602 0x111c0b4844c901f 0x58422648178596) (w 0x183240bc2cb102e 0x1e4c2d0482b8106 0xdc4383870f008a 0x1b7c438879706de)) (q (w 0x234c46d46df8096 0x1e5e06d81868f27 0x1b7a3d6c18d0f59 0x3b407046df809e) (w 0x1a4242fc3c1078e 0xb9418146898d12 0xff210ec21d11b2 0x1442126c405049a))) (q (q (w 0x144640380a9102e 0x13f440bc21b078d 0x2a400a80a310d2 0x1040238597100e) (w 0x22c439748a7809a 0x86c42f48a9867e 0x236612c84049163 0x2d407481630309)) (q (w 0x1b2a46dc95901c6 0x19c43c0812d011a 0x31c43949038dbe 0x24de0c985529237) (w 0x100a4b3c12f0b79 0x145c1054971880e 0x21e421d420b83b2 0x25de261811a8a2f)))) (q (q (q (w 0x26162e5836d0b91 0x261e2f8836d0bdd 0x2626338836d0cdd 0x1d4a4c5c14b02ed) (w 0x26361d383a912de 0x148a4c7c0830c31 0xdb43474523825a 0x1b7c4c449918d22)) (q (w 0x1d241b687389313 0x1d2c1b6873a9327 0x16041b6873c8e77 0xe7c4394581831e) (w 0xdb43a641dd83ba 0xdc43a149958e7a 0x8ec18149978e1e 0x20430949998482))) (q (q (w 0x21fc43d88a29337 0x17c243dc48f111a 0x223a451c5eb06e2 0xdc438a499d8926) (w 0x218c21e499f8e92 0x13842b2887907e6 0x1f62431c38d1126 0x1f661828301004a)) (q (w 0x224e46d802312b1 0xf2c43d85490771 0x13cc3ef8495133e 0x123c446887f02ee) (w 0x238c45d80c5111e 0xb34449888b0296 0x1f6416588890dbe 0x218a279c7c310e2))))) (q (q (q (q (w 0x124c27947c381f2 0xb40dd44f3911e 0x222a444c5a110f7 0x154c03a887f030e) (w 0x941818307065e 0x12642d081450046 0x12541a0899f005e 0x238c24781f106aa)) (q (w 0xb3415f88bb0dbe 0x2234438888f0fb2 0xd6404c487f933a 0x9413188e70682) (w 0x265c41c80030072 0x222443f8871111e 0x223c3ec82cd0932 0x228a279c4f310e2))) (q (q (w 0xc0c4738307126e 0x51444c85a1004a 0x238c41c848f0932 0xb3445d89970dbe) (w 0x223c3ec82cb0732 0x21fc4ce888d10e2 0x154a279c4f3133e 0x169624781450b4a)) (q (w 0x13ce447849509e5 0x21fe0118025078d 0x21fc18282cb0735 0x1e4a444c839004a) (w 0x20e41828301042a 0x85447380988f27 0x1264412835506b2 0x13cc4cb8839111e)))) (q (q (q (w 0xbc43883410066 0xf144cc81fc86ab 0x94447888911ca 0xafc16685a10046) (w 0x265c27983550f26 0x12321aac83910e2 0x93c209859b04ee 0x26641f281fd016a)) (q (w 0xf1c1e282e5072a 0x86c255898d0606 0x12542498839075e 0x23bc409424f86aa) (w 0x10441c81fd056a 0xc0c18282e506aa 0x1ff4167839884ef 0xad61aa87fb0a42))) (q (q (w 0x264c4ca85a5116d 0xcac47789871312 0xc1c15a827707c6 0xd5424a83050606) (w 0x169213bc4930932 0x21641808987060e 0xad63fe89890586 0xed407b86ef0ab9)) (q (w 0x1484209838b0806 0x22dc1e582b503fa 0x204c4c48993132a 0x155c2498839091e) (w 0x1b7c0208499028a 0xa3410881ff092a 0xad61aa824f04ee 0xad41b586490681)))))))) (q (q (q (q (q (q (q (w 0x93c13b8211051a 0xd5402680471072 0x20640c788a6849f 0x11c41c88550a9a) (w 0xe6a13bc355009a 0x86c2558577059e 0x26242c08868856b 0x13ce1aa8041130a)) (q (w 0x62c18083070aa5 0x5c467818700c2 0x265415a88b709e6 0xdac40989891326) (w 0x1264249814504ee 0x20e436f848f092a 0xad61278355009a 0x12641b582770289))) (q (q (w 0x84418183290c9a 0x93c15a81f107c6 0x52c3e1421186aa 0x93c46c8570849f) (w 0x6f427e862f0a22 0x2942cb88191162 0xdac42a80a70152 0x13402388390dbe)) (q (w 0x128c0a2427786aa 0x2624097812b1326 0x84413b8814856b 0x10415a89848423) (w 0x6e445a427786aa 0x217c1c5843d0296 0xadc10d86df02e2 0x12ac167873b00c2)))) (q (q (q (w 0xd5402680470146 0x47c27088791072 0x262410880c104ee 0x7540a24277891e) (w 0x6140c583e39002 0x12ac03082771322 0x11c10880a30182 0x26144c48839009a)) (q (w 0x22e213bc3550082 0x3041dd838d049a 0x1cec1cc8159116e 0xc1414681ff02ba) (w 0x9dc07288cf00c2 0x11c10880a30dbe 0x3961aa8839009a 0x157426182b5023d))) (q (q (w 0x123c4c4898501ca 0xd5410880c10082 0x11c10880a306d6 0x3961aa8839009a) (w 0x5bc03342118b1e 0x123403e82e900be 0x1fc1ac84071152 0x13842b2860f07e2)) (q (w 0x96439380f9023a 0xd020b7c48f048a 0x3041f1427786b2 0x1840c281890316) (w 0x219c35542b58686 0x4bc15a872f02de 0xd14183838482df 0x6e4030833f0486))))) (q (q (q (q (w 0x228401483c90e5e 0x131c3f6857300a6 0x1b8c39184e50f72 0xa61b782a5025e) (w 0xe6c1a1828d078d 0x1c940de858900c2 0x47406080c501ee 0x1b8c2478029023e)) (q (w 0x25d2014c12f06de 0x1a340238029113a 0x844026880702de 0x3941b7889b0882) (w 0x10a407b89708053 0x161426184bf023a 0x1cac0a5843d0b0e 0xd0c1c582b705a2))) (q (q (w 0x1b7c247889d049a 0x39441782110882 0x1c94144885e8487 0xb44395839b049e) (w 0x1a343718723058e 0x90c39788a90e4e 0x5bc3468029105e 0xa94023804d100e)) (q (w 0x110444d86df025e 0xa61b7821101ca 0xa42e380810c1d 0xd02014c36f01ca) (w 0x5be1a182d505ce 0x123c0e9819311f5 0x10fa121c0291206 0x123447d844f0622)))) (q (q (q (w 0x158c3d183f1080e 0x3e412184ff0a02 0x17c412282590e8e 0x1d3c03f835904ee) (w 0x844220889b0c26 0x90e07280290e3e 0x90c0a280830c25 0x1840c241458052)) (q (w 0x93e17382d48487 0x1340dc81591005 0x20bc014889b1012 0x1d1213bc0e5028a) (w 0x1d1c1cd886310be 0x1d2c1a18259051a 0x5243ca806101ee 0x84436f81b90376))) (q (q (w 0x11040a2882f0dd2 0x200c02382770d22 0x394404889b009a 0xdbc3a440298052) (w 0xa601480e50e52 0x1cbc014849510c9 0xa60728029092a 0x3961ff82750809)) (q (w 0x10aa0a2c2970b89 0x20ec34242118536 0xa5c48842758f76 0xa26459801e84ef) (w 0x1b6a15ac41107fd 0x1c3174355825a 0x49a1b5c6b3001a 0x3400380a50146)))))) (q (q (q (q (q (w 0x441b54385817e 0xe16008838486d7 0x1c00680110ff1 0x18dc0b643e38d9e) (w 0x12c3fc443f8892 0x138612486c88883 0x13ce022804b0161 0x292220c0450881)) (q (w 0x1fc30345118096 0x8c02780e28a43 0x9f613e86a28abb 0xf1a2c0c6550445) (w 0x8143634587872a 0xe541e145898da2 0x3bc07481268b1f 0x16863cc83b68b37))) (q (q (w 0xb4a2d2c1d50a41 0x13c131464985ce 0x1ad2326c34311a6 0x7fc10283c91096) (w 0x210c3d1828508ee 0xc341c1853f0a86 0xc0435482990d56 0x1d402785bd0d5e)) (q (w 0x62c24780870116 0x137c0e081a50d7a 0x6240ac80610b4a 0x1cee09281b48dbf) (w 0xffa27ac20509e9 0x18123ddc0ff082a 0x1b7c0bf81b900fe 0x13f236fc5a50382)))) (q (q (q (w 0x7fc10283c91096 0x210c3d1828508ee 0xc341c1853f0a86 0x22c3da86450532) (w 0x18ec2a6801510aa 0x12c022803f0b2e 0x16940e2818b091e 0x230a36fc6df034a)) (q (w 0x13b436f85a5038a 0x1c52276c5a50386 0x6aa2d2c299054a 0xe0a36fc099064e) (w 0x516247828b028a 0x1f0e3ec80db00a1 0x9da2aec4ab0ab9 0x186430e860d0796))) (q (q (w 0xc6c2ed42778c42 0xc6c2f747fb8c42 0x137c13e47fd8e7a 0x200614d87be84fb) (w 0x1abc401c4970d7d 0xa14421853f028a 0x16f4354848f0536 0xa641564807860e)) (q (w 0x201c35c42ad891e 0x7fc15686af0942 0x1841808305060e 0x13c35480db0312) (w 0x1ea403c03f0b7a 0xab41048001099a 0x1afc20a84008003 0x9841dd838d0d6e))))) (q (q (q (q (w 0x66c0f885950022 0x1af40ff82250a4a 0xc1c18d8303058a 0x3a409282990002) (w 0x1aec0c486af0182 0xb3c03080850732 0x1f6435a8605059a 0x178c35485bd100e)) (q (w 0x123c35286b30c5a 0x154027803f09da 0x1b6a000c04510aa 0x82636c807b8926) (w 0x13b404185e50636 0x2640cf87fa8777 0x7fc27682ad0776 0x102c16243bb8606))) (q (q (w 0x1d241e5829b0772 0x1b2c0cf84a30e9a 0x7fc24783bb0e8a 0x1840c480c10606) (w 0x1efc38a43bb8602 0x67c25185a50e32 0x1b142f587111016 0x13b40c5848f0776)) (q (w 0x16fc04185b28777 0x62406d83bb0803 0xfc08c830100c2 0x7040228855009e) (w 0x70401f84008777 0x75436244018002 0x18418281ff055a 0x102e18380db0312)))) (q (q (q (w 0x4408b840704ed 0x123c04181970946 0x1f424a8364822f 0x1b4436c88010daa) (w 0x45c04c85e50d8a 0x123c19781f103ea 0xc1c0e084ed0316 0x3a402f82c3059a)) (q (w 0x12043ec80610312 0x1840c481250246 0x13c01f840b0fb2 0x754365405f8382) (w 0x21541dd840100be 0x17e00081c1008a 0x45e04280910c0d 0x600081c100be))) (q (q (w 0x1efa02fc1c90c01 0x17c3024277854a 0x6000827d0106 0x6ac06c81650311) (w 0x18121ddc4ed04fa 0x41dd84018106 0x1336025827c8817 0x12c02f4525833a)) (q (w 0x14941dd840b0106 0x9dc33d405f8002 0x177c2dc86770ce2 0x67c26643bb8cfe) (w 0x1a12000c00100be 0x17e12986a3038e 0x121a129c8430505 0x102e000805f038e))))))) (q (q (q (q (q (w 0x4205840100bd 0x10062a8820c8003 0x2012205c2490501 0x11400a4487859e) (w 0x622266c04b007e 0x1a960ac85258e76 0x98a035c06b0601 0x1932131c34311a6)) (q (w 0x21ac02580a5059a 0x69a326c107020a 0x56418081d50902 0x12c05284ed0372) (w 0x29444a8001020a 0x182c00081050096 0x200606c81888ff7 0x5c24981c30db5))) (q (q (w 0x2944b184ed034e 0x20c02581251072 0x69e00081050ff6 0x12c22081c30fd1) (w 0x69c0dd47e98232 0x71437c41a78002 0xe442a47fb87c6 0x6ec00040338066)) (q (w 0xb40128854900f 0x1f0a409c3051013 0x1ac074855d0102 0x14005815912c6) (w 0x201c44a806b9026 0x13b400081a704ea 0x2ec1a9807c8abb 0x6ac3fd86df0652)))) (q (q (q (w 0x714340432989da 0xd4e03e83590db6 0xd4c04c834d0649 0xca405980b7021a) (w 0x62416b816500ce 0xc0c01182e50bd2 0xb4019880910aa 0x9d4403806b1072)) (q (w 0x15742768001034e 0x1ae0e586a08003 0x2086c49f0001 0x20c311400183aa) (w 0xca6083854483ab 0xd361f181c3041d 0xd4e30181c30c0d 0x9e22a2c1070809))) (q (q (w 0xc41fe42798636 0xa5c1c0455d87fe 0x166c016810e900f 0xf2c21348098166) (w 0x207c1404813825a 0x1640b9428185ee 0xa40e188f280b3 0x3e41f7417386f2)) (q (w 0x90411c87ae87df 0x88c00282d2902b 0x20be3fa811e904b 0x7f241dc47f030d) (w 0x196a207c40f07ae 0x1f842484859831a 0x217433847e1871a 0x1af418885e290bb))))) (q (q (q (w 0x71e0e3801690c7 0x219618683110be1 0x21942fc830f0e99 0x1c7c18d85ec8bf3) (w 0x110c030816290cb 0x2194396444382d2 0x67e0cf85f98bf2 0x21962f5830f0e0d)) (q (w 0x110e18084430309 0x67a434c8550f69 0x18442a419f834e 0x12c1808185008a) (w 0x21c61cb844c834f 0x17e2444c02d024d 0xc1c24f819f034e 0x121411d8456833f))) (q (q (w 0xc0c0c3844301b6 0x1b64363810d0936 0x1794365831b061e 0x45c183819f0d9e) (w 0x4360e381c1035a 0x19c418d849f0cfd 0x43413e85df094a 0x1482086c1c9035a)) (q (w 0x43608681c10112 0x67e34681c30d8d 0x8ee34d82970d15 0x16ba1cdc1e50735) (w 0xdcc06544438022 0x197 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429921343),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1490998),(12,968389375115788367),(13,1094503917571096746),(15,95663820357678),(20,1835103),(25,118209782104209),(30,1589832797848731696),(44,1378133375638200343),(47,105565600006207),(52,65289816507437976481112200),(53,138550679429167),(55,1139545412208287850),(59,12550856885),(61,16711680064),(74,34155991763781452579602449),(75,3894653490560290972448539659665454),(79,2028448957264014187374941544275986),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,124804368777350),(85,3689754181594428039202),(86,873791246241448070),(87,873793445264703622),(88,873797843311214726),(95,107214464712872),(101,12618090910408166268950),(102,1324114368627269638),(105,100616656593031),(112,819750800968704134),(113,1035923583082487942),(114,129207784546474),(133,837765199746654346),(134,5973205051),(135,1053944578930204810),(139,1843264),(153,4132521059414798778384),(161,1080969475564880016),(162,106393072833226210968010815),(166,6937391252185562137352696987500616),(176,837769598330101906),(177,1089973376486105234),(179,16309330130),(182,1135043461982617785),(183,1089991520709853330),(185,436899747295928375),(207,963875885588070463),(211,972895729361543343),(212,11806208975238511058961),(217,916185041101089603360561643579),(223,6711361570),(227,12214329403),(231,3547447),(234,2064577),(238,54428107423750),(243,1282437145588709881296579900271908926656102434),(244,14499591248083033849922),(260,12885884992),(261,247614002861602096447494873094),(262,194621209362531),(263,819754099772031030),(264,13577312602188029493265),(268,9150666051479267631239),(270,118211795869831),(273,963883583378350214),(274,1035941177416278150),(275,139099898642478),(276,113811936198672),(278,103367400751576146292432966),(279,133605831155925),(285,8855364996965891448886),(286,299615645240557876847273558072),(287,1094481374629412998),(289,116010826260627),(291,2028466290842674116885172300431366),(293,16175071328),(294,8670987639222433071242),(295,1089992620221554834),(297,1860038328519876682),(304,981897982156300426),(305,1053962723422486666),(306,2974031),(307,34155733495852522252394558),(314,105565331505215),(315,299615645461932319828600889361),(316,299615645646399760565159534609),(318,105565599940671),(320,232759326963785821503552569414),(324,767575416430541658444316205106),(325,12987016787982040104977),(339,8412728724089973891266),(340,8892357580805304344770),(341,16174661678),(342,3579064710502269050897),(343,1085481323207401670),(344,614091710584585833374241325254),(345,34155991687202664043896870),(346,1085496717980573866),(348,12987489730266156245072),(354,12323397936961301381199),(361,981902380739747986),(362,1089988771796639890),(363,1089990970819895442),(364,3468267139824309649430),(375,826976288808761382545797021775),(399,100949475365906288218857546),(401,9150688574425945243852),(402,8412728726839155589314),(404,71032730812578761746538634),(414,12323393366840884985935),(422,7084369478404239851583),(423,139103322202322),(424,15772115119),(425,105565331357759),(426,1135012666797334575),(436,1135030266232520860),(437,8412553066109837049914),(445,74962256293719262833090758),(450,8412526042313250930856),(455,194620672491619),(456,194621209395299),(457,72846267160992591470190726),(459,15705358563),(460,16242229475),(461,16242262243),(477,41210936217157392798244675861810184238),(478,136355079839911),(487,299613227610306595872917962786),(489,4132543606553617956898),(490,1621361843598311496),(493,16174727222),(496,1080992019110232232),(497,864790096045736000),(498,1117024664621220008),(503,13355929156955920621615),(506,1094503917571219669),(512,224308023312483),(517,100949253964441708053258310),(519,596758736461384639645541368002),(524,1135037413930401964),(525,1135039063399170220),(534,8265132242503218659472),(543,9298276039463032791218),(544,105564861513792),(545,8412589094907325808808),(553,204517015437396),(554,204517216788564),(557,1139544311555875029),(560,1117027414004367539),(561,1135041812513849524),(562,1135043461982617780),(570,1044962122311000233),(572,4464634535077439062072),(579,8966153565948462915718),(584,28454928446),(596,8265136760399987286172),(597,127008023134415),(598,3579064710502537543697),(599,91277699689437103546294314),(600,26039058466),(601,11806425149670295011375),(602,1823994135250616326),(603,36574286196931022201487422),(604,1085496717980852429),(605,27448344610),(606,3449143),(607,3481969),(608,32947139744653367101161538),(609,3547439),(610,11142315339769518096431),(611,3514641),(612,29319919527921814285729866),(613,16308986003),(614,11745247248),(615,26374602786),(616,28991799358),(617,3187043),(618,27112800290),(619,16309330098),(620,3186983),(622,299612924825278217823925354518),(623,102266258858047),(624,8043645166094993940544),(625,20334755902),(627,1597526),(628,118761685901447),(630,12416393279),(631,11843088949288446083094),(632,62476170255734852596722090179832643650),(633,106664776032402),(634,124825391327876395779637327),(635,1116958682111197208),(636,3350841),(637,1531947),(638,1035908187906162790),(643,3547457),(644,3187015),(645,134156726853683),(646,14647165200672710262850),(647,14942313105852063088706),(648,873794546454118538),(649,15052993570294320398402),(650,1080944184179867760),(651,1878064824006098994),(652,1080949678986108945),(653,526983835276705826),(654,14697603155),(655,15033303136),(657,96718234826099056666075161),(658,102816619577519),(659,3481935),(660,3514703),(662,3383639),(663,3449175),(664,76171477315282266889027794),(665,3514711),(667,71032730812578762820239498),(668,3416411),(669,3514715),(670,85771705991302),(674,1058470170803527855),(675,601710194387062244390360170690),(676,14429134919),(678,1116972981198831736),(679,8412670175645416308881),(681,299615645461891771489438859311),(682,34760417784597621097512998),(683,1080959577744744497),(684,8855446076609974075592),(686,129758144512139),(687,129207382008015),(688,24227119138),(689,3383659),(690,3416427),(691,3481963),(692,76171292834334579537576138),(696,1053922586415644778),(698,111225640025567413313937456),(699,74962256293719262832951494),(700,1697910392141611096),(701,16308986039),(702,8486326530506415726726),(703,3383667),(704,69823804974949734867583110),(705,3449203),(707,1094503917571063974),(708,8486466149785069477952),(709,299615645240557872449227046960),(711,1094503917638443174),(713,8356652372349728772538716756885552),(714,3449191),(715,13892730926),(717,101716571013289),(718,279804675603033005059975168034),(719,571994192429384540482069487754),(720,1860043827621675046),(721,11437526296992653131814),(722,1080977166776803345),(723,27918057534),(724,28186492990),(725,12282380423),(726,284757342343890301735884415038),(731,1035943925054292115),(737,21542715454),(750,684627416971264024),(756,133603213631654),(764,1117015867252736089),(767,133605831188693),(786,9150404751430072582169),(787,3579064711052628934726),(789,1121529913046163637),(791,837749804301860922),(793,8634112159971199967296),(795,133605831123122),(797,927821796849270862),(799,963869287847886934),(800,981864992377716826),(802,1008886590141939808),(804,995415378779332754),(806,986406528444915883),(808,9003105606939157643476),(810,127008761258150),(811,128654538801323),(813,423374103261937712),(815,138550546104488),(825,1040428282691272873),(836,554662729758529199673098903609),(850,102816619552915),(851,1040449725382910154),(879,4401815256244570643064535446126736),(887,1950092726733496362),(889,133603012305043),(892,810743601982406702),(925,102816284008615),(960,8264925050529462878257),(961,200118431989836),(962,1044962120431952007),(963,864786795631353905),(964,3023183),(965,12322934001327489499206),(966,196819561537603),(967,196819561537571),(968,1139533865859899488),(969,1040456872946753746),(970,8965991420966902775942),(971,127005942538415),(972,3383655),(973,9150621011627119288416),(974,9150621011629736509529),(975,129205167079599),(976,9150666047626010296409),(977,3449209),(978,133605092802707),(979,3088753),(980,9298240006267967611082),(981,9150593986187708997784),(982,19647332212727234408161302),(983,1094503917638443206),(984,8929206034605851328658),(985,1044962122311065775),(986,963850593868234838),(987,8412692696941886718105),(988,3383599),(989,1139539913509036205),(990,1612398074985767010),(991,299615645461932319830211756057),(992,13872496542763753201752),(993,532377693099126095157325283462),(994,28723363902),(995,490950640211165218),(996,27716730942),(997,8412701700842472407234),(998,14430126169),(999,1053944578863079562),(1000,8966135548799832473746),(1001,23690199102),(1002,436900846807679038),(1003,103366736668787293322403865),(1004,126458267320526),(1005,8855473062466563088465),(1006,3689727158896883679266),(1007,3481959),(1008,34760565381074805980643366),(1009,138548264091694),(1010,36574175471425634928410672),(1011,14430126215),(1012,864791195758510143),(1013,133603213639863),(1014,3514721),(1015,12349530247),(1016,133603213631658),(1017,2892097),(1018,2744623),(1019,138548264124550),(1020,864771402066083904),(1021,7084360467906450227263),(1022,9150566928848098377817),(1023,3481903),(1024,100617260753031),(1025,15101018170),(1026,1035946125889749126),(1027,12987016787982040137807),(1028,1053944579802652841),(1029,123151745400878),(1030,136902083346496),(1031,8486488680436113498246),(1032,105565062168634),(1033,111225640025577860217970735),(1034,1094503917571219657),(1035,1040455773166624934),(1036,819735405792378934),(1037,32342234076958386819817534),(1038,423372453054898214),(1039,2810191),(1040,9150548936445525671993),(1041,127005875388591),(1042,65894353330339971014918343),(1043,9150593984536427307062),(1044,9150593972441799458873),(1045,13826007118),(1046,14315123807345938333762),(1047,1508739963251187750),(1048,120411020517523),(1049,105562914799680),(1050,12322934001328496173130),(1051,873798942822842502),(1052,1761475),(1053,136904835522726),(1054,105565330718783),(1055,1062978718233223343),(1056,1094504467595583658),(1057,3383631),(1058,2892111),(1059,9335079443521531822237),(1060,12766097270135124099163),(1061,1044962120432017583),(1062,15503745190),(1063,13208413754460270542886),(1064,12550791307),(1065,783706608773414958),(1066,968374534997622918),(1067,8634085096041432768608),(1068,3468280653921726627865),(1069,102816686727315),(1070,9150593984535890436142),(1071,8523413684433464967302),(1072,36574175475925936020848688),(1073,9150422813659485626426),(1074,7896134288640320413774),(1075,12550856851),(1076,824239005419749462),(1077,1794243),(1078,1855549573910167608),(1079,12550873269),(1080,1094503367748239538),(1081,450396248902615046),(1082,13872496542212319518776),(1083,13872496542762679066649),(1084,3416435),(1085,1532043),(1086,11142315339769518088230),(1087,15503999111),(1088,9150639008432972570679),(1089,1116976274834137143),(1090,9150422825756194070571),(1091,100067236446375),(1092,96768768655499),(1096,12987052816779059060816),(1098,14161502355),(1099,13208332681418425950255),(1100,15772434571),(1103,11806461178467313967152),(1104,13577312602189237444625),(1106,1139543212648317098),(1109,118761685827667),(1110,139102919475357),(1111,13355960682153647882282),(1112,69823804979453883109982342),(1118,8264825944947636494359),(1119,68625776815219043325679982822327705674),(1120,129207314825423),(1121,11678195758),(1122,1080943079768596527),(1123,4280162592940142247998),(1124,129207314825355),(1125,15101067328),(1126,9150449786876590481433),(1127,1035928531555958918),(1128,8412710712439907877058),(1129,14698561741),(1130,12885688384),(1131,11677466670),(1134,436900847076114494),(1135,4169401061505434771518),(1136,9150449853405299318936),(1139,8412683683694915371161),(1140,623996742166823858302160109778),(1141,133605831172309),(1142,15772115083),(1143,1058466322915647686),(1144,1094498968359362743),(1145,436900847076180030),(1146,1094504467595583690),(1147,16711598134),(1148,139103254282336),(1150,9335146991469098057834),(1151,1099011914909311159),(1152,4169401061505166336062),(1154,1139544311555596466),(1155,1661881595122614352),(1156,13577312604388730871887),(1157,1085494518957400233),(1158,12986944728738332008521),(1159,12987052816779059101721),(1161,100617193595046),(1162,1044962122311196807),(1163,8634067138824441004170),(1164,1094503914618151051),(1165,31133529501154859706236946),(1166,1044962122311065769),(1167,12953436206),(1168,1121529913046130869),(1169,1139544311555612853),(1170,1085496717980950733),(1171,500915750973232424705161973518060919259202),(1172,70126220951341723301773506),(1173,1040455772629557383),(1174,14497275975),(1175,1630361895557636173),(1176,1058460275534569670),(1177,1040450275608510665),(1178,1445708813008863320),(1180,127006881923177),(1181,14698561629),(1182,14698561611),(1183,129207382007947),(1184,1139544311555924178),(1185,13624631435),(1186,9298276040561604878514),(1187,127008090284167),(1188,118761685852295),(1189,1855518784765755440),(1190,1094498968963268755),(1191,15772115117),(1192,127008090284233),(1193,25032425506),(1194,8560329705972183711912),(1195,13651581526867331268658),(1196,1089973376687325330),(1197,8929264565456209068167),(1198,31737992514565309171515426),(1199,127008023109721),(1200,9187505488733838868674),(1201,102816619479187),(1202,133605160050835),(1203,6862837375892594237487),(1204,513468638348206114),(1205,129207314800733),(1206,9298240006267967594698),(1207,1044962122311327951),(1209,133605428519059),(1210,120410080764051),(1211,15975159617400802197542),(1212,8412701696994047443101),(1213,1089990971155439762),(1214,127008090284239),(1215,129207784562827),(1216,73148055835491684444160135),(1217,9150593986187708924061),(1221,93695994050526330485137446),(1222,125908511481958),(1223,15436619878),(1228,15638126793),(1229,15033573472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a22bc7e904e9 0xdd4177452183c6 0x167e0e6868885df 0x103a050c0a103b9) (w 0x2447341dd8756 0x14c60b38530881f 0x16b22d7c00512b5 0x21ac3e545ad86ea)) (q (w 0x148e0e185228d13 0x246a3d6c1c30f59 0xe841e747cb8136 0xeee01483ba879f) (w 0x2162140c3770501 0x1d436f47e98386 0x154e0e285528dbf 0x79a3e1c0230f85))) (q (q (w 0xc413041e786da 0x110a1b6c3fd07fe 0xdbc3eb4443817e 0x8b61b9822c8faf) (w 0x201a41ac3711069 0xdc4133480786e2 0x206e1ba881a84cf 0x11221b5c6b306d5)) (q (w 0x2562224c63708ca 0x2454111485981b2 0xeda445c7af072a 0x1fb41bf488d871a) (w 0x1c6c14c85d8911f 0x16cc14c860c9127 0x6740cb83849137 0x3c00987f8870b)))) (q (q (q (w 0x228e24a86da913b 0x1b2a453c4a30382 0x18440248a98942 0x22ce000818510aa) (w 0x22d638d82050ed9 0x89418148b785ee 0x22ee0ae81889173 0x3f405748d98882)) (q (w 0x22740a9815d07c6 0x14fc145880c81fb 0x1b1c10282851086 0x61406d80010da2) (w 0x71c086848f0312 0x1b1401f85bf0536 0x7040d6827d009e 0x36c41d884a901b))) (q (q (w 0x7fc36382050da2 0x127436582ad0032 0x16fc14d81c7021a 0x18402786c5007e) (w 0x110445386d5101a 0x20360e081ad04fa 0x1b24142881f0459 0x227624f880c903f)) (q (w 0xfec0ff8343103d 0x3cc40483c31096 0x59403086c70356 0x62436b84ed0002) (w 0x43424788d9030e 0x16fc14d8441038e 0x49c02786c5007e 0x227445381c10daa))))) (q (q (q (q (w 0x235240fc1ad04fa 0x22cc3638205055a 0x1b140e3810d0da2 0x7040d6827d009e) (w 0x236c06d881e91b7 0xfc02580450b7e 0x71c0e081ad04fa 0xf0c32a83e4903f)) (q (w 0xe6c0ae851091b7 0x236c1d3838501fe 0x229c0c38189033a 0x71c426881f113a) (w 0x1c7a0cec889024e 0x202c14d8285040a 0x123c04881450b96 0x440f810d0392))) (q (q (w 0x16442cc88430fda 0x62c08683cb08ee 0x1d320a2c81f131e 0x210c048853f0516) (w 0x175c14d8205050a 0x51438c876b0e5a 0x207c44e810d091e 0xab43a441458002)) (q (w 0x1ca43b482050122 0x40a285d30e2a 0x229c086803f009e 0x71c0c3819d103e) (w 0x1db41e5877e828b 0x172c14d880a833b 0x207c04680910392 0xe1415285b2870b)))) (q (q (q (w 0x187440f808d0106 0x23640f8083114e 0x207c04188a70c39 0x36402288b2870b) (w 0x213c102860f01b6 0x184c1c1853f0f32 0x13c31086190c1a 0x244041808d070a)) (q (w 0x207c44e810d091e 0x71c0a280db0182 0x5162228398811b 0x724046891f103d) (w 0xff4018810a811b 0x15841ea438587fe 0x7240e088d687ab 0x61c06c80a2891f))) (q (q (w 0x158604086068a23 0x7042df803f091d 0x4fc02785c48b33 0xa5c2cc848f011a) (w 0x2442df413f854a 0x24440545998b96 0x183e02786c48123 0x7242cc829b0122)) (q (w 0xfc09f848f0382 0xa6c3854091891e 0x65c0c0413f8b96 0xffc072841a832f) (w 0x1d9c1e587708393 0x4a408688608b33 0x1532048c091011a 0x1d84003800d0022)))))) (q (q (q (q (q (w 0x16062c083c6821b 0x1e660e0880d0db1 0x20c310480d893e 0x1e663cc880d103f) (w 0x61a0ebc1d70119 0x123c04681c70246 0x62406d86d0901b 0x6ac04881650796)) (q (w 0x20340c584ed01de 0x2340e381c103ae 0x2463cc8467091e 0x136a0ebc24907e5) (w 0x40c244cf899e 0x48c0a8818889b7 0x4e41f181c70882 0x123c04886d5027a))) (q (q (w 0x123a0e0c1c1011a 0x5440cb4799808a 0x12c09185150022 0x4ec09a81c70f32) (w 0x123c0e081410eb6 0x11da046c091011a 0x56c21f40918af2 0x4ee1ae8324826b)) (q (w 0x1c00680110151 0x53c2214141874e 0x70600880a2832f 0x11ca0e3c2e908c5) (w 0xb2c22343258796 0x123e0cb818488c7 0xc1441c823911a1 0x8841e245798602)))) (q (q (q (w 0x3540cb4799872e 0x1372406c185030e 0x13760c8831100da 0x502426c14b02f1) (w 0x2032430c19b0346 0x227606a83c301e6 0x229e3e28529050d 0x234600880070149)) (q (w 0x4400680070c75 0x31434548d78e1e 0x23433148e38e22 0x92439848e5803e) (w 0x1c32248e78e16 0x262a47dc00d0022 0x1d0c47d4903811a 0x4400384fc91f7))) (q (q (w 0xa0a488c753001a 0x134248ac11d0fea 0x15e419f491b92ee 0xcfa469c2cb11a6) (w 0x5140de47918f22 0x5161a18109080a 0x168c1db844f0a15 0x1e8c25e859508e6)) (q (w 0xbb6176816c8a17 0xa0c10282490ecd 0x1e1c36a4937850a 0x63c32d495b918a) (w 0x78c0f785308cb7 0x13bc291497183ca 0x18418044ef831a 0x261642d851092ef))))) (q (q (q (q (w 0x23824c3c2050509 0xff439348e18172 0x9141c5840707d2 0x1ca424a872e87d3) (w 0xcdc15d83909313 0x1c74269850d068e 0x1e0c12c856b0ada 0x101c1f4870707fa)) (q (w 0x109c150829d052e 0x1f1425f853b0856 0xe2c39086e10922 0x125c38f80290e4e) (w 0x167421542bb8e5e 0x1cb41e582ba866f 0x34c24742bb9312 0x157408180d38f6a))) (q (q (w 0xe4642d872307fe 0x144c14e89270701 0x11dc25d8313062e 0x16a425f87ed0f46) (w 0xa438f84910f8a 0x1b840e8872f092e 0x1cb41e5863d0e42 0x143a15dc9890576)) (q (w 0x1cba1f4c313062e 0x1436363848f8932 0xd4433642bb8576 0x1cbc24c86c7038a) (w 0x1c9c15d808d0d56 0x1f0417188f28577 0x1c8437083370626 0xa842d487a30c7a)))) (q (q (q (w 0x12fc39683cb0856 0x62c0c3453b8922 0xa429d871e8abb 0x146a29dc72f092e) (w 0x146e23b84730626 0x10943ea840907d1 0x1c1a1f4c491097e 0xfa414b84098086)) (q (w 0x4c433685c709aa 0x1c84370853b025a 0x1cb41e582bb0c7a 0x1b1c24b871f0052) (w 0x20821f4c72f0932 0x15b624c856b8af6 0x26223e0c15f1299 0x15ec0cf43e987d2))) (q (q (w 0x143404686ab039a 0xaec1c6872b07d2 0xfa6249872e8577 0x97c20242bb8576) (w 0x243618b890c929b 0x1f3a4c5c0df030d 0x1f3e46d81271112 0x36c46d80b31139)) (q (w 0x10264038408913b 0x1e5a1ecc3d908e9 0x1ecc06d88db01e6 0xaec392838b131f) (w 0x12ea4c8c493092a 0xe3c2a8863d0e42 0x7406649938576 0x12ec4818400803b))))))) (q (q (q (q (q (q (w 0x12f409487cf0182 0x264c1f385a90cb6 0x1c844c8868d1042 0xaec392838b0c7a) (w 0x125424b8029039a 0x1aac39784930e5a 0x134426184c4819b 0x19b409689930803)) (q (w 0x125c01486ab019a 0x33639784950e52 0x1c8c44e865b0d19 0xa415d87250716) (w 0x125c06684930e5a 0x1f223e7c72f092a 0x265639784970052 0xcdc189845108e1))) (q (q (w 0x30427d811a866f 0x130c19b83c90786 0xa842b6872b09a2 0x15cc2c8859303a6) (w 0x1f3c336899509fe 0xe2c31e87210dc2 0x1cb401482bb0e4a 0x125c38f80cd0926)) (q (w 0x13ee39784950e52 0x168c0bc84d90039 0x146c23984330962 0xc4c3ee4433825a) (w 0x10241f887d504d2 0x10cc1e884210846 0x134424881cf0ace 0xa431e87210dc2)))) (q (q (q (w 0x164429f868d1326 0x1cb44ca81bb01ee 0xaec392889d1042 0x124c0e687230716) (w 0x125c38f81310b8e 0x13ec096866d019a 0x143439784950e52 0x7144c8866c819b)) (q (w 0x33424c86c7033e 0xcec38e40cd8e5e 0x263c29d87248577 0x196a19dc41d07d2) (w 0x1cb439784970052 0x1b1c19d868d07d2 0xc4c1a388f28677 0x12ec12c85130e3a))) (q (q (w 0x18f439086e1049a 0x216c20a80d287a3 0x17b44bf83d10722 0xa5c0c581930e0e) (w 0x164c0e9829d0542 0x125c38f80290e46 0x34e27f84930e5a 0x13fc06988210965)) (q (w 0xcec33686c7132a 0x34e393872f0926 0xadc19982450575 0x23cc21b83ed068a) (w 0x11ac20f856710f2 0xcdc24885a708de 0x1004355856d0e56 0x33431e87210dc2))))) (q (q (q (q (w 0x124c39684b30052 0x164c24b871f0542 0x1cb424b871f0052 0x16442b984ff0926) (w 0x19b439780d3132a 0x1e7a069c6c70676 0x10c2e342bb82b2 0xcce14b8707054a)) (q (w 0x23ca19dc56b03a5 0x11bc28788c705b6 0xa8419b84d508d6 0x1b842c981d3053a) (w 0x13fc066863d0e42 0x1f1a066c5910ae6 0xf2c2158427053a 0x33439583950e4a))) (q (q (w 0x34c363863d0e42 0x1c7c01489950ae6 0x1cbc249872d092e 0xccc33640cd8e4e) (w 0x265435585930802 0x1b1c06683e90e5a 0x1cbc24b871f0052 0x13fc36383e90676)) (q (w 0x3341f3839b132a 0x9a441a40cd81a6 0xc4c18b87070a26 0x12ec3ea88dd0086) (w 0x18f439086e10666 0x4b433681310b8e 0x124429386c7019a 0x125c014871f0e5a)))) (q (q (q (w 0x33624783e90e5e 0x2622069c25f0289 0x149435540cd819a 0x714336819f011a) (w 0x51606684990d8e 0x19b4082804b0f69 0x5140ac86c7038a 0x2343558499033e)) (q (w 0x13b44704145819a 0x1aac0a281ba833f 0x33639780cd011a 0xb4a0a2c1310421) (w 0x1152134c44d0c6e 0x30c05042db85ba 0x10e416d843c8143 0x134c2c6838f05b7))) (q (q (w 0xeda199c4b10976 0x1840b0433792d2 0xe4621f81848677 0xc721e8c3950b01) (w 0x10f20f4c1e90a6a 0xd14479431d871a 0xfb6079891c87d3 0x114a200c3951245)) (q (w 0xb86239847705c2 0xe342d3856507e5 0x107e06781868813 0x227a211c18f0c05) (w 0x1fc31144338256 0x100e20b8402886f 0x100a20bc205112d 0x226c44844038206)))))) (q (q (q (q (q (w 0xa5c2e9443f8c42 0x1782229c5a50b8a 0x179222ac8830c4a 0x177a237c883119a) (w 0x2342239c5e5038a 0x2072247c0bf001a 0x168429f44b1818a 0x35e06b865489a7)) (q (w 0x60a26cc1670eb9 0x7143fc41838146 0xf440344fb90a6 0x1fcc259403d852e) (w 0x4ac2ec450d900e 0x31441789868a1f 0x1ac431681be8a37 0x14d606a81868a4b))) (q (q (w 0x11c61d283a108e1 0x47c0e980c10ab9 0x7940ef83c08a77 0x15b60cb81b88ad7) (w 0x110a2c6c88f09c9 0x29c0c145a182d2 0x16961a487dc8307 0x196a2e3c8850ee1)) (q (w 0xc3423b45df825a 0x108c31045ed831e 0x1a2c0c787188847 0x83c0c7810c8c4b) (w 0x1d6437b87dc841f 0xe342aa462d8ca6 0x1e425a4555840a 0x446088848e80f3)))) (q (q (q (w 0x10f231ec0c51119 0x441344335866a 0x3e43b846558886 0x3e43b7468d8d7a) (w 0x1a40c247218d72 0x1cae4b386b880d3 0x1a207ac0c101e9 0x1c320406983e6)) (q (w 0x1c623acc011001a 0x1d623aec5eb0636 0xc6c35e47598e66 0x207618d85b08f9f) (w 0x23d2410c1ff0789 0x1dfa417c01b0226 0x178a442c5fb0636 0x224c1c147cf8f9e))) (q (q (w 0x17ec187872e911b 0x2246442888c911f 0xe043ae82970f41 0x17ca44bc37906fe) (w 0x3e43b9489b861e 0x233604686be913b 0xc0a278c2e309e1 0x7dc19748d186f6)) (q (w 0x86c4c688d0923b 0x227644e86be91a3 0x23424b3c2970e35 0xea41e048d1875e) (w 0x14fc14c825292d3 0x2fc00381c084a7 0x1f244364007801a 0xb2c0b388d2801b))))) (q (q (q (q (w 0x7061e5800c817f 0x164414e82a109e1 0x1f243ea88f3096e 0xf2c45044f18796) (w 0x2286097809490db 0x93e49f824f1191 0x1ca2034c0690449 0x16ca464c5f7061e)) (q (w 0x262c0c145198a32 0x1874133860c91a7 0xf2c046800c9313 0x13f42a6862f0a2a) (w 0x256e08c895a9317 0x261a262c08d0989 0xdd4205437786ee 0x261e04687c88817))) (q (q (w 0x6a21b8c3711219 0xe841ea41a9838a 0x13061d184c087ab 0x12c2219c1c50865) (w 0x72c2ef44b18396 0x243643589788bbf 0x24da277c1cb09dd 0x70c32d437386e6)) (q (w 0xdd61ba88a68cb7 0x111a1b7c36f087d 0x234426443f872a 0x12ce0e284b2909b) (w 0x146a286c1c50a19 0xa64141451b8396 0xbe017816e914f 0xb5417381f7122d)))) (q (q (q (w 0x8b437042d584c6 0x1ec2370c1d90df6 0x123a37dc7e7004a 0xf2c04a47b18226) (w 0x6060608180922f 0x752450c3cb1141 0x2c01741d58932 0x1c8409785d0926f)) (q (w 0x218c355497981f2 0x1cd6102873490c7 0x29a4c8c29b06ed 0xc34397499382b2) (w 0x16f448b86ae932b 0x245e04686b90d6a 0x1aae355830d0d5d 0x1aba4cbc9950e9d))) (q (q (w 0x82a048c6bd0122 0x1442010c3b70042 0x136c0008159008a 0x7f2105c2f309ce) (w 0xc3447d49339266 0x1d22086c63f021a 0x18fe3bb8729061a 0x213a355c6ab0d79)) (q (w 0x245247dc1ff0182 0x1264311499d8492 0x72605281c8933f 0x154a4d0c0810c45) (w 0x64c2ee45538326 0x22842df49a38ff2 0x22860e286d10daa 0x228433281930775)))))))) (q (q (q (q (q (q (q (w 0x38a1ddc47306f2 0x1dc22440e381d6 0x1de0ad8919072e 0x3ae0ad857d0bd1) (w 0x19ea2bec159119d 0x60a48cc6d5038a 0x1dc4b880a9026a 0x12dc17187dc80ef)) (q (w 0x4d61e5878d0f1e 0x60e0c4806112b1 0x245e2de8131122d 0x7541dd81d50ac1) (w 0x269404388a0934b 0x1a2450c1d50cca 0x61c03f804701c6 0x15f4181800110aa))) (q (q (w 0xc3418d86c70bca 0x1a60ea88a1060e 0x1efc14b80410cd5 0x75423981930776) (w 0x38e03481c50cee 0x7540718087012d 0x1a40e286770796 0xc6c4618472812f)) (q (w 0x75403481c5012e 0x214443387f880d3 0x9dc266409783aa 0x38e2ee89a309fa) (w 0x38a13bc03f0131 0x252071c04510ce 0x13f400a83cb0262 0x13b442d8045007e)))) (q (q (q (w 0x1143da401581c6 0xc342fc84ed10b6 0x5404ac20b06f2 0x560ea8069012e) (w 0x9f41bc803f122d 0x75404680150d46 0x1aac27681a680d3 0x2341bc83070f9e)) (q (w 0x75400a827d00d2 0x1144338514802b 0x1ae40e2867b00d3 0x75404680150daa) (w 0x6ec080856c802b 0x6e40ac80a4812f 0x4c0d3c1bb01c7 0x15b6483842a8777))) (q (q (w 0x1e343c783a30fb9 0x164c2ca8813053a 0x4b43e485a90ae6 0x15842df45dd8796) (w 0x1f242b9886d0f1f 0x754368801f03aa 0x114425b48a1802a 0x17741d1831309e2)) (q (w 0x165415088130f1a 0x1f242d487e50ae6 0x93225bc3cb025a 0x12dc00f45dd84b2) (w 0x2043ed858a896f 0x228425b8619025a 0x33225bc015003e 0x162e183830d0602))))) (q (q (q (q (w 0x6a23c6c07f0c39 0x1fc2e985f70326 0x13fc36a861d0102 0x5400f81d50f92) (w 0x1f9602284b7896e 0x11c42d485950269 0xb8209ac7c90b22 0xa8409a42e192a6)) (q (w 0x4d63ea88f3053a 0x69a409c6e3034d 0xc3440988a19072 0xeec27e4813826a) (w 0x23ec0c143bb9026 0x21a44b2858b0606 0x4d4183830d019a 0x1c4209ac5a90b2a))) (q (q (w 0x1f5448087db0086 0x4c404985ce8087 0x13fc0c581d30c32 0x162c03087c9030a) (w 0x1b4427e80430f3a 0xde40ea83bb026a 0x10e3f284b7002a 0x14a418382c50c7d)) (q (w 0x1c5422987c50faa 0x541bc804f007e 0x3200ac043096e 0xb6a049c193079e) (w 0x1dec3b8838d12a6 0x6ec0a4815b0212 0x19642d388790372 0x19fc3b581c50ebe)))) (q (q (q (w 0x1692084c701034e 0x10ac46e82df079a 0x15cc29f82a50516 0x2042eb41358f92) (w 0x196439e8135826a 0x4b4310875f0dfe 0x75436c8777038a 0xecc48d42db8cfe)) (q (w 0x1dc42e3878b07e6 0x91412d825f0e32 0x188416d83590682 0x1f142d385290aca) (w 0x1ddc33f812d038a 0x1dac3bf81d50db2 0x540ea86d90212 0x1bfc32c813485b7))) (q (q (w 0x4b40e286210ebe 0x4d60ea86d90cfe 0x9643b885c70811 0x1dec396831f0e32) (w 0xcfc4b98245059a 0x4d439e83590682 0x1f1429486210efe 0x75436c867f038a)) (q (w 0x1ddc08482db0a9a 0x75400a86d90ed6 0x69a09ac8510213 0x4d600a81350e02) (w 0xdda16dc04f0211 0x1cb416d8719052e 0x1af404687c50a52 0x543bb876b026a)))))) (q (q (q (q (q (w 0x5ac03981aa85b7 0x25940c48063019e 0x18e0ae82cf0de6 0x1c6414b833d1201) (w 0xb6c3e28529009e 0x42409a86bd011a 0xa0200ac0150eee 0x1b142c482990492)) (q (w 0x16fc36382bd008e 0x181c47686d30102 0x1b5c36486c7061a 0x42624a862280e7) (w 0x16e410282490959 0x217433c866d0cd6 0x4d61bc81c50cee 0x1f2429f84951119))) (q (q (w 0x2040238045026a 0x1cc084807f0bf2 0xde400a81d50af6 0x4d62bd83991132) (w 0x5ae0e285c30351 0x17240c980450cde 0x20403f81350bde 0x540ea80730212)) (q (w 0xb9445c40738af6 0x4d63ec82d703e6 0x2c022804701d6 0x12543be407380e6) (w 0xa0624a876c81d7 0xb5e0ea857d09f5 0x27a16dc57d10a9 0xbdc02a843d0456)))) (q (q (q (w 0x1db43fb838d057a 0xd243b9872f0efa 0x1f543708471068e 0x1e8c3e2853311e6) (w 0xc7204fc5a90b06 0x52427e831d857a 0x4c37186f50dfa 0x160c16d81a70372)) (q (w 0xb5e03982d70b52 0x69a18fc705034d 0xc7c20683fd03c2 0x1cc1cc801505ae) (w 0x1c6c45a82ac85af 0x1cbc040804f0bb2 0xb5c24a80950c46 0x25616b820b002a))) (q (q (w 0x6f420281e1014d 0x27a15dc2bb020e 0x25424a8379132e 0x6b403983990576) (w 0x228400a82d702e2 0x190204ac57b00e6 0x1ce04a807310ce 0x17ea04ac4950d7d)) (q (w 0x188c049809f80fe 0x1b6c32e87030127 0x23cc24a8349068e 0x754039827d002a) (w 0x188c03f888485af 0xa0218fc015092a 0xa0600a831f05ae 0x24a16bc4950029))))) (q (q (q (q (w 0x1c0c47983470692 0x24e3b686db0cba 0x112218fc0450501 0x29405880a7114a) (w 0x13c45a433d8152 0x1f14299877d045a 0x1254066830d119a 0xece0398281002a)) (q (w 0x24e0ea88cd0125 0x24a1ddc04f1165 0x10ba049c07305ae 0x1adc1b581390822) (w 0xeec1c987e10332 0x1acc35a86bb0f9e 0x6c421d419983fe 0x160c2ca83b908d2))) (q (q (w 0x7fc3b6808d0b52 0x12543be83070606 0x30406783bd0332 0xb0c0308183030a) (w 0xc1c2c58303056e 0x1cc1d988550126 0x1ce00a8281063e 0x24a031c06310a9)) (q (w 0x1cc03180cd061a 0x18e0ea831f0502 0x1ce00a84950e7d 0x24e09e80cf024d) (w 0x5ba031c06300e5 0x6ec0d380310016 0x21440d3407390d6 0x13b407481aa8333)))) (q (q (q (w 0x2c127428190de 0xb0e0398062849f 0x82c16bc87b05b5 0x250c1a0431f8586) (w 0x18c16d88f3068a 0x21ac0cc831f0586 0xb5c4ca42c380c6 0x18c43581990586)) (q (w 0xaec083894c8587 0x5424a82c28577 0x227420487728587 0xd04122876d0efa) (w 0x9f447288f3068a 0xb5e03181d50586 0xd0415b8259116d 0x23cc2998345067e))) (q (q (w 0xb6e13e80cd0f8a 0xd04166825f0fed 0xb5c16d83e9067e 0x75403182c304fa) (w 0xc0c23487bc85af 0x1df43b9838d118e 0xc1c1a182b70eda 0x1dca16dc5a90b2a)) (q (w 0x1db43be889d115e 0x169c2b282db048a 0x93216dc30d019a 0xb6c3fb825f1132) (w 0xc1c18680cd1062 0x9f4472839905ae 0xb5e0ea80630586 0xd0415b82450365))))))) (q (q (q (q (q (q (w 0x160c2b28345067e 0x16a42d388f3071a 0x1db43be86bf0ee6 0x22dc06641b3919a) (w 0x97c12c87f7059a 0xd1419f8341056e 0x23343e288f30a66 0x6ce03182c30366)) (q (w 0x334418804510a9 0xb5c0d98307061a 0x6ce00a849500c6 0x13c29f84f50d51) (w 0xadc35a834506fe 0x22d412d87f684bf 0xc343e2853305ee 0x18ba161c27d019a))) (q (q (w 0xb6e04682d7808a 0x96e066825b1169 0x96c05480a70721 0x21ac3e2853305ee) (w 0xb0c03b80cd05b6 0xb2c03b80cd061a 0xcfc1a082b705a2 0x1de03181b303aa)) (q (w 0xc3406682cb0601 0x18c0d988f3060e 0x9f412dc077068a 0xb0e0d9857b03aa) (w 0x1bcc22582f102d9 0x23416b816d82ba 0x97c06642db8af6 0x23416d82cb0d56)))) (q (q (q (w 0x96c031857b06f2 0x12540d980770586 0x17fc1b24063802a 0x6ce24a877e80ef) (w 0x60212dc063002a 0x20431041818316 0x1a24477425f8bae 0x125c01442c384b2)) (q (w 0x1410e89808597 0xb6e00286fa843b 0xa3e0ef81e1051d 0xbc60f181df05fd) (w 0xa417fc0850c45 0x25a41bd40298596 0xc7e1f685348597 0x722178c32705e1))) (q (q (w 0x2b446d41c9815e 0x2a402680ad8146 0x2a40e44327809a 0xdae0c686a08393) (w 0x7940f180130fa1 0x2dc05d865e86f7 0x22744ce4393817a 0xa43b9871b0e7e)) (q (w 0xee623786848767 0x8941ddc0250605 0xa41c042258606 0xa41c0874e877b) (w 0x7c40f9836487d3 0xa641298380881b 0xadc40d42538052 0x176409583b28703))))) (q (q (q (q (w 0xece0d6808d1126 0x104638d83810601 0x2043a7889307d1 0x2341a287c50fda) (w 0xfa601484a106d2 0xa406284e30241 0xe5413d807688df 0x59c49940778a8e)) (q (w 0x23a44248568895b 0x206c29c87730052 0x127401487650b4e 0xd6c1ae84ad056e) (w 0x1c6c04683450c46 0x23921adc3e90e7e 0x6b404083b3008a 0x22fa1aec0290e9e))) (q (q (w 0xd743fb43b38052 0xda403b8965128e 0x176203bc6db06b6 0x15cc0a2835b8102) (w 0x1c6c046819d0f92 0x188c24e80290ef2 0x1de1f486db00ee 0xa5c014834511b9)) (q (w 0x1c6c04680770e9e 0x201a03bc3e90ef2 0x1da0cec3b30a7e 0x20c1b4435d894a) (w 0x188a03bc07706ba 0x4ee3b280770276 0xc1c1a2808d11e5 0xa409d80770e9e)))) (q (q (q (w 0x23440d861a80ef 0xd7624b80768277 0x17d210bc217081d 0x1fb43a38771121e) (w 0xda601487c51036 0xa439887fd11e5 0xecc1a283688767 0x125403b4369868a)) (q (w 0xc0415b813a87d3 0x4ee1a286110c1a 0xa4207c07f112d 0xd1438587c50fda) (w 0xda2252c029011a 0xd7404684a500fe 0xc0415b813b07d2 0x129624585468277))) (q (q (w 0xb821aec35d0c25 0x1d0424a87490f36 0x17c225bc74d0c86 0x12dc271c19300fe) (w 0x10c425287c90b22 0x1b2c3a6813b011a 0xd74014807706be 0x9ec22d83668277)) (q (w 0x187225bc547072a 0x1fb43068807092a 0xa404683450f8a 0x12a60f884a889eb) (w 0x13d609d84f500ed 0x1f143f68495081d 0x4ec0468029068a 0x1dc249807709ea)))))) (q (q (q (q (q (w 0x1a2a09dc0770932 0x1d5a0b9c6c502e6 0x59e38781670702 0x2341a2898906b9) (w 0xd7609d83e9060e 0xd1440d82b70af1 0x1c2c3a1808d0703 0x7043a2440f8e8e)) (q (w 0x17c40c9840f102a 0x1b2c3a488470f6e 0xc1c04687430e9a 0xd8c1af83e90276) (w 0xfa6014807706ba 0x103e014830711e5 0x4ec046834507d2 0x1ccc3db83b287d3))) (q (q (w 0xd741af836307d2 0x4ec03b808d068a 0xd7642588e48277 0x4ea1f4c45503a5) (w 0x1da09dc0770932 0xd9203bc13b0926 0x7b40f7897105e2 0xbcc27380768277)) (q (w 0x9f613e881a80ef 0xbc647f815b1289 0x181227ac1310bb1 0x11140dc453980ee) (w 0x170e03b86be8b4b 0x2452208c4110ee5 0x1b542df82490536 0x171e014895b0da6)))) (q (q (q (w 0x16ee2e780c50b75 0x29216bc1bb05ad 0x94a16bc2d7008a 0x1adc2de86af0492) (w 0xb405242538d52 0x251c12981bb0b93 0x126c197425392ca 0xeca2f7c40d05d6)) (q (w 0x1b24337849b038a 0x25944a3825305ae 0xd1403f80810bde 0x94e31184a100ee) (w 0xb5e0ab80fb0885 0x5ca11fc851047d 0x6e20b9c70b0eba 0x17a216bc1bb05ae))) (q (q (w 0xc1c11243b381be 0x1abc12484c9044b 0xa41a286a90d6e 0x17be025823e8993) (w 0xadc250840d0992 0xe5c2ff80770a62 0x9f435b44c984a6 0xda40b9427d8d52)) (q (w 0x9d415b834500fe 0x132413e84a105e2 0x1dc1a28531056e 0x94c1cb85ff0c46) (w 0x206c3a342538936 0x167c0a4828884fb 0x16a4180844d097a 0x1d14348827d056e))))) (q (q (q (q (w 0x9f601483970d96 0x94e25182530e7d 0xa261298387094d 0x1e12178c2970edd) (w 0xf7416b43698442 0xe9c11f80dd0f32 0x3741e343878d7e 0xe1c11f80dd8442)) (q (w 0xe1e14480770d7e 0x1a2c2f589350a45 0xa438586c50e2a 0x1dbc29185f48993) (w 0x158c0eb86d30d32 0xdfc2a5853f0a0e 0xe2c0dd80f70e9e 0xbc22b1c029060e))) (q (q (w 0xa414382850492 0x7c2b184c885e3 0x12741a2857b04ea 0xc04014832d060e) (w 0x94c14483870d7e 0x1dc35f85a500ee 0x92409f89148ac7 0x167e01487470e92)) (q (w 0x74c08d818b01e9 0xef42a585070986 0x123c1ee859f08a6 0x1e5407b81010b8e) (w 0x6ec0a1895b0056 0x7c03f80810372 0x4b401e402b8052 0x1c6c315802a807b)))) (q (q (q (w 0x7e41a2849d0d7e 0x1afc2bd894704ea 0x7c01584c881eb 0xc1c315857b04ea) (w 0x472015c029065a 0x256c07b859f0b1a 0x132401480810376 0xac1d98275003e)) (q (w 0xc1c0fc849d068a 0x1afc07a8029065a 0xe1c2b185ff06ca 0x1dc144849d081a) (w 0x201a015c2530c46 0xac39f40f58fda 0xa22015c6230106 0x292080c6230106))) (q (q (w 0x12740804143820a 0x1dc2f786be83f3 0x1f1407a876e8513 0x111c15b80291036) (w 0x9f41cb841108f6 0xd1438d828904ea 0x94c01581f90202 0x127c03b86bf0af6)) (q (w 0x20fa015c73f0202 0x142a07ac27b04e6 0xbac1804101831e 0x169418041f985ce) (w 0x9ec13983fd1306 0x170c31181f906ca 0x94e01582ff081a 0x14fc24d88070d71))))))))) (q (q (q (q (q (q (q (q (w 0x1aa4357805f0f92 0xbfc1298077068a 0x31434d405f8052 0x634286427d8ed2) (w 0x1b6c3a786a1013e 0x7c24d87790e36 0xd1402f80f504ea 0x7e41b282530c46)) (q (w 0x127c01482ff0056 0x21843f5405f84a6 0x9cc1fe85c30806 0x94c0fc836504f6) (w 0xae02f802b05fe 0x1dc292405f894a 0x9ee40a895084a7 0xaa0b3c1670e65))) (q (q (w 0x12540154289892e 0x1d243e6898885d7 0xa440d82b70bbe 0x1dbc2868746865b) (w 0x75a196c18f065a 0x159c1c581bb01ee 0x206c15b8491088e 0xec2b843878052)) (q (w 0x74c09880450ba2 0x1d1c403854b0a0e 0x122426583870ede 0x63c1a2832d003e) (w 0xac31086110052 0xadc3e68266865b 0x1b4c36586d51036 0x18341a2832d0d92)))) (q (q (q (w 0x180c175828904a6 0x125c25b426786a6 0x40428042eb8056 0xf2c34588e30966) (w 0x1c6431287150e22 0x14040628100865b 0x143425987450f36 0xd1430e8621031e)) (q (w 0xf2c01e4101865a 0x1a7c34886970d36 0x12541a2832d0202 0x7e41b380f5003e) (w 0x99c01582eb0512 0xdf201ec02904a6 0xedc2ad87ed044a 0x1b5406283cb052e))) (q (q (w 0x1b4436c86850d96 0x7c1c5803d0d8a 0xd9c13980f507fa 0xd1424a848b03f2) (w 0x99c17582530056 0xf601482890952 0x9d407a81f906cd 0x94c1338289007a)) (q (w 0x1d342ef8748807b 0x103c45540f58052 0x143439c876f1036 0x237c3bb4101831e) (w 0x1cc41c0874683f3 0x19ac10b823e844b 0x225a0b9c32d02e6 0xa41a282250fa6))))) (q (q (q (q (w 0xda41ef82d6844b 0x177c38a4267847e 0x1c62080c0290202 0x7c07a810103f2) (w 0x59c423821504ce 0x122c2a3835f068a 0x3d6014802b092a 0x1a2c34888df0d35)) (q (w 0xd7c129834501ea 0xa40158495007a 0x5cc03f822481eb 0x3d40b38495108e) (w 0xf4015836306be 0x1f62080c34504a6 0x4041b681b9088a 0xf4129836301ea))) (q (q (w 0x12b207ac02b0916 0x206c15b88f3060e 0x9ec01486c50da6 0xe0436941018d92) (w 0x20fa0b3c6c50d9e 0xd8c428848b04c2 0xf2c1c584d282e7 0x122c36a836d100e)) (q (w 0x5cc00f80c5092a 0xd1408086d102ce 0x1b24129836106c6 0x1b2c34286d90d8a) (w 0x3d4367884706be 0xf6014802b007a 0x94c01e85ef04e9 0xac249802b0932)))) (q (q (q (w 0x14341ae86b4807b 0x8e42f181930f7e 0xa5c0ce832b0482 0x211c35784950d72) (w 0x1adc124853906be 0x1ab435486bd0d46 0xac03b83450d66 0xf207ac029007a)) (q (w 0x24207ac0f50af6 0x178c35c81930796 0x252410b8307092a 0x1abc02f80630d6a) (w 0x14e41b1835f108e 0x3d401e802b068a 0x1dc35e86a30d66 0xf601e857b0052))) (q (q (w 0x124c01e84990055 0x250409d402b8056 0xae01581e503c6 0xe0a01ec02905ed) (w 0xa41bf405f8052 0x24601482fa80ef 0xbe207ac02905f9 0xa42c941018052)) (q (w 0x59e01482828277 0xa1a0b9c0290509 0xa4479419d8052 0x85e014828a83f3) (w 0x1f22112c02905b1 0xa423c42398052 0x94e01484d08483 0x169a133c0290b51)))))) (q (q (q (q (q (w 0xa43e242838052 0xa1e0148490850b 0x261a144c0290589 0xa400f428b8052) (w 0x536014814c803f 0x1f82162c0290fa9 0xa446342d78052 0x9e6014827885b3)) (q (w 0x2372175c0290fd1 0xa448a42f78052 0xbee014865a85f3 0x246a17ec0290811) (w 0xa4258432b8052 0xd76014851a865b 0x177a1afc0291121 0xa427843618052))) (q (q (w 0x70601481c086c7 0x262a1b3c029114d 0xa400643698052 0xdf6014856c801b) (w 0x5aa031c02900c5 0xa400a416b8052 0x10e0148042802b 0x8f21bfc0291201)) (q (w 0xa412d423d8052 0x194422c86548053 0xe0606286a084b7 0xdce12483730e4d) (w 0x144a1c1c4930c45 0xbe218ac3150632 0x17a18cc24901f2 0x20840b943878fe6)))) (q (q (q (w 0xede24b877c8767 0x15cc1de82710851 0xef214ec29d0a7e 0x14a149c2930692) (w 0x5a40e34053854a 0x5a624981850602 0x107a0e3c99907c1 0x14fc02f43df81de)) (q (w 0x142db880487c3 0xe1e1c381a88807 0x14ea204c0f90f05 0x1212206c5070986) (w 0xedc3a5416982d2 0x12342498460876f 0x17c4228172881f 0xa843ee4411852e))) (q (q (w 0x179427687ee88b3 0x16242df82ad061e 0x56405388330072 0x233a230c2f30d86) (w 0x3ec0de44798b56 0x12462bf843c8917 0x14fa24fc0630db1 0x23440844918922)) (q (w 0x1fe401283c4894b 0x3540798963005e 0x1b3c406886f07c6 0x234351857b05e6) (w 0x238423f83c4805f 0x8c3f7802509da 0xbcc2bd802f00e6 0x2352017c08d0d46))))) (q (q (q (q (w 0x1a8c00181b908c2 0xbcc039802f011a 0x11e2039c08d0d46 0x56c2f487f1024a) (w 0x234351802f00e6 0x1841a88262805f 0x13c0228457094a 0x234351802f04ea)) (q (w 0x2254131402f8d92 0x118615c88d480e7 0xbcc0b388430a7e 0x1b5223cc02f0662) (w 0x11fe14d82991152 0x16421d447988f2 0x12d443a845109d6 0x32c02b808d048e))) (q (q (w 0x804103852d0f46 0xae4156853f0a86 0x1b3446586cb061a 0xcc417986c10c62) (w 0x11e423f802f057a 0xbcc230405790f2 0x15c2a0802f0662 0x36c1e3402f88fe)) (q (w 0x158401785be80af 0x13b443781aa805f 0x5644b1818501aa 0x1b2c026849f1066) (w 0x1b1402782751196 0x2343518467005e 0x16609281ba805f 0x612017c02f0411)))) (q (q (q (w 0x1a8c0ad85e90502 0x132c22b4201811a 0xbc36b808d0d46 0xbc36b807b0402) (w 0x9fc43d8050805f 0x216c41987ef0066 0xbc36380010416 0x62100c08d0d46)) (q (w 0xfc03085bf0532 0x232c3658457107a 0xbc363820104ea 0x6604686a30372) (w 0xee2017c11f003d 0x15ac494420188aa 0x82611c894a840f 0x17aa105c275003d))) (q (q (w 0x12fc14342478326 0xa0607f848e84eb 0x10a215cc6250d89 0x12fc2ba43b98262) (w 0x59a21dc2870412 0x145c141437386e6 0x115e2b3828688a3 0xef411a82df0fb9)) (q (w 0xa7402982170566 0x13943f684c7054a 0x14e097811f0f72 0xa1211ac29700bd) (w 0x11860b382b38a52 0x1caa23cc7ff050d 0x11fe08f812112f2 0x127e184830b0a25))))))) (q (q (q (q (q (q (w 0x17a177c2b305dd 0x23416244a5861e 0xa7c151882c8953 0x12b61c68768853f) (w 0x61c034c0d900d1 0x1d6c2cd80968963 0x1452258c1050962 0x62425881590096)) (q (w 0xd40a3406980d2 0x124c3bc41479112 0x12d629982848963 0x1a8a1f9c45707e5) (w 0x46a22bc6bd031e 0x2c039411b825a 0x103c174848c80e7 0x13ba174c359067e))) (q (q (w 0xeac246440f80da 0x20d438d44b7875a 0x4e422144c78e9e 0x53c04981270993) (w 0x1c4418e87068127 0x134638487170e26 0x402269c8570e89 0x99c29781f90a3a)) (q (w 0x13ae0e2801889cb 0x23243a444ef850a 0xd561aa877889e3 0x4fe229813f0e91) (w 0xf52229c29b02e5 0x21bc24745018462 0x1b404840e981d2 0x70c41580188123)))) (q (q (q (w 0x72c00c891f009e 0x5642cb45078386 0x19ac04686630372 0x13aa285c5070cc2) (w 0x754275450d8112 0x141c00b45158a16 0x145e02785148a0f 0x234354873b0a29)) (q (w 0x18ec0ac89630a2e 0x23428b86a90096 0x145402285070a2a 0x145610d87a48a0f) (w 0x29405481e311e1 0x146e18680768a2f 0x252229cc30d00bd 0x1ec229dc1fd12c2))) (q (q (w 0x4b439045418756 0x142e285801e8a87 0x203a2a3c0050af9 0x72c257455b800a) (w 0xab61568506895f 0xc6208dc1c50235 0xe841e94319811a 0x7160e2840c87a7)) (q (w 0x11ba031c46700c5 0x119c02141cb8396 0x103624b87428087 0x195c01683bb015d) (w 0x5cc39a871c88df 0xacc4c8437386e6 0x1dcc124873e8ac7 0x15b644982c48ad7))))) (q (q (q (q (w 0x1a822bac41b06d9 0x1d3c3bf85fb10ee 0x178c0c986bc8afb 0x11d407886728aff) (w 0x39e073891288eb 0x1c6c3bc856b098d 0x11861248460898f 0x1a0a2c4c1310875)) (q (w 0x63c3bb445788ae 0x1dda2c6c69b0daa 0x1d742a9459386fe 0x1c4438a85eb0e32) (w 0x75c132819c8aa7 0xe061c0876c84cb 0xf209ec13d0991 0x1504202403d840a))) (q (q (w 0x52441143fd87fa 0x10c41c58399087a 0x132603685f2880b 0xf601e81010d2e) (w 0x150636a82970d89 0x21c22cfc2970d71 0x16960ae82cf0a2a 0x1b4c34c889f0ee1)) (q (w 0x16a607c87128b4f 0x10a22d5c29b0771 0x841da45b7825a 0x170e0ea86068043) (w 0x164c3a645c78326 0x1424345938e32 0x171e2e385da890f 0x182430a85fd00a5)))) (q (q (q (w 0x8bc18040538c3a 0xc34162422f8582 0x12be07c84ae8ba3 0x1b14369824905f9) (w 0x72c00f804f0652 0xca619886d10032 0xa140ff85290339 0x15862b080508bb7)) (q (w 0x92419485db078d 0x41c36286d30736 0x10c400c804f024a 0x1b2a194c02d01ee) (w 0x1a9c1c48291058a 0x22c4183839b07f6 0x72c368856112fa 0x3dc0168329003e))) (q (q (w 0x6434282db0376 0x3a2194c3310862 0xb407145618206 0x10c419482db0d86) (w 0x253c0cb40e38662 0x101c17443318d9e 0x23541bc82790132 0x1b6c45186d512b6)) (q (w 0x68c0d086d90bca 0x61c0c4857b0662 0x16fc00c8441003e 0x6ea13cc9630066) (w 0x1b5c13c86c901c6 0x15840de42798af6 0x21ec3fc885b02b2 0x9e636782790046)))))) (q (q (q (q (q (w 0x19c29d835700f9 0x1d436f82e511c2 0x1fe423787e70fde 0x5640a780b30066) (w 0x1b2432681b90cae 0x9e40dd802d01c6 0x1b0c367857b0dae 0x9e625a80f481c7)) (q (w 0xba614387df066d 0xb2e1e0847d0595 0xcc61fa881503f9 0x228a19bc2990589) (w 0x9d4215435783aa 0xe8c13580aa84eb 0x9ae249810c8157 0x65a1fac16b0bb1))) (q (q (w 0xea40c3818901e6 0x11be2ab8208832f 0x197a29dc4970ef1 0x94412645618926) (w 0x176e040861c849b 0x1d3a2efc00510b1 0x85c36a45e38926 0xdf210bc6cb0b7e)) (q (w 0x125c311437d825a 0x1bcc24089648bd3 0x17be09682088903 0x17ce27580450c01) (w 0xb122fac5e90c25 0x734275843b8876 0x125c30985fd825a 0x17fe1c186210c46)))) (q (q (q (w 0x17fe2ff82970be9 0xe0c30182fb0c41 0x4c401a85b28c07 0xd62ff86010c06) (w 0x36c44481290875 0x17cc309829700c6 0xc1c18621092e 0xd42ff8601039a)) (q (w 0x17f201ac5c30c46 0x12401b801f0a32 0x141c20e83830c42 0x125c30980350c1a) (w 0xd631184990c0e 0xd401bc1090c39 0xcfc2448530806b 0x12616888eb088e))) (q (q (w 0xe0c0c582430845 0xf0c07988da867f 0x62c0c384228877 0x162411e44238706) (w 0xe0c31085b30a32 0x12263038613083a 0x122226dc4db06a5 0x136c2f78601007e)) (q (w 0x42430e81cd067e 0xde401a853d12ee 0x3342c583bb0b86 0xc1c1c18621061a) (w 0x3a40de433f8bea 0x12c29e815912c6 0x13ac300898511c2 0xe0c305861706a6))))) (q (q (q (q (w 0x267c0468605006a 0x18044c2835281d3 0x3a4286808909da 0xd4305808d0c0a) (w 0x2260ac848a806b 0xda074c5e904ed 0x1834045861306fe 0xd419f80e9009e)) (q (w 0xd42f7803681d3 0x184c0848052806f 0x21c04580c10b66 0x188401b85c70846) (w 0x3a430080350706 0x71412940358c0e 0xd64cf8034806f 0x205a029c47b087d))) (q (q (w 0xb0418040e9910e 0x145405441098642 0x1d1213bc04d008e 0x942c043219136) (w 0x2a219fc0db00ae 0x54c13443538096 0x48e09183b284d3 0x6621c1c7890421)) (q (w 0x70c33e869d0096 0x1aec37e86d709d6 0xece3be8499011a 0x1772211c2a10b39) (w 0x3ac3ba447b9132 0xd1c1a4845881d7 0x144a22cc1f9058a 0x7e41628347052a)))) (q (q (q (w 0xa143f68293062a 0x64c18d8386852b 0x1624249877a862b 0xe1e15283b3058a) (w 0x1b5a1d9c18d0411 0x6440bd44898932 0x246188809082f7 0x187a17ac2f502e5)) (q (w 0xe1c244448b8102 0x3ac24585d50efa 0xe1e11883d281d7 0x122606c80db00c5) (w 0xeda157c213055d 0x13c2c040eb81d6 0x38e0ea80e2876f 0x114a091c3c90245))) (q (q (w 0x8dc21786d50566 0xfc0ff82230b7e 0x166c36283f71096 0x13c1f680e701e6) (w 0x16bc0c381650356 0x208c06d801908ce 0x1c603881d506a2 0x15cc29381230855)) (q (w 0x4a414d828b050e 0x1b542df860f0247 0x49c09e8223826e 0x61c0d183e301fe) (w 0x36c367801902a2 0x1b641a888230d46 0x144211bc1d500e2 0x2e40cd849b028e)))))))) (q (q (q (q (q (q (q (w 0x1b6411b8163016a 0x208c06d86c300e2 0xf8a038c1d506a2 0x640a8813d0446) (w 0xf7c41186a30d9e 0x88e0ea866506a2 0x29c05c88a3028d 0x1b0c1ef822302c6)) (q (w 0xd442ef882301b6 0xa020a3c1d50cca 0x1e5c09381650342 0x1b3c03885e5028e) (w 0x754332882301b6 0x21fc07980fc80e3 0x36c0ea8797024e 0xf8c08a884081fb))) (q (q (w 0x54c07e80f10222 0x754367858f072a 0x2562078c82301b6 0x36c367844302a2) (w 0x7541a880f11046 0x12ac09186c481fb 0x58c36a85bf00c2 0x3f405c8139026e)) (q (w 0x75441186a30032 0x3f61a880f107be 0xa0c1ba88790669 0x212c3c981ff0d92) (w 0xfb407986c50716 0x3fc0c184430956 0x3f43cb812702ca 0x52407880eb00e2)))) (q (q (q (w 0x1b3c00c83511046 0x1c60ea866501b6 0x1e5c06d83570875 0x75433280710736) (w 0x67441884e081e3 0x1b4c06d86c50b02 0x199402b81ff00e2 0xa1c293804f03aa)) (q (w 0x1ecc00c80f10906 0x1e5c038839b10fe 0x43c05781d50cca 0xe6c361802d10fe) (w 0x65a016c1d500e2 0x1ecc06d802d01f6 0x75433280710736 0x2be1c18452805b))) (q (q (w 0x4dc36a85bf0c1e 0x208c0b283e3027a 0x49c23a81290f2e 0x15c1e481ff005a) (w 0x36c367839b0f66 0xb60ea80710cca 0x199406d81d511b1 0x1312016c1d5005a)) (q (w 0xacc205405792b6 0x1444be854680e3 0x3c617983bb10d2 0x20b207ec58701d5) (w 0x151207fc3470692 0x5ca087c1e503c2 0x239c17c41118a56 0x1d1c3a4870b0f02))))) (q (q (q (q (w 0x1a6a08ac01f027e 0x1a42091c5f700da 0x25d40b74127917a 0x4de20c842e8253) (w 0x1d6209cc3ad0b41 0x3aa09ec8d703ae 0xe2c21a8147889a 0x160c1994151856e)) (q (w 0x1dc4230873c82c7 0x70c352869e82e7 0x1142a6881f0db2 0xf643b541978096) (w 0x75c14d838d0eee 0x123c131873d02e6 0x159c0dc806102aa 0x132c075839b050e))) (q (q (w 0x3dc38c87710ec2 0xd44027819701f6 0x175c022804b0a9a 0x1dfa0b9c1bb007e) (w 0x24dc16a4197892e 0x88e24380ea83af 0x10fa11bc5990edd 0x3aa140c8e908be)) (q (w 0x54c07542b39082 0x55e0ab80ea82a7 0x3aa17cc45d01d5 0x112c0754335888e) (w 0xe0e1ca80ea86eb 0x3aa1cac4310735 0x1bc075439b888a 0xb0616080ea80df)))) (q (q (q (w 0x3aa164c2c901d5 0xb3c07542d185a2 0x56e0ad80ea859f 0x3aa0afc15f01d5) (w 0x132c075415d82ba 0xe66218839887bf 0x3aa1fbc8eb01d5 0x23a4075441991fa)) (q (w 0x10d622d80ea885f 0x3aa221c7af01d5 0x18dc07544458de6 0x112e47a80ea888f) (w 0x3aa226c65101d5 0x25cc07542b18562 0x1176218895888b7 0x3aa22fc56901d5))) (q (q (w 0x112407544618c56 0x11d644580ea8893 0x3aa231c46301d5 0x241407544838fe2) (w 0x122e4b880ea890f 0x3aa265c7c101d5 0x248c07544018802 0x138649080ea89b7)) (q (w 0x3aa00dc01b01d5 0x20bc07543918722 0x10fe21f80ea8a1b 0x24da05fc0bf01d5) (w 0x5b407545118862 0xb6e21882da82db 0x3aa0c1c4310305 0x10c410e433d867a)))))) (q (q (q (q (q (w 0x4d62188134843b 0x3aa015c02b01d5 0x15ec075423f847e 0xdee1bd80ea8a2b) (w 0x93a28cc96501d5 0x10c416a424f8862 0x5a6218816885ab 0x3aa12dc25b01d5)) (q (w 0x10c426845318b1e 0x145e28b80ea89a3 0x3aa29ec43112f5 0x10c40b744d789ae) (w 0x15162d280ea82df 0x3aa13dc27b01d5 0xcc4075426984d2 0x9de13b80ea8663))) (q (q (w 0x3aa2b4c4310bbd 0x1204075422f845e 0x42608480ea8903 0x3aa024c04901d5) (w 0x22ec075405380a6 0xf461e880ea8af7 0x75a094c4310251 0xa0407541d78862)) (q (w 0xbe3c3802e81d7 0x16dc215827112b9 0x1d7c37f8659097e 0xaf43984271825a) (w 0x10c63cd81448503 0x3342b1849b0e91 0x1d1435787c3011a 0x1e5c42d81870486)))) (q (q (q (w 0x464405804f0b96 0x158e02580450c8a 0x147a044c0890d5d 0x172c36582090262) (w 0x44044808d0316 0xfc2b181a30336 0x62008c1d50e86 0x22143a740898386)) (q (w 0x6ec41c80a48337 0xbc43a341c38096 0xc041c483d903fe 0x14a438987d9060a) (w 0x7540278089050a 0x123c3268737072a 0x1d5c07d81c302aa 0x22540dc81bb020e))) (q (q (w 0xbc60e183df0386 0x15ac2ec83670e9d 0xca436443678e36 0xe5402c83c28653) (w 0x22543ec81b902be 0x70c17883e7009e 0xe260c7800c82bf 0xc04183847d02e6)) (q (w 0x5c419483c90112 0x225413183df03aa 0x13c17883e702be 0x215440c415f8386) (w 0x70c35280168387 0x57e428804b02be 0x28a166c2cd0f25 0xbc60258839008a))))) (q (q (q (q (w 0x892194c4550411 0x19403e42258296 0x10a4280842680cb 0x1b4c31e868487b3) (w 0x63411244558da2 0x89636a85f70d36 0x32a280c1f11239 0x12bc3b540cb896a)) (q (w 0x740bb44b58d7a 0x13cc070401d82f2 0xf143684179816a 0xf2401784530762) (w 0xa1413a84c30a52 0x10744ad801904a6 0x942df829b0cca 0x20cc01c84410046))) (q (q (w 0xec443d87f88763 0x110615e814c8763 0x7d60fa83a9040d 0x1a8403680cb0e7d) (w 0x2a42c040cb8bf6 0x7d61d381f4840f 0x1f5a279c8650e15 0x1044285451f857a)) (q (w 0xf1418881ff044e 0x68c06a80f30cfe 0x82c24a867b0cda 0x126400f84ed08e6) (w 0x89c43786f8844f 0x12641058675101a 0x12c2cb82068417 0xedc1a88394840f)))) (q (q (q (w 0x21441038005044f 0x16610580590416 0x1f8a105c04b044d 0x49402581b502aa) (w 0x82c06881f5000e 0x1a040aac059009e 0x15843b0405980b2 0x1ecc3a1804b00c6)) (q (w 0x2dc05d83a70752 0x10343b241f5817a 0x1fec0fa820b86f2 0x2ec05e80b7069a) (w 0x135c19d84d883eb 0x12541c94227817a 0xf0c060832a8677 0x4b40fa83a9074e))) (q (q (w 0x2ec05e80b707c6 0x1cca1a6c33b0eb6 0x12341ac84d500f2 0x24441958617018e) (w 0xe143ab80f9069a 0xeac1ce83ad074e 0x4b435986eb0c8e 0x2dc1f181f5003e)) (q (w 0xcec3ad80bb017a 0xd3618383ba818f 0x12240c3818b0382 0x7ec1d6844d002a) (w 0x1d6c105874303ea 0xea43d989110676 0x2dc05d8227074e 0xd8a0fdc761017a))))))) (q (q (q (q (q (w 0x1d840fd8463021a 0x31c3d989110926 0x2dc1d380bd044e 0xea41ce80bb075a) (w 0x82c3a181f50dd6 0x8f2063c33b0eb6 0x52086c18f061a 0xe9c3d981fb8ad2)) (q (w 0xcec10587430752 0x12341ac8616844f 0xd1421182f686f3 0xeb411e8313091a) (w 0x1bac32383ab073a 0x1d6c105874303ea 0xf8c10787610676 0x2ec0b880b7017a))) (q (q (w 0x124c11343938926 0x89e06383930d2a 0x244439981b10639 0x30424683c306b2) (w 0x99c19586170b06 0xeac1d483ad074e 0x2f405b83e3025a 0x3e419d875b0176)) (q (w 0x520d8c1f5003e 0x4f434a8493043a 0xa0c1958565018a 0x82c3a183af071a) (w 0x2f405b83e3025a 0x3e419d875b0176 0x4f639181f5003e 0xa5c08d87f50815)))) (q (q (q (w 0xf0438780c103fe 0x4f43a9898d0786 0xf8c1d483a70e66 0x1d0c05d80bd016e) (w 0x3e419d875b0416 0x6c439181f5003e 0x89c1c2875706f2 0x2ec1d583ad074e)) (q (w 0x2dc32f80c70d66 0x31e0af80bb017a 0x1d8410784e90085 0xc1c387848512de) (w 0xeb41d381f9100e 0x62c10587430752 0x2f405b83e30bde 0x7c11c853f0176))) (q (q (w 0x7d419d875b018e 0xd1424687648087 0x10e1d583ad0086 0x197a063c2a50771) (w 0x2f405d8345096e 0x2f4135413d816e 0x10c10580bb016e 0x1d0c0fa876503f2)) (q (w 0x197c24c813d0416 0x10e05d80b7017a 0x1b6205bc9970efd 0x192205dc6cb0ba2) (w 0x1bbc12940bd8672 0x32e03580ca827b 0xa9a0d8c04303f9 0x10c2bb41f58086))))) (q (q (q (q (w 0x82e021842e83fb 0x1e4a107c0430561 0x10c154421d8086 0x9ae0218578844f) (w 0x123a153c0431019 0x10c48642a98086 0x25e02180968563 0x96a161c0430585)) (q (w 0x10c2a7425b8086 0x1e02180068657 0xcc2049c0430125 0x10c07543318086) (w 0x10e02182cc81d7 0x1c0a0bdc06d02f5 0x125438142cd8932 0x124c1b086fe8677))) (q (q (w 0xcec37b86c10e06 0x1bfc24987028677 0xb3419d866686f3 0xe161c1847a8677) (w 0x2221c9c4970e05 0xcea166c285059a 0x67436e433b809e 0x14a40ed81d90676)) (q (w 0xc6c313419d859a 0x76c0ec83790532 0x2042e0807f0bce 0x199c095803683b3) (w 0x76428386dd009e 0x2042e081d50d82 0x1824373819d0d0e 0x36415d40378726)))) (q (q (w 0x7cc169820a81b3 0x1274165820f0606 0x125c00283830942 0x12841658302833b) (w 0x4941ff41d98706 0x7c40f9844d0646 0x3b4250849d07ca 0xe0c42f80fd0886)) (w 0xecc1d9033a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429921343),(3,98967590600871),(6,544992735422562360),(8,9187487455640946892896),(10,9150666050926625734753),(11,1490998),(12,12885426239),(13,1058472919582457970),(14,767611684168092490685460398126),(15,11677450286),(16,59485062437019639940397353020015870024),(20,1117019163707097185),(21,995415378846400626),(22,127005874454574),(23,91280983714334314741612582),(25,118209782104209),(26,156),(27,67),(30,846820506821127387566534443087),(33,127008291610771),(36,1117016967099867250),(41,9187537021627946123378),(43,91282754682830183748558895),(44,8523359635189950996526),(47,193520556769360),(49,1035928528602734689),(50,120958427046035),(52,1080966727188471920),(53,138550679429167),(55,1139545409791606890),(56,3948013103325702045758),(57,1053962723153895571),(59,193520556802136),(60,14942272563558670942214),(61,16711680064),(68,12885418039),(70,516155),(72,12618117929805699014681),(73,72844680538322124993282214),(74,16174759994),(75,102816619495563),(79,16912719896),(80,445886602833879058),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,124804368777350),(85,490941842641739810),(86,614090803558139176332473483398),(87,4169432578455012507665),(88,873797843311214726),(91,1135043460573347929),(93,74961665822190993291083838),(94,995413179554685074),(95,14698602610),(99,13577312604388260847633),(101,623987672972300109040642089007),(102,1753174),(105,1058472370967634059),(107,1040455772226789511),(108,71032730817071915745009831),(110,1040455773166362759),(112,819750800968704134),(113,118210050842688),(114,129207784546474),(115,12282372265),(116,69823804979453883109982376),(117,76171477279255118063509618),(120,65289927201415417851674762),(122,1540278906820018198),(126,1058472919313989746),(127,117269494288334069109948482),(128,1540279456911474710),(132,136903627808882),(133,837765199746654346),(134,36574175444400187866857527),(135,129205704024239),(136,237499880955974),(138,39881586512057762335855039784818294826),(139,1843264),(141,11142342363015744405542),(145,8855256894083166822423),(147,8264961083723387428887),(148,986405979695833203),(153,4132521059414798778384),(154,69521278376644494291419251),(155,623994626214584615929455706284),(156,134702188298408),(157,1020099166546597742856454520880),(158,34088082071594),(159,1080987069696835665),(160,124806650757288),(161,7158178969948368552070),(162,13577312602188029632529),(163,124258908258418),(166,846849518089030855946956030024),(168,97863179329587),(169,100617462112370),(170,69823362131477731656753198),(171,102816485367922),(173,102816619585650),(174,100617327632498),(175,14429937839),(176,837769598330101906),(177,1042381785096107204935806238754),(179,183623811194954),(180,75264192533156596718952563),(181,35737886384145),(182,76171477216193176596013170),(183,986405979695497331),(185,136351992635512),(188,7158156455248498147462),(189,93696215524046854884212761),(192,100617259786279),(193,950361788238839923),(203,16644841592),(204,873801144329429126),(205,1135043460572840025),(206,71032915311551294041284722),(207,1116998273120706623),(211,873801144329126022),(212,1441187618644942865),(216,116561924391106),(217,16644972664),(223,6711361570),(224,4464621029226359275576),(225,968354193495605302),(226,1950159248327835695),(227,1080992019110355112),(228,76171182131329593450250374),(229,56628540203050),(231,3547447),(234,193),(235,8634062632476034089075),(236,71032915311551294041669746),(238,72846525446946367144100034),(243,156547503123621811077211596800599509188642),(244,2434136767347830231678982132613144),(250,1013426478418354370),(252,53332488683582),(253,614090803521065538154591576161),(254,9150666051479267770566),(256,1116998272919207993),(259,69823362077429586581340206),(260,35738289111088),(261,76171477279255118197964914),(262,194621209362531),(263,74962256311735308865028210),(264,13577312602188029493265),(267,106394327572154627270574144),(268,9150666051479267631239),(270,127008291610834),(273,1035946125620830322),(274,4868253728863219608412470685163542),(275,1085484072456282306),(276,113811936198672),(278,12618090910408166268998),(279,124259244089458),(282,1585329197751664719),(283,9150666053128802877545),(284,3383358),(285,8855364996965891448886),(286,36574175444400737622671416),(287,873801143792222322),(288,544999332492329016),(289,116010826260627),(291,7600743172037384085561),(293,16175071328),(294,71032730763038616022532234),(295,1058466323317743731),(297,3539006),(301,616562451916671906465533198450),(303,16643981328),(304,981897982156300426),(305,1053962723422486666),(306,32342381646400779262148650),(307,3440702),(308,68312352552513623454531698),(309,121510464995532),(312,70620267610795126376670532507357683759),(314,508963937866727472),(315,1040456322922438770),(316,391858252256100374),(317,1058472920455127154),(318,8855473083357954695207),(320,8265123192969007652947),(321,3407934),(322,3506238),(323,3473470),(324,1504321037226606671),(325,3383355),(327,13960339651),(329,1585320401255915597),(330,1010189298781438891347935739929),(334,1855545175393804336),(335,117269494288329120636485649),(339,1040434330609311916),(340,98967590625448),(341,16174661678),(342,436897547064696849),(343,1085494517682487497),(344,120410080870557),(345,1062978720179241074),(346,1085496717980573866),(348,9150512907648506642489),(352,118211795902578),(353,1058466322848481478),(354,53332220182590),(356,117112149532786),(359,118211661160562),(360,120410684416114),(361,981902380739747986),(362,70730241085243671257890931),(363,4243233078742872473638),(364,522480785270915134),(365,119861196939379),(368,113643491669308518970097698),(372,282282369328673183423078383650),(373,35737819283481),(374,1135043461982658745),(375,32342566113845914806902846),(376,118209245405330),(378,12322825909438941618199),(379,53332488618046),(380,139104664068210),(381,66524816007216),(382,4243233078743140909098),(383,2064609),(394,36573585072016539659739153),(396,32342123342444150420537391),(398,111829881547431942942285874),(399,127008761110697),(400,8486511163792654278743),(401,9150688574425945243852),(402,13872496542763753201720),(403,74962256293707715812933770),(404,9150404799259365326896),(405,954878033860771985),(406,56628540211247),(408,8671010165468115255410),(409,916111901088998416896095567906),(410,134155586912370),(411,436897547668668433),(414,614091105937023891002551746674),(415,8523413693231168676015),(422,14429511769),(423,139103322202322),(424,15772115119),(425,124806314999946),(426,1135039060378001455),(427,1974336),(429,16912719888),(430,31133049948876931300982831),(431,106394770402106484475428961),(432,544997681681326127),(433,2454453846526764071806047716130878),(435,100954604150800158440407184),(436,5030631862444568721908888289083448),(437,1135007166018035737),(438,8707921672962785788108),(439,106394622638975222121504855),(440,1585333595798102089),(441,100953940049995807582715983),(442,134154512908402),(443,1504258906229702735),(445,107214867447922),(446,34155991763778153507987503),(447,508960090113040446),(448,1135033562148757543),(449,129208120270962),(450,71032915284523648158122098),(451,504460889471721506),(452,4464580488581832228919),(455,194620672491619),(456,9298276030114298216562),(458,15705333875),(459,15705358563),(460,15436898419),(461,124808731189362),(472,864793942591152192),(473,292768064330924057),(475,8523413693229088161926),(477,14497276039),(478,193520556802128),(487,36573880323514957749043234),(488,71032915262005098922950770),(489,504460889471647778),(490,540489686490611746),(492,111225603132089712731619362),(493,16174727222),(495,12550561906),(496,226505905602640),(498,1117024664621220008),(500,96723215973969593341820976),(502,1040455771153162409),(503,13355929156955920621615),(505,481939041164967978),(506,1134986275297099823),(507,124259512524914),(510,1058470170803470504),(512,9335110974215340597362),(513,8486470661088258408595),(514,13651613032277540233298),(516,13429720619805338624043),(519,34155364430346315352104985),(520,508960090113040454),(523,108202661326189092844003375),(524,9334998371030180708458),(525,1135039063399170220),(527,101167352111273),(534,8265132242503218659472),(536,7464540821924799542774677616730129),(537,11806461178466844139537),(538,1139534964968824946),(539,2064537),(541,9150666051479267647654),(543,1099007517198532722),(544,6937391256114866212516770131591240),(545,1058473471284658290),(546,101167351881842),(547,124259109585010),(548,9298276030114096889970),(549,1062978720179503218),(550,9003029041347177382002),(552,522480784197009458),(553,1504264403250888721),(554,7261682063566002567025611843829807),(555,9150449853955188408377),(556,279804675603064534105254772770),(557,120960977100914),(558,837770147146121331),(559,76171182131349938308202610),(560,1121520564580032626),(562,1135043461982617780),(567,8855220860884947025976),(568,206716307021912),(569,864786796167815192),(570,71032952232058840738758770),(572,2482238),(573,8670987648569691291822),(575,747788327911460538985312804902),(576,1121514516997365874),(577,102816619511922),(579,1139534962686836850),(580,824254950284402785),(581,138555109695602),(584,1589833896957722674),(591,123314123386405015691821122),(594,1585320400987488281),(596,53332220182587),(597,127008023134415),(598,8855473046524315656291),(599,91277847448039477437923375),(600,16712073328),(601,1441214007528063023),(602,6125901788082387373775800200724527),(604,1085496717980852429),(605,27448344610),(606,3449143),(607,3481969),(608,4021867640762111950914),(609,3547439),(610,1360145915297792047),(611,100954604177827254165520590),(612,8486186877130685997079),(613,1017933924859535474),(614,11745247248),(615,19797934114),(616,7505070978810781986970028349177906),(617,8634112177563386011744),(618,27112800290),(621,1139534962821079154),(622,36573843357957120254591001),(623,102266258858047),(624,1121520564311597170),(625,8264848476690272755769),(626,8080110801832989147158),(627,1597526),(629,12885418031),(630,12416393279),(631,28724166703),(632,8855446079355061403737),(633,8265105228602035347534),(634,1134986278518399025),(635,1116958682111197208),(636,3350841),(637,7084333430913241235519),(638,1035908187906162790),(640,1117015867454496920),(643,639039),(644,3187015),(646,1058472919582482546),(647,1134986275297042479),(648,120410885677171),(649,15052993570294320398402),(650,12550856818),(651,56524034345510701504708722),(652,118761685409906),(653,1585333595798208599),(654,14697603155),(655,103367400765086945107173401),(656,69823509818040105039192202),(657,11806425149669825175577),(658,1523770),(659,3481935),(660,3514703),(662,3383639),(663,3449175),(664,1058473471284396146),(665,3514711),(666,127005942538409),(667,71032730812578762820239498),(668,1585333595798167632),(669,16107970672),(670,981904029939548275),(672,8855365002463449587776),(673,72544183090809514660061227),(674,8634044614227690414194),(675,1035930730914758803),(676,14429134919),(678,1116972981198831736),(681,5030631862445306618670890688716847),(682,284758551601733291994249576486),(683,1080959577744744497),(684,8855446076609974075592),(685,1035948325248549011),(686,12282282041),(687,129207382008015),(690,3416427),(691,3481963),(692,837770147750010995),(694,9298086833844199817278),(696,1053922586415644778),(698,623994324019996184319509495980),(701,100616455217266),(702,113648325319804157141647476),(703,9150422813657874776121),(704,8523413693231168536710),(705,3449203),(709,115456841883737),(710,9150666030035837517881),(713,74962256262181963698995262),(714,3449191),(717,101716571013289),(719,8855274878243026100282),(721,11437526296992653131814),(723,792356587177400500631468752944),(724,8634004010904221769771),(725,13577312604387052888081),(726,34760417753075723381891134),(733,8486322008206566809616),(737,1278016),(740,106664104706182),(744,544988887064903742),(749,16107315312),(750,71032730817082911062605962),(753,16711942240),(758,113643491624268673533354039),(759,508942496181977135),(764,1117015867252736089),(766,4464621025927287545903),(790,1080925488857841736),(793,8634112159971199967296),(799,9150666047630171045977),(800,981864992377716826),(802,1008886590141939808),(838,9150639005135377129515),(853,9150593984536695742522),(912,8855491099955487432747),(966,16107380848),(967,12885426192),(968,1139533865725608032),(971,127005942538415),(973,9150621011627119288416),(974,9150621011629736509529),(975,129205167079599),(976,9150666047626010296409),(979,3088753),(980,9298240006267967611082),(981,9150593986187708997784),(982,2398324453952576495638),(986,963850593868234838),(988,3383599),(989,1139539913509036205),(995,490950640211165218),(997,3800479675433942835218),(1003,12618009843415447429145),(1004,126458267320526),(1007,3481959),(1014,3514721),(1015,12349530247),(1017,2892097),(1021,7084360467906450227263),(1023,3481903),(1024,100617260753031),(1025,15101018170),(1026,1035946125889749126),(1027,1585329197751697487),(1028,1053944579802652841),(1035,1040455773166624934),(1038,5608458783281008812048),(1041,127005875388591),(1042,65894353330339971014918343),(1043,9150593984536427307062),(1044,9150593972441799458873),(1049,105562914799680),(1051,873798942822842502),(1052,1761475),(1053,136904835522726),(1057,3383631),(1062,11437499272096421175318),(1063,13208413754460270542886),(1065,783706608773414958),(1069,102816686727315),(1071,8523413684433464967302),(1073,9150548933144977547322),(1074,7896134288640320413774),(1075,12550856851),(1076,824239005419749462),(1077,1794243),(1078,111225640025575111036100625),(1079,12550873269),(1081,450396248902615046),(1084,3416435),(1085,1532043),(1086,11142315339769518088230),(1087,15503999111),(1088,9150639008432972570679),(1089,1116976274834137143),(1090,1135043455740551257),(1092,96768768655499),(1095,1135024764042879065),(1097,1135020365459497041),(1098,14161502355),(1100,15772434571),(1105,16174809152),(1110,139102919475357),(1120,129207314825423),(1122,1080943079768596527),(1125,15101067328),(1126,16912957503),(1127,1035928531555958918),(1128,9150666051479267893455),(1129,8523269561548874596490),(1133,9150666051479267508390),(1136,1116998273120706712),(1142,15772115083),(1143,1058466322915647686),(1147,16711598134),(1148,139103254282336),(1153,11437499272096421175334),(1156,13577312604388730871887),(1157,1085494518957400233),(1164,1080969475363045439),(1170,1085496717980950733),(1171,500915750973232424705161973518060919259202),(1173,1040455772629557383),(1174,14497275975),(1175,1630361895557636173),(1176,1058460275534569670),(1180,127006881923177),(1181,14698561629),(1182,14698561611),(1183,129207382007947),(1187,127008090284167),(1192,127008090284233),(1194,8560329705972183711912),(1195,13651581526867331268658),(1197,1080969473349263407),(1199,127008023109721),(1201,102816619479187),(1203,1135020363379122257),(1205,129207314800733),(1206,9298240006267967594698),(1207,1044962122311327951),(1214,127008090284239),(1215,129207784562827),(1218,7158178974896976421002),(1223,9150666051479267631279),(1225,7158178974346951868550),(1228,15638126793),(1229,15033573472),(1232,2064529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127410781f30415 0x51c09c82b5082a 0x110c0768383066a 0x83a09cc2b301fa) (w 0x9a4003849d056a 0x3b41c181f30582 0x76409c80fd0886 0x76c18182d283b7)) (q (w 0xe0c07283310272 0x117a09cc00b001e 0x111c0ee83e503e2 0xff40a984e109b6) (w 0x3c09c80310896 0x3f422180ed0706 0x125c224400f83b2 0x28c085815d0172))) (q (q (w 0xe0c1f281eb0a2a 0x36c0ce844301da 0x128400780fd03b2 0x57405140b9893a) (w 0x1132085c1ef088e 0xcc40ee897d0646 0x6c07281e104c2 0x42c24e80b90566)) (q (w 0x110c0ce81d9001e 0x82a007c38301fa 0x2c1698497093a 0x6c4109821504c2) (w 0x77c1c180e50036 0x97423a40b9801e 0x236c1f280270146 0x77c1c1841b0166)))) (q (q (q (w 0xb2416084a1004f 0x3c072801b0566 0x12741c180b903e6 0x128418080268147) (w 0x394198801b0566 0x2e40f9800f03be 0x9e051849d0706 0x9c005828d04c1)) (q (w 0xe0c00780e50036 0x9440d84027892e 0x2c2051c1df0426 0x20942248221059e) (w 0x7c424e820b0a42 0x77c1c180a306da 0x112c0188497001e 0xa341b64031804e))) (q (q (w 0xe0c225803103ee 0x128422f4031801e 0xfe424b81f70147 0x29205cc0270062) (w 0x884167810b9132 0xe0c24e820b104a 0x9c24b800f03be 0x7c405141398172)) (q (w 0x9c01883f9092e 0x2d424e84648147 0x494126851501c2 0x6c44bf821f092e) (w 0x4e41c1821b089a 0x9c00781df0146 0xf7423240e18172 0x96c46d4153816a))))) (q (q (q (q (w 0x38422683c302a6 0x6c409c84b90436 0xc408980b90146 0x3c0ef8027092e) (w 0x20ec1e1400f8706 0xc603486b8804f 0xf82051c3d308ed 0x29205cc1671086)) (q (w 0xb9c13540e1859e 0xbec34d411386ca 0x14209cc7770daa 0x54e00580050102) (w 0x67601b84bb0529 0x25420ecc3830891 0x76e41c81b10662 0x20e4180894701c1))) (q (q (w 0x1a841c486da81c3 0x83c251806b0efe 0x125434084430792 0x3f406f847d041e) (w 0x37413d83070886 0x1ae1c189470442 0x51c02e807d0069 0x95c13980a5059e)) (q (w 0x76c07284130896 0x1ac1c18839086a 0xb3c117820a80bb 0xb04180407d8706) (w 0x37641c833103b6 0x1ac41c807d0215 0x1f61c180dd01ca 0x14a06fc3831131)))) (q (q (q (w 0x37c05280e1059e 0x394035883900fa 0x14e02e838301ba 0x17638a82b90bdd) (w 0xa5c40382df04e1 0xd840cb88290b26 0x1fb414385ef002e 0x1ae0e6805d050a)) (q (w 0x3dc0d781b50d71 0x16340bb81490242 0x12f4035869b04fa 0x73414387ff04ce) (w 0x754018891880d7 0x5940d54031811a 0x67a03ec18909da 0xfc26f40dd83aa))) (q (q (w 0x16f206fc1d50032 0x81435780df055a 0x200c283808d0d6a 0x1e9c0a240df811a) (w 0x1af42bf83cb08ee 0x75400c8507011a 0x39624988cc81c3 0x1a0c00c848909bd)) (q (w 0x1af435781d50112 0x61a07ec08d01ca 0x1a0c07280fd00fa 0x200c0ea8089011a) (w 0x20243cb407d811a 0x6426f80890d06 0x3f6046807d03aa 0xfec15e83430d59)))))) (q (q (q (q (q (w 0x42cd8383019a 0x33c07e818707da 0x1a0c00c84df00fa 0x3f60ea8089011a) (w 0x224341841f00f9 0x2340ea801909be 0x68443180de8217 0x1f40ea80890d06)) (q (w 0x42c00080cd011a 0x39607e80df81ca 0x62c2bd853106d1 0x68c0d0886301e6) (w 0x12c44488090002 0x1a0c03e80cf01de 0x6426f8089011a 0x149c22940ef83aa))) (q (q (w 0xf1420281ff0b0a 0x16f407086b5076e 0x218c025803f01de 0x68c0d0800101e6) (w 0x137c03e80cf0a0e 0x23434180310032 0x42c067c1d50112 0x125446640e181ca)) (q (w 0x37a070c0e101cb 0xadc07280cf0a6a 0x234341807d01c2 0x145403ec1d50112) (w 0x56404b88d2811b 0x19a403e80590166 0x33e0c281d509d6 0x216c06d8045040d)))) (q (q (q (w 0x1f40ea84eb019e 0x25a067c07d0a2a 0x139c15388d30166 0x1f406782f310b6) (w 0x8c43d8852812f 0x13ac0af885b030e 0x1f2011c07d03aa 0xaf42aa867911da)) (q (w 0x8c33685110cde 0x75428384eb0cee 0xc04b88cf0292 0x1fbc27d40b38182) (w 0x2340c381d50166 0x23604b807d0a8e 0x98c2aa82bd0dc9 0x3040a4815b0ae2))) (q (q (w 0x78c37186f1021e 0x26140c381850012 0x25c283827f008a 0x1f4046885b0046) (w 0x12c4b187b48013 0x4275866d008a 0x8e00481d500fa 0x1b8c02289930379)) (q (w 0x13ac336804b00fa 0x2360ea80090002 0x19b404681250045 0x754004800109d6) (w 0x12c2bd85168047 0x992046c07d020a 0x98c32080978492 0x13f40f1838d040a))))) (q (q (q (q (w 0x141c13f80a50ae2 0x141a059c0f70046 0xf2c0574097812e 0x75400c85070262) (w 0x5544b180b28033 0x754004800109d6 0x41c08280fb0096 0xc2046c08d00fa)) (q (w 0x23c2dc40318556 0x141c20880190ce2 0x19fc01881d509d6 0x2408187fb0346) (w 0x13ac33b820500fa 0x66283802303aa 0x25c4b181d70cdd 0x413f8679071a))) (q (q (w 0x13ac28a80f70012 0x81403e808d03aa 0x19fa018c5070046 0x643fd83110346) (w 0x1f433b80310206 0x2427684730046 0x6604681d509d6 0x3740818395004d)) (q (w 0x1454004800100b2 0x603e81d509d6 0x1f4000886f0031 0x603e81bb0012) (w 0x40bf81b900f9 0x75404480170012 0x3ac17c843e8003 0x6603f836e8013)))) (q (q (q (w 0x1c62011c3210e49 0x94a013c0010ba2 0x416240318002 0x1874456877880b3) (w 0x1f2044c2d100fb 0x54c30e408d80c2 0x18410e855a812f 0xb5c0ba80f4815f)) (q (w 0x2340dc40b38002 0x7d41de8748811b 0x84c47780cf8522 0xac430e40dd8026) (w 0xb1c1a280dd01bf 0x28421e40dd8672 0xa0c3ff887910fa 0xadc06e876f050e))) (q (q (w 0x22435c814b00aa 0x217a050c001003e 0x2244608395000a 0x1ae2070c343051a) (w 0xf1c060887d10ce 0xd0c00f828d01c2 0xa1c3ff83950ede 0x38600080891182)) (q (w 0xfc4203848d0ef1 0x11441a0844f048a 0x159c07082b70142 0x1c8411c82870a7e) (w 0x22435c814b0ede 0x1242050c001003e 0x177415b80dd0716 0x2c050855f1182))))))) (q (q (q (q (q (q (w 0x28604486b90296 0x7c050832d0ed1 0x3760008895009e 0x7c3b784790989) (w 0x1fcc06740e18002 0xefc0c588ef0352 0xd1434d8189030a 0x17742af80dd0732)) (q (w 0x4c36a895b01c2 0x7c03082c70016 0x22444a86b9009e 0x33e0ea80010ba6) (w 0x1840c480c110f9 0x1ae43b78001003e 0x225402782870ffe 0x12b421e40dd8002))) (q (q (w 0x37434d814b0142 0xadc3b7828310f2 0x22444a86b9009e 0x84c06f40a18002) (w 0x9642ee88ef0732 0x2254067832b0142 0x2c00982c7009e 0xcda009c07d0112)) (q (w 0x25a03ec74909e2 0x4c057855b1046 0x25e00980968143 0x2143a4813f0949) (w 0x1ca404b803f0c3a 0xa2c29f80130142 0x1e342fb808d0d72 0x2861838288812f)))) (q (q (q (w 0x4fc09183370e52 0x21411285d30e92 0x14a438a80830102 0x1e340098001050a) (w 0x22404686b9012e 0x256c1d940138c3a 0x15ea044c0010daa 0x1940d5408d81b6)) (q (w 0x120420c82ec80cb 0x5742a2837507ce 0x25e1678519088a 0x187404085570389) (w 0x1b54129804f003e 0x222057c00103aa 0x13c00f80410106 0x17dc057869b0c3a))) (q (q (w 0x1f2041c0010f1a 0x20404285d30002 0x1f604187150f1a 0x4fc3a480a10589) (w 0x14a403e8081010a 0x40418715050a 0x408f407d8c3a 0x216000811c8107)) (q (w 0x74a044c0010241 0x409d40af8002 0x376000817c819f 0x8e206fc00103f1) (w 0x412040e18002 0x3ae000826681cb 0xa12077c0010505 0x414340f38002))))) (q (q (q (q (w 0x3f601b892681eb 0x16b2085c0370a25 0x400f410f8002 0x47601b81e6803f) (w 0xf3a08fc0370f95 0x416c4121806e 0x4ee00082f68247 0x21ca0a2c00109b9)) (q (w 0x417e4147806e 0x56601b84c082a7 0xd8a03cc03700f1 0x7020b2c0370002) (w 0x400641758002 0x5de000837e801b 0xfa20bec0010479 0x4104417f8002))) (q (q (w 0x65e000847e830f 0x127a0cfc03703d1 0xdc14f41a1806e 0x6d600083f28353) (w 0x13920dec00105dd 0x42b641c18002 0x74e0008592839b 0x17ba0edc0010b4d)) (q (w 0x423741dd8002 0x78e000827483c3 0x4520f3c00105d1 0xdc07f41158002) (w 0x1c6000807081ff 0x1742017c001005d 0x405d41e98002 0x7be00083288177)))) (q (q (q (w 0x43209ec0010279 0x413c410d8002 0x76000801c83e7 0xde01b800108b1) (w 0x6720bdc00102f5 0x402e419d8002 0x6000806a80bb 0x552035c23f003d)) (q (w 0x14f4255415582be 0x130c01841f592fa 0x17e449805e83ef 0x213a0fcc52901e5) (w 0x42a103c1750a92 0x4ac042410b8976 0x83e1a8801e8413 0x1cbc14c81f906ed))) (q (q (w 0x856250877883f3 0x1da04bc0970445 0x14b43f681010a3a 0x7f203bc4ff0a0a) (w 0xff2080c1eb03be 0x21ac05241418282 0x8d411983d4814b 0xbea0efc42b0a7e)) (q (w 0x31410341338266 0x2a4053844883fb 0xc0c29e8304843b 0x2c6058821c843f) (w 0x1b142a080a102ed 0x28607985290d96 0xcca10ec31701f9 0xd2408542218296)))))) (q (q (q (q (q (w 0x3ee07d801e844b 0x542117c2050045 0x31420b80dd0292 0x42e1a3810a81bb) (w 0x8ac220850901fd 0x37c02c8533045a 0x43439c40ff81e6 0x1c440bb876882a3)) (q (w 0x8b615080588457 0x6f2119c30d02c9 0x1ddc3b58771052e 0x1e5a0dec7190e7a) (w 0x220434c41a5834a 0x1c6211cc1b5030e 0x7211ec8070a36 0x150c041401d899e))) (q (q (w 0x11c43af40838112 0x9060c1858a847f 0x1c62124c95f0199 0x14340a042418482) (w 0xe0c005825d04d2 0x84c1eb84428283 0xcf40ae84470362 0x122c198897d0282)) (q (w 0xe0c485892b0972 0x4c415280ce8283 0xc1c4be86aa82bb 0xc344be80cc8427) (w 0xa5c0ef424d860e 0xe841d1842684a3 0x3dc20a82b284a7 0x30406a811b000e)))) (q (q (q (w 0x15cc12842578802 0x9042ae817c84a3 0x90638c871501b6 0x33212dc98f003d) (w 0x2f410540bb8176 0x2f61c1834b0f52 0x4ca12ec38307ed 0x4ce350865d0ec6)) (q (w 0x9861d083a31211 0x99602c83870019 0x194a133c3d30019 0x6d2134c09b0236) (w 0x62c10341b5927a 0x4d40c182430182 0x872103c569100a 0x3f210ec5730626))) (q (q (w 0x5dc40383710626 0x7207ec261052e 0x1a5c0a5818f06c2 0x12f43b487510c96) (w 0xd3c3c8426181d6 0x9c64b5851a84d7 0x3840bb821d0275 0x9ce2cf86a8843b)) (q (w 0x107a13ac4930e35 0x15cc0ef41a38346 0x24e400641df81c2 0x79408042798182) (w 0x97449281b08203 0xc5c11641e58706 0x37c28d8248845b 0xc9a124c0f30fda))))) (q (q (q (q (w 0x4fa13dc34508b6 0x73213ec13b007e 0xc340bb4283869a 0xa1e4d0835e850b) (w 0xd241a3822d0041 0x1c5438c838d0796 0x1654388870d0e12 0x1564147402181d6)) (q (w 0x1e720f5c1ed03d6 0x7a0f6c30712fa 0x147c39f404f809e 0xadc0da42898bf6) (w 0x6d60758583087a 0xf63eb803d0bd5 0x7f20f6c1ed0bf1 0x5120fec0eb0b2a))) (q (q (w 0xf2c0f341458796 0x2a605480ac83cf 0x7a056c107003d 0x464028404b8096) (w 0x416082801e80a3 0x7a06dc0db003d 0xfc00f4045808a 0x41e092801e807f)) (q (w 0x2552068c0d1003d 0x200400f41258232 0xa56266801e851b 0x151a14fc797003d) (w 0x46423d42a18232 0x6660cc801e854f 0x7a155c1190805 0x208c00f42ad8f3e)))) (q (q (q (w 0x1a6034801e8563 0x7a159c7bb003d 0x101400f40938126 0x3a608c80e8856b) (w 0x7a0f0c11903c1 0xd4c00f42b9867e 0x45608c81148577 0x3c20b9c173003d)) (q (w 0x46401740f18232 0xb061db801e805f 0x7a0a1c143003d 0x4400f42c585e2) (w 0x57e0af801e8023 0x7a0aac155003d 0x23400f40d981b2 0x6960d2801e811b))) (q (q (w 0x7a01dc03b003d 0x4641c241fb83f6 0x9f613e801e8233 0x7a0d1c1a3003d) (w 0x90400f4207840e 0x7e2b4801e8483 0x16fa13cc1ff04f1 0x101c21282a50082)) (q (w 0x13a163c3cb07fe 0x15cc16380f70396 0x1b4436586d50516 0xb1e1cc81d50d46) (w 0x73c2d180c5009d 0x52c0b8803104c2 0xcb2163c2c70a4a 0x1ddc3b5804f025a)))))))) (q (q (q (q (q (q (q (w 0xb1e0ea82c70db2 0x1b542a0821d0d89 0x75436686d10d96 0x9cc10e86a88597) (w 0x1ac435786b50d72 0x172c10e85c484e7 0x1f41928131074a 0xbec130803f027e)) (q (w 0x63c1f381710002 0xb2c139828b0b22 0x175a10ec2c707ce 0x9ce0c38131007e) (w 0x10a4166c3cd02b1 0xb7c13981d103c6 0x5c400081d30276 0x1c6414b876b07ce))) (q (q (w 0xa2c2b987770e9a 0xb1c10e86bd0db2 0x16f210ec49503aa 0x3140f342c7807e) (w 0x1b4436c86d5009e 0xf9c0ea86310d9a 0x164417041e7843a 0x1e6c167c18f01c2)) (q (w 0x63c02081e085a7 0xb5e02781e703c3 0xb660c3813104bd 0xb86441807f0c41) (w 0x1ddc0f382d985b2 0xf9c16541e785ae 0xc1c28c82948597 0x3840be80cd02ba)))) (q (q (q (w 0x79c165818f021a 0x1d04169415d843a 0x79c165815d0c86 0x16aa0aec07d043a) (w 0x97c0988211059a 0x74c09d857305be 0x75436c83e701c2 0x1ddc3a68719052e)) (q (w 0x5760ae81e70ed6 0xb2a108c30d0951 0x5740f381710002 0x1b640b88000843b) (w 0x79c0ae821d03aa 0x75436d415d892a 0x7540ae84a683cf 0xa560ae81e6843b))) (q (q (w 0xb2e0b580410bb1 0xa540ae804f031e 0x16403f819a859b 0x188c0b881330532) (w 0xb3410e841d0e36 0x188a099c15d052a 0x4cc0b5819b86b6 0x1d3c14a818f02ba)) (q (w 0x4ce0ae877f02ba 0xfc2ec415d892e 0x79c17d813102d7 0x4cc250815d0ef2) (w 0x7541b086da843b 0x4cc10a821d02ba 0x5743bf413382ba 0x57624981338266))))) (q (q (q (q (w 0x8561d2839f0871 0xcb435a864b0441 0x4c4163421d825a 0x13d41754221830e) (w 0x188c03f85fb0102 0x1b6c14cc779052b 0x4cc24d815d03aa 0x160c10a819c8267)) (q (w 0x3fa0aec14b01d6 0x1b6436586c9061a 0x5460a8873c81ff 0xc6c303807f0bc9) (w 0x1b543628177033b 0x2072163c6d90d96 0x7bc3d082730262 0x5c402c807f0402))) (q (q (w 0x4c40c341ef8102 0x20a43a482738b96 0x5c4040813f03de 0x75402782c7006a) (w 0x1b5414286c483df 0xbfa142c6d90d96 0x7be0f782cd892e 0x73c481809b0039)) (q (w 0x3ac2c182150062 0x1964199401d8296 0x160c10a801d031e 0xf9c1d7814b01d6) (w 0xb5e04a81ee85a7 0x4ca0f7c35703dd 0x7be0f782d705a6 0x1af435183610d71)))) (q (q (q (w 0x282169c1d503de 0x1b2c0408217049a 0x3fa16bc1d50daa 0xc34142817704e2) (w 0x1b5436586d90d9a 0x33416b860681ff 0xa2c29f80ff04e3 0x75409983af0db2)) (q (w 0x256c09c40ff85a6 0xd840b885db03aa 0x3aa07fc1ef01fe 0x4e632c875f02c6) (w 0x4cc1d783e701fe 0x45c07fc2d30296 0x7bc1b0853a822f 0x52c09c811701fe))) (q (q (w 0x4cc1d783e705a6 0x66a08bc35701ff 0x13fc0f784950866 0x3fc0d980950516) (w 0x1840bc4095822e 0x3440038009090e 0xe0c43f82b30582 0x5c4099837b00a6)) (q (w 0xd1c1124009812a 0xa9c364822d01be 0x125436a86cd0c62 0x14c066830d0706) (w 0x75409980950012 0x33424a86cb050a 0x25409981d500a6 0x194c31f826680c3)))))) (q (q (q (q (q (w 0x32068c18f03ba 0x1d2431f81e90462 0x63c06681dd01a2 0x12541d7806101a3) (w 0x4cc04a800900a6 0xa743e383d880c3 0x1d7c32c80e10ae6 0x1d3436c8777025a)) (q (w 0x7541d783e700c2 0x125c0998009092a 0x6e29b801a8013 0x1240278581020e) (w 0xe0c43f833d00a6 0x2a4024800e80c3 0x2264030887f094e 0x3440f340498706))) (q (q (w 0xdec0248053075e 0x24099809502e2 0x186004877f03aa 0x49405a816103b1) (w 0x79410583d705a2 0xdec024838304ba 0xe1c2f6404983aa 0x16443a7865d03d2)) (q (w 0x3341d781e701c2 0x254030841d00a6 0x243bf80090266 0x24fc43f80b080c3) (w 0x12410582d1017a 0x14c030800f04ba 0x4cc1bd83830012 0x109a004c09502e2)))) (q (q (q (w 0x124c14c400f825a 0x2424981d50db6 0x10f2004c0090936 0x1504319813b0a3a) (w 0x12607585830d96 0x1dc438980fd0ecd 0x15cc29f87470ede 0x160c4ab406181c2)) (q (w 0x1daa04ac14b01d6 0x9f430940b584c2 0xe3404a834506b2 0x1240b88061016a) (w 0x24292814b009e 0xb1a024c49303aa 0x16c0a340958926 0x240c426809b0192))) (q (q (w 0x52c10a8031039e 0x1c202dc0eb0b06 0x63439e819f0406 0x8d414b805b08da) (w 0x854070853f0042 0x160c21c843d05ba 0x1594497814b01d6 0x5c405a838d01de)) (q (w 0x8408681bc8043 0x26e1b8862c8043 0x24bc01087770e2a 0x1594070853f04fa) (w 0x10e421e82dd01de 0x160c0b880b5071a 0x16a010c14b01d6 0xe3421e80211052))))) (q (q (q (q (w 0x160c0b88061016a 0x254249814b01d6 0x240ea804f0092 0x24ec40340218a4a) (w 0x10f415b80e10a7e 0x52c0758583071a 0x1de43b9876d0e36 0x14940048021009e)) (q (w 0x27a024c0210e9e 0x1c6c39f862302ba 0x84024804f0cba 0x86010874f0a4a) (w 0x18635f8049892e 0x10f42fd818d00b5 0x52c0758583071a 0x1b6c3b9876d0116))) (q (q (w 0x2402481d50042 0x314041402180c2 0x130c0ea86b50d46 0x12601080090062) (w 0x1154257842107dd 0x1b4436a86d30c66 0x8743b7405b82e2 0x16c2c1814b042a)) (q (w 0x3bc2b280210092 0xc426180eb0b2a 0x1dc423381d50012 0x12402d876f06c2) (w 0x165407785650042 0x2401884c301d6 0x744481406183aa 0x2d2041c0c5095e)))) (q (q (q (w 0x16c03080830926 0x130c0b881d50092 0x3ac2ca8031039e 0x8400480ef0aca) (w 0x75402d86a280c3 0x3ac2ca80310986 0x8400480ef0aca 0x1dcc041876c80b7)) (q (w 0x8402d80610092 0x2401884c3039e 0x12602782c68043 0x16e24981d51196) (w 0x5c40ea84570441 0x18624986b900b6 0xebc00e818f05c1 0x16c01080610926))) (q (q (w 0x17ea030c6bf00b7 0x1b6c00e818d086e 0x16c01083af03aa 0x274134401d80c2) (w 0x12cc249845680b7 0x1a8c07084ff0d72 0x740b886bf03aa 0x20e020821680c3)) (q (w 0x22e070853f049a 0x2560ea86cb0db2 0x1b6404a828504e1 0x754070853f0042) (w 0x860ea88cb0926 0x2563b7812d03b5 0xc4261812d0989 0xbec04088c4813f))))))) (q (q (q (q (q (q (w 0x25404f861d0eee 0x124c07084ff02e2 0x2400e81d50042 0xd54262402180c2) (w 0x184010877303aa 0x7400480310986 0xa6c1f58166803b 0xb3a010c2090b56)) (q (w 0x6740b240618796 0x1b3436886cb0db2 0xb3c3b8409583aa 0x2d63aa864f046e) (w 0x173c2e685b500c1 0xfc030c2fb0262 0x67c09882ea817b 0x1c404082030bae))) (q (q (w 0xa5c14983470c42 0x74c39e871904fa 0x2f43af876b0e9a 0x14fc06680bf009e) (w 0x7404a80b501c2 0x266c03040718012 0x5fa030c01d021a 0x188403f825f0262)) (q (w 0x38427f817100c2 0x18600e809500e2 0x1c541a483470135 0x2fc027827d0e72) (w 0x1ddc3a4853f003a 0x482038c06101c2 0x39404ac26d05c6 0x18fc28d85390bda)))) (q (q (q (w 0x1ddc2c68071019a 0x194c3b486d50e92 0x164429f817100c2 0x332030c1d501c2) (w 0x8cc4278307125a 0x1b2c36c80c502ca 0x3ac2ca86cd0da2 0x2d409684b480e3)) (q (w 0x130c00e807106c2 0x75403080090062 0x1ddc0f0800080e3 0x5c403080710daa) (w 0x20410b406183aa 0x75402440718b86 0x16c418d817c8093 0xd403f80810b96))) (q (q (w 0xb640c782fb0262 0xb5c2e140498092 0x12427787ed00c2 0xa1204dc1d50db2) (w 0x26c066830d0106 0x13bc3f686cb0db2 0x2aa041c1d50092 0x30c106823900f2)) (q (w 0x46c1ec84d50aa2 0x1d3434684bb04a2 0x16c09683610ebe 0xc42b984c30106) (w 0x240b8804901c2 0xebc0ea8525003a 0x1312004c07d00c2 0x124c004401d825e))))) (q (q (q (q (w 0x1de414a81e70013 0x4c40cd40098012 0x18624b80088093 0x2203cc2790121) (w 0x1762004c06105fe 0x125400440218042 0x37a041c1e700c3 0x15f40068059012a)) (q (w 0x63c311807f110a 0x19743a7876d0efe 0x184070859102e2 0x1284004849b0106) (w 0x2214132400d8012 0x1dfc0c7862300fe 0xebc20e865d0e9e 0x20c0308009001a))) (q (q (w 0x5ea006c0090942 0xc40e7819100f2 0x32030c0f30a66 0x1a84004c0090936) (w 0x1e60048016801b 0x16fa041c00911ed 0x1b2c43680150072 0x75436a86d10db2)) (q (w 0xbc02a811e8123 0x1b5436880411066 0x130c13f81d50d9a 0x712017c04f0062) (w 0xbc020805592b6 0x13c03c81d50062 0x7740c0811a805f 0x15e0208056812b)))) (q (q (q (w 0x1e401780290495 0xbe026802f0942 0x3c0f1826f0811 0x15bc1c7843908d6) (w 0x21425d81af0aa2 0x3ac2b984c30b06 0x4b40ee80e10062 0x26e096813c801f)) (q (w 0x1a0c0ea800f0d09 0x2ae00486930c52 0x17f4124826d0215 0x2ac08c868f045a) (w 0x75434283e7075e 0x13c00486930c52 0x2434d869f0d22 0xa9411440ab805e))) (q (q (w 0x1ae410986af00b2 0x22c36540b5805e 0x1f2045c02f03aa 0x130c11f805b001e) (w 0xf9c07080310b22 0xbc1d7804f049a 0x1d04321800e817b 0xebc02780bd0e92)) (q (w 0x22c05a83e7005e 0xb2402388368117 0x2344037843f089a 0xe0c08c84a71256) (w 0x7ac1f3804f03aa 0x6bc199406f805e 0x1964075809b0b06 0x22c3af86d90eee)))))) (q (q (q (q (q (w 0xebc02781d5016a 0x2ac017806f07ce 0x1bc00483da80df 0x23041df81828117) (w 0xa9c12c82af0586 0x262055c02f009e 0x24c403a811300ca 0x60c121822701aa)) (q (w 0x12ac172804103ea 0x75410d897d1072 0x196055802f092a 0x13fc284852d0299) (w 0xc5405782a30352 0x17642fd812b0326 0xd1c311808100fe 0x1d8c39f811d057a))) (q (q (w 0xebc027827f0cba 0x334055849507ce 0xd5c017824d00ca 0x12543a7806f0116) (w 0x1bc24a877f00de 0x13c08c814080cb 0x22c032802f092a 0x1040cb406580de)) (q (w 0x236c01880c10986 0xbc1ca831f009e 0x1e4032835700df 0x10428781c48117) (w 0x1bc24a808b0062 0x1be03c8065009e 0x11c080827b0491 0x116a045c02f00de)))) (q (q (q (w 0x20da04cc2d102da 0x12542458099009a 0x27c3a44099808e 0x27e0ea87470d96) (w 0x1b64346809b0eed 0x26405a809f0116 0x1e4032804f03aa 0x754038408b80de)) (q (w 0x1cda038c0f30fda 0x130c02d876f006e 0x8fc03880570062 0x38401885910986) (w 0x19402781d5016a 0xde017824d0116 0x1114040818b07e9 0xa3c0268047106e))) (q (q (w 0x1b6c02c86230522 0x7541268037092a 0x1bc03c802f009e 0x1abc125809e805f) (w 0x26c0d98776806f 0xdc01786d90d1a 0xb34032804f03aa 0xde00488f7005f)) (q (w 0x1ea02bc493005d 0x13e40ca405b83aa 0x71401840658342 0x13c0f3812d00df) (w 0x126c01b805700fa 0xb40fd402f805e 0x16c00481d50d0a 0x7fc2088240805b))))) (q (q (q (q (w 0xc04182807d060e 0xbc0fd80db0306 0x5d40438246806f 0x9c1868711027e) (w 0x33401787190482 0x15e0168079006e 0xfc2eb8159018d 0x5dc0f483090616)) (q (w 0x15cc11e8057052e 0x33401780e10a7e 0xf9c0168079006e 0x1c6025801480af) (w 0x22e01783950572 0xdc045805700f9 0x61a01bc02d00f2 0xc1c0b4818b0092))) (q (q (w 0x68c01681c700b2 0xb603c80370926 0xc1c0ff84110e35 0x36c0c18301060a) (w 0xdc249802f005a 0x124c017896700f2 0x7e40b5402d806e 0x259a024c71b0eda)) (q (w 0x6944474057805e 0xbc02b80590092 0xdc249802d0093 0x156c162402d80f2) (w 0x166017827480af 0x117406d80570269 0x12c200fc02f003e 0x81a016c037005a)))) (q (q (q (w 0x1a4401787450ab6 0xfc13940378012 0x165401b829f0316 0x7c008874d01d6) (w 0x75436580090d22 0x10c401f85ca8023 0xad41358280803f 0x96c06d874f0306)) (q (w 0x1b2c0048691003e 0x3842b9870b03aa 0x4406680eb0b06 0x178c016802f0e92) (w 0x7540504011805a 0x1bc03c402d805e 0xb6008802d025a 0xde01785a90d51))) (q (q (w 0x44202bc02f0c19 0x1ec142408b838a 0xb4066802f03aa 0x154c043813e8133) (w 0x3340178011004e 0x13da013c099005a 0x7740bb85fd061e 0x3340048027052e)) (q (w 0x9e0088099005a 0x1c3404d80f9001d 0xbc35487190c72 0x17f432c81de801f) (w 0x3c050c297025a 0x2640088027075e 0x5dc2528064801f 0x94c0ee829d052e))))))))) (q (q (q (q (q (q (q (w 0x9e09680e10ae6 0x119c27787ed00b2 0xb40668099001e 0x3e008800903aa) (w 0x1f2016c03300a9 0x138c0ee400f801e 0x1d243a788f90c26 0x754008800f0d96)) (q (w 0x10ec02282ba801f 0x4606d808d053e 0xbcc019c04510d1 0x3c03c80970096) (w 0x234025803280cb 0x3c179807900ca 0x19603880788067 0x3c032801100f1))) (q (q (w 0x4424980488023 0x29a019c03300f2 0x126158804b008a 0x75434288f70001) (w 0x242032c02f0012 0xc2038c0e10ae6 0x1c401981d5005a 0xbc01980650556)) (q (w 0x1bc032402d80b6 0xb6019802d025a 0x12a40068493104d 0xbc00486830476) (w 0x84436c400d805a 0xbc0ea86a30a82 0x21c09f837c80cb 0x154c388830d0796)))) (q (q (q (w 0x81404540718e32 0x1c40508297025a 0x334017803300ca 0x16c006c00d005a) (w 0x13bc3f6802680cb 0x164013c00903aa 0x334006846700ca 0x1e3a006c033005a)) (q (w 0x8d42a584c3003a 0x1b6402986d3033a 0xbc0ea86a30d8a 0x8ec2fe869e803b) (w 0x15a016c02f0012 0x1c642fe813f0102 0x3c019801d005e 0x3c00e80a1001a))) (q (q (w 0x7600683af0066 0x181c040895b0631 0x14c36980bf0d92 0x75435186c50a82) (w 0x20c00e4057805e 0x71429584c680cb 0x19405f80530926 0xcc00e8057025a)) (q (w 0x76007800d005e 0x75401785410176 0xcc016805780b6 0xde01b809a805b) (w 0xbc1e881f704ad 0x1c6c01b83830432 0x152a01bc02f001e 0x33435e8539038a))))) (q (q (q (q (w 0xb401b8297025a 0xcc006801d00ae 0x9443dc84c480b7 0x4b40f486590ee2) (w 0x19641284065852e 0xf42038c297019e 0xe0c253821904ae 0x19403cc02f03aa)) (q (w 0x3c02d80710f72 0xdc09680cd075e 0x3400e8057005a 0x9c02c800d8066) (w 0x33402b800d08ce 0x42006c033003a 0x152008c00d0962 0x1a6c0ea86d50bb6))) (q (q (w 0x3400880310012 0x10c44cd85ca801b 0x75436580f5097e 0x1d242f1802f0e16) (w 0x342f14011801a 0x1ba40468048803b 0x3c004800d0d22 0x266c08a40278022)) (q (w 0x2fc029874701f2 0x3404f86ae805b 0x7dc03c4033804e 0x1a443a481d50d96) (w 0x9c01680330012 0x3c00686af0022 0x26166801d005e 0x1d3a006c0630c89)))) (q (q (q (w 0x1254017853f06be 0x384040800900fe 0x128400484950c46 0x126c004400f8012) (w 0x3e0d68009801e 0x22008c20f0011 0x9e07b801d8376 0x22016c14f0011)) (q (w 0x40c004402f82ae 0xde05680088067 0x22024c1b70011 0x56c00440558372) (w 0x16607d800880af 0x2202dc1050011 0x23b40044063912a 0x1c6230800880cb))) (q (q (w 0x2203cc3df0011 0x120c004408390de 0x23606980088117 0x6fa048c4cb0011) (w 0xa84004400f801e 0x2660cc8008812f 0x2204dc1a70011 0x1454004406b80d6)) (q (w 0x29e1568008813f 0x22034c0690011 0x24c004407380e6 0x2ae07180088127) (w 0x22056c1290011 0x21ec00440af82e6 0x2ee0788008816b 0x2205ec1430011)))))) (q (q (q (q (q (w 0x55400440c182be 0x31e1d880088187 0x22064c0d90011 0x134c0da40099326) (w 0xe6406440cf8e8e 0xdc053808b0126 0x33c183805e806f 0xa3401d81490776)) (q (w 0x38429f855b017a 0xee01b80f7092a 0xec16a80050131 0xee00e803700b6) (w 0x126c24a80570721 0xde01b83970076 0x2ba006c00d0a99 0x5c1428013021a))) (q (q (w 0x126424a804f05aa 0x3040088045019a 0xc3403f803c8027 0xfc05786a106de) (w 0x38415b852f0a7e 0x4c027826301d6 0x3040088045019a 0x91407b81528027)) (q (w 0x1d143a380ad003a 0x4e06080110026 0x544115810f0e29 0x5c142830d021a) (w 0x33424c8495037a 0xa2201dc0c10022 0xec350862300fe 0x304075852f019a)))) (q (q (q (w 0xc7415e80b28077 0x1cc43a3870b040a 0x160c01d86910e8a 0x33402780eb0a5e) (w 0x4e06080130022 0x4c01dc04b00d5 0x1b2c2b9801e8027 0x5438580e103aa)) (q (w 0x12c027803700d2 0x12c01440158026 0xed42348122803f 0xe343ef82bd021e) (w 0x1cc43a380f5013e 0x4438f8745040a 0x13c00f874d0e16 0x4e00980c1002a))) (q (q (w 0x11405e806304c5 0x560278011003a 0x7cc0e0822f10c9 0x12c00a401f819a) (w 0xdcc24d813e802b 0x30402a814909a2 0x3cc294803f0026 0x13c00880eb0b06)) (q (w 0xb34025806b002a 0x164061803a8023 0x18c2008c01d0022 0x3a2009c09d04d2) (w 0x5640b896f01da 0x20c06a8033000d 0x1e0c281890092 0x26a01bc0650011))))) (q (q (q (q (w 0x3dc04a403b808e 0x2600480110092 0x256c01ec0270279 0xfc24989a0807f) (w 0x31c36a40458022 0xfe020803e8093 0x1740ee80a11051 0x1e82025c001075e)) (q (w 0x61c4ad80a3010e 0x1d242c6877706e2 0x402e83af0096 0x164407987ed058e) (w 0xc4261801301c2 0x142009c011008a 0x42005c00b010e 0xa12009c013007e))) (q (q (w 0x11405586c70076 0x2d4004403b8026 0x4c01d80310986 0x9c042400980fa) (w 0x256c03740278986 0x2400280490072 0x126c004c0130022 0xee2e4801c8027)) (q (w 0x125407987ed050d 0x2c01fc4950e9e 0x11624a80088017 0xec009800b0011) (w 0x3742f0400b8022 0x7042798023061e 0xc40e780cd003e 0x73200fc0eb0b2a)))) (q (q (q (w 0x1b42011c947060e 0x16ec09586850396 0x4f426180890046 0x4401c84950062) (w 0x2e2011c01d01ee 0xe405b871b1126 0x114002816f048a 0x2400580230063)) (q (w 0x17e406540238026 0x21c00c403b819a 0xb6c24a80cd0076 0x4c01180f30fda) (w 0x2e00580090022 0x2c009c0450e9d 0x10c05a88368017 0x25c046800c8047))) (q (q (w 0xa0a006c0110046 0x126c24a800d0072 0x26a006c00b0012 0x126c006824f0062) (w 0x1a006c00b0012 0x1e24d8029006e 0x2200cc01906bd 0x1cba003c00b000e)) (q (w 0x3cc3f684950032 0x1401c8025043e 0x2424d800d000e 0x2d40e140058026) (w 0x1cc0eb807302e2 0x26640738136800f 0x1eac19781ab11c2 0x1fbc03a849b0a02))))))) (q (q (q (q (q (w 0x15405d82bf005a 0xc01c826305aa 0x440398045000e 0xe002800b0012) (w 0x2684079852906cd 0x240028003092a 0x1b6c287803c8007 0xc02280110082)) (q (w 0x12844ad400383aa 0xc0478011007a 0x1604f800383aa 0x14a003c36b0bf5) (w 0x5dc03e40098006 0x1b2c36c831b0d8a 0x232c03d88a30bca 0x17ec3d686a08017))) (q (q (w 0xe4216400d8702 0xbc44c80670392 0x4243ec80550736 0x88c05f802b0926) (w 0xaa2004c0030012 0xcc05281b101ae 0x1c404883f704aa 0xe0c032896d003a)) (q (w 0x7c00840138006 0x6417a82348033 0x152c29580cd052e 0x66008812d004e) (w 0x642f8840f0d21 0x33400880550292 0x148a00cc00b0ef2 0x13cc38a806d00ee)))) (q (q (q (w 0x6438585eb0d16 0x33400580110026 0x11d2009c0090926 0x15d415481f107ba) (w 0x6c1c180710066 0x3200cc38300ca 0x360058011025a 0xa5c350835d0991)) (q (w 0x44096800d024e 0x6438d87790016 0x2406684930026 0x21fc05440098006) (w 0xc1c1806500f2 0x340008010801b 0x82000c0090016 0x1ee442184bf0102))) (q (q (w 0x13fc28187730c46 0x1f400880070966 0x1c6c00580010926 0x77400840018926) (w 0x1f400082010016 0x401f849b0003 0x1f2003c49d0003 0x2c004c01103ba)) (q (w 0x425080070402 0x3140a24001800a 0x1a1436a86d10db2 0x7743bc40058bca) (w 0x1b6c2fd8011031a 0x27c00b849b0926 0x9dc00a40078006 0x4001809f0022))))) (q (q (q (w 0x2c03080cc8017 0x5c1d7849703da 0x17940018001013e 0x2e36d80070db2) (w 0x2c004c4950011 0xc04f80070402 0x341658010801b 0xc04f82010016)) (q (w 0x332005c001000e 0x80400286d503fa 0x1b64001809f0d0a 0x4400586d1000e) (w 0x22002c6db092a 0xc04f80070402 0x11c0584005800a 0x1c026800300f2))) (q (w 0x60ea8001000a 0x6000807f0069 0x1bb400040038c6a 0x4001800e8003) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h75 h79 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u80 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u95 95) u111 111)
  have u71 := (R (R (R u79 (R (R Z776 u75 75) u77 77) 79) u95 95) u111 111)
  have u16 := (R u80 Z777 80)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1751,(R Z2749 u119 119),(R Z3943 u14 14)⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1979 u55 55),(R u128 Z3116 128),(R Z4033 u62 62)⟩,⟨Z1057,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3616,Z4100⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z2459 u16 16) u64 64),Z3835,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R u1 Z104 1),Z1792,Z2872,(R Z3959 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,(R u128 (R u127 Z3298 127) 128),(R Z4049 u62 62)⟩,⟨(R (R Z1155 u7 7) u55 55),Z2252,Z3670,Z4116⟩,⟨Z1428,(R u34 (R u18 Z2557 18) 34),Z3875,Z1428⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u98 Z1839 98),Z2947,Z3998⟩,⟨Z917,Z2093,Z3337,Z4065⟩,⟨Z1217,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3759,Z4133⟩,⟨(R u63 Z1557 63),(R (R Z2641 u119 119) u123 123),Z3904,(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z452 65),Z1900,Z3015,Z4017⟩,⟨Z964,(R u34 Z2131 34),Z3538,Z4081⟩,⟨Z1282,Z2374,Z3800,Z4150⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2696,Z3923,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1765,Z2756,(R Z3947 u14 14)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u71 Z1988 71),(R u128 Z3215 128),Z4037⟩,⟨Z1069,Z2224,Z3620,Z4104⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u128 (R u80 Z2480 80) 128),Z3842,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z141,Z1799,(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z3317,Z4053⟩,⟨Z1182,Z2257,Z3686,Z4120⟩,⟨Z1445,(R u98 (R u82 Z2583 82) 98),Z3883,Z1445⟩⟩,⟨⟨(R u71 Z342 71),Z1866,(R (R Z2960 u123 123) u125 125),Z4004⟩,⟨Z937,Z2100,Z3399,Z4069⟩,⟨Z1235,Z2331,Z3763,Z4137⟩,⟨(R u63 Z1568 63),Z2647,Z3908,(R u63 Z1568 63)⟩⟩,⟨⟨(R Z510 u66 66),(R u34 Z1910 34),Z3085,Z4021⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3546,Z4086⟩,⟨(R u82 Z1323 82),Z2378,Z3808,Z4154⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2706,Z3927,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1777,Z2783,(R Z3951 u14 14)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2011,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4041⟩,⟨(R u82 Z1103 82),Z2233,Z3639,Z4108⟩,⟨Z1404,Z2512,Z3858,Z1404⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1811 34),Z2912,Z3987⟩,⟨(R u82 Z903 82),Z2044,Z3323,Z4057⟩,⟨Z1202,Z2276,Z3721,Z4124⟩,⟨(R u30 (R u13 Z1453 13) 30),Z2604,Z3895,(R u30 (R u13 Z1453 13) 30)⟩⟩,⟨⟨(R u71 Z349 71),Z1881,Z2968,Z4008⟩,⟨Z950,Z2109,Z3489,Z4073⟩,⟨Z1264,Z2361,Z3774,Z4141⟩,⟨(R u30 Z1617 30),Z2664,Z3913,(R u30 Z1617 30)⟩⟩,⟨⟨Z565,(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4025⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3575,Z4092⟩,⟨Z1341,(R u63 Z2390 63),Z3823,Z4160⟩,⟨(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3931,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1782,Z2804,(R Z3955 u14 14)⟩,⟨(R u80 Z829 80),Z2020,(R u128 (R u127 Z3294 127) 128),Z4045⟩,⟨Z1129,Z2241,Z3647,Z4112⟩,⟨Z1423,Z2538,Z3863,Z1423⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨(R u82 Z910 82),Z2065,Z3327,Z4061⟩,⟨Z1212,Z2307,Z3735,Z4129⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3900,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z420 1),Z1892,Z2995,Z4013⟩,⟨Z960,Z2117,Z3498,Z4077⟩,⟨Z1273,Z2365,Z3789,Z4145⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2680,(R Z3917 u62 62),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u13 Z637 13),(R u98 Z1943 98),(R Z3097 u64 64),Z4029⟩,⟨Z1038,(R Z2193 u59 59),Z3587,Z4096⟩,⟨(R Z1364 u59 59),Z2435,Z3830,(R Z4164 u62 62)⟩,⟨(R u98 Z1740 98),Z2736,Z3938,(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1752,(R (R Z2750 u119 119) u125 125),(R Z3944 u14 14)⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R Z1982 u7 7) u55 55),Z3117,Z4034⟩,⟨Z1058,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3617,(R Z4101 u62 62)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2460 u16 16) u64 64),Z3837,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1794,Z2878,(R (R Z3960 u14 14) u62 62)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2029,(R u128 (R u127 Z3299 127) 128),Z4050⟩,⟨(R u71 Z1161 71),Z2253,Z3680,Z4117⟩,⟨Z1429,(R u34 (R u18 Z2560 18) 34),Z3880,Z1429⟩⟩,⟨⟨(R u71 Z336 71),Z1850,Z2948,Z3999⟩,⟨Z934,Z2094,Z3339,Z4066⟩,⟨Z1232,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3760,Z4134⟩,⟨(R u63 Z1560 63),(R (R Z2642 u119 119) u123 123),Z3905,(R u63 Z1560 63)⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1901,Z3016,Z4018⟩,⟨Z966,(R u34 Z2134 34),Z3540,Z4082⟩,⟨Z1286,Z2375,Z3801,(R Z4151 u62 62)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2697,Z3924,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1768,(R (R Z2778 u22 22) u62 62),(R Z3948 u14 14)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u71 Z1991 71),(R u128 Z3217 128),Z4038⟩,⟨Z1070,Z2228,Z3632,Z4105⟩,⟨Z1394,Z2488,Z3848,Z1394⟩⟩,⟨⟨(R Z189 u66 66),(R u34 Z1800 34),(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2041,Z3318,Z4054⟩,⟨Z1190,Z2258,Z3688,Z4121⟩,⟨Z1446,(R u98 (R u82 Z2586 82) 98),Z3884,Z1446⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R Z1874 u5 5),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R Z938 u20 20),Z2102,Z3427,Z4070⟩,⟨Z1248,Z2356,Z3764,Z4138⟩,⟨(R u63 Z1571 63),Z2652,Z3909,(R u63 Z1571 63)⟩⟩,⟨⟨(R Z511 u66 66),(R u34 Z1911 34),Z3086,Z4022⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3560,Z4088⟩,⟨(R u82 Z1328 82),Z2379,Z3810,Z4156⟩,⟨(R u98 Z1730 98),Z2710,Z3928,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1778,Z2787,(R Z3952 u14 14)⟩,⟨(R u80 Z814 80),Z2013,(R u128 (R u127 Z3291 127) 128),Z4042⟩,⟨(R u82 Z1109 82),Z2235,Z3641,Z4109⟩,⟨Z1413,Z2513,Z3860,Z1413⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u34 Z1813 34),Z2921,Z3988⟩,⟨(R u82 Z906 82),Z2045,Z3324,Z4058⟩,⟨(R (R Z1205 u20 20) u22 22),Z2281,Z3722,Z4126⟩,⟨(R u13 Z1464 13),Z2610,(R Z3896 u14 14),(R u13 Z1464 13)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1882,(R (R Z2990 u26 26) u62 62),Z4009⟩,⟨Z951,Z2112,Z3491,Z4074⟩,⟨Z1265,Z2362,Z3784,Z4142⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z2670 u20 20),Z3914,(R (R Z1631 u16 16) u64 64)⟩⟩,⟨⟨Z607,(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4026⟩,⟨(R u82 Z1011 82),Z2170,Z3577,Z4093⟩,⟨Z1344,(R u63 Z2394 63),Z3826,(R Z4161 u62 62)⟩,⟨(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3934,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1789,Z2805,(R Z3956 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R u128 (R u127 Z3295 127) 128),Z4046⟩,⟨(R Z1151 u55 55),Z2242,Z3649,(R Z4113 u62 62)⟩,⟨Z1424,Z2539,Z3864,Z1424⟩⟩,⟨⟨(R u71 Z332 71),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z3994⟩,⟨(R u82 Z912 82),Z2070,Z3328,Z4062⟩,⟨Z1213,(R (R Z2323 u111 111) u125 125),Z3739,Z4130⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3901,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),Z1893,Z2997,Z4014⟩,⟨Z961,(R u34 Z2122 34),Z3500,(R Z4078 u62 62)⟩,⟨Z1274,Z2368,Z3791,Z4146⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2681,(R Z3918 u14 14),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),(R u98 Z1948 98),(R u128 Z3109 128),Z4030⟩,⟨Z1051,(R Z2195 u59 59),Z3601,Z4097⟩,⟨(R Z1366 u59 59),Z2446,Z3831,Z4165⟩,⟨(R u98 Z1742 98),Z2745,(R Z3939 u62 62),(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1763,(R (R Z2752 u119 119) u125 125),(R Z3945 u14 14)⟩,⟨(R u80 (R u79 Z807 79) 80),(R (R Z1983 u7 7) u55 55),(R Z3121 u123 123),Z4035⟩,⟨Z1063,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3618,(R Z4102 u62 62)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2461 u16 16) u64 64),Z3839,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1795,(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R u128 (R u127 Z3300 127) 128),Z4051⟩,⟨(R u71 Z1167 71),Z2254,Z3683,Z4118⟩,⟨Z1430,(R u34 (R u18 Z2561 18) 34),Z3881,Z1430⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1852,Z2958,Z4000⟩,⟨Z935,Z2096,Z3341,Z4067⟩,⟨Z1233,Z2329,Z3761,Z4135⟩,⟨(R u63 Z1562 63),(R (R Z2645 u119 119) u123 123),Z3906,(R u63 Z1562 63)⟩⟩,⟨⟨Z491,Z1903,Z3017,Z4019⟩,⟨Z969,(R u98 Z2145 98),Z3542,Z4084⟩,⟨(R u82 Z1316 82),Z2376,Z3803,(R Z4152 u62 62)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2699,Z3925,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1769,Z2781,(R Z3949 u14 14)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u71 Z1997 71),(R (R Z3228 u94 94) u125 125),Z4039⟩,⟨Z1072,Z2229,Z3633,Z4106⟩,⟨Z1400,Z2499,Z3849,Z1400⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u34 Z1801 34),(R u128 Z2899 128),Z3985⟩,⟨(R u82 Z901 82),Z2042,Z3320,Z4055⟩,⟨Z1191,Z2259,Z3716,Z4122⟩,⟨Z1447,(R u98 (R u82 Z2587 82) 98),Z3885,Z1447⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R Z1875 u5 5),(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨(R Z940 u20 20),Z2103,Z3446,Z4071⟩,⟨(R Z1256 u26 26),Z2357,Z3765,Z4139⟩,⟨Z1606,Z2653,Z3910,Z1606⟩⟩,⟨⟨Z522,(R u34 Z1916 34),Z3087,Z4023⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3561,Z4089⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3813,(R Z4157 u62 62)⟩,⟨(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3929,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1780,Z2788,(R Z3953 u14 14)⟩,⟨(R u80 Z815 80),Z2016,(R u128 (R u127 Z3292 127) 128),Z4043⟩,⟨(R u82 Z1115 82),Z2236,Z3642,Z4110⟩,⟨(R (R Z1418 u20 20) u26 26),Z2525,Z3861,(R (R Z1418 u20 20) u26 26)⟩⟩,⟨⟨(R u71 Z329 71),(R u34 Z1815 34),Z2932,Z3990⟩,⟨(R u82 Z907 82),Z2063,Z3325,Z4059⟩,⟨Z1210,(R u13 Z2294 13),Z3726,Z4127⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3898,(R (R (R Z1494 u77 77) u94 94) u95 95)⟩⟩,⟨⟨Z406,Z1886,(R (R Z2991 u26 26) u62 62),Z4010⟩,⟨Z952,Z2114,Z3495,Z4075⟩,⟨Z1267,Z2363,Z3786,Z4143⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z2671 u20 20),Z3915,(R u128 (R u80 Z1651 80) 128)⟩⟩,⟨⟨(R u80 Z610 80),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4027⟩,⟨Z1021,Z2179,Z3579,Z4094⟩,⟨Z1355,(R u63 Z2396 63),Z3828,Z4162⟩,⟨(R u98 Z1737 98),Z2732,Z3935,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1790,Z2859,(R Z3957 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,(R u128 (R u127 Z3296 127) 128),Z4047⟩,⟨(R (R Z1153 u7 7) u55 55),Z2247,Z3651,Z4114⟩,⟨Z1425,Z2541,Z3866,Z1425⟩⟩,⟨⟨(R u71 Z333 71),(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R u82 Z914 82),Z2076,Z3333,Z4063⟩,⟨Z1215,(R (R Z2324 u77 77) u111 111),Z3756,Z4131⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z2630,Z3902,(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z1894,Z2998,(R Z4015 u62 62)⟩,⟨Z962,(R u34 Z2125 34),Z3505,Z4079⟩,⟨Z1277,Z2370,Z3792,Z4148⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2682,Z3921,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z1955 u70 70),(R u128 Z3114 128),Z4031⟩,⟨Z1052,(R Z2196 u59 59),Z3613,Z4098⟩,⟨(R Z1367 u59 59),(R Z2456 u64 64),Z3832,(R Z4166 u62 62)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125),(R Z3941 u14 14),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1764,Z2753,(R Z3946 u14 14)⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z1984 u7 7) u55 55),(R u128 Z3214 128),Z4036⟩,⟨Z1064,Z2223,Z3619,Z4103⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u128 (R u80 Z2477 80) 128),Z3841,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),Z1796,(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,(R u128 Z3316 128),Z4052⟩,⟨(R (R Z1177 u95 95) u119 119),Z2255,Z3684,Z4119⟩,⟨Z1443,(R u98 (R u82 Z2577 82) 98),Z3882,Z1443⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1854,(R (R Z2959 u123 123) u125 125),Z4002⟩,⟨Z936,Z2097,Z3397,Z4068⟩,⟨Z1234,Z2330,Z3762,Z4136⟩,⟨(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z3907,(R u63 Z1566 63)⟩⟩,⟨⟨(R Z509 u66 66),Z1905,Z3071,Z4020⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3543,Z4085⟩,⟨(R u82 Z1322 82),Z2377,Z3806,Z4153⟩,⟨(R u34 Z1719 34),Z2700,Z3926,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1770,Z2782,(R Z3950 u14 14)⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63),Z4040⟩,⟨Z1074,Z2230,Z3635,Z4107⟩,⟨Z1401,Z2511,Z3854,Z1401⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u34 Z1803 34),(R Z2908 u119 119),Z3986⟩,⟨(R u82 Z902 82),Z2043,Z3322,Z4056⟩,⟨Z1192,Z2275,Z3719,(R Z4123 u62 62)⟩,⟨(R u30 Z1452 30),Z2594,Z3886,(R u30 Z1452 30)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1880,Z2965,Z4007⟩,⟨Z948,Z2106,Z3488,Z4072⟩,⟨Z1262,Z2358,Z3767,(R Z4140 u62 62)⟩,⟨Z1611,Z2655,Z3912,Z1611⟩⟩,⟨⟨(R Z533 u15 15),(R u34 Z1917 34),Z3091,Z4024⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3572,Z4090⟩,⟨(R u82 Z1334 82),(R u63 Z2388 63),Z3817,Z4158⟩,⟨(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3930,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨Z88,Z1781,Z2789,(R Z3954 u14 14)⟩,⟨(R u80 Z821 80),Z2019,(R u128 (R u127 Z3293 127) 128),Z4044⟩,⟨(R (R Z1126 u70 70) u94 94),Z2240,Z3644,Z4111⟩,⟨Z1421,Z2537,Z3862,Z1421⟩⟩,⟨⟨(R u71 Z330 71),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),Z3992⟩,⟨(R u82 Z909 82),Z2064,Z3326,Z4060⟩,⟨Z1211,(R Z2297 u61 61),Z3733,Z4128⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3899,(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z1888,Z2992,Z4012⟩,⟨Z953,Z2115,Z3496,Z4076⟩,⟨Z1268,Z2364,Z3787,Z4144⟩,⟨(R u128 (R u80 Z1652 80) 128),Z2679,Z3916,(R u128 (R u80 Z1652 80) 128)⟩⟩,⟨⟨(R Z615 u75 75),(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4028⟩,⟨Z1023,(R Z2191 u59 59),Z3582,Z4095⟩,⟨(R Z1363 u59 59),(R u63 Z2399 63),Z3829,Z4163⟩,⟨(R u98 Z1739 98),Z2733,Z3936,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1791,Z2871,(R Z3958 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,(R u128 (R u127 Z3297 127) 128),Z4048⟩,⟨(R (R Z1154 u7 7) u55 55),Z2250,Z3665,Z4115⟩,⟨Z1427,(R u34 (R u18 Z2551 18) 34),Z3868,Z1427⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u98 Z1837 98),Z2946,Z3996⟩,⟨(R u82 (R Z916 u66 66) 82),Z2091,Z3335,(R Z4064 u62 62)⟩,⟨Z1216,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3758,(R Z4132 u62 62)⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2636,Z3903,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z1898,Z3001,(R Z4016 u62 62)⟩,⟨Z963,(R u34 Z2128 34),Z3536,Z4080⟩,⟨Z1280,Z2371,Z3794,Z4149⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2683,Z3922,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z1958,(R u128 Z3115 128),Z4032⟩,⟨Z1053,(R (R Z2217 u111 111) u123 123),Z3614,Z4099⟩,⟨Z1369,(R (R Z2458 u16 16) u64 64),Z3833,(R Z4167 u62 62)⟩,⟨Z1746,(R (R Z2748 u119 119) u125 125),(R Z3942 u14 14),Z1746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
