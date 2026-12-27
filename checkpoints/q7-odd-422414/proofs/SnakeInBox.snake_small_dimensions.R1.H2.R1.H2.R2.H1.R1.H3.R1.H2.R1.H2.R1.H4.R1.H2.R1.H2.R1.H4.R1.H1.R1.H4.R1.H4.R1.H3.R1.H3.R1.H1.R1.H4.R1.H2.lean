import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4094009387) (lf 1744981) (lf 3318163)) (node (lf 114910844559497) (lf 12685090997) (lf 68725987057749) (lf 119857371365406)) (node (lf 10671595675) (lf 4228243487) (lf 4501501009324950503466) (lf 15704342595)) (node (lf 10805780625) (lf 15772278987) (lf 545000433883349080) (lf 1015920))) (node (node (lf 1400973) (lf 4058562945784431853606) (lf 48934106587207) (lf 113259361976336)) (node (lf 116560313417877) (lf 101167352135846) (lf 6376087583) (lf 15704342563)) (node (lf 103914386186389) (lf 1679561) (lf 130307833233580) (lf 119861129461846)) (node (lf 1368103) (lf 14832738445) (lf 563017031415988284) (lf 1368103))) (node (node (lf 112710479126669) (lf 62125695688745) (lf 53332287348821) (lf 113259898847256)) (node (lf 118209782210711) (lf 833265998702641304) (lf 133056343867619) (lf 11677925422)) (node (lf 17044242358287) (lf 117661570236615) (lf 4501537042520553046098) (lf 133055537627226)) (node (lf 2751782921) (lf 936862535504150670) (lf 3293443) (lf 2751782921))) (node (node (lf 113810124972175) (lf 133603213615283) (lf 4501428942933745877018) (lf 117658213859356)) (node (lf 119307280490633) (lf 102816283967642) (lf 127558852821158) (lf 113262180548666)) (node (lf 18144022437905) (lf 14564270217) (lf 112434528969722038816768052) (lf 16241279077)) (node (lf 58827831877675) (lf 114912791199888) (lf 3326259) (lf 58827831877675)))) (node (node (node (lf 4764852231) (lf 15906218155) (lf 7852466261) (lf 3285391)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 121510733389981) (lf 126454441230366)) (node (lf 14698127515) (lf 1548449) (lf 129207851638955) (lf 1015875)) (node (lf 417827) (lf 5436448843) (lf 8389615731) (lf 417827))) (node (node (lf 1663119) (lf 97318524510375) (lf 4353854988144777773126) (lf 15369109520)) (node (lf 30238650343447) (lf 1515577) (lf 436900847076180048) (lf 100067235512366)) (node (lf 103914386137229) (lf 1876173) (lf 7584211023) (lf 126458199326806)) (node (lf 88859811084653856798556166) (lf 61028331806795) (lf 1007711) (lf 88859811084653856798556166))) (node (node (lf 43431850270727) (lf 11879702697) (lf 66526426882073) (lf 15369175064)) (node (lf 117659959279767) (lf 67623924949019) (lf 958565) (lf 113261912113206)) (node (lf 3468267126078467915790) (lf 5436416071) (lf 134706483716275) (lf 1876064)) (node (lf 11342766217) (lf 1712209) (lf 3227913) (lf 11342766217))) (node (node (lf 13892968591) (lf 133053390684339) (lf 121510733439131) (lf 126454307012636)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 66528037642343) (lf 15369453626)) (node (lf 53328528777241) (lf 58829979639883) (lf 134705476960436) (lf 1876092)) (node (lf 102816082665643) (lf 63227757764691) (lf 3350935) (lf 102816082665643)))) (node (node (node (lf 110511187435657) (lf 15906349229) (lf 14295916693) (lf 3219847)) (node (lf 1812127763) (lf 4353710855362368127014) (lf 121510666272924) (lf 10604183582)) (node (lf 120409073901723) (lf 1450145) (lf 129758144315562) (lf 13825253454)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 8255332459) (lf 10773348927599370633250))) (node (node (lf 909820593553129612) (lf 96768768688294) (lf 119311441748119) (lf 133050571571216)) (node (lf 47830836371475) (lf 11511308765289616048152) (lf 436899747296051232) (lf 117659421818926)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 7449960495) (lf 14362280022)) (node (lf 127005875314855) (lf 61028331806735) (lf 974911) (lf 127005875314855))) (node (node (lf 25840603750407) (lf 797232803100295312) (lf 119311441764505) (lf 133051108442136)) (node (lf 84122774184073) (lf 4501284810151336165402) (lf 2007269) (lf 15369420854)) (node (lf 87971601793174) (lf 14027399367) (lf 134156727763122) (lf 16241279072)) (node (lf 15637815465) (lf 53331750412305) (lf 3326245) (lf 15637815465))) (node (node (lf 2951695242168969052172) (lf 4094107701) (lf 120960977551514) (lf 10469965852)) (node (lf 7969822190145161560200) (lf 12685058205) (lf 66528037642313) (lf 133053390143546)) (node (lf 88521357631633) (lf 120410416455883) (lf 8121147447) (lf 15436021862)) (node (lf 129205167038635) (lf 120410953392339) (lf 3293509) (lf 129205167038635)))) (node (node (node (lf 109962438246537) (lf 26941189349415) (lf 16443482325) (lf 95667175669776)) (node (lf 1220629) (lf 101717107957927) (lf 6510338127) (lf 13825064995)) (node (lf 51129237069837) (lf 680003) (lf 68727060930667) (lf 13825343566)) (node (lf 1482925) (lf 14832771277) (lf 8255266875) (lf 1482925))) (node (node (lf 13758505101) (lf 96218677297294) (lf 118761685926038) (lf 86871619387416)) (node (lf 47832447049751) (lf 12416639129) (lf 106994141352965631956762658) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 62129856946257) (lf 15369715802)) (node (lf 126456052383911) (lf 4058707078016750108686) (lf 549504033107984446) (lf 126456052383911))) (node (node (lf 10671497359) (lf 63225878470707) (lf 1794139) (lf 95667980976156)) (node (lf 119307280507017) (lf 103366643826858) (lf 4353927054535982366758) (lf 133053121708086)) (node (lf 1318945) (lf 14564335817) (lf 68727597867123) (lf 15704342629)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 97316511015049) (lf 12416622771) (lf 53332555817037) (lf 102265185058846)) (node (lf 50031738724379) (lf 4228341807) (lf 1925227) (lf 14362001475)) (node (lf 10805829777) (lf 14698520779) (lf 7986798679) (lf 15704457322)) (node (lf 15772016811) (lf 119861130461395) (lf 3162443) (lf 15772016811))))) (node (node (node (node (lf 2617319431) (lf 11879686315) (lf 5973385299) (lf 3162467)) (node (lf 114910844690577) (lf 12416622741) (lf 68725987057741) (lf 10603986974)) (node (lf 102815008792731) (lf 1548473) (lf 4501501008774590709802) (lf 917571)) (node (lf 725166411895472272) (lf 15772377291) (lf 545000433883349048) (lf 16241328242))) (node (node (lf 1663117) (lf 4058562945784431853582) (lf 48934106587159) (lf 117657408552976)) (node (lf 1237015) (lf 101167352135830) (lf 6376054863) (lf 917539)) (node (lf 121506572230805) (lf 1745097) (lf 130307430383788) (lf 14362083414)) (node (lf 30239724216359) (lf 15906480269) (lf 563017030879117372) (lf 30239724216359))) (node (node (lf 112711552966797) (lf 62125695688721) (lf 53332287348809) (lf 117657945423896)) (node (lf 100066162573463) (lf 1531963) (lf 133056612303075) (lf 11677958190)) (node (lf 3468267126628559306774) (lf 126457663258823) (lf 4501537042520553046066) (lf 14630715482)) (node (lf 7046897705) (lf 114363102478478) (lf 3326211) (lf 7046897705))) (node (node (lf 113811198713999) (lf 133603213631667) (lf 4501428942933745811482) (lf 119857237147676)) (node (lf 119309428007061) (lf 1548349) (lf 127558852591782) (lf 117660227125306)) (node (lf 53328528793625) (lf 15638012041) (lf 134706483601589) (lf 16242221170)) (node (lf 58827831894059) (lf 114912791167120) (lf 3211577) (lf 58827831894059)))) (node (node (node (lf 2617434119) (lf 12685025453) (lf 14564368595) (lf 3309941)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 121510666338508) (lf 128653464518686)) (node (lf 120409073885339) (lf 12416589985) (lf 129758144512202) (lf 117661569302606)) (node (lf 811043) (lf 6241755211) (lf 8389615723) (lf 811043))) (node (node (lf 1400987) (lf 97318524510351) (lf 4353854988144777773078) (lf 126453501706256)) (node (lf 47830836387863) (lf 66524279136309) (lf 436900847076180000) (lf 102266258800686)) (node (lf 121506572181645) (lf 1876181) (lf 7584210991) (lf 128657222615126)) (node (lf 88859811120682653817520134) (lf 44535523139599) (lf 1007679) (lf 88859811120682653817520134))) (node (node (lf 25840603766799) (lf 11879702673) (lf 66526963769429) (lf 126454038577176)) (node (lf 1253401) (lf 67623924883483) (lf 1876195) (lf 117659958689846)) (node (lf 88521357615255) (lf 5973286983) (lf 133605898215603) (lf 15435874400)) (node (lf 15637749927) (lf 53331750412365) (lf 3244301) (lf 15637749927))) (node (node (lf 113811198828687) (lf 133053390700723) (lf 120960977617098) (lf 128653330300956)) (node (lf 7969822190145161576596) (lf 12685107381) (lf 62129454243913) (lf 126456320278586)) (node (lf 53328528777233) (lf 12175256455500821782594) (lf 8121147507) (lf 128658296356966)) (node (lf 11745468587) (lf 63228026216531) (lf 3178821) (lf 11745468587)))) (node (node (node (lf 110512261177481) (lf 15906218125) (lf 14832836821) (lf 83572547584016)) (node (lf 3422740499) (lf 4353710855362368126998) (lf 121510263619740) (lf 10604216350)) (node (lf 14698373275) (lf 103366442483872) (lf 1062978719843958954) (lf 15369617486)) (node (lf 1417385) (lf 14832738507) (lf 8255332443) (lf 1417385))) (node (node (lf 1207006484530167821) (lf 792729753094504590) (lf 119311441649815) (lf 9664659472)) (node (lf 47832446984211) (lf 12416639157) (lf 1859683) (lf 119858445107246)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 7449927759) (lf 14362312790)) (node (lf 127005875364007) (lf 4058707078566841499718) (lf 909407) (lf 127005875364007))) (node (node (lf 43432789794823) (lf 1466419) (lf 119311441666201) (lf 10201530392)) (node (lf 101715094462613) (lf 4501284809600976371738) (lf 1892455) (lf 126456051843126)) (node (lf 87971601793166) (lf 14564270279) (lf 1099011914909499570) (lf 983136)) (node (lf 12416524425) (lf 62127843434513) (lf 3309863) (lf 12416524425))) (node (node (lf 2951695242168969052168) (lf 7852204085) (lf 120410617757850) (lf 10469998620)) (node (lf 1269787) (lf 12684992669) (lf 128108608430249) (lf 12483231802)) (node (lf 10805829789) (lf 129206509478091) (lf 7986896999) (lf 15436054630)) (node (lf 15772000427) (lf 133605092925651) (lf 3342661) (lf 15772000427)))) (node (node (node (lf 109962438312073) (lf 26941189349391) (lf 14832803989) (lf 100065222246416)) (node (lf 99516339658901) (lf 101717107957911) (lf 6510338079) (lf 14362001443)) (node (lf 51131384569869) (lf 811075) (lf 68726792233005) (lf 133054732320846)) (node (lf 1876141) (lf 15906513101) (lf 8255135803) (lf 1876141))) (node (node (lf 11611119757) (lf 1450033) (lf 118761685827734) (lf 95667712540696)) (node (lf 100615985504407) (lf 101717107875993) (lf 106994141370980030466244642) (lf 128654538260526)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 62129722695761) (lf 126458467762266)) (node (lf 126456052433063) (lf 114912858300615) (lf 3162371) (lf 126456052433063))) (node (node (lf 11745239183) (lf 92487031319405306755432466) (lf 51133398278219) (lf 100066027552796)) (node (lf 119309428007063) (lf 103366643826842) (lf 4353927053985891008550) (lf 12214796342)) (node (lf 18144022470681) (lf 15638077641) (lf 68727329415253) (lf 15705350250)) (node (lf 1400875) (lf 114912858316945) (lf 3326251) (lf 1400875))) (node (node (lf 114910844559503) (lf 12685058227) (lf 68725987057755) (lf 10603749406)) (node (lf 32437673615379) (lf 4228341791) (lf 58830516477995) (lf 14630469699)) (node (lf 88521223381137) (lf 15772262603) (lf 7986798647) (lf 15704490090)) (node (lf 15772115115) (lf 133055269994707) (lf 3244363) (lf 15772115115))))) (node (node (node (node (lf 1543626759) (lf 12684992683) (lf 6241820755) (lf 3309923)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 68725987057693) (lf 10604027934)) (node (lf 120407194837147) (lf 12685025441) (lf 130307900334283) (lf 16241279043)) (node (lf 319523) (lf 1053962173398221003) (lf 545000433883217976) (lf 16241361010))) (node (node (lf 1269903) (lf 4058562945784431820814) (lf 48934106488855) (lf 119856431841296)) (node (lf 17044108140563) (lf 101167352037526) (lf 6376054815) (lf 16241279011)) (node (lf 103914386186381) (lf 1876169) (lf 7584211051) (lf 14362124374)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 1007735) (lf 30239724199943))) (node (node (lf 1171471) (lf 11879702701) (lf 66526963769431) (lf 119856968712216)) (node (lf 117658348617879) (lf 33539064422427) (lf 827491) (lf 102266795671606)) (node (lf 3468267126628559306766) (lf 126458200129735) (lf 4501537042520552914994) (lf 14630748250)) (node (lf 11879653543) (lf 114363102445710) (lf 3350935) (lf 11879653543))) (node (node (lf 11745353871) (lf 102266796671155) (lf 4501428942383386017818) (lf 10469769244)) (node (lf 119309428007049) (lf 68723570860085) (lf 127008761233574) (lf 119859250413626)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 134706416615636) (lf 1876088)) (node (lf 10994520702001000833058) (lf 114912656949392) (lf 3277113) (lf 10994520702001000833058)))) (node (node (node (lf 9740205152083657170950) (lf 15906250925) (lf 14832804051) (lf 3252619)) (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 995415378645057692) (lf 10604118046)) (node (lf 12550660251) (lf 1515697) (lf 129758144512170) (lf 119860592590926)) (node (lf 434221) (lf 6241787981) (lf 8389615707) (lf 434221))) (node (node (lf 1663131) (lf 97318524477583) (lf 4353854988144777674774) (lf 128652524994576)) (node (lf 47832447000599) (lf 66524279136297) (lf 436900847076114464) (lf 11677491246)) (node (lf 121508719730837) (lf 125358554317000) (lf 7449960551) (lf 14362214486)) (node (lf 100617059377319) (lf 61028331806791) (lf 974959) (lf 100617059377319))) (node (node (lf 43432789811215) (lf 11879686289) (lf 66526963769417) (lf 128653061865496)) (node (lf 31338296188951) (lf 4501284810151336230954) (lf 1908965) (lf 119858981978166)) (node (lf 88521357615247) (lf 5973352521) (lf 134156727894226) (lf 15704342624)) (node (lf 12416589993) (lf 53331750412361) (lf 3178789) (lf 12416589993))) (node (node (lf 927837191354318991) (lf 1482805) (lf 990912328639266970) (lf 10469900316)) (node (lf 7969822186296669536392) (lf 12685107373) (lf 62129454243881) (lf 128655343566906)) (node (lf 53328528744465) (lf 12175328513094859710530) (lf 8121147495) (lf 15435956326)) (node (lf 129204361732267) (lf 63228026183699) (lf 3227973) (lf 129204361732267)))) (node (node (node (lf 110512261243017) (lf 8707709976289488486540) (lf 16443449557) (lf 85771570872336)) (node (lf 3422773267) (lf 4353710855362368028694) (lf 6510338139) (lf 11677319203)) (node (lf 981886983952629915) (lf 581699) (lf 129207784521898) (lf 126457662455886)) (node (lf 1482921) (lf 15906480331) (lf 8255332411) (lf 1482921))) (node (node (lf 10537279629) (lf 96768768688270) (lf 118211661586583) (lf 9664692240)) (node (lf 30238650327047) (lf 101717107974297) (lf 63229100089443) (lf 11677728814)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 7449927727) (lf 14630518874)) (node (lf 100067236446375) (lf 4058707078566841499662) (lf 909375) (lf 100067236446375))) (node (node (lf 43433863536647) (lf 32439284441139) (lf 119311374647496) (lf 10201563160)) (node (lf 119307280507029) (lf 103916399648923) (lf 4353927054535982596166) (lf 128655075131446)) (node (lf 87971601760398) (lf 15638012103) (lf 133605831098546) (lf 1015904)) (node (lf 15637881001) (lf 62128917192781) (lf 3326247) (lf 15637881001))) (node (node (lf 79724190736521) (lf 7852236853) (lf 1810525) (lf 95668115193886)) (node (lf 32437673631771) (lf 851282596235411612) (lf 128108541542600) (lf 12483264570)) (node (lf 88521357598865) (lf 13893214411) (lf 7986896983) (lf 15704391786)) (node (lf 12550791339) (lf 133605361361107) (lf 3211591) (lf 12550791339)))) (node (node (node (lf 1171597) (lf 34637770743847) (lf 16443416725) (lf 102264245534736)) (node (lf 117108525703317) (lf 101717107859607) (lf 6376087639) (lf 14630469667)) (node (lf 3394471143134332141588) (lf 630851) (lf 130307900154029) (lf 13825409102)) (node (lf 1876149) (lf 14027432077) (lf 563017031416119388) (lf 1876149))) (node (node (lf 13758603405) (lf 26941189365777) (lf 118211594469526) (lf 100065759117336)) (node (lf 118208171548823) (lf 12416622745) (lf 133606435250403) (lf 11677859886)) (node (lf 1302559) (lf 127008023060679) (lf 1990771) (lf 128657491050586)) (node (lf 1384489) (lf 113813078204559) (lf 3187075) (lf 1384489))) (node (node (lf 13892722831) (lf 102816619602099) (lf 51133398212635) (lf 102265050841116)) (node (lf 119307817394325) (lf 103366643761306) (lf 127008828350631) (lf 12214829110)) (node (lf 18144022470673) (lf 14027399305) (lf 68727329415221) (lf 917605)) (node (lf 32438747504683) (lf 114912858284177) (lf 3162419) (lf 32438747504683))) (node (node (lf 97316510998665) (lf 12148170901) (lf 53332555816989) (lf 113260301500446)) (node (lf 50029859659795) (lf 4228309039) (lf 4501501009324950700106) (lf 786499)) (node (lf 10805813401) (lf 129207314800843) (lf 7986667575) (lf 16241279088)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3342667) (lf 1053944579064430763))))) (node (node (node (node (lf 2617368583) (lf 11611234445) (lf 6241853525) (lf 3342691)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 121510733455517) (lf 15369224222)) (node (lf 12550643867) (lf 1548465) (lf 130307900334251) (lf 983107)) (node (lf 352291) (lf 1679437) (lf 545000433077911608) (lf 1015928))) (node (node (lf 1400975) (lf 4058562945234340462606) (lf 65426780905495) (lf 9664462864)) (node (lf 17044108140551) (lf 100617260679318) (lf 6375989279) (lf 1015843)) (node (lf 103914654638221) (lf 1745101) (lf 7584211047) (lf 15369683030)) (node (lf 56628540203047) (lf 1695823) (lf 1007727) (lf 56628540203047))) (node (node (lf 17043571204103) (lf 97318524526737) (lf 53332287348761) (lf 10201333784)) (node (lf 117659959230615) (lf 32439015923739) (lf 893029) (lf 12214362166)) (node (lf 3468267126628559273998) (lf 1646665) (lf 4501537041969656250418) (lf 827488)) (node (lf 12416524455) (lf 113813011087502) (lf 3211529) (lf 12416524455))) (node (node (lf 13892837519) (lf 133053122248883) (lf 121510733439179) (lf 15369207836)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 1908841) (lf 12483035194)) (node (lf 18143888220177) (lf 1663051) (lf 134706416615604) (lf 1015909)) (node (lf 10994736881380184383522) (lf 1728595) (lf 3309881) (lf 10994736881380184383522)))) (node (node (node (lf 92919001391241) (lf 12684992653) (lf 16443416787) (lf 3187075)) (node (lf 7674638256168252833928) (lf 1499191) (lf 121510666338460) (lf 133051511095326)) (node (lf 14698143899) (lf 1515681) (lf 1062978719843958954) (lf 13825212494)) (node (lf 827437) (lf 7315628109) (lf 8389615675) (lf 827437))) (node (node (lf 1663147) (lf 792729753094504590) (lf 4353854987594686316566) (lf 9664593936)) (node (lf 30238650327059) (lf 66524279136281) (lf 436900846807679008) (lf 113261375242286)) (node (lf 121508719730829) (lf 1630279) (lf 7449960527) (lf 133055269191766)) (node (lf 127005338443943) (lf 44535523106831) (lf 974943) (lf 127005338443943))) (node (node (lf 43433863553039) (lf 11879653521) (lf 66526963769369) (lf 10201464856)) (node (lf 48929945346057) (lf 4501284810151336230938) (lf 1941733) (lf 12214599734)) (node (lf 720663361889681550) (lf 5973286921) (lf 134156727894194) (lf 917600)) (node (lf 11879653513) (lf 62128917192783) (lf 3195173) (lf 11879653513))) (node (node (lf 1187857) (lf 3825639475) (lf 120960977617050) (lf 133051376877596)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 66527500755017) (lf 12483166266)) (node (lf 88521357631641) (lf 12175328519691929477186) (lf 8121147479) (lf 133056342933606)) (node (lf 12550774955) (lf 102158438002440724053245970) (lf 3260741) (lf 12550774955)))) (node (node (node (lf 109961364504713) (lf 1433647) (lf 14564368533) (lf 86871082516496)) (node (lf 5570256915) (lf 4353710854812276670486) (lf 6510338135) (lf 12214255651)) (node (lf 1286173) (lf 614467) (lf 1941613) (lf 128656685744206)) (node (lf 1876137) (lf 13758980237) (lf 8255266907) (lf 1876137))) (node (node (lf 11611021453) (lf 96768768655502) (lf 118761685926086) (lf 85772107743256)) (node (lf 47830836371463) (lf 12416639145) (lf 106993846205060452603936802) (lf 15369355310)) (node (lf 8117414157133615939724) (lf 98531217821732469624815622) (lf 7449731119) (lf 14630559834)) (node (lf 126455515512999) (lf 4058707078566841466894) (lf 778303) (lf 126455515512999))) (node (node (lf 43433863667727) (lf 32439284424723) (lf 119311240331416) (lf 86871887822876)) (node (lf 101715094462601) (lf 102816351084699) (lf 4353927054535982596134) (lf 12214730806)) (node (lf 87421510402190) (lf 13490512009) (lf 2007157) (lf 15436914790)) (node (lf 15637749897) (lf 62128917192777) (lf 3244331) (lf 15637749897))) (node (node (lf 97316511015053) (lf 4279914871868140961812) (lf 53332555817045) (lf 100066161770526)) (node (lf 50029859676187) (lf 4228341815) (lf 128108407095464) (lf 13825065027)) (node (lf 10805829785) (lf 129207314784459) (lf 7986896951) (lf 133056611369066)) (node (lf 129205167055019) (lf 133605361377491) (lf 3227975) (lf 129205167055019)))) (node (node (node (lf 1269901) (lf 61026049777679) (lf 1761367) (lf 9664225296)) (node (lf 116560313385109) (lf 100617327796375) (lf 6376087631) (lf 786467)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 130307833233612) (lf 13825441870)) (node (lf 125356406571176) (lf 15906611405) (lf 563017031416119356) (lf 125356406571176))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 1777753) (lf 102264782405656)) (node (lf 118209782161559) (lf 12416524441) (lf 128658297356515) (lf 133052584837166)) (node (lf 18144022454287) (lf 127008023109831) (lf 64329148555347) (lf 14630649946)) (node (lf 3825541159) (lf 114363102478534) (lf 3195139) (lf 3825541159))) (node (node (lf 96217938927759) (lf 133602945179827) (lf 4501428942933745877066) (lf 113260167282716)) (node (lf 101715094446217) (lf 846779546229620890) (lf 127558852821190) (lf 12482797626)) (node (lf 53328528793629) (lf 15638143177) (lf 68727597867061) (lf 1876080)) (node (lf 58827026571307) (lf 114912791199944) (lf 3309875) (lf 58827026571307))) (node (node (lf 114910844559501) (lf 16443154611) (lf 68725718605853) (lf 117658348077086)) (node (lf 50031738740763) (lf 4228309023) (lf 4501501009324950700074) (lf 15435874371)) (node (lf 10805813393) (lf 14698537163) (lf 66528440393817) (lf 983152)) (node (lf 1417261) (lf 133055538446547) (lf 3342675) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad23c4c3f7086d 0xeca3c5c6270486 0x12641d9478d8a52 0x1c523c7c3cf0a52) (w 0xcb23c8c5270a52 0xd441e1479386b2 0x15b426a4795878e 0x1db429586b88f2f)) (q (w 0x149c29a86bc8f33 0x12c11147998f32 0x1d2c27487528f37 0x1e7e227864a8f3b) (w 0x113c32747a189d2 0xf0a3d1c77f0e9e 0xf6c1e147a5804e 0x1d2a3d4c0630f4f))) (q (q (w 0xb6a3cfc7710f3e 0x3fc37347ab81e6 0x1ebe1ac84568f5b 0xcb23d8c4bd09bd) (w 0x15b42c047b388a6 0xf6431547b589d2 0xf6430b47b78eda 0x71c15147b98d1a)) (q (w 0x1ef629385b88f77 0x68426b47bf8ada 0x11aa3e1c2a10f83 0x72c27b47c586fa) (w 0x1f261fb846a8f8f 0xf143e5c3910f25 0x1f3e01483c48f9b 0x1f461ed83dd0659)))) (q (q (q (w 0xd123e9c32f0851 0x8e23eac3c70f2a 0x69c11047d783ee 0x1f6e13182a28fb3) (w 0x12ba3eec3c9095d 0x76c11047df8f6e 0x1f8e13182d88fc3 0x1f9639f847d0cd9)) (q (w 0x19e23f3c32f0789 0x16123f4c67503ee 0x28c15147eb8552 0xf640b684ae8fdb) (w 0x165c2cc86e48fdf 0x15b42b787288fe3 0x1494296876c8fe7 0x125424b87208feb))) (q (q (w 0x1dc42bc87308fef 0x127439a47f38fe6 0x5123fbc7f70e46 0x15bc35847f981fe) (w 0x15f436d47fb8d82 0x15c436547fd8ade 0xf1a3ffc7fd0e62 0x15c436947cd8f9a)) (q (w 0x15ec3b848018ada 0x11c2400c8010db6 0xdfc401c3c7004a 0x125424d8680900b) (w 0x1cd42508682900f 0x78c1114807900e 0x202e33a86791013 0x1cea406c445095d))))) (q (q (q (q (w 0x1cea407c721067e 0x15ac2b68741097a 0x177630785dc9023 0x1532409c0c102ad) (w 0x20561f98439082a 0x10ea40bc2850ad1 0x136240cc35106b2 0x15b4296881b89d2)) (q (w 0x207e2748586903b 0xa428848218ada 0x51a412c2351047 0xbfc0b188278152) (w 0x20ae13c82649053 0x198c32f837d0cd5 0x20be0d984e0905b 0x552418c2bd033d))) (q (q (w 0x2f40a84833817a 0x1b2a41ac6750d62 0x20de0a880bb017a 0x1b2241cc06b02a5) (w 0x1b0a41dc6a900d6 0xb1c14b483d80ca 0x210617b8678907f 0x210e372858d0de9)) (q (w 0x211608381090dc9 0x174418f85c50be5 0x212619f83be908f 0x1eca418c2bf1061) (w 0x19c38647b388a2 0x2136033870e9097 0x213424b80670e15 0x12642518722909f)))) (q (q (q (w 0x1ad2427c84f10a3 0x1d12429c6b1092e 0xb3a42ac755092a 0x15bc3c3485784a6) (w 0x1b2242dc73310b3 0x19fa42ec71d0ae2 0x8d242fc6770afa 0x111436d486183d6)) (q (w 0x892431c6cf0d96 0x18442e748658a56 0x1d4a2e7c1910bc6 0x54a2f1c7230ade) (w 0x21a6086886780ce 0x1b0c435c245033d 0x16242d0486d8ed2 0x21b412486c290df))) (q (q (w 0x21c6393819e90db 0x67a439c5eb063d 0x15bc37948758ed2 0x15bc34848778dc6) (w 0x15c434848798cfe 0x14a433e487b8cee 0x17142e8487d8d1a 0x1a411c45c58322)) (q (w 0x21fe1bf84708ba3 0x1a0a440c06502a5 0x153a441c4a5092e 0xb62442c4cb09a2) (w 0x1b8a443c2db0056 0x1ad2444c6e7092e 0x1940ab488b83ea 0x1442447c10d111b)))))) (q (q (q (q (q (w 0x1ac0ab489183ee 0x1b3c2b887529127 0x225e25e850c912b 0xf1244cc4970959) (w 0x4b4050489b8672 0xefa143c2870836 0x1cf244ec3c50052 0x1fc63f886ed0b36)) (q (w 0x227e33a82fb0d55 0x227c18082f90cf1 0x1d942b78726913f 0x228e1bf846a9143) (w 0x229634685250d15 0x8e2453c1b309c5 0x14cc33e48a98366 0x14bc34548ab8d12))) (q (q (w 0x16242dc48ad8cfa 0x22c60fa8238915f 0x149c344881b0d19 0x19fa459c6890d1a) (w 0x220e44187230936 0x22d63a5849b0d11 0x22de34784b50d15 0x1d4445cc4b50e99)) (q (w 0x28245dc8b70936 0x126c3a448bd84fa 0x122409948bf8d0e 0x1a442b688b29183) (w 0x199407b87349167 0x132c268854c9187 0x231e0fa8234918b 0xc0411248c980d2)))) (q (q (q (w 0x14b429387749197 0xbac12e82d8919b 0xd641c883e4919f 0x1af2468c3c5078e) (w 0x1aea469c7750a62 0x234e469852b0a4a 0x235635884450d81 0x235e35a85310e99)) (q (w 0x19943aa847f0e69 0x814108851091b3 0x133c1cd852291b7 0xc8c19383e491bb) (w 0x23862ac858491bf 0x238e17481e305a1 0x23960c981990581 0x212473c259059d))) (q (q (w 0x542474c021004e 0x1cea475c0bd02de 0x1502476c6cd034e 0x113c2c248ef87ce) (w 0x23ce28c859c91e3 0x140247ac2590a85 0xf241e248f78a32 0x9e414082da91f3)) (q (w 0x23f617485a291f7 0x69c47fc259052d 0x240e0f182269203 0x2416387849f0e69) (w 0x1734483c60f0b75 0x160a484c1910002 0x1564348490b89ce 0x243e20b80a0921b))))) (q (q (q (q (w 0x1902488c3610031 0x2434349491382ee 0x2456174886e921b 0x16ee2de85bb0001) (w 0x23c22dec44f0961 0x14642d148f1855e 0x24662ac8544922f 0x124a48dc2af0529)) (q (w 0x68414a491d881a 0x1bcc0f186c0923f 0x1d4424c871a9243 0x1b3c24c86c89247) (w 0x1d4c24c871c924b 0x1c7c24c8754924f 0x24ae088846e9253 0x241424a84990e19))) (q (q (w 0x24b601782e0920b 0x89a497c2af0b09 0x132c2604931834e 0x24ce17086e68983) (w 0xac49ac02d0a29 0x24e648a8664926f 0x1d4c15781770c8d 0x24f61be83c69277)) (q (w 0x24fe28885170b45 0x250601380290a29 0x250e38784970e15 0x251642887f706fa) (w 0x19f24a3c1a70449 0x1a0a4a4c4990936 0x25264a4870f094e 0x8d24a5c80706fa)))) (q (q (q (w 0x964148494d83ee 0x25461218220929f 0x254e367849b0ced 0x88a4aac2590a8d) (w 0x43c23949578f16 0x250e428894292b3 0x16dc2d989570d69 0xabc054829292af)) (q (w 0x1ad424d867492b7 0x1d3424d868a92bb 0x814105823492bf 0x258e0e2823492c3) (w 0x151a4b2c02b0471 0x5dc321496787ce 0xf642584969855e 0x16cc2d4850292d7))) (q (q (w 0x25be129829092db 0x25c62db85b30445 0x1b9a4b9c0671249 0x212a4bac6e10932) (w 0x24141d3884d092a 0x1b9424a86e69097 0x1d2c24a873a92ef 0x1d3424a873c92f3)) (q (w 0x1d2c24c871492f7 0xabc24c891292fb 0x17e2489c9271276 0xdf423945f98c1e) (w 0xd5c1aa81d892ff 0x260e2d7881e9303 0x8824c2c5570b05 0x78c4b6498783c6))))))) (q (q (q (q (q (q (w 0x26261fb847292db 0xf1a3ddc7bb036d 0x941e1498b867e 0x263e2748582931b) (w 0x264611a802b02a5 0x10e44c9c4130659 0xf0a4cac3991032 0xbc11a499780d6)) (q (w 0x266e1a984389333 0xcb24cec39308dd 0x15642c1499f881a 0x268e0d384d69343) (w 0x11ac4d2c02d08dd 0x11aa4d4c3f7134f 0x16bc26c49ab805a 0x7e411c49ad8b66))) (q (q (w 0x16dc2d98808935f 0x26ce03583c69363 0x21a3ddc7bb054d 0x164045824f0036) (w 0x448385ea936b 0x95c48445eb863e 0xa242b4490784aa 0xec17981309213)) (q (w 0x26e602c8152936f 0xb824ddc2430449 0xbb416e49bd84c6 0x211e4238190937f) (w 0x270635784a30d61 0x69c2d785b7052d 0x1ac424e86b29387 0x271e23f85a2938b)))) (q (q (q (w 0xcb225fc4cb097d 0x1d32009c1970026 0x1ad24e4c7170932 0xd024e5c6af0932) (w 0xc9c24849cd86a6 0xf64257448f891e 0x273e01683c68923 0x15324e8c3f70871)) (q (w 0xfd423789d38832 0x275e1be83be93ab 0x186a4cdc99b0879 0x8d24ecc6a90096) (w 0x3cc0a149db8496 0x26764ce847293bb 0x50a478c57111e1 0x15524efc4a50156))) (q (q (w 0x137426049e184c6 0x27962b585b893c7 0x279e1ad835109c5 0x27a629483cf0769) (w 0x162c292851909f9 0x27ae1ab801a89fb 0xbec0a149ed83a6 0x3fc23149ef81fe)) (q (w 0xda407b846293e3 0xe6c28749f38b2e 0x143e1ac87cb065a 0x27d613f828905b1) (w 0x27de17d80f50285 0x13a44fcc44f0b0d 0x27f600d808e93f7 0x118a4ffc33f0879))))) (q (q (q (q (w 0x8e2500c58d08f6 0xb44c6496392c6 0x170c2f485fc931b 0x16e21b6c00106da) (w 0x1e6435c8a038ada 0x281e0ba8154940b 0x98c2a74a0980c2 0x283608181529417)) (q (w 0x2822507c10502a5 0x2b42164a09817a 0x284e051842c9423 0xed250ac0f70285) (w 0x51a50bc04d07a2 0x2e42164a19809a 0x287623e84aa9437 0x287e17f80b90285))) (q (q (w 0x26f2510c58d0d85 0xf3425749bd83f6 0x289622784aa9447 0x12ba513c47b0955) (w 0x11d42554a2987a2 0x28b61e886189457 0x11fc17181390cb1 0x1672517c59d0b3e)) (q (w 0x12142554a3188f6 0x1aaa51ac15f1467 0x1b0a51bc67513de 0x28c43614a3988f6) (w 0xc7a51dca210aae 0x3ac31d45f38be6 0x16e2066c0cd02b2 0x286c33a4a3d8b1e)))) (q (q (q (w 0x290617f86a8947f 0x28da521c7b50d79 0x28de33a84a102c6 0x1ad2522ca430d71) (w 0x2fc31d8a45089e 0x1b042ab84150872 0x11e41b68464948f 0x17a42ff83ef08c2)) (q (w 0x29c05280010b86 0x10e4228863b146e 0x100427c86950d5a 0x3fc24a859b083e) (w 0x18ea1b6c6ab0cea 0xdb405180bf146e 0xf0c0bc83e486db 0xdb403380c102aa))) (q (q (w 0x1e5a1b6c3a7064e 0x1af43cc83ef89d2 0x98c1b686b48bff 0xdb629e8a470aa2) (w 0x16342ab85171461 0x1ae234ac6b50d86 0x19c0ab45ff8bfe 0x291e19785fe9463)) (q (w 0x19c1e34a49887a 0x292421980c31497 0x1a542a684b308a2 0x291e52384369493) (w 0x12b2526c045028d 0x29245234a4f8792 0x1b0434a854d0966 0x12a21b6c6b306da)))))) (q (q (q (q (q (w 0x594257469588f6 0xf2433a805d0c32 0x294603083e49493 0xf1c19388d51492) (w 0x271435a8345077e 0x208435e436d86da 0x271631d86a9055e 0x271413180c1146d)) (q (w 0x1ad42a8863b0d82 0x28c21f841508a2 0x271635c843d086e 0x54251bc58d0b71) (w 0x13a426a4a4982b2 0x12cc35e8a538a66 0x15e41998a3b0a9a 0x1ad436086b10a2e))) (q (q (w 0xdb43578343138a 0xb3a1b6c6b90d66 0x227c2c789c585d2 0x43c12981130d56) (w 0x1544084865901e6 0x11cc23584190d86 0xe041a1436d86da 0x16345174a3b886e)) (q (w 0x1acc517c023005a 0x106420e85570a2e 0xe0c282854d0d86 0x3e4167436d86da) (w 0x6041f2450585d2 0x295e1e484a894ab 0x294a3cbc32f0f2d 0x28f43554a598666)))) (q (q (q (w 0x2976224892e94b7 0x145252fc2090a45 0xc9c28b8a5f145e 0x106420e85570d6e) (w 0xdb425e854d0d86 0x137c1c08340945f 0x28bc3594a5f8a2a 0x28bc4d589d4945f)) (q (w 0xdb425e854d0832 0x26ae1a1843686db 0x15344eac5570b39 0x10fc21b4a2f8d86) (w 0x298652984a9065e 0x1b02531c345077d 0x12b2529c33314a6 0x1864532c3d902ca))) (q (q (w 0xf0c033805d0cea 0x10fc2544a67892a 0x1b042b68a6094d3 0x1abc1e784950d72) (w 0x1ac42bc8a5294c3 0x299c3578a6114a7 0x12cc23d86b90d7a 0xe6c1ca8517145e)) (q (w 0xcb4361847b0b1a 0xa82517c6b706da 0x28bc35a4a61836e 0xbfc13186a8945f) (w 0x6540db4a6b913e 0x11ac3594a6d8542 0xcb41cf8395145e 0x12a2517c6b706da))))) (q (q (q (q (w 0x29c646a8a6f879e 0x7ec1324a7388f6 0x29de27081b114eb 0x15342aa827f0ad1) (w 0x28bc53dc4bd14f3 0x11821b6c6b706da 0xe6c5334a2f81fe 0x20d253ec6c308f6)) (q (w 0x12b417f80f302b2 0x113c31d85b908c2 0xf3c53984a9083e 0xdb41f38a7d0d5e) (w 0x1ae4360856d092a 0x20d6361847b0b1a 0x2fc53ec3430875 0x12a421f844f0c76))) (q (q (w 0x299c35783cf14e6 0x1b0c23d88350d52 0x1b043cc84950736 0x10a241ac6bd0d6a) (w 0x28c0664a678666 0x161c21584af0552 0x299c3578a630792 0x104420586b111aa)) (q (w 0x13a441a832d07e6 0x1adc35e86c10ada 0x125435c836d07ce 0x299c35740cd8d6a) (w 0x11ec22f458794c6 0x3341b386c30b1a 0x1ad41b683e7092a 0x20d624b8428819b)))) (q (q (q (w 0xe541cd88d50b0d 0x1ac41968579092e 0x33435983f707ea 0xdb41f386b70d6a) (w 0x12842dc40cd8d72 0x299e0608a7c8b0f 0x1aba539c2b70541 0xac2384a7f94de)) (q (w 0x212453f4a818a2a 0x17b62f6831e94ff 0x125422c8a7f07f1 0x167253fc6c308f6) (w 0x97c0da457f8afe 0x2a0e27b819f09c2 0x29de0ca84bd14ed 0x139421a82a514e9))) (q (q (w 0x6544188a770396 0x18ec4ea854f1506 0x11ec53f88d5089e 0x147428a86c30b1a) (w 0x1adc19683950736 0x33425e836d0a2e 0x297a4eac6c10d7a 0x297e0c9820909ee)) (q (w 0x1f4e0e587d309c9 0xd0426f4a7594ee 0x12f453a851494ef 0x29d625e8a830702) (w 0x29d453b87d309ed 0x1fec46a854f14be 0x27541f9840f0d62 0x12f41b683e70d6e)))))))) (q (q (q (q (q (q (q (w 0x13923e9c495019a 0xb423e3c4df0f8e 0x235441a49d581fe 0x1acc1fb86b10ff6) (w 0xcbc1b683e70fa6 0x1adc06684bd0f8e 0x1e9428a40cd8d6a 0xdec289436d8702)) (q (w 0x20d623a84a88fa7 0x12aa52fc495146d 0x2a40a14a7582d2 0x2a0e3cc85b894ff) (w 0x16e417b81fb0d55 0xdcc28886c10ada 0x2a1606686b7065a 0x10dc21e80bf08ad))) (q (q (w 0x163454286a90f2e 0x1ad436084e9092a 0xcb41b9850b0966 0x26723cbc0cd0d6e) (w 0x14443cb86b30056 0x1adc19680cd06e6 0x17c62f8831e8f2f 0x11ec359837708d5)) (q (w 0x26ac21f8a6f08ea 0x1ad43cb86af1396 0x1af435b832d0d72 0x16342c347978f32) (w 0xdcc52b8a628b0f 0x235423d8a6f0d5e 0xcb435a86b1093a 0x2a163cb86b70d7a)))) (q (q (q (w 0x1ad435789c114e1 0x11ac23a839914c6 0x1e5c54286b306ee 0x1e5e35e86b7065a) (w 0x1b0a4e0c1fb0a21 0x1341da47978f2e 0x2a1623d84ac94e3 0x11ca543c11308e5)) (q (w 0xb5c52d4a898056 0x27c252dc51108e6 0x3e423149f18b36 0x28ec2854a8b8b36) (w 0x28162c68a049477 0x1aaa535ca6b0ce9 0x294c35e4a8d85ee 0x29441e34a538d72))) (q (q (w 0xcbc1c08a5194c6 0xc9c5028a6b0bfe 0x12cc52986af0f2e 0x294e36085510a9a) (w 0x1b0a547c1db0599 0xbc2854a5394a6 0x542549c50d1523 0x2a5e05d8a95821a)) (q (w 0x155c35a88d51485 0x290e35c86c114a6 0x1b022a4c5491475 0x28ee2a684b3148e) (w 0x17fc19783811495 0x19d40b18a26948f 0x1af453786af148e 0x18ec35a847b0d82))))) (q (q (q (q (w 0x12cc51d843f0f66 0x1e5c19386b70a9a 0x290433a4a3b9486 0xcbc25985fe9483) (w 0x10542a484370aaa 0x1b043cb80cd1476 0x29622a4c6c31486 0xcbc5284a3b8ada)) (q (w 0xdf452d8a6b0bfe 0xc9c0668a3b0d5e 0x12cc2a886b90ada 0x152435986b10a9a) (w 0x1e6435e87970d82 0x1e3c35e45ff8d86 0xd9c35783330d6a 0x17fc20c846b0f8a))) (q (q (w 0x152435986b90f2e 0x1f144d545ff8d62 0x104c1c1846a9477 0x152435985ff1356) (w 0x227c52d4a438f2e 0x11cc36182d7021e 0x1e64521837d0a22 0x1ae4360856d019a)) (q (w 0xb5e2a885490d66 0xb5c20a84191475 0x1e5c2a486b30bfe 0x1acc1be895885af) (w 0x272c35a895d092a 0xbbc16d42d785ae 0x10da2ffc1030a93 0x12f45484797867e)))) (q (q (q (w 0x33416b8a3b912e 0x290e012815485af 0xcbc1db4a4782a2 0x1596268856494a3) (w 0x205a2b3c4d10acd 0x13442b4481789a2 0x13d626684f48ad3 0x148a27bc4cd09ed)) (q (w 0x133c28f4523899e 0x148626785208a3f 0x2422425c84b100d 0xc5419b49098832) (w 0xdbe18b836e866f 0x79a1b5c31706d5 0x13242b041e7830e 0x96e0c4825a8ac3))) (q (q (w 0x6aa0f2c18703c9 0x6140d441ab830a 0xcd618a83348353 0x12da25cc18b0971) (w 0x62c25d44b78316 0x20a624d88288977 0x254a427c84f1105 0x12844f7497392e6)) (q (w 0x296603289ae94a7 0x1cc2500c4951401 0x244c4a4496992d2 0x238e2c788e29227) (w 0x256a405c89f1015 0xbfc149495b85fe 0x29ae24b842c94b7 0x12ba548c58d08bd)))))) (q (q (q (q (q (w 0x12545134a998932 0x2a6e24d8142944f 0x118254ec52709a9 0x15f450d4a9f892a) (w 0x22ce45986889437 0x16e2508c4471421 0x17040004aa18afa 0x170e2e180008b83)) (q (w 0x642000c5bf0001 0x17bc18f41918b9a 0x16fe3078602863f 0x17da000c6110001) (w 0x18342e445cd8c1a 0x17b630685ec8b93 0x170218fc609063d 0x18042f845c18c02))) (q (q (w 0x17562f485d48bdf 0x17822edc5e90bb5 0x17a42e145e18bd2 0x12e618d84b88b87) (w 0x12ea25bc31b096d 0x131425c44bb8636 0x12de26284b68973 0x130a25dc4c50975)) (q (w 0x134448444c38996 0x17a62528a1e898b 0x27a22f8c2f911c5 0x12844f845f78932) (w 0x180e2528a1a8c03 0x2842304c56d13f5 0x19c1e1460d8afa 0x184619783be8c1f)))) (q (q (q (w 0x16e2471c52d0b71 0xb1428049098b2e 0x177e2e085de858b 0x17a24f4c3750785) (w 0x162c2dc49f181ee 0x274e20689d293f7 0x28462a7840f0aa9 0x242250dc0b914b5)) (q (w 0x234c2dc4a5b8a5e 0x2a9629785b89547 0x242646989090d75 0x271a553c10d02a5) (w 0x7409949c785d2 0x27ca554c10102a6 0xf4c53849f388fe 0x2aae2b4855094e3))) (q (q (w 0x1542556c263110d 0x15c42dc4aaf87ce 0x2ace05c81469563 0x11ba551c58b1545) (w 0x2ad621580f307ce 0x2a424efc0ab13be 0x15dc2dc4a9186d2 0x2ae607c8460956f)) (q (w 0x2aee01483450789 0x2af622480ab0855 0x148a55fc0a30285 0x2b0e28a8ac18412) (w 0x14a42dc4ac58a16 0x1fb612987ec958f 0x10a2564c37d08e1 0x1143f34acb87ce))))) (q (q (q (q (w 0x16442dc47e7885a 0x2b3e2c489e4959b 0x16e2568c2690541 0x15ac5634ad38a4a) (w 0x16542dc4ad58d82 0x2b66087815295af 0x2b6e29783690765 0x55248ac47f1229)) (q (w 0x2b1c35e4add8146 0x2b86055814695bf 0x17a2562c37d1589 0x11fc2304ae381e6) (w 0x1adc0cf4ae581ee 0x2ba653786bc95cf 0x1672575c3e708bd 0x163456f4aed8ab2))) (q (q (w 0xcbc1f3843695df 0x10da578c78f08be 0x2b5435e4af387fa 0x146451d86ba95ab) (w 0x15b42bf86b90a2e 0x1afc35e86c315de 0x1af453786c115aa 0x29be25e850a8aff)) (q (w 0x10ea2bfca390afd 0x2fc21d4a39867a 0xedc00285c295ab 0x2bbe0148470800b) (w 0x12da57ac7fb15bd 0x4242384af78c0a 0x2bee178819e95f3 0x2be257ec36f0765)))) (q (q (q (w 0x14bc35d8aff8706 0x1acc24286590b72 0x15ac2bf86c308ea 0x11d457a89a90d7e) (w 0x2bd62bf86b30d82 0x2c064c481090925 0x1adc53d832305ad 0x2ba657a8ae89607)) (q (w 0xe0c19083231601 0x23ca57ac3f705ae 0x4244c44b018ab2 0x1afc05f89d0960b) (w 0x2b7c2b8856b0d52 0x10fc46a844f0c76 0x1b042bf86b315d2 0x44c1c184708aff))) (q (q (w 0x1afc2c486c295bf 0x3c0ec4ae98afe 0x2c2645e80ec960f 0x12f4585c1fb0a29) (w 0x1b0c2c786ab0706 0x8241908522961b 0x12f45378515019a 0x15fc5868ae8961f)) (q (w 0x13941aa84e0961b 0x2c4e0c981b49623 0x1b0a58ac3cf095d 0x15fc58686bb0b16) (w 0x1aac2c786c2961b 0xb5c1918568962f 0x154425f850913ea 0x1aa258cc26313c2))))))) (q (q (q (q (q (q (w 0x19d40af8b19143e 0x3cc08581110cb2 0x2c3458b846f08d6 0x287e2bf86b115d2) (w 0x2c5e2b4881714d9 0x124c262810b05b5 0x98c19083230aa2 0x163c35d86ab05ae)) (q (w 0x54258cc6c30b16 0x2a62509c5a51426 0x284c0ac8171145a 0x2c643548333147e) (w 0x1ac446a8b0d0d72 0xc8c249810b0b4a 0x162c35d82d70642 0x163c3558a1f15d2))) (q (q (w 0x15a216bc57f0d86 0x2b2c16b4a138512 0x169458686b90666 0xb5e46a86b10afe) (w 0xb5c50fca210d65 0x9ec13342d78afe 0xb84516c2dd1443 0x1aac56f86ba947f)) (q (w 0x15fc35f85950b22 0x1e3a4d4c2d71352 0x2bd435d4a9986ce 0x1822565c6c30b16) (w 0x2b2c5744b0d855e 0x287c16b857f1352 0x41c16e42d78afe 0x215a4d4c1fb0aff)))) (q (q (q (w 0x287e237855101e6 0x2c3c581836715d5 0xbb40f882dc9597 0xc8c19e8af295d3) (w 0x2c0e1f3854495d7 0x51a16bc2d70d69 0x16444f24b198146 0xa8258dc6bb11a6)) (q (w 0x2840784b1d84c6 0x2c7e1b483b48143 0xcb2590c4850959 0x26e2591c489090e) (w 0xe7c5604b25820a 0x12b2560c50b0a2a 0x17e44394b27879e 0x6d42704afd95fa))) (q (q (w 0xa9413c82689653 0x10fc2574b2b854e 0x1f2e20587ca965b 0x2cbe24084410951) (w 0x1e4e20983990f25 0x51a598c3fb08d5 0xb62599c073019e 0x3c0774b3584ce)) (q (w 0x2ce607f8a00966f 0x2a9259dc3990659 0x27ec35d4aa58b16 0x2cf601f808493f7) (w 0x64259fc26314c1 0x18422dfc4bb0b7e 0x1846214845f06ce 0x2b1456083271661))))) (q (q (q (q (w 0x2d0619f84de9663 0x1f125a1c3eb0851 0x1741e34b458816 0x106420787c4968f) (w 0x2d2e02e83c29693 0xf645a6c16b0959 0x238e2c888e2969f 0xcfc3e7c7cf1091)) (q (w 0x2d4e080815296a3 0x1862598c37d1661 0x11c25aac3d91696 0xfac3084b579646) (w 0x291452b88488c23 0x156416b86af087e 0x2d12522c6c10d7e 0x16245764b458826))) (q (q (w 0xb5c5a886ae95db 0x2bcc02e88de96b3 0xb5c3578a69067e 0x29a635a8b590792) (w 0x29a45acc3811315 0x15ac54182d70d5e 0x1afc35985930d82 0x279c589852294d3)) (q (w 0x2fc1cc83e50a22 0x18ec402805d004e 0x2914254843b089e 0x262c19f86c10d6a) (w 0x29a41be88490792 0x201636182d70d5e 0x824522c8dd06d9 0x2014260850b0a2a)))) (q (q (q (w 0xb5c3578a6906fa 0x15ac2c98610900b 0x12a2308c2d70d5e 0x29a616b86af16aa) (w 0x2c4e1be898d08e1 0x1acc1be8a690d79 0xb5c35786bf0c22 0x201446a8a570d62)) (q (w 0x2122308c6c10d6a 0x1564437480586fe 0x29a61ad87c690df 0x1afc3088b1b0d81) (w 0x12a429c859c8c23 0x6dc15245398ab2 0x2d6e19784d49637 0x15862f7860b0ac1))) (q (q (w 0x2272305c3931325 0x1abc19f84a90792 0x2b2a5aec6b505ae 0x1fec48486c30b1a) (w 0x2c3e1be8b0e9597 0x1acc5878aa30d75 0x1abc5ae87fb1596 0x2a8e30886c305ae)) (q (w 0x2b2e1fb8af50f89 0xdf425483c916a9 0x1acc35e82d70d5e 0x1e642b68a0513f6) (w 0x1ad43618aa30d72 0xd6c1b64a058d82 0x1adc25e87b10f8e 0xf241b64aa3867e)))))) (q (q (q (q (q (w 0x9d4204856095eb 0x10261c083c284eb 0x9d42ce456180ba 0x297c35942758b46) (w 0xb5c35786b11596 0x297e36186110d6a 0x1ae4354833f15a9 0x2422565c56d0ae2)) (q (w 0xcfc3c486b31546 0x2354227863b1596 0x242616b86af087e 0x18ec565844514bd) (w 0x1abc21f88d5089e 0x1b04484879905ae 0x27ec35a8611140a 0x113c31d8acb0d86))) (q (q (w 0xb5c357843f11aa 0x184450289090f32 0x1e9a308c6c10d6a 0xb40a947a786e6) (w 0x294a4fdc3c71213 0xce444e4a058172 0x2a8e13d826494bf 0x54a3f3c7e7028d)) (q (w 0xe4c4cf4acb931a 0x2b561298546933f 0x16023eec7dd16a1 0x42443f4b0f8ab2) (w 0x1acc242865908ea 0x1ad430886c308f6 0xff216bc2d70d5e 0xe041e346118816)))) (q (q (q (w 0x137c1af87c690ff 0x2d761cd832c96ab 0x10aa5afc4910c31 0x1fcc2dc4b6187d6) (w 0x24be2ac892e96c7 0x10da5b2c2f10261 0x177412d4b678672 0x2da623e84628bbb)) (q (w 0x19625b5c3d91641 0x12142d04b6d9466 0x2dc62d5859e96df 0x2db40ac817f16bd) (w 0x2db625984d696bf 0x5525b9c5b111c1 0x76c27f4b7580c2 0x2de61ec84ac96ef))) (q (q (w 0x148a5bdc4bd0f8d 0x12aa5bec5690332 0x1645a94b7f892e 0x2e0e51584709703) (w 0x1b5a5c2c1f505b9 0x1b525c3c6c9079e 0x2e2628b85190a22 0x116c23a846f0d99)) (q (w 0xed421584a907ce 0x107c1e887fd10c6 0x19c364445b8946 0x28c52484908ffb) (w 0x164012861b08b6 0x1b5c20f8863008a 0x116e3fe86cf092e 0x116c294852b1075))))) (q (q (q (q (w 0x113c31e445b8dae 0x18f23fec1770db6 0x2f431e483b906e 0x113c3fe883a9493) (w 0x56441d47fd8db6 0x1b5c3fe84910fde 0x116c02c80250c36 0xb8222dc9730d9e)) (q (w 0x294421d47fd83ee 0xba45c485a29077 0x29224b9c6d70dba 0x292636d8863089e) (w 0x196c016847d12e5 0x43c366859b0202 0x25ce086802b0d8a 0x1b3a528c4bd0a29))) (q (q (w 0x113c248497392e6 0x2dfe2238b7e9717 0x5e430d896b0dad 0x1b740b9865b090a) (w 0x54c0ac81571492 0x116e367845b12e6 0x245a4b9c1fb05c1 0x3ec2e149178b16)) (q (w 0x9ce13985a0971b 0x1ea256bc57315ad 0x9ec17047a986e6 0x67a5c8c2dd171f) (w 0x42c16e4b938da2 0x2e5e29486d6972b 0x1b225ccc1650921 0x2e6e36a852f113a)))) (q (q (q (w 0x2e7620a840b0a99 0x2e6e5cd8381077d 0x2e6c5cfcb970d91 0x2e862d986949737) (w 0x1a562d9843f0d29 0x2e725d1c1f705b9 0x1a5436e4ba5897a 0x1a565cd83c90d9e)) (q (w 0xdf423880250f99 0x1b445cd8793168a 0x1b125cbcb970d92 0x1a543664b9b94a6) (w 0x149436b4695972e 0x1a5634a8b978daa 0x143a5d3c069078d 0x2d143e283fb097a))) (q (q (w 0x1b4c36a833f03f2 0x1e4c36b85270a4a 0x1a434a86d10786 0x12f45a186d88a1f) (w 0xcbc2d985ad087e 0x145434a833f0d96 0x149436986d503f2 0x143c36686d70a4e)) (q (w 0x258c0dc82388a1f 0x143c1c08b968d2b 0x1aa429586d68a1f 0x14f44f1450f8a1e) (w 0x2ea622d8676972f 0xf12287c50f173d 0x98416c4bab80d6 0x22c0e789ea975b))))))))) (q (q (q (q (q (q (q (q (w 0xbc45c94baf810e 0xd8c4fe4bb185e6 0x12a24fec08f03ae 0x12f45614bb38b52) (w 0x12642544ac394de 0x6bc1184bb5879e 0x2d862ba8b60976f 0x118a5dcc0f90be1)) (q (w 0xafc5c94bbb86d2 0x12840a24bbd857a 0xcec1964bbf81ee 0x10d401284729783) (w 0x25241de8883100e 0x9a418182dc9787 0x254c15282a704f2 0x1a44c4895d034e))) (q (q (w 0x6844038027004a 0x252419f88b5077a 0xf1a1decbc31106 0x2524441833f004a) (w 0x2f0e0b5865692a7 0x257a4cac9951319 0x19e4174893f122e 0x1a4c32b81130056)) (q (w 0x11ac23984751646 0xcb41f8868d0b52 0xdfc45f8883100e 0xf6c1ee88071292) (w 0x78c27f493f9292 0x24fc5a58948978b 0x2d2e2398806927f 0x140a5e3c1a10449)))) (q (q (q (w 0xdfc49f4bc98966 0x11b249fc8071292 0xefc1e38793004a 0x252445f8bcb86fe) (w 0x2f364418437100e 0x26345e7c39907c9 0x2f3419c893f1696 0x252445188831292)) (q (w 0x2524403837f100e 0x16bc48685409697 0x156c4234bd18b52 0x13fc2a081e10aba) (w 0x13ac2d485af0b66 0xef426d41e189da 0x1a3c45d8bd0877b 0x220c5a583e707ee))) (q (q (w 0xe6c1b644eb900e 0x22fc19c832d09db 0x252c4a4850b1106 0x156c46e89d68ab7) (w 0x130428585150412 0x252444183f707e2 0x10da2aec94b100e 0x211e3e289d70f26)) (q (w 0x144433c851711f9 0x11d42d4802b0226 0x2c8c32b894b08e6 0x1f1444188470672) (w 0x157445f88071292 0x13ae269869309d6 0x23f611c81a11165 0x22fc5a5cbcb0f2d))))) (q (q (q (q (w 0x26ec3464bcb867e 0x25241bf880697a3 0xe7c591849297a7 0x211c288847107e2) (w 0x22fc4f384e50986 0x201c4a989891092 0xcfc5e983c7004e 0x252427586891106)) (q (w 0xf1c0228bd0908f 0x185c2d985b7067e 0xf1c034895d127e 0x1a24441833f17a6) (w 0x211c0d0894909d6 0x211e48f84e489d7 0x220a48fc33f1695 0x24fe40389491796))) (q (q (w 0x267423583991319 0x201c4a4846b86e2 0x44c4e286e692a7 0x1544079866504a6) (w 0x2d244c48755090e 0x16a42db894b0f8a 0xce44a9832d100e 0x22fc4418949179a)) (q (w 0x228a4e2c4eb0936 0x271425f8b4b93a6 0x201c45f8953065a 0x25245e68339127e) (w 0x78c28149539106 0x11d42438938938b 0x1564275849b100e 0x25741b5896c9273)))) (q (q (q (w 0x68443982390bf2 0x16cc26a84db09de 0x11644a483a70b5e 0x126c3a386fd100e) (w 0x16842cf838f09d6 0xac084866505d2 0x156449c846d004a 0x1d5454386e70ea6)) (q (w 0x16a44af88bb06fe 0xcbc49f88b5100e 0x254c3a88949179a 0xdae20084eb0936) (w 0xdac4a58a890a29 0x24fc4a984c1100e 0xdac235832c86d7 0x252445f8bcd0672))) (q (q (w 0x8921b5c883100e 0x201a1c7c5b30b6e 0x2a72200c9491006 0x1bf42d7851903c2) (w 0x1d441f3869f0e8e 0x220c403836b07ee 0x22d41c384eb0936 0x11c408986e70eaa)) (q (w 0x13042ad895f1176 0x1004197833f116a 0xcb41fb89490e9e 0x201c441836b07e2) (w 0x786275849b117e 0x25240f083391005 0x25241bf88071106 0x94c49941e1900e)))))) (q (q (q (q (q (w 0xe1e2a381db03c6 0x255a200c05d1291 0xf9c2d485af070e 0x257c0f084690ea2) (w 0x13ac24d855d1176 0x220c403836b07ee 0x1004022895d116a 0xf0c19783bc870f)) (q (w 0x22d42ae88bb077e 0x25242d785b31092 0x784233888307ee 0x1d3a1dec80706d6) (w 0x25242338795070e 0xfc40f08399065a 0xef4275849b117e 0xe1e441880706d6))) (q (q (w 0x16dc1c38bc713cd 0x12c3a7878b0b66 0xcb41ee862712ba 0xdac1f881e10732) (w 0xef445f88071106 0x2e9c275849b1292 0xef41cc832d0672 0xdac1f881e108ce)) (q (w 0x22fc4418949100e 0x24121b5c06503c3 0xc4411b438786f2 0x7840878904877b) (w 0x199417489288803 0x11c448287491646 0x2a3c11c4467920a 0x16bc2db82970342)))) (q (q (q (w 0x2494051836b0b52 0x119c4a181e10182 0x24144c4892304b2 0x10040ab80c1124a) (w 0x7844a1836b070e 0x11c41d0803088cf 0x100423386e71116 0xdac4828217070e)) (q (w 0x119e1888234870f 0xcb41f88473005e 0x24140a98749070e 0x43c0f0894306d6) (w 0x11c21c3c1e1120a 0xc4411a8493005e 0x54c1c383230642 0x7841b58401120a))) (q (q (w 0xdac200815302e6 0x4340ab438783c2 0x1356308843a88d7 0x13ae3738aa703c1) (w 0x1b9c1c383111191 0x2cea275c36b09d6 0x13be2398471081a 0x26cc4cb855b86a2)) (q (w 0x1d240f0837f021e 0x9fc132455d870e 0x1a522fcc5550a9a 0xac23346118056) (w 0x7840ab880382aa 0x1f2c21d480786d6 0x5cc0a947cb878a 0xdac0f088838202))))) (q (q (q (q (w 0xb440ed84669117 0x3e42d4836b0b6e 0x13ac39a888b0cca 0xba43aa44678aba) (w 0x13ac445866508ce 0x13ae19f869488cf 0x54c016802b1366 0x201c06084671117)) (q (w 0xdac1c3855d0fee 0x2b640f0436b83c2 0x194233c905070f 0xd4c1a1455d83c2) (w 0x155245ac43d0872 0x9fc2aa48bb87ee 0x155245fc3f70a9a 0x24ce1fb88bf04ca))) (q (q (w 0x157249cc1f5147d 0xef60f08065077a 0x16bc2db89130529 0x28c1de81a10aba) (w 0x10040f0806502ae 0x157626e84be877b 0xb7249fc44f12d5 0x252e0fa89498612)) (q (w 0x10044a9c0651025 0x1c2c0f083bd124a 0xef61b584970932 0x13ba4abc1b30549) (w 0x10d4239495d8e4e 0x26cc035815712bf 0x265c1a8895d06fe 0xdac24b837f1366)))) (q (q (q (w 0x23c24aec1e1077a 0x68414b496b8ab2 0x784087895c92db 0xcfc017869492bb) (w 0x260a544c3c50786 0x260e3a182af089e 0x9942aa88ff0e81 0x10d40dc84bf032a)) (q (w 0x7e401789b3067e 0x8dc11a86e50342 0x16bc2db83111192 0x30436680a300d6) (w 0x257424b8721100e 0x7841de836b092a 0x1c8440380c11116 0x12541de806b12ba))) (q (q (w 0xdae0f0836b092e 0x7841dec06713f5 0x201e3fb8905067e 0x137c27281cb0369) (w 0x30442581549117 0xe3a425c7f703c2 0x1acc0d3873f0486 0x78402280610c4a)) (q (w 0x201c4bc836b120a 0x2121c7c84b0d9a 0x260c39f48ff861a 0x55405e895d8c8a) (w 0x25e442586cd071e 0x1fdc0f08735100e 0x260e19f83bc871f 0xef44fdc32f09b1))))))) (q (q (q (q (q (q (w 0x1b3c0d3874f0f3a 0x16cc40389791096 0x1ad448281e10b5e 0xe3e1b5838f092a) (w 0x201e2d785b70529 0x248c1f384b312a9 0x16bc4c484730a2a 0x124a425c9430b52)) (q (w 0x2722547c511073e 0x1e2c3a74b3b9012 0x119c02c836b1797 0x16dc59d4bcd83c2) (w 0x2f341b586b50b66 0x9c4c48a3f0dce 0x250c0a880c10052 0xe3c0f08467008a))) (q (q (w 0x28fc37389251096 0x119c01380291312 0x7844a181510182 0x782233c401071e) (w 0xe3c56c846700ce 0x5440f0446783c2 0x25ac493484b8802 0xa44c489231252)) (q (w 0x30405e845b0c82 0x78438584011096 0x119c24c8497071e 0x212e19f84e488cf) (w 0x119e0f0806708cd 0xf0a403c1a7100d 0xe3a2adc3c70ab6 0xcb21c3c467070e)))) (q (q (q (w 0xcfc445438f867a 0x2cee13482a288cf 0x2cac0db8195038e 0x1cf42f888549657) (w 0xdac24a86b301e6 0x2a742748742979b 0x2f3428a84b30e7e 0x16bc1e3832f101e)) (q (w 0x198c016802b083e 0x43c24a86e50202 0x1e2a407c1e1021a 0xdac1c381e102f2) (w 0x69c3ce89ac953b 0x26b6269836b0d6a 0x1b3c3dd82530a09 0x16a42db8855135a))) (q (q (w 0x1cd41c3814b06d6 0x43437381010cca 0xf1c19784d303c2 0x1d3c0f0810f005a) (w 0xb44c58979101e 0x1872407c1e1021e 0x201c36748558486 0xdac35a880f1026)) (q (w 0xe1c49d81e10146 0x78440788130d9e 0x201e0f0880f02ae 0x2f4403849512b9) (w 0x201e0f0880f02ae 0xf1c1e18339179d 0xe1c1bf847102f2 0x201c4aec1e1101e))))) (q (q (q (q (w 0x784407881308b6 0x1ad424a86b2900f 0x13345a08756935b 0x27144bb4bcd8996) (w 0xd9c2d485b31292 0x25ec259802f070e 0x203c409888b0702 0x262c1b5833f03c2)) (q (w 0x201e403895d12f2 0x2574403836b1359 0x262c3e589fe900f 0x69c26c47cb867e) (w 0x203e19f84e289b3 0xd561af83550875 0x55a4aec04f0449 0x100640381e10802))) (q (q (w 0x16a42d98bc91265 0x78c16183670182 0xe0c4e4836b1396 0x10041c3814b08e6) (w 0x25de403890503c2 0x964489c9130525 0x16bc2db89771246 0xe1c06089250146)) (q (w 0x25de40381e10802 0xbc4bb894912e9 0xe1c0a5890508e6 0x252640381e10802) (w 0x130c4e1888b12f9 0x99c13d82dd03f6 0x28c1b589cb04a6 0x30449283870296)))) (q (q (q (w 0xfdc200843503c2 0x25de40389051292 0xb8c493886f1251 0xb6c017847108ea) (w 0xe1c0a5897705c2 0xfdc491840103c2 0x249e40389051292 0x244a494c1e30599)) (q (w 0x28c1c385af0b6e 0x248c493897504b2 0x1004060892507ee 0x201c482894903c2) (w 0x1d3c24c87188803 0x11c41cf85128b5f 0x844291451386ee 0x189c24c8620900f))) (q (q (w 0xb744d889749227 0x5cc54783091392 0x244c1218027008a 0x11c41b589cb00b2) (w 0xe1c0148905029a 0x11cc1f885af03c2 0x10044828029029a 0x21322d7c1e1070e)) (q (w 0x13d2482c3d907a6 0x206452f435586aa 0x100403385ae9227 0xdac429440183c2) (w 0x16f4398436b8802 0x5dc3308643090a 0xe1c0ac81e102e6 0x1ccc1ec84970802)))))) (q (q (q (q (q (w 0x188a2d7c4970802 0xe1c0f085af02f2 0x156a2d7c4970802 0x103423845bd86fe) (w 0xb6a429ca8707f6 0x68411049238612 0x249e087855a924b 0x2a024a4c47508e1)) (q (w 0x100442749759582 0x1e5446f8b5c909f 0x1d2420089430786 0x2514288884f0b5e) (w 0x10040ed81e30e9a 0xe1c0f0817906d6 0x25c41b543878b5e 0xdae1c385af153a))) (q (q (w 0x10043fb89271285 0x1140f085af0e92 0x23dc3aa436b86d6 0xd9c1c385a90b66) (w 0x1fdc1b5837d0e9a 0xdae2d784011286 0x7821c3c40d07f5 0x16bc2008851109a)) (q (w 0x250c08885bc8b53 0x22242d485af0e92 0x10043fb81e106d6 0x1cb424b874e83c3) (w 0x1d2a0f0c1e10802 0xe4c1e1436b834e 0x16a6056891a8803 0x9a22d7c215033d)))) (q (q (q (w 0xd4c1a245bd84f6 0x213625a85428fef 0x213e28683950a29 0x214602780570c2d) (w 0x214433e804b0c41 0xc0417e867690a3 0x23de02b81469113 0x10aa1b5c36b0d9d)) (q (w 0x23a48dc0b90afa 0x3d432f49438082 0x19b24a2c6e10cfa 0x25c6377868d01ea) (w 0x25de366857d0e41 0xb724bcc08910a1 0x201e427850d100e 0x2da24bdca990a29))) (q (q (w 0x17624bec5b70b56 0x18c22ecc1e50b82 0x1d8c0cf49ad8496 0x21ae124886a9363) (w 0xb824e1c6e9033d 0xbdc36649c98222 0x210433b49cb8dca 0x297e17e8a8c9083)) (q (w 0x8d248ac5591229 0xfac54f4a81804a 0xbfc17d86c4951b 0x22264448a40951f) (w 0xb72520c10d1709 0x2b9c0f78a99821a 0x7ac5404a419482 0x290452f89c31102))))) (q (q (q (q (w 0x290622d82fd05ee 0xb7254eca8f1081 0x2f260f48b699502 0x2ef25e8c687033e) (w 0x2a745e882ff1792 0xc0c1878a411112 0xae415e82bf061a 0x2f261f585449483)) (q (w 0x2f4e234840d07f9 0x2c7a5eac687033d 0x11fc48b4bd787a6 0x263e2d8898e97b3) (w 0x2f5e2db85b517ad 0x2f6e2a78a11102d 0x8c25eec48510dd 0x3cc5004bdf8372))) (q (q (w 0x2f861e884ac9403 0x21ba5f1cb110681 0x12f42724be588fe 0x2fa625e84e097cf) (w 0x8c2140c28105b1 0xee25f5c1cd038e 0x16ac5464bed86d2 0x2fbe20683f8951b)) (q (w 0xb724c7c559131d 0xa024b0c1e912c2 0xf6438c428184f2 0x11f43394bf187a2) (w 0x4343734bf388f6 0x19640b4863a97eb 0x19c4227863697ef 0x1d0c227864497f3)))) (q (q (q (w 0x6cc4cb88b497f7 0x16dc5144bfd8182 0x2ffe30486ee9453 0x3006373847d0cb9) (w 0x2872601c44f0fdd 0x4344094a1d8b6e 0x301e08882dc980b 0x23ee47d826705b5)) (q (w 0x302635982fd0d99 0x302e35a82fd0d9d 0x1d12606c4851449 0x303e5f98663090a) (w 0x304631a85590c61 0x2dca609c5590e81 0x9c16e4b73889e 0x305e0868c1582a6))) (q (q (w 0x1af260cc26705c1 0x1ac260dc6d705fa 0x116a60ec6cb05fa 0x16dc2554c1f85fa) (w 0x308e0138a3e9843 0x1ad40b588d51841 0x164238861908ea 0x54c17786590052)) (q (w 0x2622610c41f1112 0x54c6118c258052 0x307c6104c239112 0x222460b8c23183a) (w 0x18644828b4c983f 0xbf402c8bf30cb2 0x116c0a98c1b1816 0x302444485b705de)))))))) (q (q (q (q (q (q (q (w 0x24164448c17183e 0x307e30c82fd0c35 0x2416444810d1209 0x30861258b790c35) (w 0x1a4c3418485169d 0x308e125868d0c2e 0x185a613c9170d15 0x19f402d83cf169a)) (q (w 0x16dc0fa88c9046a 0x1a343498683090a 0x195c6118657120a 0x3082464c9050b6e) (w 0xa45c44b4d8b6e 0x16ac0fb82350b46 0xb8c48286dd0dae 0x245c36a4b898626))) (q (q (w 0x2d3418982e31712 0x1b74367815f090a 0x196c31e8a410dae 0x232648288c905fe) (w 0x2a9c5a6c0651209 0x2d365a688c89713 0x23265a68aa71191 0xbfc31c81031101)) (q (w 0x2a9e46489050c7a 0x2d365ea82ff1725 0xbbc189822b0afd 0x2a9c52088c9120a) (w 0x2a161ec8a849843 0x24e4611c1071191 0x9141248b4d04c2 0x241452082ef0626)))) (q (q (q (w 0xb6a553c8c9154e 0x23241778aa71846 0x23264648c21141a 0x2aba506c0c702a1) (w 0xda42804aa78aae 0x29aa557c5b50b56 0x303c46c4c21888e 0x1a0c17f86ce91b3)) (q (w 0x1b5c17f868c9847 0x30ae3f786169853 0x2dc2616c4b309fd 0x300c6114c2f8a32) (w 0x58c5c54c318d22 0x30a436d8c230c36 0x24142db83130496 0x30ce17f8b891192))) (q (q (w 0x30b261ac2eb061a 0x30b60ed85b50b56 0x30b42a788e10db1 0x7dc22786d50a32) (w 0x2a0461486dd1846 0xa1436d8c3505b6 0xbac61982a904f2 0x2e2446489050b62)) (q (w 0x7d45f548e185fe 0x3032616c0cb0582 0x30b44824c338b6e 0x3032616c8e11192) (w 0x1b6c611865b02c6 0x16dc616831305de 0x1b7417f8b891192 0x9245a64c2d85fe))))) (q (q (q (q (w 0x24144708c2d048a 0x30c21c48e19712 0x185c6188c28985b 0x232448285b70496) (w 0x8d2618cb8911c2 0x30ac61ac1f500b6 0x30a43488c23089e 0x238446489050b6e)) (q (w 0xf7a464cc311712 0x2f42482c39b06b6 0x84410681930332 0xd3c001800c9713) (w 0xf8419083e28007 0xd3e00880e8801b 0x2ae21f0c49f163d 0xfac2a343e38b36))) (q (q (w 0x2c7e085846e9573 0x1a02611c35f09ed 0xd4c3d84c2988f6 0x6c4132435f86be) (w 0x29bc25e84ec9857 0xe0428a44ed8702 0x30de29585b89863 0x195a61cc3811585)) (q (w 0x271c10982110272 0x1a4c2c685170a46 0x13b62768c38938f 0xfe261dc1d50549) (w 0xc8c19e8a790706 0x2ca261ec4bd0d0e 0x271c33c8b8904c6 0x274c2868bd509ee)))) (q (q (q (w 0x1a1c427832d1422 0x64c29149c7897a 0x15342b1841d138e 0x1a04016834107e6) (w 0x213c61e832d0706 0x12f4343802f0a1a 0xc9c561441d89da 0x30f65ed82a2938f)) (q (w 0x65427b8b2904be 0x6c461d84e0987f 0x15a45ea854f04ca 0x271c53c8435187e) (w 0x1a1c0fc81fb0682 0x1454537820909da 0x2224e3c4bd083a 0x89c11088510476))) (q (q (w 0x8433a889f0a6e 0x19f44a081f903f6 0xd4420e851503b6 0x2c440d084ed06ae) (w 0x2b0a20ec4bd138e 0x72c01784f70642 0x10743d884bd09ca 0x271e10b888a89db)) (q (w 0x6640d98b8904c9 0x185c42889ba9713 0x227c4a083810112 0x145420e84e50342) (w 0x19d429584bd09da 0x30ec131888a9877 0xd8c2b4854f1712 0x72c27b832306b6)))))) (q (q (q (q (q (w 0x1a3420e87b109ca 0x148c109820d0332 0x12f4276850d109e 0x13b61be83c2883b) (w 0x2e2633c858f0d25 0x18c34a80210111 0x1ad261dc1bb0392 0x290407548d591aa)) (q (w 0x31061ad84f6987f 0xbdc161845b1539 0x111422486469887 0x194c22387528893) (w 0x113c3214c458892 0x113c31c4c478e46 0x311462387309893 0xf8e23e83e29897))) (q (q (w 0x31362db86710ea6 0x1c2a627c3690ef5 0x8c2628c641088e 0x6cc4594c53804e) (w 0x113c34148b38342 0x200a62ac6390d22 0x312c060895300ca 0x200e62182fb18aa)) (q (w 0x18ec35a844f0d81 0x291a401c2f91006 0x315e0bb89538176 0x1940aa4c598d52) (w 0x316422d80bb02ee 0xbde17c82f71006 0x5f430b8b6b0cad 0x1a225b5c1590302)))) (q (q (q (w 0xcbc0d081b31036 0x19fc05f843b054a 0x1a0c348868d088a 0x290417b8841113e) (w 0x16c42da82fb1006 0x2f5217bc2c3087e 0x2a22401c2f305e2 0x7e4412484180d2)) (q (w 0x2a266298236904b 0x1a24629c41d0d1d 0x7440e5823698b3 0x29fe0ad8a7e98b7) (w 0x29aa463c065118d 0x6bc0cf4c5d8666 0x236262fc4cb097e 0x79a630c47508de))) (q (q (w 0x17f42f685db031e 0x12a4241836f0bf6 0x88c2c6858f165e 0xedc18b83310b72) (w 0x63e1e78499076a 0x10ec07783570031 0xe5e1cb81368663 0x2e4a2f6c1650289)) (q (w 0x14422fdc24d049e 0x3d42f84b2f8736 0xba407a82ce98c7 0x319e04d80f098cb) (w 0xa32634c0570d91 0x168404c82530aae 0x163c174811d059e 0x105c04d8456823b))))) (q (q (q (q (w 0x2026298880898d7 0x2ef2470c8e1151d 0x11246234a8f8572 0xe0e080028893) (w 0x2d820e0c4a51235 0x19454e491b893a 0x2b962508ae4977b 0x27ca282c58d0a09)) (q (w 0x12843fc49f3893e 0x1fe62ba8b428943 0x2c52559c4a51565 0x16645e24b438932) (w 0x29e64628a78978b 0x2c02306c4970c19 0x5b449f4b018b22 0x61e0c385d8927f))) (q (q (w 0x29c22ecc57d14b9 0x129455e4a5d894e 0x2af624e846494e3 0x2b82623c4950959) (w 0x128c21444a5894a 0x14e62d9853895c3 0x63a2d9c571108d 0x1254255418f8a56)) (q (w 0x2b962c68ae4908f 0x1fe2250c2fb0941 0xbfc559449d893a 0x2c9e24c8b268ff3) (w 0x26d25e2c5311789 0x126456349b582f2 0x296e24f8a5a958f 0x29c252ec52914b9)))) (q (q (q (w 0x162c5694a718ade 0x238e2b988e298db 0x2b325b5c17716d5 0x57c3394acd8aea) (w 0x15a42a74c6f8eaa 0x149c1f74c719422 0x31ce23a846e87df 0x156a3d8c3410f61)) (q (w 0x16dc5194c7586fa 0x1c7c1e8863498ef 0x18541e8865e98f3 0x31f617b8c7698f7) (w 0xadc63fc2b3033d 0x320e174886e9903 0x194642c1f90469 0x32262db84a8990f))) (q (q (w 0x322e2db85b10859 0x2a4a646c4af0e45 0x2b9a647c4cb099e 0x2b82648c2b70566) (w 0xccc3b94ae18666 0x9ec1514c938e3e 0x2dbe2d58b6e992b 0x325e1f384b30aa5)) (q (w 0x16c464cc0a314d5 0xac5404c9b85ee 0x138458884f6993b 0xbdc2d8881e993f) (w 0x32861e783b6903f 0x328e38e8a290c65 0x32960ac82f71451 0x1a42653c5b118b9))))))) (q (q (q (q (q (q (w 0x6cc344868d103e 0x207e17d8c431512 0x18c4ed802f0785 0xf3c1ec867d0c2e) (w 0x121425486830792 0x200c34186930cae 0x1a3440f82a90626 0x6b417b82fb0b6e)) (q (w 0x1e1a40fcc431512 0x2d4a654c77309d2 0x1944c84cab80ca 0x2eaa40fc81f1323) (w 0xf4c38789fb93f6 0x16c43ce874b0c4e 0x2a240d981a10b6a 0xf2440f81791886))) (q (q (w 0x188427489fa995b 0x1edc1e783d90c66 0x6842da85b1195a 0x5e46218a890366) (w 0x265a4fdc3c9103e 0x18bc5f8806b1332 0x5e41e489fb0e9e 0x11f464449fb903e)) (q (w 0x12bc3a74cad85ee 0x16dc40f815905ee 0x204c1a24caf93f6 0xbc01583c70f2a) (w 0x2a240d9806b046a 0x16c440d43459886 0x1d2c38783330b6a 0x68417b85b7095e)))) (q (q (q (w 0x207c65789fb02b2 0x310c54483450366 0x32bc6518752995f 0x207c0bc815905ee) (w 0x32744094345868a 0x16dc64680651886 0x207c0ac89fb05ee 0x152c2604345868a)) (q (w 0x32360ac8c7c93f7 0x185c651c7ef0c71 0x323432b817f02fa 0xbdc2db86830d26) (w 0xbec1a2868d103e 0x18640308408868b 0xf241e783d90d5e 0x227c17b85b70952))) (q (q (w 0xbe41a286bd0586 0x4145778a0e903f 0x11ec32c86b302e6 0x207c577c475090a) (w 0xd14161889f0d6a 0x184045481f85f2 0xf241e7803f0d5e 0x18ec3f784a90c32)) (q (w 0xb8c1898a411922 0x310c17b85b7122e 0x227c0b982f90d7a 0x227c57782c3068a) (w 0x323617c83450586 0x31f40ac895317ed 0x207c35d8c8d0cb2 0xbe4161889f0d6a))))) (q (q (q (q (w 0xd143618c43068a 0x5e4565434585f2 0xf64357861900c2 0x207e35a83c9079e) (w 0x1ad457782f71911 0xbe4161889f0d86 0x1abc0338aca92a7 0x1af44a983c9079e)) (q (w 0xb0c44f83110d6a 0x265a17cc34505f2 0x185c310806b1212 0xd1417d824b0622) (w 0xf241ec83cf05f2 0x28c6458722913f 0x263419788931026 0x189c1e9870f1756))) (q (q (w 0x310c17b80650496 0x227c1e482f9068a 0x189c1e9870e9127 0x2af61f58abc92a7) (w 0xbec44f88930d05 0xcfc01788fc9127 0x227e19782f905f6 0xcbc44f842d0cfd)) (q (w 0x16dc2d883c50786 0x1a405182f705f6 0x22cc152489f85f2 0x9241228bd50566) (w 0x310c17d834505f2 0x227c1e2832f1167 0x1a4a44fc2f900d2 0xbdc2db84a908f6)))) (q (q (q (w 0xccc45948fd85f6 0x2f5415989570d12 0xd1417c8249048a 0x150a459cc4305f6) (w 0x94c12f868f121a 0x6cc27282a10966 0x326c19783330d12 0xacc2d885ab1166)) (q (w 0xbe4124824517aa 0x22ce62182fb068a 0xbdc2db80bf1945 0xd1417c824b0c2e) (w 0x1a42565cc4305f6 0x4242894bab89d2 0x1a0432b8c3f0f66 0x22dc0ac816b0c72))) (q (q (w 0x135c25787ef11fa 0x68411484c11756 0xa94344825f04fa 0x16d42d889570546) (w 0x1a1c44982f70b6e 0x2f54159824b0c2e 0xd1417c8249048a 0x2b2c289cc4305f6)) (q (w 0x1a0c17d88b30cfe 0x227e17d889f0cfa 0x19fc2158c9709ad 0x6cc34484e91596) (w 0xa8c15080a30342 0x16dc2da85b104be 0x9145ea82b305ee 0x310c1a282f90492)))))) (q (q (q (q (q (w 0x22ce17d86830d22 0x1a0405f83fb1145 0x1fbc47e84750c72 0x224c17b85b70952) (w 0xbec3418c430c2e 0x92c44f88df001a 0x1a02451c2f9068a 0x23f445b84750f8a)) (q (w 0xfec27484d70952 0xa9428986890342 0x16d42d888a312ae 0xacc44982f70b6e) (w 0x310c124824517aa 0x3417d86830d22 0xd14125889f11be 0x1ed4344451385f2))) (q (q (w 0xa842ab81b31127 0x1a44289825f1166 0x9145ea82b305ee 0xbec1a282f90492) (w 0x213c29145139886 0x16c42c0489f8a1a 0x1d940cf48a385ee 0x73412282b31167)) (q (w 0x23f65f184e4839b 0xbe41a281cd1885 0x2b2e1c087d4839b 0x2eae261854b08e5) (w 0x43c5f1c31102a5 0xd1428982f900ca 0x1cd448d872297ef 0x1fbc3a94c3f8ea2)))) (q (q (q (w 0x92c31982f70b6e 0x2ec32982f9068a 0x1eba63ec5131886 0xd9c5fe843911be) (w 0xfac07c897d0e62 0x5dc626867107ce 0x1d0c12582a502e6 0x1e0c289875317ee)) (q (w 0x9143b2819f04be 0xa8c1a282f90492 0x5540e68c4318fa 0x31f428982f900ca) (w 0xa941168154839b 0xd14621830d0622 0x1d424bec51305f2 0x154c32886310fde))) (q (q (w 0x16d426b84b30a7e 0x68412585130176 0x310c14f82f9068a 0x28c2d8842b07ce) (w 0x155c17b85b712fa 0x1d2a29fc1cd1146 0x14fc315864b0fde 0x6cc12585130176)) (q (w 0x25f462182f9068a 0x1e7229fc2f70b6e 0x13a4315864b0fde 0x73417b85b70a7e) (w 0x6cc12585130176 0x310c4be82f9068a 0x190c3f78722839b 0xbdc2db81cd0c46))))) (q (q (q (q (w 0x310c4be80c10176 0xd1417c824b0a26 0x1cbc2ac8732839b 0x8e40158be28a7f) (w 0x144c17c834500ca 0x130c64f41cd839a 0x67c15982a104be 0x9243af81b314b2)) (q (w 0xbe41a28c43048a 0xc440aa4513839a 0x144c01687d50182 0x310c1a282f900d6) (w 0xdfc50e873e8aa7 0x5cc3ea874f0cda 0x154c409815302b2 0x73462182f700d6))) (q (q (w 0x1d3a17bc2f90a26 0x92c3178153194a 0xd1417c82f70e32 0xf446564513839a) (w 0xbe403285128aa7 0x18bc2a9874e8a27 0x1cfc17b87190496 0x144c080866d021e)) (q (w 0x1a340e6834505f2 0x6a0e6c2fb039a 0xbac0cf42f786c6 0xbac44342f985da) (w 0xd1605f82a285f7 0x12fa289c26317b5 0x2c742a9cc710362 0x71458e48a384c6)))) (q (q (q (w 0x132c640497d967e 0x1d8c2ac8768943b 0x2fde0cf8be38eca 0x67a5fec4cb033d) (w 0x15643be4c4384ba 0x27cc3ba4c4d8f02 0x1e0439f87190cda 0x16ac4264c7d8d1a)) (q (w 0xbfc366484d8b62 0x24343474c818d02 0x322e01682dc9913 0x2da2646c1f716d1) (w 0xc444644c918622 0xc244644c97953a 0x325c54e888916d2 0x326e1fb854c992f))) (q (w 0x11c2651c485164d 0x7d464b4ca58216 0xbea64bca9d1112 0x93c1268bd51886) (w 0x16dc5a74cad8d0e 0x169f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(1,1188999232510689289),(2,67959012582317134502898406325194252306),(6,14027440272),(9,954875282531164297),(80,534854176828936409132123234440),(102,8966185102140568354862),(142,31240590312484671468248254063212470298),(195,19949416053143706691321862),(199,1393957206962846245367628086171025980195725326),(200,14315123789751604543522),(212,10847144907794660253702),(213,10847144912192706764806),(224,396364601467789343),(230,516155),(240,95),(242,1342104577880981547),(243,1342130966965354539),(301,11289920815357093109778),(313,4612235508163488981045),(314,170161456621576387110593497139729249402946),(320,102816753819818),(323,14832607381),(354,302090619030650835145106874395),(363,95663820357678),(379,128104380170377),(380,125357010673832),(381,12550840498),(399,14794739153262386675778),(408,534855083523247076908274466960),(410,12027736546106405347334),(411,12027736550504451858438),(418,968375087236792473),(423,65289410570967669760229521),(426,128108541436054),(431,1094503917571219657),(437,1035927976296177703),(438,129207784571087),(439,1486246157188956235),(451,133055739773139),(455,8523422700980582056135),(459,66498484158208914712928410),(478,113812742340767),(496,4058765631409378418702),(497,3579091738697908314141),(503,544997684231815238),(512,995409880751382670),(516,129206576603278),(526,1094503917570736158),(548,117657945710681),(557,12215115830),(563,8523413693780991590574),(565,102815008735374),(583,14832844956),(584,4169401061505165950993),(590,517963990832963654),(592,409860003831472142),(594,3210012709596625575950),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,15705358563),(608,16242229475),(609,16242262243),(610,16443482301),(618,8929206034605851328662),(620,35667370430758767548620847),(629,64987400652649227045126286),(630,1058466322915647630),(631,8412701700842472407194),(634,15638249672),(635,15638003880),(638,563012083009732682),(642,4612095880082298912797),(647,119309226336310),(649,1094498966815842487),(655,15906717900),(656,15906717868),(657,15906472108),(668,2535603294400293739227754827317336),(671,1089988765688963158),(676,102816283861146),(681,73450877442072918235619495),(685,8412701699742960402574),(686,128658095792295),(688,129206576603281),(690,16443654356),(691,16443654324),(692,16443408564),(703,103366643761309),(707,4612217503662664564767),(724,36574359866791184122036249),(727,584376614251204040031496110220),(729,571996609764109536384279568406),(733,1751936541212688390),(734,133053592060083),(735,282282369181081190045405478946),(736,1823994135250616326),(737,1842008533760098310),(738,15089887040847405711394),(740,3252489),(742,3252551),(743,11548112178695171801122),(744,113811198918822),(746,3350823),(748,544999332425162777),(749,3350827),(750,14352080331592878678034),(751,1382641371768307718),(752,3350835),(753,14362271840),(756,391843406298734618),(757,247613398103517356855681761286),(758,29319919392780835954499598),(759,14942313105852063088706),(760,4612167936026263920666),(761,15052993570294320398402),(763,508960089509019662),(764,1094498968359354550),(765,819754100107386934),(767,102816283877533),(768,414381198463688735),(769,396364600662482975),(772,4464621029226963206169),(773,1026942225639629000),(774,436896997308817433),(775,114363102478495),(776,1035927981598662798),(842,1035927981598785678),(964,1094495120471548102),(965,783705507583754289),(966,4169387543009098809414),(967,508960089509019718),(968,126457662546031),(969,125359158403281),(970,113813011112078),(971,1040450275608510671),(972,15436464239),(973,33247747651866065744683025),(974,126451421356128),(975,126454038577241),(976,69518842983037269615321177),(977,10201464921),(978,114363102478507),(979,1058459725644046478),(980,1058459725644292241),(981,103366643826715),(982,837722313356206107),(983,119311240405144),(984,73450914556265487358607560),(985,1026940026482163865),(986,544999334170386520),(987,1035907085978312785),(988,711647912471961630),(989,1035928531555958934),(990,4501537040870480265278),(991,4501550551669362376766),(992,6161744005855139651682),(993,455617249380839685924370309218),(994,1058466873409683663),(995,1040456873416392902),(996,1094495670428688586),(997,8523422700980246069390),(998,8412692695292820635790),(999,1040449725382910150),(1000,1026937277300465809),(1001,1062978719843983530),(1002,1035945575932575886),(1003,1058448728514674830),(1004,33249260347934903160397866),(1005,1094477526137757846),(1006,69823399114994985435070496),(1007,69518547749554900511162400),(1008,6309281903255759478822),(1009,1094478076094898346),(1010,981870488190722141),(1011,34564126641378030866406233537574592534),(1012,8670739917045080899614),(1013,833232459436818520),(1014,101167351095319),(1015,4169401061505165893649),(1016,128657491705979),(1017,15436791927),(1018,15435948139),(1019,126458401571015),(1020,391843406298734606),(1021,117659422089262),(1022,1058448728716075162),(1023,14362787959),(1024,15436529783),(1025,851272699154243614),(1026,1040451924875935951),(1027,1058470169796755610),(1028,3947882487389555646478),(1029,460566288716981280709896552462),(1030,4464548966684452061216),(1031,1044962121573064870),(1032,8670992151613790937178),(1033,968374535870169230),(1034,1094498968695120022),(1035,16443408569),(1036,118211527385238),(1037,36574359983911165934223398),(1038,4464621031426389229606),(1039,783713753920839726),(1040,544997684231733304),(1041,129758144053391),(1042,129758144102575),(1043,28412044404924499361996814),(1044,436879402505281550),(1045,102266998014131),(1046,7490080713748104462364),(1047,1044962122311065775),(1048,125356742115481),(1049,968361891486441614),(1050,995348850271780944),(1051,5903674260600472125494),(1052,932341340871843994),(1053,534855082268607234828854222862),(1054,87420771991598),(1055,292172589798517293947684085782),(1056,968388282986971311),(1057,119859250683962),(1058,86322065391674),(1059,436899747497443360),(1060,1040449725382910154),(1061,1040455773166624934),(1062,4280162597888548397106),(1063,129207784546474),(1064,927828394320977935),(1065,8929210537655118815386),(1066,6862837375892594237487),(1067,6604483851631446155290),(1068,8322474071),(1069,14362312823),(1070,113261912449102),(1071,963870386419589150),(1072,96768768712846),(1073,117659958714422),(1074,4169243410226689130510),(1075,113810192195738),(1076,113812004143263),(1077,125356406612143),(1078,98967925784622),(1079,563016481593065532),(1080,963869287847886934),(1081,14315123807345938333762),(1082,98967590600828),(1083,117660227395642),(1084,117658348347422),(1085,100066162303006),(1086,113260301770782),(1087,129206509420686),(1088,96218006151322),(1089,10671595662),(1090,16309330098),(1091,12617998514),(1092,100067236364351),(1093,1040455772025569454),(1094,96217939001494),(1095,102816082550934),(1096,1062978718233223343),(1097,69519064343967803934179358),(1098,12214788192),(1099,1094504467595583658),(1100,436899747228942368),(1101,968388282987126926),(1102,13960339654),(1103,129207784276138),(1104,15369683063),(1105,73450877460089516103991465),(1106,128653464559646),(1107,1044962120432017583),(1108,1040432130981970062),(1109,1035941174596984862),(1110,1053955573106466846),(1111,4612217506412718964798),(1112,102816082608270),(1113,98967590600824),(1114,1035946125889749142),(1115,8929278060856559296542),(1116,1053905541636317280),(1117,1094498968963571890),(1118,116560246309013),(1119,1094498968963571893),(1120,66196252509633430609363084),(1121,981870487116439579),(1122,16309330130),(1123,102816149790879),(1124,102816552321087),(1125,4058499894839288782862),(1126,15704383591),(1127,102816619602090),(1128,977394931881607310),(1129,15704899695),(1130,117659421843502),(1131,128654538301536),(1132,14631010397),(1133,129206173802669),(1134,15906513068),(1135,14295900304),(1136,100066296061983),(1137,517972787932676158),(1138,101717040799896),(1139,36876480528639309231087642),(1140,792727553399988360),(1141,968361341596418201),(1142,8486484158686758821927),(1143,7785075503138941591650),(1144,544999333096251417),(1145,4612235521361185693788),(1146,36876591452328370553446455),(1147,28412671625756449282711574),(1148,113812742193233),(1149,8929070911222122463386),(1150,1040455773099507878),(1151,6826015962937036996744),(1152,292188609688972200265315115030),(1153,33249407921889691792883726),(1154,130307765969102),(1155,2028404386284037923462673126932486),(1156,111611168940174),(1157,1049405241550602296),(1158,86869271273502),(1159,119309092487317),(1160,119308287082633),(1161,118211393167510),(1162,4612231017210325721117),(1163,563012083009683516),(1164,37783433413511580656222258),(1165,517963990832963606),(1166,121510196510876),(1167,8523422703179806687439),(1168,837765196256469035),(1169,102816283893914),(1170,6161707950666083065898),(1171,8412701699742960443534),(1172,36876185380734129878220847),(1173,990912328639144095),(1174,111612981035162),(1175,37783396506510983275405337),(1176,33249260347934903093248014),(1177,8966135553749580988598),(1178,129207784259739),(1179,15772434587),(1180,1089973926376104090),(1181,725166957623975991),(1182,1058466322848465038),(1183,4464621025928092524561),(1184,15772434575),(1185,62871706577752443885592712),(1186,7600896314770914394139),(1187,33249260347934903160397838),(1188,120410080493661),(1189,102816082567322),(1190,1058448728581857422),(1191,35667554709024130099240998),(1192,34156212967058508525912081),(1193,927820695659610193),(1194,36876591447815424003498039),(1195,1040432681274695830),(1196,120410617757855),(1197,4464643520833666670617),(1198,33248374904215516744040465),(1199,8080642289268698595479),(1200,842269349196808334),(1201,96218677321870),(1202,96218408771726),(1203,7785075503138874343474),(1204,7895931630504640978999),(1205,4612231017210728341529),(1206,6161743979463571816470),(1207,6604465837232668205094),(1208,837756402579406875),(1209,129205167079578),(1210,129207784661194),(1211,981902378725728346),(1212,4219251282054298898613384639799311),(1213,71032730596354846301478982),(1214,73450729886136926427553966),(1215,1058466323049865370),(1216,7416487435123968778406),(1217,1040449725315416223),(1218,1103448437078949944),(1219,33249407921889691860066342),(1220,1094495120404332698),(1221,1040449725315760270),(1222,13960339611),(1223,37783396492999085888364600),(1224,96768768606367),(1225,1026942225639637192),(1226,68916926147303825078444182),(1227,936862535503962271),(1228,111612242813070),(1229,118211594494102),(1230,120410617782426),(1231,1026942225236975816),(1232,4612231018861204144184),(1233,35667370430758769427669039),(1234,120960977617099),(1235,14765744338),(1236,129205234262173),(1237,8486475169637500305608),(1238,1089968428347703312),(1239,129204361674894),(1240,1089970077414260850),(1241,932356186829086879),(1242,7674746342010023714956),(1243,779210707002671252),(1244,87971601793169),(1245,34156212967058508257304590),(1246,1094503914618151066),(1247,102815948423322),(1248,129758144315579),(1249,837768498281513018),(1250,36876296263881447094837295),(1251,1040455772025569327),(1252,986391134678106271),(1253,981886985562701887),(1254,119311374598343),(1255,113812742299790),(1256,1094495120471548054),(1257,133605831188693),(1258,36875595084923771172503583),(1259,1058466322915647686),(1260,6715398548333900587023),(1261,96218677125262),(1262,5718914035301942026262),(1263,36558212023970648495807031495010541593),(1264,1094498968359362743),(1265,133056142303399),(1266,4501550552769343766590),(1267,127007620407462),(1268,114363102503054),(1269,109412682498185),(1270,109413823348873),(1271,3468397745861227175958),(1272,3357699264821437128733),(1273,4612167953620597465117),(1274,134702725243050),(1275,3468253615829677219862),(1276,4464643547774855872537),(1277,126459072635059),(1278,70427603630808318149271692),(1279,1040449725517127830),(1280,698126668229468234),(1281,4501550550020094935102),(1282,3357699267022003896351),(1283,716156463458951310),(1284,968387730009694353),(1285,1099011914909311159),(1286,7896026206651471315096),(1287,986376289995956366),(1288,133605831123122),(1289,16443408573),(1290,28413114347605971907616790),(1291,33249039131134402605867025),(1292,28412671625748202878320657),(1293,4353823445353052389407),(1294,124806986391724),(1295,4949509648649100976788615798947899),(1296,133053592027315),(1297,3579091737048439660576),(1298,4464548966684787212313),(1299,563003285842886688),(1300,3579064710501799034897),(1301,995348850271780896),(1302,8929066404873313271962),(1303,36875705900513246224801823),(1304,113810125045910),(1305,4612122919274195189789),(1306,4612122919274195181597),(1307,4612217503662866128958),(1308,1040450275608436886),(1309,133606502392039),(1310,4612217503662865891387),(1311,1089973926376063130),(1312,12416393279),(1313,87971601801366),(1314,1067482319471370412),(1315,10738720918),(1316,6715330998190666883126),(1317,113813011087519),(1318,5276192177532912787478),(1319,941305654743367712),(1320,1094503917571096746),(1321,409860003831472150),(1322,941364485729558681),(1323,941305654743367768),(1324,129204361674911),(1325,531483586009358398),(1326,508950193568473105),(1327,102266258841655),(1328,8486331036855090659496),(1329,8486466158589753508040),(1330,4169401061505434378257),(1331,69521204589668203077492895),(1332,8597223195222067519686),(1333,4353868498943659786262),(1334,8486331036855292018862),(1335,1094504467595583690),(1336,544983389170819097),(1337,100617260703910),(1338,3579091739248066535449),(1339,8560329705974331457736),(1340,133605831114962),(1341,8966176092744169717970),(1342,8486475169637231820950),(1343,28412044404923949471973401),(1344,96768768688283),(1345,8486285967319685120062),(1346,37783101264018667076845585),(1347,120410617757883),(1348,11812593830),(1349,3468402267055859392541),(1350,34760196396652087761952794),(1351,101716369547318),(1352,37782879889577884168896591),(1353,15839617250),(1354,102815075917974),(1355,842273746370945177),(1356,103366643761311),(1357,3578947591070816616470),(1358,102266796490815),(1359,4501442453732627988506),(1360,4501501001627026833463),(1361,103916332564659),(1362,4612217502013598588990),(1363,133602609111123),(1364,990879889623326868),(1365,1094491271777910962),(1366,133603280773303),(1367,3984978655114472972330),(1368,4501550550019490693175),(1369,3210012722241076453390),(1370,544759810328046210047707144214),(1371,4501523528421726470199),(1372,36876591447815424607707186),(1373,8486466158589753516232),(1374,4501523517975896342554),(1375,5571340082712265613338),(1376,129207784677578),(1377,1094503917571113162),(1378,1058470171944542412),(1379,4501537040870077489214),(1380,1058466873409659034),(1381,1058472370632253582),(1382,4243246591742388658238),(1383,4612231017211601076286),(1384,8929061902373466046630),(1385,4501537040870748700734),(1386,6604483882421463040082),(1387,4243246589543365197883),(1388,120407261962382),(1389,3948026620171965292614),(1390,87971601694743),(1391,129207382007995),(1392,4353895520541424107599),(1393,698105774689484831),(1394,562999986703556637),(1395,810743601982406702),(1396,129205167038618),(1397,8929264583050610270409),(1398,563016481593196636),(1399,6420183078717662928942),(1400,35893516906349038996672578884435828810),(1401,8929206035155875692742),(1402,129207784562769),(1403,222108463186019),(1404,120960977551517),(1405,1026924630433398941),(1406,1226685282260015467361762109561884892551757890),(1407,129207382007965),(1408,4612231017211802509404),(1409,7785075503138941591602),(1410,1094495120404332701),(1411,70124486732194071539032209),(1412,534854176828931903333271257224),(1413,129207784521915),(1414,4464621029226963197977),(1415,4612231018861204144216),(1416,127008761258150),(1417,1058466873409667279),(1418,4169401061505166336032),(1419,9039940540592490430638),(1420,5571340082712265613326),(1421,8486331036854822174870),(1422,1094477526137757862),(1423,990912328639144093),(1424,4612122919273658318877),(1425,1026942225773822109),(1426,986376289995956369),(1427,508960090381475872),(1428,8560329705972183711912),(1429,8929260061856581927062),(1430,977334451762233376),(1431,1058460825156141226),(1432,8929282601847367581903),(1433,15620234283016632912183898308027228174),(1434,8929070911221921120426),(1435,65288783422205408773849233),(1436,4612122917623988445215),(1437,8929061902373466046614),(1438,53199119357155448965939336),(1439,73450729886136926427529384),(1440,1044962122311327951),(1441,508960090113040416),(1442,1058466323519676623),(1443,113813011087505),(1444,1103511116020621519),(1445,8966135553749446967503),(1446,6715425585332479049791),(1447,4169401060403976577041),(1448,127008023118031),(1449,87971601817742),(1450,1040456873416532166),(1451,8412701696994047139994),(1452,1058472920455176334),(1453,7342335626572550955106),(1454,1067478470241165512),(1455,3529537925511141810234006117400608),(1456,4243174525351855054870),(1457,8486466111304243068990),(1458,6678442016945235722380),(1459,972895731106570441),(1460,846779546095444138),(1461,48664909506187461743329310),(1462,8375353294700285845542),(1463,4612208489314705178653),(1464,563013732343996476),(1465,37783396492990287110930457),(1466,932333094467453073),(1467,6309335972843594014818),(1468,4169401061505434386449),(1469,8966176092744169619654),(1470,134706080940236),(1471,436899747228549145),(1472,87971601817745),(1473,66196141802114401211973664),(1474,103366643802266),(1475,927841585306673206),(1476,102265185591326),(1477,36574175444404033942659089),(1478,123615100291544634567647238),(1479,851283146058317978),(1480,102816485294234),(1481,819754099772031030),(1482,986391685037899933),(1483,124807925784691),(1484,4169401061505165942801),(1485,56221765636780341953028118),(1486,133605831155925),(1487,113261912383542),(1488,4612185971318447603792),(1489,1058449279075868826),(1490,1094503917571219669),(1491,113813011087535),(1492,12214255646),(1493,8634098664021563957402),(1494,1094478076094881962),(1495,62871485144761566481203340),(1496,851280396406726710),(1497,553996086655254608),(1498,508960090381549647),(1499,1040428282691272873),(1500,4612167953619255418909),(1501,36876185524866912287842330),(1502,837769597994262591),(1503,3357586662186302021646),(1504,8523422699330979070151),(1505,5829873742162616893457),(1506,486447590205251631),(1507,6161707950666083065870),(1508,36876591452328370083913778),(1509,95667176079409),(1510,125908511481958),(1511,121510062260368),(1512,465521978694990563564387024926),(1513,133055739748507),(1514,810742502202261534),(1515,34156102417216049057505294),(1516,4612194984015260254237),(1517,133605830893746),(1518,4612231017210728382493),(1519,8486322025807343861928),(1520,3579091739247462580241),(1521,16242221173),(1522,4612231017210325729309),(1523,1094503917571063974),(1524,1094503917638443174),(1525,101716571013289),(1526,33249408066022474202529806),(1527,121510666354899),(1528,113256207884305),(1529,85768417288283),(1530,87421577068602),(1531,1089970077414260853),(1532,702645111263797276),(1533,981868288160776281),(1534,124806650757288),(1535,56219515188070186161209369),(1536,837755298839748666),(1537,4464621025928226742289),(1538,968376736504078478),(1539,986391685037899935),(1540,981884786002575423),(1541,100067235856447),(1542,37783396411923842470223897),(1543,119857237205085),(1544,1089950282781990928),(1545,8929205985121787617370),(1546,846779545021571226),(1547,103366643679391),(1548,8929066404873380380826),(1549,100067235987519),(1550,963870387493060671),(1551,819750799357239312),(1552,4353868498392762753046),(1553,15638143144),(1554,1094495120403939471),(1555,70727990181595180941410334),(1556,8043492053604476100638),(1557,8523233530552564129959),(1558,7969961829223346978968),(1559,4612208498113751015484),(1560,129207784562858),(1561,37783396411906800039993369),(1562,102816149790865),(1563,4501537040869876023343),(1564,1094503917571137740),(1565,569515289851666685586983674001),(1566,1094498966547349654),(1567,8929206034048377094166),(1568,15638077608),(1569,8412557571359201657000),(1570,10201276503),(1571,436899747497377824),(1572,5829855740962542395422),(1573,14362542169),(1574,133049028092016),(1575,1053910488633172043),(1576,7896134288640320413774),(1577,1058472916629209118),(1578,86871619870750),(1579,12282224793),(1580,1058432781501906974),(1581,128104850071694),(1582,35667112144808293027143702),(1583,8634098642579275219111),(1584,115459191160925),(1585,4612167936026263937053),(1586,37783433147766762685849629),(1587,65288783476248604570755208),(1588,7600878243190485016591),(1589,977391082450165909),(1590,4612217505313006010430),(1591,85770228736031),(1592,133605830852786),(1593,120410617364573),(1594,8670996655768945770638),(1595,4612122915973982584861),(1596,927820696397815889),(1597,7600761199081552486428),(1598,8634058124475139063920),(1599,1026922432148373672),(1600,981884784928833599),(1601,4612231017210392829981),(1602,129204428857486),(1603,129204428857503),(1604,133051511119902),(1605,111613048217770),(1606,1058449279075877039),(1607,1925349),(1608,846779546028294305),(1609,1035941172315086919),(1610,851281496925184150),(1611,12215107647),(1612,5571448188348534546502),(1613,1099011914909573335),(1614,11812593819),(1615,127008760987814),(1616,34156213124710336490422286),(1617,4612194978516896579613),(1618,990912328102273181),(1619,31133418919791602168225814),(1620,126452159619177),(1621,96218006151325),(1622,6899906539616564551710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c33f80bf01dd 0xbac3488bd5088a 0x32b421f831305da 0x12b42548159195f) (w 0x29040e686790b6e 0x2340078bd49963 0xc4c02e82ed05d6 0x32ba659c159195a)) (q (w 0x19e464b85b716d6 0x32cc2558a41039a 0x32c41e483cf0cfa 0x325c2db8b4f0c2e) (w 0x18e452081cd0cf2 0xe0c5434caf8d06 0x32be657868c9963 0x98c3458b010d1d))) (q (q (w 0x1a3444389a90d22 0x73433c8c9705de 0x310a657ccaf0cae 0x12aa659c24d049e) (w 0x32d606585b718aa 0x32c0b48c5518ed 0x32de65786830cae 0x32dc65cc2ef0afd)) (q (w 0x2f5265bc1cd0cf2 0x325c15982b703de 0xc4a65dc1cd0cf2 0x195c1778cbb195a) (w 0x5640b681690c2e 0x32d40e68679192e 0x32b63418caf196e 0xb72657cc4b0955)))) (q (q (q (w 0x329432b4cb5804a 0x11ec24283670d02 0x1464656850108ea 0x16d42d586830d26) (w 0x329634681cd0cf2 0x10e421e83531325 0x242e48584e0996f 0x32b42428cb90cad)) (q (w 0x32b60e686790d06 0x31c263bc16918ed 0x15646174cb996da 0x227c106850c985f) (w 0x32f612186169977 0x2c02656ccad0d25 0x74464f4cbf88fe 0x31ce1f38c729983))) (q (q (w 0xa8c15281b11885 0x1a2c0ed8ca49987 0x32b40e6867903f6 0x32b60d888fc994b) (w 0x2f9434088ef150d 0x162c34788b7121a 0x7ec017868b1146 0x1a24348856d0d26)) (q (w 0xbbc32b82e30362 0xbb41758bd5056e 0x118455385a0916f 0x2a9e0f08a3691df) (w 0x14d42b68693194a 0x6c434481ad0cea 0xbac5ea81130d02 0x1a4445b82e105da))))) (q (q (q (q (w 0xbac5ea82b70542 0x2edc33a48b785da 0x21bc3484be58d12 0x1a3c3418485198b) (w 0x195c17188b704c6 0x2f9245bc69305de 0x2294293852b0fd2 0x2eda5f2c3070d1a)) (q (w 0x149c3444cc78492 0x2f541618be49993 0x19f25f2c2ed05d6 0xdf45314ccb8666) (w 0x185c61d8980999b 0xf241ec8ccd13ae 0x16345d9868b0d02 0x107c34686930b16))) (q (q (w 0x15ec65285b9088a 0x2a1a61dc6770d12 0x1a2c340837d07ee 0x15ec2dc858b0b1a) (w 0x19fc652886f0d1e 0xbb41758bd51876 0xc1c18186770d12 0xbbc32b84850d22)) (q (w 0x32c261dc2e30d26 0x1a04222867f07ee 0x1a2c2dc858d1766 0x30ec33e83cf18da) (w 0x15ec348886f0d1e 0x19dc1718ca50d12 0x1a0c24281e1116e 0x2f9417786570d26)))) (q (q (q (w 0x10743454c3b8d1a 0x16242c58ccd8d1e 0x121420e8c26999f 0x309c55b868e984f) (w 0x2f943468c3b199e 0xb8c65281e10d06 0x19dc34982ef0cae 0x7dc66348b7916e)) (q (w 0x2f962c48542956f 0x2fae1408beb17f9 0x309e015802f1311 0x30ee0e688c90c7d) (w 0x67a668c02908e5 0x1d6c0cf4cd38c92 0x335e02684a099ab 0xadc66ccbfd18e1))) (q (q (w 0x3376389819e99b7 0x337e38a81a70d91 0x268a670c1cd05a1 0x338e29884b50af6) (w 0x339629a85310ed5 0x339e16b81cd0d55 0x2022674c0f50cc5 0x7344944ceb839a)) (q (w 0x78c298850099db 0x16641684cef8b32 0x73417e86c485a3 0x239e2ca88e699e3) (w 0x1802674c0ff19d1 0x76c1184cf386d2 0x16542c886ec99eb 0x2e4054864299ef)))))) (q (q (q (q (q (w 0x9642bb829299f3 0x5ac0b4861299f7 0x7342bb894e99fb 0x253e0e6894e99ff) (w 0x340607c80ff0cad 0x33e431e80ab0d95 0x5840b1862699f3 0x34160e682229a07)) (q (w 0x67a683c749033d 0x12c6824d098eae 0x342e49282a09a0b 0x17b2512ca250c99) (w 0x34122f6c0ff0096 0x11ba682c53103c6 0x34361fb899d196e 0x343e1a883590f11))) (q (q (w 0x28f2688c4a70771 0x7341674d13839a 0x34562c78754859f 0x7ec28a89fb05c1) (w 0x1d524fdca870226 0x27ec68bc74d0b16 0x345668a86e709a6 0x346639a858d0ea9)) (q (w 0xe0c3a64d159a2a 0x1d542c6858b0e6a 0x7c43f14d159a2a 0xc0c1598cdb1a37) (w 0x347e0d385a89a3b 0x1ff416c83071501 0x95c14b4d2183ee 0xe8e1d1852284af)))) (q (q (q (w 0x232a691c0570e1d 0x1592465c53700ae 0x1042454d25882a 0x1d42693c1350262) (w 0x3292694c755115e 0x7342dc4d2b8602 0x34be0f085b89a5b 0x16be013801d0b5d)) (q (w 0x202436a81a70ed5 0x14c438b4d31844a 0x14645e24d338a6e 0xb6414c82309a6b) (w 0xbb40f787e29a6f 0x34ee29589469a73 0x34f60e688c90dc1 0xeda69fc2630aa1))) (q (q (w 0x22a6a0c3330a66 0x4da6a1c213041a 0x12c0a24d4588ea 0x12826a4c0ff1a8f) (w 0x228c59f4d4b808a 0x1b8c289826305f6 0x353610b81cd183a 0x29b65ed8a6d18e1)) (q (w 0x76c27d85150e55 0x88227dc3670966 0x69c10b8c1d0a6a 0x25bc6384d4f8d96) (w 0x8fc2e2826d0556 0x1a6c3928d4f0482 0x15ec0d38217183a 0x26e24b7c7310d96))))) (q (q (q (q (w 0x1640aa4d4f821a 0x1b8c1318a6c9aa3 0x1ccc2c4858f0e5e 0x15642af85be94db) (w 0x354e1c185148b7f 0x163c39086e303ee 0x17ba6aac7330b1a 0x17c5a945ef8902)) (q (w 0x149c2698b629aaf 0x79a6acc1e10e5a 0x25bc0ed889f03fe 0x176c6aa86b114da) (w 0x163c39784bb0c0e 0x12cc3998d590b12 0x25be396872b09a6 0x227c65d821116d1))) (q (q (w 0x14fa6acc1f70a1a 0x305a6adc5571416 0x5dc151815105aa 0x1ed41548c4b0176) (w 0x13a426987f30b06 0x2c943304d5d8e62 0x2c9623d84850e42 0x30746958d5b1ab9)) (q (w 0x1b8c3988d590d62 0x1cac396896f039a 0x784636496f8966 0x1fcc6afc7331abb) (w 0x3586396896f09a6 0x312c64b81771191 0x1fcc2c188211ab6 0x13a40e686e309a6)))) (q (q (q (w 0x27d2410c72d0e62 0x282c1318c7103ea 0x325c4b488c89ac7 0x7343718d630d96) (w 0x35846a686b11042 0x25bc27c84b50e5e 0x34ba410c4d30966 0x12042f949698a4e)) (q (w 0x76c44f496f8906 0x7e444f4d4d83fe 0x7fe2e281ff1ac3 0x8826b1c1fb113d) (w 0x7ec4fa41e783ce 0x27d6505826318e2 0x17ba511c44d1445 0x97c43845ef8906))) (q (q (w 0x359e0d98a889acb 0x33026b4c8210e52 0x20be6b3882f0366 0x88411180070355) (w 0x138462d8c9e8357 0x208439489411983 0x6646b04d6b8966 0xa44397825318e2)) (q (w 0x6840d986cb129e 0x1ac4292872b1ad6 0x1ccc2c785b90a56 0x2084394872d03c2) (w 0xaac0ff494f8966 0x35ac0d986cb055a 0x12dc3588607129e 0x16e4292852b0e56))))))) (q (q (q (q (q (q (w 0x1ca4259869b0e4a 0x1cc439681e11042 0x17120ffc7330b1e 0x1672156c2ad0556) (w 0x15c33f494f8bde 0x35ae0c98d629ac3 0x12cc4108729193e 0x634049825a9adb)) (q (w 0x6840f38291052a 0x1cbc4fa86cb1ada 0x1ccc0f085b90b12 0x12dc30385e10bb6) (w 0x3564358852b1042 0x12cc0ff86e30e56 0x357c39640938e5a 0xab46a68220831b))) (q (q (w 0x27d46b686cb0342 0x1c942dc85890e5e 0x1cc439981e10d36 0x208425b86070126) (w 0x1cac6ac86b10a56 0x12cc0ff86e3031a 0x35340f340938e5a 0x6ac358418d8442)) (q (w 0x74444f8d6903b6 0x138464f8193037a 0x1ffc2d687290966 0x12e430385d50ae2) (w 0x208439880930ad6 0x1c2c0ab8d6083cf 0x31c414f8381005a 0x11428a889f0332)))) (q (q (q (w 0x1ac4110822503b6 0x12cc0f381a10366 0x1ffc2d688210e52 0x1cc4049856b0e5e) (w 0x1ac40f181aa83cf 0x7544518d690dc6 0x327c0ca81bd03a2 0x16b439484b309c2)) (q (w 0x175439785710ffe 0x24c2b584b90c0e 0x6ae39588210e62 0x2784467840f0ad1) (w 0x76c0f186e31416 0x6840d986b10442 0x208439484b30356 0x15ac39787ff0b5a))) (q (q (w 0x79c39587310126 0x35640ff86e28127 0x1494295872b0d62 0x6ae39684b30b5a) (w 0x94c14881a11215 0x17142df826d18e2 0x1ac43658241047e 0x1cbc6ac860713ea)) (q (w 0x1624371872b096e 0x1c942dc81ff0b16 0x208439484b30d36 0x1cc4396873303c2) (w 0x1c2a0f3c1ab0126 0x86c2fb872b1862 0xb340ed84fb03c6 0x94c13186e305ca))))) (q (q (q (q (w 0x8fc2e2826d18e2 0x35a430386b10482 0x1ffc2b5872f0972 0x12cc34d87250b4a) (w 0x1cb439987231042 0x86e049823b0e62 0x1ac4365823f0559 0x1cbc6ac89f50c0e)) (q (w 0x1624371872b096e 0x16e40ff81e70b16 0x12cc34d87250436 0x1cb439981e11042) (w 0x24e0d580930e62 0x6ae2f7844d0b01 0x253a0f3c4b31525 0xb5415141ff89e2))) (q (q (w 0x2c942ce421b982e 0x167211fc62302f2 0x16ac39286f90356 0x12dc30287330b62) (w 0x1c8c0f385171042 0x356460e87311ab6 0x24c0e686e30e56 0x1c9437c81ff0966)) (q (w 0x12dc30287330b56 0x1c8c0f385171042 0x356460e87311ab6 0x24c0e686e30e56) (w 0x300c31141ab8966 0x5dc0bc81e78c86 0x1b8c2db8c971192 0x86c41b41ff839a)))) (q (q (q (w 0x1b8c52081770176 0x8fa10dc28f039a 0x34ac10d86431806 0x7fc4178d5b0d62) (w 0x16ac41087290966 0x24c0e686e30b6e 0x1ccc0d585190e62 0x167a049c72d0e46)) (q (w 0x30dc35841ab8a7e 0x6843f0889e83ff 0x8fe59484e10326 0x2b22120c0350261) (w 0x1a43eb42ad8216 0xb560fc85d0859b 0x198225bc70b0366 0x11ec2428721055a))) (q (q (w 0x14fc47a42ad88ea 0x13c6399858f0e5e 0x1fcc2b584bd0e5d 0x1141e244fb8e62) (w 0x1ca425b86b08b7f 0x12de293852b0a52 0x1b2a166c1b30599 0x250464244f189e2)) (q (w 0x344a2e8c72b0b8b 0x16c43045d58a4a 0x162c6aa872a8bc3 0x2b4c2e846058e66) (w 0x1caa2e8c60503c2 0x327c1148cbb15a6 0x25a439485d10492 0x2da22e8c1e10c0a)))))) (q (q (q (q (q (w 0x18160fb8ab705f2 0x7e434dc0690469 0x2a240d984f08e4b 0x1b8c25e87310126) (w 0x1f862e887270c0a 0x1f84410cc6d0e55 0x13c23f0c73303c2 0x12f43988093096e)) (q (w 0x3ac60b80c8896f 0x14e413e843f1896 0x7dc16682ad05b2 0x14a438584b70dc6) (w 0xc3418387310e46 0x92412288710622 0x1ccc25e872f0b12 0x12f439785890b72))) (q (q (w 0x1f842e8873303c2 0xab639981e11042 0x91416c826110e1 0x68411883070492) (w 0x344c37181f709ae 0x12fc260852709d2 0x24c2e882ad0e52 0xab6398873303c2)) (q (w 0x14640498b770461 0x9146b282a0859b 0x1cac166830d0492 0x6cc417872f09f6) (w 0x16943ff87f30ad6 0x1cc439982ad0b5a 0xb362e1896e855b 0x7fe0f082ad03fd)))) (q (q (q (w 0x5e453483630119 0xcbc33f84df0f8e 0x17dc3c7804500ae 0x2b7a25bc7230e4e) (w 0x23f2278c37d1582 0x173419b45d1897a 0x1542eb834712f6 0x6340e584f703b6)) (q (w 0x68411f8221044a 0xab4358852b0ba2 0x1b8c4fa84d309f2 0x156391870b097a) (w 0x163439084f111f9 0x162439786e3097a 0x63639981ff0b1e 0x2a4a11fc367096d))) (q (q (w 0x2ca419081930a46 0x2b0a19bc4bd0f62 0x72c27b8321047e 0x90c311818d066e) (w 0x27d4278870b00aa 0x1cbc39086e3097a 0x7fc2c4858d0b1e 0x63615686b10e66)) (q (w 0x7fc53689a30d95 0xab4358852b0126 0x8fe398872909d2 0x1b2c1318d1d1639) (w 0xcde26b81a1034e 0x13040ff858f0dc6 0x63439484e9047e 0x14ac39887330126))))) (q (q (q (q (w 0x19820c6c2ad0d62 0xbbc11fc917090a 0x13c402a45cd85c6 0x1cac0c6823b097a) (w 0x1c842c4872f1abe 0x7fc2c786e30b1a 0x13a419b40558e66 0x1cbc37180550e52)) (q (w 0x1cac0ff85890b1e 0x1cc439980931abe 0x15615686b10a56 0x636522851d1871) (w 0x14541b38cbb096d 0x88402781db0c46 0x1c2c47e81a1044a 0x1ac42958a3b031a))) (q (q (w 0x15ac39787f3055a 0x7fe02a84fb0e62 0x29da0c6c18d1525 0x2b0c190833789ee) (w 0x23f40d884b706ce 0x90c311818d0e16 0x1ac427d81ff0476 0x1cbc3f987ff055a)) (q (w 0x63639880550ad6 0x1b8c0ed85cd0fc5 0x1c8c0498d3509fe 0x1cac39985190a56) (w 0x1ffc2b5872f031a 0xab435880550b4a 0xe0c4fd40558e62 0x15602a872c831b)))) (q (q (q (w 0x34820ffc3091921 0x9145fe42ad84c6 0xab42608605156e 0x35640ff88c9119e) (w 0x4344de42ad83ee 0xbbc0b98c16896f 0x2dbc27dc66109e3 0x307469584b70a7e)) (q (w 0x1b8c39382ad0d62 0x1cc43918055039a 0x23240b9823e855b 0x1c8c0e686e3192e) (w 0xbb462f8230847f 0x233c3f18c71060e 0x16ac0498b7704c6 0x14640e686e30b6a))) (q (q (w 0x1cb4156872b047e 0x14642d581ab00aa 0x1cb439882ad0e56 0x31dc27d41ab80aa) (w 0x34ac10d86430892 0x1cac11f81ab0d62 0x1c8c3968731055a 0x6ae02a81cd0dc6)) (q (w 0x1c8c39681e70e61 0x325c464817902ee 0x1540e686e30b6e 0x73444386e283cf) (w 0x1ccc0d582e300aa 0x1cbc29f85428357 0x1cc40d5825304c6 0x1b8c2d885ab0126)))))))) (q (q (q (q (q (q (q (w 0x24e0f38055039a 0x344a0d5c1cd13a9 0x3d433041e78a4e 0x8fe23a85a08437) (w 0xab62aa8a1107f1 0x2f62224c2e9059d 0x2d42dd44b785d2 0x17360e68c6489f7)) (q (w 0x126c4f745d18b1e 0x175e6a582348937 0x239a302c5270e51 0x2f3c1e14643839a) (w 0x12cc5e246b18f2a 0x1ec607d85ba8e4f 0x33823f0c0f50c85 0x2bc27d48218b1e))) (q (q (w 0x6940d1890689f7 0x14ac689483783ba 0x233e1298cec90c3 0x232473c057044d) (w 0x1442e048f58302 0x253e0c083129217 0x23ba4bdccf90cfd 0x27562c7847b01fe)) (q (w 0x14544a0802b0ab5 0x27be2b58d1293c3 0x73407f885713a9 0x83428848578b1e) (w 0x73456b49d58406 0x1fb63f681429423 0x34b2534c56b0e5d 0x7343de4a6d8b32)))) (q (q (q (w 0x1c2c02b84a09593 0x2dbe0d68ad0964b 0x6845e2c0a30549 0x21a5e7c227028e) (w 0xa44ea4bd981b2 0x30c60e68d48983b 0x30e633785590ce5 0x31963fa88cd0ed5)) (q (w 0x31de2c5858d0e79 0x111438e83d11131 0x16243a048998956 0x15bc2ba87829923) (w 0x96e2ef825a9a43 0x177e3c3847b0e85 0x1b326a4c04d0ff1 0x7d42bf4d4d944e))) (q (q (w 0x355646c84aa8aff 0x23ba566c5311599 0x238c3bc48ef8b1a 0x98c43787509ab7) (w 0x62404a825a9abf 0x1a3420e8cc884b7 0xf643c04cc9914a 0x359603489629ac3)) (q (w 0x168623d858d0b41 0x32426b4c51d0a21 0x16243bb4c918b1a 0x10744554d6d8b16) (w 0x15f450d48ab915a 0x286e46c84ac915b 0x1cd26b7c04b028d 0x149439f49f193e2))))) (q (q (q (q (w 0x35ce02287f89ae3 0x226425584450c65 0x14bc29287189133 0x19c463d880c9aeb) (w 0x1e1c63c880c9aef 0x203644c8d77090a 0x1a3466485390d1d 0xd8e1b180189133)) (q (w 0x2fc431083cf0c5d 0x51c21283b697e3 0x164c3c24425895e 0x1c52648cc910e8a) (w 0x1dfa6bbc5370a6a 0x12b425583d9088a 0x2d3e2428b4e9af3 0x1b3a6bdc58b0db9))) (q (q (w 0x124439f4d7d8ff2 0x15f42bc86d29aff 0x11ec1e8870c9b03 0x8d26c1c4ab095e) (w 0x31a433b4d85848e 0x33e4056863898d3 0x353436e4d87883e 0x362605588f69a9b)) (q (w 0x1182527ca4f0111 0x14d44a344238846 0xe2402885ea928f 0x118c5df83ed0806) (w 0x12b4255834d08c2 0xd362c980f708fa 0xe2625584230285 0x1d321f6c8c50ec5)))) (q (q (q (w 0x2c5434644038b2e 0x362e5f884ae8847 0x1c626c6ca5b0e99 0x1dc26c7c5370a56) (w 0x311a6adc7831ab6 0x11ec3124c4788f6 0x15c5df4d918c6a 0x30a661486929b27)) (q (w 0x365633680f70e7d 0x15c3388bbf0e85 0x2f1e5e382a49b2f 0xe2607f859b0711) (w 0x1cd226cc33309b1 0x28c5e34d99940a 0x169c5e44bc7828e 0x163c3a24d9b8b5a))) (q (q (w 0x367e0d88ad09b3b 0x172a6d0ca330cb9 0x15c433845c98b92 0x2e436645cb8cb6) (w 0x6c458e4da38e42 0x369e0f782dc9b4b 0x2126d4c03f026d 0x2f140a14dab801e)) (q (w 0xf240474bc5836e 0x12f44694dad895e 0x289c36e4daf8f32 0x1e042c786ee9b63) (w 0x36d611d808a9b67 0x2cb26dbc0ff0d89 0x7241524b2d8792 0x36762cd8d9c9b73)))))) (q (q (q (q (q (w 0x1d0c3c3847b0711 0x248649087788713 0x2cda6ddc56b0e35 0x97c1a24b378576) (w 0x26c0754dbd856a 0x1d9459b819f056a 0x370601a80869b7f 0x1a3a6e1c00f01cd)) (q (w 0x29a43984dc5959e 0x15dc62c4a699a42 0x162c3ba4c598af6 0x165c3bd4d218f02) (w 0xb6a63bcc770e8a 0x163439f4dc784c2 0x146438c4dc98f02 0x15ec3654dcb8e2e))) (q (q (w 0x2c9a365cd810e52 0x94c5f24d8188fa 0x1a225f2c4b3121a 0x1cf26e6c6910ada) (w 0x8526e7c77b08f6 0xf240454dd18736 0x36e66dc80ee9ba7 0x2dea2e7c5cf0561)) (q (w 0x14d45014dd58642 0x3766101819e9baf 0x1b4a6edc5770ced 0x19726eec5770ae6) (w 0x16643bb4ddf82be 0x1dea6f0ccf70de2 0x214440445918b22 0xccc2228a6a9bc7)))) (q (q (q (w 0x1d0c2b886cc9bcb 0x7440e284e09bcf 0x1a2c2cc86789bd3 0x57c0b286149bd7) (w 0x37be0da8c9e9bdb 0x37c630a8bbf0c49 0x153a65eccbd0d19 0x2ee43a142898512)) (q (w 0x1bcc3bc87870ce2 0x37d62c786ec9be7 0x12bc63c8a3318f5 0x37e60b2861c9bef) (w 0x37ee2cc858b0de9 0x1b52637cc6f0d25 0x1dd26fec6c50b32 0x1e1a6ffc6ef03c6))) (q (q (w 0x1a4a700c6dd0ae2 0x2022701c68b0b16 0x38163878627009e 0x2c2605f8b090689) (w 0x381e0ca819904a1 0x2f0e6f68bc30c2d 0x382637080570cf1 0x1bba705c8090cf1)) (q (w 0x33c4673485590aa 0x383644481771192 0x210a707c5950d1d 0x133c0cf48439b3a) (w 0x38460af89f69b3b 0x1a0262ccc590ced 0x21d2709c6790b36 0x1e1270ac9c30b1e))))) (q (q (q (q (w 0x1bc270bc5950b1e 0x386670b86f50b12 0x386e33e81650c41 0x387636285710de5) (w 0x18a270fc58d0c49 0x163439d4e2182ca 0x387e70f86349c47 0x892712c15d0cc9)) (q (w 0x15bc38e4e2780ae 0x38ae42881449c53 0x19f438f85d10cbd 0x214411285370dc2) (w 0x86e10d86e29c5b 0x38be3368bbf0e7d 0x17b630085ed1b21 0x126a618c1651861))) (q (q (w 0x166c3784e3182ca 0x16543a04e338b26 0x18fa71ace330dca 0x1dfa71bc6450b36) (w 0x192a71cc6d70ae2 0x1b1271dc63d0af6 0x18da71ec6cd0b36 0x195a71fc16302be)) (q (w 0x390671f863902d2 0x50a721c75f033d 0x23dc38c4e45928a 0x392602b84a49c8f) (w 0x1c72725ca690b71 0x2eea726c641089e 0x362439845978b2e 0x3fc3794bbb8ca6)))) (q (q (q (w 0x1ce40cf4e4f8e86 0x394e22786f29ca3 0xf44319844f0c25 0x395625584ad1c9a) (w 0x185272bc629033d 0x33f667e863702da 0x3966528820914dd 0x107c2b7838910ed)) (q (w 0x195422787869cb7 0x394e729863e9cbb 0x216c72fc4850ce1 0x1c7a730c41f0ade) (w 0x31e2731c65f090a 0x399625784ab08f6 0x399e3c084850cd9 0x39a672a847b1cb9))) (q (q (w 0x39ae32a84470e65 0x1e1a736c24d1c85 0x39a47324e5f9cbe 0x188c6a3867e9ccb) (w 0x29a46d287f29a8f 0x39341e787a29cd3 0x32ba737c4ab095a 0x5b431c4caf91b2)) (q (w 0x58c3094e7182ca 0x1c2a739ce710c2e 0x15bc390470b9c52 0x15bc3304e298e86) (w 0x2ee43954e758ce2 0x13c3124bb98cc2 0x1cfc31289bb0e1a 0x15bc5dc49bb9b1e))))))) (q (q (q (q (q (q (w 0x38a442d88771be6 0x37ce14c8c9e9773 0x38a632081690cbd 0x5b4322847b0ca9) (w 0x312c5f884a91b22 0x39e656789b09cef 0x2ee63f988971771 0x39ee32781690cd9)) (q (w 0x27a08ec0f50239 0x39f609881370836 0x2eee6958bbb0d21 0xb3273fc0c50545) (w 0x50c1eb805101f6 0x1a643888719028e 0x1b840558e818dee 0x1a32741cd2b0cfa))) (q (q (w 0x3a0c1e78d2b1b12 0x9341894d89895e 0x18cc742c17f1d07 0x22cc179877f07b2) (w 0x26c2743ce7f04be 0x3a1c5344e8985e2 0x39842b780cb083e 0x2ad655a81429d0f)) (q (w 0x185a6facdfb1be9 0x2f5434683d91d0a 0x39fc12f89df1006 0x11d4065841f1a56) (w 0x277c32b4e8b9d0e 0x3a1c23a8d2b1d16 0x2ac3f34e8b890a 0x2c4e58988d29d1b)))) (q (q (q (w 0x3a343478acf0d21 0xf247438e8b1626 0x362423a8d2b042e 0x263409b4b13895e) (w 0xf241ec8633007e 0xbcc187877f095e 0x15bc73088a1033e 0x22861598475083e)) (q (w 0x398625783c91d19 0x34ac6c48b131142 0x19e4430868c9d0f 0x362458988a11d0e) (w 0x107c43c8d129627 0x3a1e295868c9b13 0x2c4c0b186791b12 0x1a2a6c4c4ab1627))) (q (q (w 0xa8420e81a1130e 0x34ac10b825f14c2 0x167429d8580930f 0x1a4444c8d128a77) (w 0x58c33c858f10f2 0x226620f8b131b12 0x2ac0b188f70e3d 0x12bc1e487e69627)) (q (w 0x2c4c0b18e608fcf 0x34ac44c869310b2 0xbcc1788e5090b3 0x58c42c8e5a9133) (w 0x294c38648599a56 0x3141524d898dc2 0x32c3f98e5b8362 0x111c42c82b7083e))))) (q (q (q (q (w 0x11ec6bf8d9090b3 0x398602586249aff 0x58c0658bbb0e15 0x39fa385c56f083e) (w 0x22842554bbb84c6 0x111c0b180cb1776 0x1c2c42c841f14d2 0x1c2c15b8e688e17)) (q (w 0x3622385c41f10b2 0x23dc722485991ee 0x11d44ef48a19a56 0x277e22381630956) (w 0x277a5ddc8f70e19 0x27d2722c70b1a56 0xbb468d4e8b897a 0x2c4c5138bba9d1f))) (q (q (w 0x1f9c055844702c6 0x111c0b18d2b1c8a 0x1e12385c70b0156 0x1dca2c8cd6d0b22) (w 0x1df2589c73b144e 0x2b025ddc73f16c2 0x35b623884730a96 0x37ec6facdf50ef5)) (q (w 0x6546cf84c09c8b 0x205414f88ba9d23 0x231425e8c9f14f6 0x27742394e9387ee) (w 0x3a5e23a8e6e9d2b 0x26aa74cc3f7134e 0x15274dc323082a 0x58c3858d2b1d32)))) (q (q (q (w 0x3a6c40b4e9d8196 0x154414d88b49d37 0xe0c74a4e9b9d36 0x3a7e45a80a31d2b) (w 0x64c25e8c27113d 0x202274fc3f71d3e 0x2f12404c04b0486 0x2d2440b4bc581e6)) (q (w 0x154414d89949693 0x26247498bc51692 0xfdc462837d0f8a 0x12fc5a58a788f8b) (w 0x23143e2891f132b 0x237428847c587ee 0x2624613898d1693 0x64c48f899506fa))) (q (q (w 0x24c1fb88c50f8a 0x58c69582171d3a 0x2c9437149958e16 0x11ec59347218e42) (w 0x21d459c89c2964b 0x23647374b399ca2 0x854185813a9697 0x38aa185c2f30076)) (q (w 0x4e409d80f302fe 0xe7c3e94bc59a56 0xec0f98bc50916 0x3a5c5e247d385e6) (w 0x3a5e24d8bfa9c57 0xda459c4e9d9ca6 0x3a867288cdd19aa 0x36443a28bfb1b05)))))) (q (q (q (q (q (w 0x2a7a6c1ce551cca 0x270c54fc47b01fe 0x39564218e5110ea 0x38aa751c3930061) (w 0x37545be4e2b8076 0xfcc151854f086a 0x1f4a5bec4cf097a 0x2df412f819f013e)) (q (w 0xfcc25e8a93099e 0xbcc1788ea08fa7 0x3624465823b0626 0x28c0d08d8302fe) (w 0x38aa465c2a30542 0x97c72a809f05e6 0x1c841f987d31196 0x26541f38b4b0e16))) (q (q (w 0x27f23e9c0cb02c6 0x360c271803f1882 0x122a153c2a7086a 0xec22b8bc50642) (w 0xa9c14e84dd0876 0xfcc159809f17b6 0xa9c2a58df2854f 0xc3c18683031caa)) (q (w 0xf9c5a587d30566 0x1c2c4ca87210196 0x232c5a542a782c6 0x327a3e9c555097a) (w 0x29ec25e8815053e 0x36261798e84978b 0x375615284dd0879 0x38ae5a58d891b05)))) (q (q (q (w 0x1f4c12f8e85833e 0x2346c147d3918a 0x16be28f83df0b5e 0x205c19183270036) (w 0x23145ed8551097a 0x115c19385ae902f 0x10f421c833d13d6 0xc0c40b829b178a)) (q (w 0x1f4c159830f061a 0x1c8406582a7118a 0xa9e0b1870b132a 0x58c0658e2b1ca9) (w 0xf9c4628e848b5f 0x85c530825f0b5e 0xa9c0b189950196 0x58c0658d828b5f))) (q (q (w 0xe646a182148fa7 0x4ec01580250916 0x27c3e9803f1a4e 0xf9c1f98b4b1caa) (w 0x1c2c4ca87210196 0xc3418782b302c6 0x16bc74d85af0606 0x1c2c4ca8721054e)) (q (w 0x28c42c42a782c6 0x10d427245af9a56 0x1f4e695885889cb 0xa92272c54b09c9) (w 0x205e15b81b10b5e 0x29f2411c8dd1045 0xd404788190f5e 0xfcc5a58d8302fe))))) (q (q (q (q (w 0xa9445a81c9038a 0x16be40b82b70b5e 0x58c0658721054e 0x3582153c9950e16) (w 0x12bc2558d911afe 0x1bd407f87448e43 0x1de44048632902f 0x1c84729844f0f46)) (q (w 0x2fe242cc1630196 0x12ac53ece531c22 0x294c7304b4b91b2 0x35fc2584bc5828e) (w 0xf245e286f51ca6 0x85c530833f113a 0x310444e44b19a56 0x10da5e2c33f09c6))) (q (q (w 0x237c4a087af0a96 0x35861c0889d078e 0x2fec3d18a850c65 0x38460658e5d089e) (w 0xf94715ca4d0811 0x23140cf81f31ad2 0xe046b08339086a 0x32c258825f10b2)) (q (w 0xa9c04980a302c6 0x12c6695870b132a 0xfcc2a884150f2d 0xf141c883dd065a) (w 0x2f3419f805d1316 0x308c3cb4e6189a6 0x398414f84e509c6 0xc240424e61867e)))) (q (q (q (w 0x147c00d824d042a 0xbc01183dd1672 0xf141b383810722 0x293a1eec05d078e) (w 0x9346c4803711b2 0x10d44f588c5033e 0x298412f805d07ba 0x32c10b84b11cc2)) (q (w 0x2654153809302c6 0x2d5421d44b18e16 0xcfc5e6854b149f 0x6dc59cc4d313fe) (w 0x24c25882a3054a 0x12c6153870b042e 0x2d2e0b180cb1695 0xac179803b0271))) (q (q (w 0x3844390430b8616 0x1bac2b686f28e43 0x265469588589d0b 0x39541f388c49d37) (w 0xd8421d4e55833e 0x38aa4f6c01b13da 0x286a715c0a302c6 0x27c2458ea18276)) (q (w 0x84c71583c911be 0xe040f98d690a22 0x58c0658bc5097e 0xdc4f58084978b) (w 0x336c5e283dd00ba 0x32c14d829d17b6 0xc0c186830f0566 0x30f425e87ba853b))))))))) (q (q (q (q (q (q (q (q (w 0x10fc09d8d5487bb 0xcb421c8cb7082e 0x144419c854b0426 0x7cc6b08d690a2a) (w 0x39540cd83dd0702 0xacc74d81630196 0x15414e8303061e 0x265415384b10e16)) (q (w 0x2120f9c2171a56 0x39544f6805d006e 0xc3414e81f30196 0x12c41598055061e) (w 0xa9c4ca870b1a56 0x1bd423d86e483e7 0xa764218dcf1252 0x12c31280ff0c39))) (q (q (w 0x2aaa1eec1470286 0x10241e388df086a 0x6540b18a4d0702 0xe7475044b18146) (w 0xf2446f83e5013e 0x29341c084090d62 0x13d40ec8311060e 0x358419c833f002e)) (q (w 0x58c06584b1053e 0xadc0ca82a7132a 0x34ac02a81f30146 0x3a7425740178e16) (w 0x5c02e84090792 0x26540b180cb0146 0x152c21c4017854e 0x237c46e84571526)))) (q (q (q (w 0x12c61938456873b 0x152c28884390a46 0xe74204836d004e 0xce61c08d610672) (w 0x1444474817f1435 0x17420483c911ba 0x7240e283810672 0x32c00b82a3054a)) (q (w 0x64c153899502c6 0x34ac02a81f3056e 0x154c53940178e16 0x2cb41e24339832a) (w 0x58c19f84e5086e 0xc21cec85900ba 0x2a6c21b80f30776 0xf6c00983f3173a))) (q (q (w 0x5fc01a808b010a 0x1741ce84bf1696 0x28c14f8859049e 0x154153899502c6) (w 0x64c0fe870b1a56 0x7cc00b8339042e 0xcb41ed89e8873b 0x12fc74d881500ba)) (q (w 0xce41ce8b391226 0x7cc0cb8055002e 0x5e3858d2b054e 0x26f20f9c2b319b5) (w 0xa8c153c0a313ba 0xe761318e8f03e6 0xbec6388d3917f9 0xadc45143bb84c6))))) (q (q (q (q (w 0xe74272c2fb0776 0x58c695801704c6 0xe7602e898a802f 0x154e43a8e791165) (w 0x1eee2b5856d0edd 0x1e0a42cc2f315f5 0x15cc2ea49138ae6 0x11b6084846c932b)) (q (w 0x277638d83d10c61 0x1bcc3c385d10ce1 0x1ca429f87b493d3 0x14fe3988c4b0e5a) (w 0x1ca63c08acf0ef9 0x12ac25783cf1cc5 0x1c6c567871e93db 0xcfc5e68a4e9437))) (q (q (w 0x1de4404877e949b 0x16e2527c6f30c66 0x78c3bd4a738f76 0x1f746c54aab8dea) (w 0x11d457c8e5e8fbb 0xf6470884ad0706 0x1f7422787a30c66 0x1d0a3eec1630196)) (q (w 0x11d423d8e5f15fe 0xe041ce4af98f0e 0x1dfc57c8b270e3a 0x1b84740871e873b) (w 0xf12596ce47079e 0x2cb419f8b4b80ba 0x113c25584af0792 0x58c69587dd073a)))) (q (q (q (w 0x1f761c08b46873b 0xcfc5a08c410789 0x51c02280570e3a 0x12ac59684ae968f) (w 0x20145754b2d9a56 0x2d045aa87c71882 0x2016269833f179a 0x2d1c402844f1659)) (q (w 0x58c695839d0986 0x2b5c3b8439d8146 0x1e643798ad78f06 0xdf44ba4b47842e) (w 0x2cb457a84ae92eb 0x58c6958b47089e 0x26543bf4af58982 0x1e1c3c187710ef2))) (q (q (w 0x5fc6e049958de6 0x27ac630846f0e42 0x11407983c5086a 0x51c0a183c908ea) (w 0x113c59684af0956 0x28c1ce8af5132a 0x15400b81630196 0x2d0a1cec70b1a56)) (q (w 0x2a7c3a14af582c6 0x10ec20587af13ae 0x1c744ff833f07ce 0x328257ac0cb15ea) (w 0xcbc19f8e4d00ae 0x385c57a843f0876 0x32c37987870efe 0x16ec1e6887295eb)))))) (q (q (q (q (q (w 0x1a8c3ae87190902 0x12061c687810e06 0x1a6437b82cd0e3d 0x12041e783d70e22) (w 0x29c166c4ab095e 0x2960b18b2d014a 0x1541ce8af5089e 0x29e695870b002e)) (q (w 0x102c3d789d707f9 0x29c4ff833f0876 0x34ac02a80170196 0x1cfa053c39d0e16) (w 0x102c3d789d7153e 0x27fc19f83e70876 0x14ac6c787810dde 0x15406580a70b4e))) (q (q (w 0x29e1ce870b1a56 0x239a240c4d31499 0x2942278e4d1242 0x234c64f81a10902) (w 0x32c10b80a70986 0x1c2c6958055002e 0x85c59540a7873a 0x29e053839d002e)) (q (w 0x2eba1cec1951b3d 0x3184011872102fe 0xf141e1843508de 0x51c0a1804501e6) (w 0x58c0658d2b0146 0x12ac1e48b2b08ea 0x34ac02a80a5095e 0xadc1ce870b02c6)))) (q (q (q (w 0x29610b8017014e 0x2374113840912f1 0x2a4c0ed80270042 0x1e7c29a8995113e) (w 0x2b440d081c9038a 0x3a441ce80a5089e 0x29c0ca8193056e 0x29600b80cb1a56)) (q (w 0x29e3dd89130ee1 0x1c7217dc25d05f5 0x2ff440347119436 0x13546ea472195d2) (w 0x44c016851513c6 0xa9412e81fb0e42 0x133426f44d58546 0x390c58a8cdc8f5f))) (q (q (w 0x2c54394877e8f77 0x5c6958d8f0e22 0x94390471182c6 0xbec1c081fb1316) (w 0x1ca602a88050986 0x5c3858d2b0e22 0x7c449a48e7814a 0x30443da491395d2)) (q (w 0x24d631987b70c5e 0x1d5a4bcc0a70b71 0x22cc6218bf70f6a 0x369a3dac25d1c86) (w 0xbb4051814301e6 0x1ed653087b51636 0x244c4cac5910b71 0x29c3da82b30aa6))))) (q (q (q (q (w 0x85c47384c10f32 0x29400b81631a56 0x1df42b5877e8f6b 0x244e6dd871c91cf) (w 0xc4a50dc9ed1c8d 0x286c526c2ef02fe 0x286e6958d8b049e 0xe040fd8b491091)) (q (w 0x286c54fc84b0986 0x64c0d88cc30146 0x2a0a568c2b7032e 0x2c560538af5842e) (w 0x32442c8837f13f5 0x1545688711162a 0x1c2c0b18d2b0f6a 0x20ea388c0a5002e))) (q (q (w 0x15c1e788f70146 0x363c625877f1c9a 0x10fc0b180cb1a56 0x10ea3dac711089e) (w 0x1ca43da483b867e 0x1c2c05280171a56 0x1e0c05388ae8e17 0x1ed63cc8e5d0e53)) (q (w 0x32c69582170e16 0x1c2e388844f002e 0x28c47b8a9f0e39 0x64c0d88cc31896) (w 0x1c2c3da82b7032e 0x5c0528711089e 0x58c0658d2b042e 0x68402b8902802f)))) (q (q (q (w 0x1c2e66a8cdd014b 0x1c72168c0f505a1 0xd4c22b47119b2e 0x1baa3dac439087a) (w 0x3a5a481c6f317fe 0x1b924fdce531176 0xb8c4944a9f9802 0x5c211867c95a3)) (q (w 0xc4c11d89868847 0x2b424c3c80317aa 0x93c19c831304a6 0x34ac20e868b130e) (w 0x362429b86930b1e 0x2b462b68ac6930f 0x1a4456889870d11 0x1a4c33c858f0d1a))) (q (q (w 0x2f6a4c3c0171a56 0xadc3938b159be6 0x10743458519130e 0x1a343488ad10d12) (w 0x34ac34986790b1e 0x185c3488dc5002e 0x108c0ac8e411ce2 0x14dc34980cb1a56)) (q (w 0x1a42211c0170cfa 0x108e00b8423089e 0x1752393c3f7123d 0x12ac614872710f2) (w 0x1a4c343841d0d16 0x2b3c349491f8d1a 0x280c34449878d22 0x261c347891f165b))))))) (q (q (q (q (q (q (w 0x113c349858f1a56 0x247e346852b0d22 0x261e7308b390545 0x212c24081b11cc1) (w 0x1a4c43c8d350966 0x16e420e868b0d1a 0x14ac349858f1a56 0x14ec2544b478d1a)) (q (w 0x34ac5a38dc48a77 0x1a3429586910d26 0x108c48f8e710c2e 0x2cb406580170cf2) (w 0x163c348868d0a56 0x5c33c8d2b0d26 0x98c45b88868847 0x2cb62958ace923f))) (q (q (w 0x2d1e695868d0d22 0x1a4c211891f0d1e 0x12fc2894017802e 0x10cc4e644239a36) (w 0x334c1788e408a27 0x24960f18924939b 0xa8c2aa8b7d0189 0x12f46698a9304be)) (q (w 0x2e7612985d096fb 0x6646c48c710c6e 0x12f4248861316fa 0x2f1632786550c7e) (w 0x97c73f87c51d31 0x11ec6c4864519a6 0x318c25586130c6e 0x85c5e2864d1012)))) (q (q (q (w 0x193c32a863f1a56 0x3a7c2d747c5802e 0x34ac25e8e5b1096 0xb8c67645af8362) (w 0x93c0bf8313178b 0x16bc32688090c26 0xa8412985d10c6e 0x193c69587c50362)) (q (w 0x5c31f86550b1e 0x8ec49282a08f8b 0x2df4189825f0c9a 0x18fc69589cd19a6) (w 0x56400b864f0a56 0x27f2492ce411b12 0x13845498021120a 0x12f472d889f1096))) (q (q (w 0x24a432649058362 0xc4c12982e3120a 0x24940d8824f0542 0x59472086131b12) (w 0x19542c787c502b2 0x1f1600b8d2b0c7e 0xc4a494c20d04a1 0xcda4fec17d10b2)) (q (w 0x67c1b683211b7a 0x133c25e88dd0a46 0x37c41218e2e866f 0x24a44fe88511c5a) (w 0x2ffe2678d2b042e 0x94c5ff824d129d 0x396463883810706 0x2a4c19b81990422))))) (q (q (q (q (w 0x253e25e8c9f0342 0x33540cf88090c51 0x362a5ffce431386 0xa8c2b780a30fce) (w 0x34ac6de825f0126 0x12446ff82209803 0x12c58c82a50342 0x4da630c21711a6)) (q (w 0x12ac23a8d7f0212 0xec11d8c610c6a 0x66c0be89fd05e6 0x32862e8866c98c3) (w 0x124466dc7810dde 0x12c58c82a304a6 0x18d4631861c9a37 0x318468d862d0c2a))) (q (q (w 0x34ac5278c0117fe 0x4ea5ffc7c5129e 0x26c17880351456 0xdfc1a04a2b8302) (w 0x1ce40848c9b08e2 0x137c255847508f6 0x67c19284d1099a 0x13465158bfd10ea)) (q (w 0x137e3bc8c630ce1 0x228669587e71141 0x15bc43b84df10b5 0x24c15180a31142) (w 0x199a42dcdbd04be 0x21d466a819f18c6 0x253c268885b1386 0xb32268cbff0f8a)))) (q (q (q (w 0x2c405b808b00ba 0x15bc25788a10792 0x94c4f68ca0816f 0x2dc02a8345130e) (w 0x36244a78d2b09be 0x604268824d006e 0x36246d087c517fe 0xb42166cbff09a2)) (q (w 0x1bd43bd867303c6 0x93418982e3059a 0x2ffc0c084d11b12 0xb363e28d2b129e) (w 0xcdc108820d0625 0x378a168c4bd1526 0x15405f83451672 0x27f411d85d50ade))) (q (q (w 0x18d430e862f0c52 0x34ac6f68a4f0c5a 0xcde0ac82d102ca 0x134612f823b1a15) (w 0x2484459862993fa 0x362410b88d30eca 0x37fc3148e4290b7 0x18a610b88d30ebe)) (q (w 0x4ec2ab84750a75 0x335412f809b051a 0x31c2515c3070baa 0x132c3ad82e3119e) (w 0x28ac4fe8313033a 0x1c2c15248cf85a2 0x24c05f8dbd130e 0x85c46988cf0ade)))))) (q (q (q (q (q (w 0x362442d8629006a 0x2b4a385c2d11c8a 0x1bb44e18dbd10ee 0xb4472286290e16) (w 0x78c26846299b12 0x1bd43bd887513fa 0x234c6c486290ed2 0x1752268c2d1042e)) (q (w 0x29432f46298ade 0x15405f8987054a 0x19c432e85b90ade 0x391419b84d10cd6) (w 0x5640af82d111a6 0x1f146958217059a 0x2a4c5228cac814b 0x1f9a166c193097a))) (q (q (w 0x34ac5278d8b0ade 0x5f401a8dac866f 0x15be17a831289a3 0x3c12784d10302) (w 0x28c0c98195066e 0x18ba19bc0bf0126 0x18d4316861d0c52 0xa7425444d1949e)) (q (w 0xa40128cad1756 0x23c04283c900ba 0xd417a429d84a6 0x93c18982e3053a) (w 0x5640b284d1001e 0x2fc04982cd066e 0x64c0d882a50542 0x34ac3e280a5032a)))) (q (q (q (w 0x34ac10d8d46814b 0xa762b5853a8437 0xcde338886f0cdd 0x19c2268c9e50ca5) (w 0x1bcc4598e5f023a 0x2e74337411d8f0e 0x29a42b583450de2 0x1c2e72f84aa8c53)) (q (w 0x193c3288b2d0ca5 0x124431947c58caa 0x124431848778efe 0x16e443b856b11ce) (w 0xe7c28848cf9c32 0x4c409d837b0056 0x36fc07387b300fa 0x26c3b28a69017e))) (q (q (w 0x3752473c39d1166 0x4c409d8ac117a6 0x39c3d9807d06f6 0x1d8c4d8827d01d6) (w 0x29a42b580bf068a 0x3cc55f80e69457 0x291609d813500fa 0x26c5fe836d0f75)) (q (w 0x12bc23a83c9148a 0xc4c4678d890956 0x2a4a3ddc17d073a 0xbcc467cbfd1b3a) (w 0xdf439f4a4585e2 0x94431789d51862 0x1fc2764abf842e 0x11ec09d873f00ee))))) (q (q (q (q (w 0x39b404d84ab08ea 0x363c3c086ef157e 0x291418987bb0a56 0x2943e2817d073a) (w 0x18723ddcd2b002e 0x18c4319863513de 0x386447385b8957f 0x5f41ce8a450626)) (q (w 0x28ac2dc48e79b12 0x2afc6c48e1911ce 0x291418987bb02ca 0x34ac00b87c502fa) (w 0x2d22473c0a5073a 0x4c4016898d0056 0x39b46c4809b006a 0x239c2958d8f0c5e))) (q (q (w 0x291418987bb02ca 0x2943e2839d02fa 0xa723ddcd2b002e 0x18c431a8c11090a) (w 0x386468d86150c5e 0xa766958bc30e16 0x18a62b586290f09 0x34ac385ce190b71)) (q (w 0x9341ce811d0c52 0x1eec14e81810626 0x29469580170f8a 0x19c44f2866e823b) (w 0x386408e88e782be 0x47669580a50f76 0x28c0498a691141 0x228613d8c95068a)))) (q (q (q (w 0x18a41a2825313d1 0xe0c46c462994d2 0x228417a88db0956 0x1f1470c811d11ce) (w 0x1eec6958017014a 0x1e0451a866c823b 0x4763dd811d0a56 0x2fc2408e271225)) (q (w 0xc4c11d85b914d2 0x68410b88d31c32 0x5f41ce84c3193e 0x26c44f288b28f77) (w 0x38643dd82f105e6 0x5c05287c5073a 0x85c08e88d31a56 0x19ac2ea865c8f77))) (q (q (w 0x8846ff8aab090a 0x2cea473c21711a6 0x83c04580451632 0x8ec18988a105ea) (w 0x12ac25783c911ce 0x130c64f81a10c52 0x1eec14e8181073a 0x5c05287c5023a)) (q (w 0x15ac2ea429d9a56 0x19ac337865d0c53 0x57c637866d0ce2 0x29408e87bb053a) (w 0x47605f8330814b 0xa760b2804b179d 0x396432283670bd9 0x5942d78b7d1d26)))))))) (q (q (q (q (q (q (w 0x5c31f8d2b0c26 0x24122d7c0a51896 0x36240bf8b7d049e 0x19422d7c0170b5e) (w 0x163c69585af09a2 0x193c295863f0caa 0x1fb42e844d1802e 0x134471f863701ea)) (q (w 0x5c695863f0caa 0xb3405f82a489a3 0xb4616882cd8362 0xd14075809b04d1) (w 0x30dc3bf45af817e 0x16bc5348093088a 0x10fc0be82d11c32 0x564166894e8bdb))) (q (q (w 0x18ca166c4d105a2 0x1eee3bf8e5f16f2 0x9a400c827d01d9 0x2fc1a2843b067a) (w 0x1eec22280551143 0x13442f6843f1786 0xb341ce8d2b014a 0x27a407a87ec859b)) (q (w 0x22f23f6c6f30ce2 0xd1421c80eb0822 0x57c3f648bd817e 0x22f404984450ce2) (w 0x13442f682cd0302 0xb36052843f1a56 0x184a268c8090dc5 0x18fc327864d1012)))) (q (q (q (w 0x188c268872c8bdb 0x6458444d18e56 0x6c408e833d02fa 0x10e4152843b07e6) (w 0x11142f684d1017e 0x232a473c43f149e 0x334c4928e9904be 0x2fe46c48c4b130e)) (q (w 0x1954326863f18c6 0xb3469580a511ce 0x94c5e248cb802e 0x232c12783390626) (w 0x19346318bf902fe 0x239c722863f0caa 0x34ac00b80a5059a 0x394402b8bec9197))) (q (q (w 0x274466a8cdd065e 0x2fc6de89870876 0x10fc42d84450126 0x216e6c4821711a6) (w 0x1dfc3bc84b31a69 0x111465687870de6 0x2fc042809300ba 0x216c59b800f049e)) (q (w 0x216e0c0843f006a 0x137e3c384df0de5 0x19843998c630dc5 0x22f426f84450e56) (w 0x232c0c0885b120b 0x10fc00b8d2b11ce 0x134242dc2cd014a 0x293c2f684451142))))) (q (q (q (q (w 0x1942268c39d087e 0x193c32686530c52 0xc4a2f6c63f0caa 0x22cc11082f10476) (w 0x327c22281a11242 0x10fc6c485af0126 0x130c1ce821711a6 0x17b40c089050302)) (q (w 0x10fc166885b09a2 0x29600b8d2b014a 0x194c325858f1bad 0x5c695863f0caa) (w 0x134605f8b2a859b 0x1f7a2d7c0bf1635 0x2e0a2f6c8770ada 0x2bd442183830212))) (q (q (w 0x15b451e45ed8bda 0x18ac31986350c3a 0x1e6469585ed02ca 0x1c722f6c0a5042e) (w 0xf64212838906fa 0x1dfc31981650096 0x16bc04984450de6 0x2914189825113aa)) (q (w 0xe260be82170f32 0x1dfc3198af914c9 0x36e405f8093088a 0x5f42f6843f0712) (w 0xe2605282cd1a56 0x12ac31a84850c29 0xe246958bc31a36 0x1562d78054884b)))) (q (q (q (w 0x298412989e9088a 0xfcc0e48b088bdb 0x18a605f8439054a 0x18a404984450fd9) (w 0x2f0c212843f0bda 0xb3469582170712 0x80c65d4389814a 0x17b6522831304a2)) (q (w 0x2f0c10d84450f75 0x18cc0ed829c8437 0x24c0c98445113e 0x134410d817d0bda) (w 0x1e641c484c1084a 0x2941668d2b042e 0xa7669585b88437 0x233a166c0a50599))) (q (q (w 0x2121c4ca6104be 0x23a401a808f1046 0x6041c4800f049e 0x280c3ab44259b12) (w 0x85c21244d1833e 0x2b4442b882c884b 0x31bc334866d0cba 0x24c4f480b702be)) (q (w 0xb8c10788db0b5e 0xe24129824d0626 0x34ac21284f914c2 0x85c052821b0302) (w 0x93c2b740b7859a 0x236a107c1950326 0x111405b456f8706 0x15bc2d788430126)))))) (q (q (q (q (q (w 0x94c12689e90626 0x10941078a610712 0xb340c080a5042e 0x9a453040b78436) (w 0x84015813084d3 0x1096178809b113e 0x3c12788e9113d 0x6046c4842504d2)) (q (w 0x251416944258982 0x88c20480571c12 0x2a4c0ed802711ba 0xc4c3cc823b1976) (w 0x9a4129819904f6 0x1304212820f14c2 0xb340c080b71c32 0x86c0528d2b042e))) (q (q (w 0x1dac404862a816f 0x293c501876d0dd6 0x22ca10dcce51c8a 0x85c530825f09a2) (w 0x1daa134cce51c8a 0x1de2169c6eb19da 0x280a212c6f319da 0x391421282d319ca)) (q (w 0xce4189825305c6 0x86c6c48269049e 0x2dc0528d2b02fa 0x1744334421b859a) (w 0x199a134c6eb0ee6 0x67c4e188750ba2 0x318c33442cd84a6 0x280c37587730ed6)))) (q (q (q (w 0x3914695821b09be 0x86e05280b719ca 0x33947228d2b12f1 0x29610d80a5016e) (w 0x214443c80bf0f95 0x32f47058ad3008a 0x1a4c2c786871a56 0x67a05bc68d0cf2)) (q (w 0x2fc6de82a50362 0x86c43c8c6c8437 0x34ac34680b71b12 0x1a4c00b86390d0e) (w 0x2de052841d0d16 0x121417489170d19 0x107434580b70cae 0x2de05286790d26))) (q (q (w 0x1a3c348856b10c1 0x2dc33c86930d1a 0x280c34840b7814a 0x19e4349858f1a56) (w 0x29405b86890a6a 0x12f469a864c814b 0x195415b8b150966 0x29415c864f0c7e)) (q (w 0x280c32540b7802e 0x34ac327852b016e 0x18fc32a858f0ca6 0x2de00b80a50572) (w 0x2dc3288b2d0c9d 0xae432a86531a56 0x1c42052c017014a 0x294c33140b78902))))) (q (q (q (q (w 0x5c329421b93ee 0xbec69c819e85a7 0x107658e81b10eca 0x1cfa212c0a31add) (w 0x1d743be866d069a 0x2da1a6c7030d46 0x26fc2618113020e 0x330c0c981ef09aa)) (q (w 0x1d9420e8d2b017e 0x392c05282d30572 0x1dfc3c1852b0b12 0x294695841d0f0e) (w 0x1d0a05bc2d30572 0x39a44de8113146e 0x98c59f83450672 0x1ca43c387990572))) (q (q (w 0xb4c05b87990f0e 0x2de0528d2b042e 0x2934169ccb3110d 0x1d94338863305de) (w 0x57c0b286530572 0x2de0528017016e 0x194220ec04b178d 0x36941dd44d1915e)) (q (w 0x13921ddc56b0ca2 0x139613184df9d16 0xeec268856f814a 0x294695864f0a56) (w 0xeee00b8655016e 0x2cfc0d081951971 0x13a42688263163a 0x192c29a856d0c9e)))) (q (q (q (w 0x29469582170776 0xeee00b8655016e 0x34ac2b78acf0ca1 0x193c2958655016e) (w 0x268432844d1802e 0x192c2b684e90846 0x334c176864f09a2 0xeec15482b3056e)) (q (w 0x5c32a80b7014a 0xbbc1698312802f 0xeee08389be85a7 0xd46a244d183de) (w 0x390c66a88f3020e 0x1644128887517ee 0x6c40e884e08adf 0x15bc10183ba8b5f))) (w 0x85c17d82ef0626 0xc4c4d484c30b5e 0xeee15c82ef02fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170374),(1,1188999232510689289),(2,67959012582317134502898406325194252306),(6,14027440272),(9,954875282531164297),(11,55314186103097052943999007),(42,569508035411269249077737078846),(73,1753174),(80,534854176828936409132123234440),(82,6863013041019690926127),(83,16242229367),(91,55314185958981864868143135),(102,8966185102140568354862),(142,534855083523314635301201322128),(195,19949416053143706691321862),(198,129208053096635),(199,1393957206962846245367628086171025980195725326),(200,14315123789751604543522),(212,10847144907794660253702),(213,4501415414540529909791),(224,396364601467789343),(230,516155),(240,95),(242,1342104577880981547),(243,4612217505312737574971),(249,1094476426558980268),(255,102816082641057),(263,6863017550670860615825),(269,65892212976519090115174422),(287,995364245313847356),(288,6936696433977169445009),(299,35665599340639317773172755),(301,34456821090472030252523526),(308,8486340029205837135903),(313,4612235508163488981045),(314,170161456621576387110593497139729249402946),(320,102816753819818),(323,14832607381),(324,1094498966950027442),(334,5829720631325326295087),(339,4929207422029854297158501204754463),(342,1094498968896454834),(354,302090619030650835145106874395),(358,56221692246185694637293599),(359,549472143847866394),(360,73450914551736047127232665),(361,68915671629080377819373713),(362,129206509232294),(363,95663820357678),(379,128104380170377),(380,125357010673832),(381,12550856885),(389,8707854096425366560916),(399,14794739153262386675778),(408,534855083523247076908274466960),(410,12027736546106405347334),(411,8928926761942944022556),(412,1094503364593860777),(418,968375087236792473),(422,40213568824058446978572162212319985695),(423,65289410570967669760229521),(426,128108541436054),(431,1094503917571219657),(433,128104380104841),(437,1035927976296177703),(438,129207784571087),(439,1486246157188956235),(451,133055739773139),(452,601709891970928209919810568360),(455,8523422700980582056135),(459,66498484158208914712928410),(462,8929264565456276480169),(465,15906209933),(477,73148535324720865052139567),(478,113812742340767),(494,4422025850815476087144288507650070),(496,4058765631409378418702),(497,3579091738697908314141),(502,15369650290),(503,544997684231815238),(512,995409880751382670),(513,128651115626587),(516,129206576603278),(526,30575955856385754019632212759615365137),(529,73450729890642175456633005),(530,45640417957587126308823057),(548,4612235490020875804698),(557,12215115830),(563,8523413693780991590574),(565,102815008735374),(566,990912328639266973),(576,1040455773166624918),(583,14832844956),(584,4169401061505165950993),(589,3579078210303484485654),(590,517963990832963654),(592,409860003831472142),(594,3210012709596625575950),(600,119310770569368),(603,4612194984015260246045),(604,194621209362531),(605,194621209395299),(607,15705358563),(608,16242229475),(609,16242262243),(610,16443482301),(616,12550774941),(618,4908925025725567396295265016414358),(620,292187098568775833105761493039),(623,1094501715594895538),(626,133606166454455),(629,64987400652649227045126286),(630,1058466322915647630),(631,8412701700842472407194),(632,12550660253),(634,15638249672),(635,15638003880),(637,14351864157160289329175),(638,563012083009732682),(642,4612095880082298912797),(647,119309226336310),(649,119310837670039),(655,15906717900),(656,15906717868),(657,15906472108),(668,2535603294400293739227754827317336),(669,20771662187728113116807950158910947416),(671,1089997568023396438),(676,102816283861146),(681,73146653689263102775509054),(685,8412701699742960402574),(686,128658095792295),(688,129206576603281),(690,16443654356),(691,16443654324),(692,16443408564),(703,103366643802269),(707,4612217503662664564767),(712,16242262139),(715,3948026620722459303962),(720,563013731606028348),(724,36574359866791184122036249),(729,571996609764109536384279568406),(733,1751936541212688390),(734,133053592060083),(735,114363102445583),(736,1823994135250616326),(737,1842008533760098310),(738,129207784308911),(740,2203913),(741,100066028085276),(742,4612235490020875821085),(743,297135834677144667480610062360),(744,562982392370028573),(746,4612217505313006010427),(747,53199193189131450421870623),(748,544999332425162777),(749,3350827),(750,14352080331592878678034),(751,119854821285981),(752,96768768712849),(753,14362271840),(756,391843406298734618),(757,247613398103517356855681761286),(758,581900129562122493580952182928),(759,122408351372412926619615298),(760,4612167936026263920666),(761,15052993570294320398402),(763,508960089509019662),(764,1094498968359354550),(765,819754100107386934),(767,102816283877533),(768,414381198463688735),(769,396364600662482975),(770,1035945569623597142),(772,4464621029226963206169),(773,1026942225639629000),(774,436896997308817433),(775,114363102478495),(776,1035927981598662798),(801,517946946456313882),(842,1035927981598785678),(845,113811266068650),(856,995409330659524750),(869,126458199982199),(901,8929061866084682678334),(912,8670811986741263925402),(914,129206509240495),(915,8966158076695788839119),(964,1094495120471548102),(965,783705507583754289),(966,4169387543009098809414),(967,508960089509019718),(968,126457662546031),(969,125359158403281),(970,113813011112078),(971,1040450275608510671),(972,15436464239),(973,33247747651866065744683025),(974,126451421356128),(975,126454038577241),(976,69518842983037269615321177),(977,10201464921),(978,114363102478507),(979,1058459725644046478),(980,1058459725644292241),(981,103366643826715),(982,837722313356206107),(983,127008962789574),(984,117570471193471488694116358),(985,1026940026482163865),(986,968390482211307670),(987,1035907085978312785),(988,711647912471961630),(990,4501537040870480265278),(991,4501550551669362376766),(992,6161744005855139651682),(993,455617249380839685924370309218),(994,8928908730499990937624),(995,1040456873416392902),(996,1094495670428688586),(997,8523422700980246069390),(998,8412692695292820635790),(999,1040449725382910150),(1000,1026937277300465809),(1001,4422075381113129935665513705496598),(1002,1035945575932575886),(1003,1058448728514674830),(1004,33249260347934903160397866),(1005,1094477526137757846),(1006,129206509420689),(1008,4243021385370123362333),(1009,1094478076094898346),(1010,981870488190722141),(1011,34396167955456709733639554803911876630),(1012,8670739917045080899614),(1013,833232459436818520),(1015,4169401061505165893649),(1016,128657491705979),(1017,15436791927),(1018,15435948139),(1019,126458401571015),(1020,391843406298734606),(1021,117659422089262),(1022,1058448728716075162),(1023,14362787959),(1024,15436529783),(1025,851272699154243614),(1026,8929264587448589607080),(1027,1058470169796755610),(1029,460566288716981280709896552462),(1030,62265435742876078841716768),(1031,1044962121573064870),(1032,8670992151613790937178),(1033,968374535870169230),(1034,1094498968695120022),(1035,981886981669904411),(1036,118211527385238),(1037,36574359983911165934223398),(1038,4464621031426389229606),(1039,783713753920839726),(1040,562982942729912346),(1042,129758144102575),(1043,28412044404924499361996814),(1044,436879402505281550),(1045,102266998014131),(1046,7490080713748104462364),(1047,127008761110703),(1048,125356742115481),(1049,968361891486441614),(1050,995348850271780944),(1051,2028404386284037923464322595741730),(1052,932341340871843994),(1053,1040450275608486038),(1054,87420771991598),(1055,292172589798517293947684085782),(1056,968388282986971311),(1057,14631256187),(1058,86322065391674),(1059,436899747497443360),(1060,1040449725382910154),(1061,1040455773166624934),(1062,4280162597888548397106),(1063,129207784546474),(1064,927828394320977935),(1065,8929210537655118815386),(1066,837748699420827695),(1067,601676641603649509459115859999),(1068,125357010518173),(1070,113261912449102),(1071,963870386419589150),(1073,117659958714422),(1074,4169243410226689130510),(1075,113810192195738),(1076,113812004143263),(1077,125356406612143),(1078,98967925784622),(1079,563016481593065532),(1080,963869287847886934),(1081,14315123807345938333762),(1082,98967590600828),(1085,100066162303006),(1086,113260301770782),(1087,129206509420686),(1088,96218006151322),(1089,10671595662),(1090,16309330098),(1091,12617998514),(1092,100067236364351),(1093,1040455772025569454),(1094,96217939001494),(1095,102816082550934),(1096,1062978718233223343),(1097,69519064343967803934179358),(1098,12214788192),(1099,1094504467595583658),(1100,981888633891168346),(1101,968388282987126926),(1102,13960339654),(1103,129207784276138),(1105,73450877460089516103991465),(1106,128653464559646),(1107,1044962120432017583),(1108,1040432130981970062),(1109,1094487969752801310),(1110,391843957598208031),(1112,102816082608270),(1113,98967590600824),(1114,1035946125889749142),(1115,103916399476766),(1116,1053905541636317280),(1117,1094498968963571890),(1118,65289927187904618030137497),(1119,1094498968963571893),(1120,66196252509633430609363084),(1121,981870487116439579),(1122,16309330130),(1123,102816149790879),(1124,102816552321087),(1126,15704383591),(1128,977394931881607310),(1129,15704899695),(1130,117659421843502),(1131,128654538301536),(1132,14631010397),(1133,129206173802669),(1134,15906513068),(1135,14295900304),(1136,100066296061983),(1137,517972787932676158),(1138,101717040799896),(1140,792727553399988360),(1141,968361341596418201),(1142,8486484158686758821927),(1143,601692660903777071975251804186),(1144,544999333096251417),(1145,4612235521361185693788),(1146,7674638252319962153096),(1147,28412671625756449282711574),(1148,113812742193233),(1149,8929070911222122463386),(1150,1040455773099507878),(1151,6826015962937036996744),(1152,292188609688972200265315115030),(1153,8486339996767291375641),(1155,2028404386284037923462673126932486),(1156,111611168940174),(1157,122406174417886809864421391),(1158,86869271273502),(1159,119309092487317),(1160,119308287082633),(1161,133054732361806),(1162,4612231017210325721117),(1163,563012083009683516),(1164,37783433413511580656222258),(1165,517963990832963606),(1166,121510196510876),(1167,1094477526070444062),(1169,102816283893914),(1171,8412701699742960443534),(1172,1067450430144184464),(1173,990912328639144095),(1174,111612981035162),(1175,37783396506510983275405337),(1176,33249260347934903093248014),(1177,8966135553749580988598),(1178,73148498237530650025009168),(1179,15772434587),(1180,1089973926376104090),(1181,725166957623975991),(1182,1058466322848465038),(1183,4464621025928092524561),(1184,15772434575),(1185,62871706577752443885592712),(1186,7600896314770914394139),(1187,3800308532600855977998),(1188,120410080493661),(1189,102816082567322),(1190,1058448728581857422),(1192,34156212967058508525912081),(1193,927820695659610193),(1194,36876591447815424003498039),(1195,1040432681274695830),(1196,120410617757855),(1197,4464643520833666670617),(1198,33248374904215516744040465),(1199,8080642289268698595479),(1200,842269349196808334),(1201,96218677321870),(1202,96218408771726),(1203,7785075503138874343474),(1204,549504033309384766),(1205,4612231017210728341529),(1206,6161743979463571816470),(1207,123315045737123898500644930),(1208,837756402579406875),(1209,129205167079578),(1210,129207784661199),(1211,981902378725728346),(1212,8929260026667310235710),(1213,7896026205551489368087),(1214,73450729886136926427553966),(1215,1058466323049865370),(1216,7416487435123968778406),(1217,1040449725315416223),(1218,1103448437078949944),(1220,1094495120404332698),(1221,1040449725315760270),(1222,13960339611),(1223,37783396492999085888364600),(1224,96768768606367),(1225,1026942225639637192),(1226,8929278038866796462142),(1227,936862535503962271),(1228,111612242813070),(1229,118211594494102),(1230,120410617782426),(1231,1026942225236975816),(1233,35667370430758769427669039),(1234,120960977617099),(1235,14765744338),(1236,129205234262173),(1237,8486475169637500305608),(1238,1089968428347703312),(1239,129204361674894),(1240,1089970077414260850),(1241,932356186829086879),(1242,7674746342010023714956),(1243,779210707002671252),(1244,87971601793169),(1245,65894057876123486882488358),(1246,1094503914618151066),(1247,102815948423322),(1248,129758144315579),(1249,837768498281513018),(1250,36876296263881447094837295),(1251,1040455772025569327),(1252,986391134678106271),(1253,981886985562701887),(1254,467993324858934834043308744728),(1255,113812742299790),(1256,1094495120471548054),(1257,133605831188693),(1258,129206173704365),(1259,1058466322915647686),(1260,6715398548333900587023),(1261,96218677125262),(1262,8929151952371149709393),(1263,542253404097766928464012894233),(1264,8670996659618042208458),(1265,133056142303399),(1267,127007620407462),(1269,109412682498185),(1270,62265435603264490393239584),(1271,4612231017211601076283),(1272,65889999335702848554131485),(1273,4612167953620597465117),(1274,1094503917235429559),(1275,3468253615829677219862),(1276,4464643547774855872537),(1277,330792015699211742642340173531553370202134),(1278,8412544056711290527897),(1279,1040449725517127830),(1280,698126668229468234),(1281,4501550550020094935102),(1282,3357699267022003896351),(1283,716156463458951310),(1284,968387730009694353),(1285,1099011914909311159),(1286,7896026206651471315096),(1287,986376289995956366),(1288,517974437200117819),(1289,16443408573),(1290,28413114347605971907616790),(1291,33249039131134402605867025),(1292,28412671625748202878320657),(1293,2297231317234783067043304129068399760538591254),(1294,124806986391724),(1295,4949509648649100976788615798947899),(1296,133053592027315),(1297,4464548966683915132960),(1298,579401882031292825292264669216),(1299,563003285842886688),(1300,3579064710501799034897),(1302,8929066404873313271962),(1303,36875705900513246224801823),(1304,113810125045910),(1305,4612122919274195189789),(1306,4612122919274195181597),(1307,4612217503662866128958),(1308,1040450275608436886),(1309,133606502392039),(1311,1089973926376063130),(1312,12416393279),(1313,87971601801366),(1314,129205301215389),(1315,10738720918),(1316,6715330998190666883126),(1317,113813011087519),(1318,842274297200484497),(1320,1094503917571096746),(1321,409860003831472150),(1322,941364485729558681),(1323,941305654743367768),(1324,129204361674911),(1325,531483586009358398),(1326,508950193568473105),(1327,102266258841655),(1328,8486331036855090659496),(1329,8486466158589753508040),(1331,69521204589668203077492895),(1332,16242098295),(1333,4353868498943659786262),(1334,531485236350664763),(1335,1094504467595583690),(1336,544983389170819097),(1337,73148498138464653838893118),(1338,3579091739248066535449),(1339,8560329705974331457736),(1340,133605831114962),(1341,8966176092744169717970),(1342,460560848329373532054865829910),(1343,28412044404923949471973401),(1344,96768768688283),(1345,8486285967319685120062),(1346,37783101264018667076845585),(1347,120410617757883),(1348,11812593830),(1349,3468402267055859392541),(1350,34760196396652087761952794),(1351,101716369547318),(1352,37782879889577884168896591),(1353,15839617250),(1354,102815075917974),(1355,842273746370945177),(1356,103366643761311),(1357,3578947591070816616470),(1358,102266796490815),(1359,981886983817895994),(1360,4501501001627026833463),(1361,103916332564659),(1362,4612217502013598588990),(1363,563014831990071358),(1364,990879889623326868),(1365,1053944575707963435),(1366,133603280773303),(1367,3984978655114472972330),(1368,4501550550019490693175),(1369,3210012722241076453390),(1370,36558212023970648495807031495010541590),(1371,1058472918575866025),(1372,36876591447815424607707186),(1373,8486466158589753516232),(1374,4501523517975896342554),(1376,129207784677578),(1377,1094503917571113162),(1378,1058470171944542412),(1379,4501537040870077489214),(1380,4501537040870480265275),(1381,1058472370632253582),(1382,4243233073796210999343),(1383,4612231017211601076286),(1384,36876702119275416791932990),(1386,6604483882421463040082),(1387,73148498129451406196195387),(1388,120407261962382),(1389,3948026620171965292614),(1390,87971601694743),(1391,129207382007995),(1392,4353895520541424107599),(1393,698105774689484831),(1394,562999986703556637),(1395,810743601982406702),(1396,129205167038618),(1397,8929264583050610270409),(1398,563016481593196636),(1399,6420183078717662928942),(1400,35893516906349038996672578884435828810),(1401,8929206035155875692742),(1403,222108463186019),(1404,129200670122077),(1405,1026924630433398941),(1406,1226685282260015467361762109561884892551757890),(1407,129207382007965),(1408,4612231017211802509404),(1409,7785075503138941591602),(1410,1094495120404332701),(1411,70124486732194071539032209),(1413,129207784521915),(1414,4464621029226963197977),(1415,4612231018861204144216),(1416,127008761258150),(1417,8486484114706763808800),(1418,8966158075593995247784),(1419,9039940540592490430638),(1422,1094477526137757862),(1423,990912328639144093),(1424,4612122919273658318877),(1425,1026942225773822109),(1426,4612194978517702271008),(1427,508960090381475872),(1428,8560329705972183711912),(1431,1058460825156141226),(1432,8929282601847367581903),(1433,15620234283016632912183898308027228174),(1434,8929070911221921120426),(1436,8966158069548157657238),(1438,53199119357155448965939336),(1439,73450729886136926427529384),(1440,1044962122311327951),(1441,508960090113040416),(1442,1058466323519676623),(1443,5829734140473866838046),(1444,1058460824954568874),(1445,114363102445713),(1446,6715425585332479049791),(1447,4612194978515822813201),(1448,127008023118031),(1449,87971601817742),(1450,1040456873416532166),(1451,8412701696994047139994),(1452,1058472920455176334),(1453,7342335626572550955106),(1454,1067478470241165512),(1455,3529537925511141810234006117400608),(1456,4243174525351855054870),(1457,8486466111304243068990),(1458,6678442016945235722380),(1459,972895731106570441),(1460,846779546095444138),(1461,48664909506187461743329310),(1462,8375353294700285845542),(1463,73146875104243433854066857),(1464,563013732343996476),(1465,37783396492990287110930457),(1466,932333094467453073),(1467,6309335972843594014818),(1469,8966176092744169619654),(1471,436899747228549145),(1472,87971601817745),(1473,66196141802114401211973664),(1474,103366643802266),(1475,927841585306673206),(1476,102265185591326),(1477,36574175444404033942659089),(1478,123615100291544634567647238),(1479,851283146058317978),(1480,102816485294234),(1481,819754099772031030),(1482,986391685037899933),(1483,124807925784691),(1484,4169401061505165942801),(1485,56221765636780341953028118),(1487,113261912383542),(1488,4612185971318447603792),(1489,1058449279075868826),(1490,1094503917571219669),(1491,113813011087535),(1492,12214255646),(1494,1094478076094881962),(1495,62871485144761566481203340),(1496,851280396406726710),(1497,553996086655254608),(1498,508960090381549647),(1499,1040428282691272873),(1500,4929209907280251825732771807944751),(1501,73148055371556043652522006),(1502,837769597994262591),(1503,3357586662186302021646),(1504,8523422699330979070151),(1505,711654512695975969),(1508,36876591452328370083913778),(1509,95667176079409),(1510,125908511481958),(1512,465521978694990563564387024926),(1513,133055739748507),(1514,810742502202261534),(1515,34156102417216049057505294),(1516,537328847096122237376208683148),(1517,133605830893746),(1518,4612231017210728382493),(1519,8486322025807343861928),(1520,3579091739247462580241),(1521,16242221173),(1522,68613144909146062205116446),(1523,1094503917571063974),(1524,1094503917638443174),(1525,8375664084311025746090),(1527,121510666354899),(1528,113259362132049),(1529,85768417288283),(1530,87421577068602),(1531,1089970077414260853),(1532,702645111263797276),(1533,981868288160776281),(1534,124806650757288),(1537,4464621025928226742289),(1538,968376736504078478),(1539,986391685037899935),(1540,981884786002575423),(1541,100067235856447),(1542,37783396411923842470223897),(1543,119857237205085),(1545,8929205985121787617370),(1546,846779545021571226),(1547,103366643679391),(1548,8929066404873380380826),(1549,100067235987519),(1550,129204495949967),(1551,819750799357239312),(1552,4353868498392762753046),(1553,15638143144),(1554,1094495120403939471),(1555,133605361377451),(1556,981871586695684126),(1557,8523233530552564129959),(1558,7969961829223346978968),(1559,37783396492999086156800060),(1561,37783396411906800039993369),(1562,102816149790865),(1563,4501537040869876023343),(1564,1089956879851757596),(1565,819743103312715800),(1566,1094498966547349654),(1567,8929206034048377094166),(1568,15638077608),(1569,8412557571359201657000),(1570,10201276503),(1571,563003285842821152),(1572,5829855740962542395422),(1573,14362542169),(1574,133049028092016),(1575,1053910488633172043),(1576,7896134288640320413774),(1577,1058472916629209118),(1578,86871619870750),(1579,12282224793),(1580,1058445978594369566),(1581,128104850071694),(1582,35667112144808293027143702),(1583,8634098642579275219111),(1585,4612167936026263937053),(1586,15705358447),(1587,65288783476248604570755208),(1588,7600878300365559554063),(1589,977391082450165909),(1590,4612217505313006010430),(1591,86871888592929),(1592,133605830852786),(1593,120406858768467),(1594,8670996655768945770638),(1595,15705260155),(1596,927820696397815889),(1597,7600761199081552486428),(1598,8634058124475139063920),(1599,1026922432148373672),(1600,981884784928833599),(1601,4612231017210392829981),(1602,129204428857486),(1603,129204428857503),(1604,133051511119902),(1605,111613048217770),(1606,1058449279075877039),(1607,1925349),(1608,16242131067),(1609,1035941172315086919),(1611,12215107647),(1612,5571448188348534546502),(1613,1099011914909573335),(1614,11812593819),(1615,127008760987814),(1617,4612194978516896579613),(1618,10603716638),(1619,31133418919791602168225814),(1620,126452159619177),(1621,96218006151325),(1623,65894353078105948973416480),(1624,129207314825403),(1625,8412557571359201697937),(1626,103366643761295),(1627,8412710711340798935190),(1629,129207784317098),(1630,711647909250457630),(1631,37783396492999086157029405),(1632,1040455770481934478),(1633,69823878640316744065187990),(1634,5829734140473732726814),(1635,127005338452137),(1636,133601266884638),(1637,7600770183740147687454),(1638,1040418382992457758),(1639,1040418383730794526),(1640,120410617364623),(1641,810742502202212376),(1642,1053941280395296874),(1643,3357663238223441420305),(1644,1094473677444317352),(1645,837755300114481183),(1647,8486430115490425069607),(1648,549472143847800858),(1649,4243233079294842822703),(1650,128658296397871),(1651,102266259095598),(1652,981870484633411611),(1653,481917598943272974),(1655,486447588594638895),(1656,102266795712559),(1657,3948017612972643278879),(1658,96768768655403),(1659,128655343706227),(1660,963870386016215063),(1661,4243030392569445408790),(1662,702645114417979425),(1663,517946396499173414),(1664,711654509138894875),(1665,79167052046361),(1666,3947868970543292342289),(1667,98967590600800),(1668,1035926881885814886),(1670,8966144560948835467414),(1671,1094495120404390089),(1672,4058639521273291726862),(1673,563014831990095931),(1674,8255234144),(1675,15704481888),(1676,14630740064),(1678,8966176068552027988146),(1679,299617156619161784526542594073),(1680,15704481904),(1681,927794302950825999),(1682,16443654361),(1683,539805937133561809179447034001),(1684,8928755616911035449406),(1685,10603716655),(1686,549504033107984443),(1687,67078129041470),(1688,4746653354682745509547569660157966),(1689,128656685785135),(1691,56826413437437686773571754),(1693,34155954712645875041427470),(1694,927841589534507071),(1695,1099011913835569335),(1696,3800452665383265624078),(1697,8744693534779314937998),(1700,3210089283434741751825),(1701,644064778452729887),(1702,8043600124601765904416),(1703,102815075917969),(1704,87971601760401),(1705,129207784661162),(1706,8043483031011857203232),(1707,788217906391654545),(1708,129207784399023),(1709,8929278100440118706238),(1710,563014832191529022),(1711,463044889653476986965352742972),(1713,129207784399020),(1714,113811198918825),(1715,127005875372207),(1716,1058458625931321514),(1717,129207784399017),(1718,8966176086145354850458),(1720,119854217388122),(1721,644062579161038879),(1722,13825335403),(1723,126457662529583),(1724,3579091739247999451153),(1725,100063813394486),(1726,6715047236225407901710),(1728,4169401059855294529565),(1729,65894057912181973064597536),(1730,788225053955334286),(1731,6715326495140123959319),(1732,101166680875153),(1733,7600707130047299518496),(1734,8633607704034765561918),(1735,13825335343),(1736,981863890114289680),(1737,27505977261045477401681949),(1738,981870488190181403),(1740,65889999335705049120899103),(1741,4280162600086766542898),(1745,8043744286519219970071),(1747,103366643785882),(1748,66497856833787026402918545),(1749,53198971783200660266270860),(1751,133605897912431),(1752,6715051742027816812576),(1753,12483256432),(1754,7674566190327676370993),(1755,6863008500583537827867),(1756,65288783485260751829147798),(1758,1094492919233421465),(1760,7674566196924947480712),(1761,55616823422429918951276689),(1763,1094478076094881946),(1764,14630740080),(1765,1053955570891857998),(1766,126454441369630),(1767,1053962166686457949),(1768,63173938086708093874684044),(1769,6493974569610265067601),(1772,1026919682966642856),(1773,819742001586921502),(1774,126456051982451),(1775,6862891410292029530143),(1776,133056611958907),(1778,36574359938868021761269782),(1779,119858982215770),(1780,127008761061545),(1781,1053944577990287390),(1782,702640713216827423),(1783,1040455770951762088),(1786,128655343706218),(1787,62265435742876078841724960),(1788,6862837367096501084191),(1789,12483256427),(1790,1053944579600900150),(1791,1053944574902657067),(1792,12214829175),(1793,128653464657950),(1794,510074821463118411335620493359),(1795,99517682008208),(1796,7600896314764337471503),(1797,460561451131918721457049550862),(1798,819750799961473087),(1799,1089957979497127966),(1800,65891770268191365246746649),(1801,981886983952359454),(1802,837768498281513083),(1804,16241868923),(1805,7600770206280807202849),(1806,102266796171322),(1807,119856432111632),(1808,1031403486014873631),(1809,1035947769452257382),(1810,702614320642777105),(1812,7600761203479598972961),(1816,3579078210303417303057),(1817,133053390217307),(1818,133055538217083),(1819,981886983549706264),(1820,12214788208),(1821,1035927980054863896),(1822,981886985562972214),(1824,711654513232846881),(1825,98967590600816),(1826,15704998011),(1828,26297051441430848226975769),(1829,8929187969073272307774),(1830,927825092632322126),(1831,981886981401468955),(1832,981883686357368922),(1833,837753100084912186),(1835,810742502202146832),(1836,1094503917571096749),(1838,83571206004825),(1839,85769960824925),(1841,927827291655610446),(1842,62265288168923489165336608),(1843,85769423954013),(1845,963853891463290969),(1846,810745250981224560),(1847,7600743158844318515232),(1848,711652310518079505),(1849,711652313672720417),(1850,117658214129692),(1851,539806542260518367199908053025),(1853,702645112270495777),(1854,56826155070416369027842188),(1857,846777896626552977),(1858,126456320417850),(1859,86868868063262),(1860,8929075406574271570034),(1861,1094503917570973879),(1862,34564126641378030866406233537574592537),(1863,1094503914618151085),(1866,581898014900808513559896252438),(1873,8154384211972057055372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12043a08d931225 0x13544df84c30226 0xa9466181b103de 0x29a43b1866f017e) (w 0x120615c84e50ad6 0x11140c084d50c45 0x12ac18980a307b2 0x8441068143095a)) (q (w 0x144446c834d17fa 0x3cc01681130a2a 0xeec17d81fb0e42 0x2dc00b82b909ca) (w 0x199a1a6cd2b014a 0x3354479819f090a 0x164443a8bf71c86 0x12041a689948adf))) (q (q (w 0x2dc00b84e50776 0x29521a6cd2b014a 0x944c683130f2a 0x390c108820d0a3a) (w 0x7ec17d85110e42 0x14ac4698d8f0702 0xae40528217069a 0xe1c658434d802e)) (q (w 0x1476648859115be 0x24c22287e71435 0x65c66180a3017e 0xeec240834d0326) (w 0x2dc0528d2b09ca 0x21d21a6c0170572 0x16be4d884818b12 0xce2314c667033d)))) (q (q (q (w 0x98c59f87db054e 0x7c412842a78572 0x5f418946879976 0x29c541471185de) (w 0x29400b82a70e43 0x1ca61a682171a56 0x213c562880d00a9 0x97438885af03e2)) (q (w 0x130415c8a610d0e 0xa9c39485911922 0x34ac0528017069a 0xbb47414055842e) (w 0x9740c085af0d0f 0x16446b58a6100aa 0xd3415384c10e52 0xae40528d2b042e))) (q (q (w 0x940424055802e 0x26f46f6801f054f 0x25f425f81c90e22 0xbec2728c71167e) (w 0x56415c8263163a 0x162461b862e869b 0x34ac31a86310ad6 0x5c02a834d02ca)) (q (w 0x139610b80a5016e 0x15ac2c48c370cd9 0x34ac1dd8c6f0cde 0x85c05b834d02be) (w 0x2de052801700aa 0x298412e85af0b71 0x2940ac86871a56 0xeee10b8799014e))))) (q (q (q (q (w 0x1e641dd8d6b1329 0x139405b84c1014e 0x5c15c8055069a 0x5e0528d2b042e) (w 0x247c3478b470d25 0x183a00bc017014a 0x121463d405586fe 0x300c37740a598f2)) (q (w 0x2de31f861d0de6 0x111c396434d839a 0xf6433643bb8c9e 0xf145f844e58c2a) (w 0x40443345af8792 0x12bc51984e48c1f 0x18d424887808d0f 0x111c33047298d0e))) (q (q (w 0x312c39446618c6e 0x1e023edccfd0f77 0x1e6431a8aab12a2 0xf8c5fd47df842e) (w 0x1f9e080815087c7 0x12bc73b883508e1 0x54c033802917e2 0x1f9c0608c4b0202)) (q (w 0x23623f6c01702e6 0x20266fb84ab12ea 0x204c0cf802d1cb1 0x6c45498941099e) (w 0x30415182a504be 0x12f4404480d897a 0x33f400b880d1896 0x19c20448098fda)))) (q (q (q (w 0x30445a87b511be 0x208e67e87288f6b 0xf9c1f148358fda 0x312c06087b513a2) (w 0x20d421f8bf91ca6 0xf8e3f680171012 0x12bc1e4805517e1 0x15667e8017195e)) (q (w 0x3041518b391b15 0x1fb467e801700aa 0x274459c8d8280ab 0x10fc62580c10546) (w 0x1fb467e801700aa 0x2fe42828bfa80ab 0xfdc3ef80b70d0e 0xa9453c82530342))) (q (q (w 0x12fc06088150546 0x33f41f180550fb6 0x1561a680170fda 0x4041288c1d02a5) (w 0xf8e0b98a450626 0x234c72580c10fcd 0x386410b817307c6 0xe7602a839d002e)) (q (w 0x10ec19f8bf11641 0x39745fc8c4b0182 0x33f400b8729087e 0x386410b8721073a) (w 0x2e0202ac34d00aa 0x2ee4563439d82f2 0x54c52b898c87c7 0x39ec1f18e2900c2)))))) (q (q (q (q (q (w 0x23646258e45195e 0xa7c08782ac80c3 0x327c02c815502a6 0x2b62390c4bd101a) (w 0xe6c6a147b580b2 0x197228fc5210a3e 0x1840e6863f14ea 0x3040158c4b0a3e)) (q (w 0x1ed40aa815311b2 0xe74107872100b2 0x18602a801702f2 0xc4a390c0591211) (w 0xe261c4824d11b6 0x12ac73d83e31c51 0xf8e62588d91086 0x7343758ca70dc1))) (q (q (w 0x1f541c4851f07c6 0x30401580931896 0x1c8415281530146 0x1840db80590f6a) (w 0x5e410b839d041e 0x152030c01700aa 0x19ca0dbc017073a 0x1f142558169066e)) (q (w 0x26d2107c8d91896 0xcde46e85230642 0x19bc3388b010cd5 0x32bc73d81690ce6) (w 0xc4c12683370a22 0x5e43e2820f05c6 0x2a34372420f91b2 0x7c10781cd0de2)))) (q (q (q (w 0x54c46c80f30056 0x24c02c87b50e42 0x3040aa420f82f2 0x2b1c714433780b2) (w 0x83a1c4c4ab1cf6 0x5e40db8061066e 0x5c62b8055002e 0x39f417981f280ab)) (q (w 0x5440a9829b003a 0x5cc15c82b30202 0x6de25e8b1480c3 0x734107c9030c7d) (w 0x1540308016866f 0x15415c8c4b1046 0xf8e72285b880c3 0x343228fc0670f95))) (q (q (w 0x1f161fb810f118a 0x19b433886090cd1 0xc3c02a47db8c6e 0x1fb60608a468fbf) (w 0x1863ef801700c2 0x214045835d0035 0x7c0f9824d0037 0x1640aa81530536)) (q (w 0x5e402a82b70572 0x1bca030c01700c2 0x18fc37a86f116e6 0x7342a9429b839a) (w 0x39f46c782f31386 0x4040a9801d00ce 0x5c3f68c4b1046 0x15415b82b90566))))) (q (q (q (q (w 0x154a3efc7df00c2 0x6c1268e6d0a56 0x5e402c8153003e 0xacc15b87df0536) (w 0xaa415c8061002e 0x75c17b405580aa 0x84e10983a280c3 0x361a17bc2470bc1)) (q (w 0x93c73643a3851e 0x14160e685048aa7 0x35022f0c75710d5 0x127c56d44a38946) (w 0x202617f8a7e8fbf 0x2a1224cc4991445 0x15c42d44815892a 0x208e1318d1c8b53))) (q (q (w 0x251a41ac189106d 0x14cc26c483785fa 0x216e0e68d3089b3 0x2852430c189120d) (w 0x129c47b4867892a 0x125e24b8d78894f 0xa5a43bc49516c1 0x654451487985fa)) (q (w 0x5860b08b329143 0x382a451c1cd1c09 0x73450f48af994a 0x125624a8856918b) (w 0x20ca42bc4bd0a99 0x5cc507483382ee 0x16de2db8e0c9197 0x165a467c1cd19f5)))) (q (q (q (w 0x147470c449f893e 0x165e1808e488a3b 0x14e226cc57909b1 0x339442d45398b4e) (w 0x219e0af886690b7 0x2efa473c301094d 0xa442948f782be 0xa8c0a589229207)) (q (w 0x24d2482c30f04c6 0x5643dd490787b2 0x5c0b9817702f2 0x54405d87ba9213) (w 0x242402a8017021a 0x40c1778c148f77 0x44448181529227 0x1eec54b8cfc9207))) (q (q (w 0x242402a80171226 0x242402a80171a9e 0x39bc4a48d828f77 0x56440980670052) (w 0x3012409c17702f2 0x204e4098909829a 0x2a543dd8055002e 0x5c3dd80c100aa)) (q (w 0x189423e8614802f 0x826104819e80ab 0x1d323ddc24319d5 0x1e742c0491f8a32) (w 0xbc4298c3e8b03 0x5dc622830905ba 0x5c0a580a30e46 0x16062c0875290a7))))))) (q (q (q (q (q (q (w 0x2dc4038811b1601 0x1c3c4a98aa5009e 0x156410b878b0c4e 0x2364580411b8a32) (w 0x330c5fa8da69243 0x214c18783090b02 0x27bc37385590e92 0x31143aa852b0ea2)) (q (w 0x1d4c0bb85e30e46 0x160600b874f002e 0x2414429cd130dcd 0x178c3a7852b0b02) (w 0x1b9a2c0c0170eaa 0x13c25149059a5a 0x1d3c2c48c369247 0x34ac53487550ea2))) (q (q (w 0x1d3a492c0170b02 0x131416d49358a56 0x1b9c1f382631a7e 0x230c07a842b156a) (w 0x251e332814301e6 0x251c025817f0c4d 0x312c32380ab028e 0x178c3918d2b02b2)) (q (w 0x5c49285810d06 0x98c07a86e68e47 0x51c05182a3028a 0x5f431386650096) (w 0x1a0c39182b90302 0x16046958159002e 0x332c3444581924a 0x1bac19986e08e47)))) (q (q (q (w 0x251e2c5862c924b 0x166c312494f8c6a 0x87426b49518c3a 0x1b9a10ec4b509fe) (w 0xa724bec73514a6 0x90c316429d8a56 0x16e20f1c1e31bfe 0x14ac2c48519043a)) (q (w 0x244c4908754843b 0x248600b874f0e9a 0x7ec1718d5f05c1 0x23624c3c10d182e) (w 0x160449089871226 0x240c00b87530eaa 0x160600b85810ea2 0x1d542c48a691a5d))) (q (q (w 0x7343a7852b0ea2 0x160600b85810dce 0x1d443aa88d910dd 0x56c33649038ea6) (w 0xbac45949138d1a 0xbac4d8492185da 0xbbc5ca498785da 0x29a400b8d28932b)) (q (w 0x5c49a85811a56 0x26861788d068b03 0x270a4dac2f10625 0xf4c25149e59a26) (w 0x24d4556885293d3 0x160400b85e30eaa 0x27a602789e890a7 0xbb417588a11a0d))))) (q (q (q (q (w 0x1d342c589050606 0x2db2450c0170eaa 0x684482c74b0f3a 0x24d458e8e8b13ea) (w 0x344c3aa4a15802e 0x228450a86e70bc6 0x214c181874f126a 0x160600b85e30b02)) (q (w 0x18ca2f1c211113d 0x125e3a98731092e 0x2f8c3b1884d0ead 0x310c3ad82531886) (w 0x12440be8c4490a7 0x1dfc31984971cbe 0x124437344978e62 0x734450c6ef0c3a))) (q (q (w 0x286e2938b12942b 0x1a3432780ab1775 0x35540b98e4b1436 0x14fc6258e1902b2) (w 0x1b8c22286e68a7f 0x287e0e68a150dc7 0x355422286050e59 0x1992302ce1914e6)) (q (w 0x1d4439a86e7122a 0x1c62302c6050eaa 0x1e463c8876d0a66 0x14fc5988a238b72) (w 0x14fe70c84c114d2 0x1972515c4451235 0x1bbc373861d169e 0x14ea51ec1cd0dea)))) (q (q (q (w 0x21d47218485088a 0x341c314887117ee 0x29a417782eb05da 0x1b9c5ee865c8a77) (w 0x16ac29d86f50de2 0x227a29dc2e3039a 0x2b9a522c2ed03ee 0x293e67382eb05da)) (q (w 0x29560e6829b0dcd 0x295e3a585330e1d 0x168c2cf847f1871 0x12922cfc59f1826) (w 0x18d432a871f009a 0x1a0a530c7330d26 0x29965e186271c4a 0x29ce72185271a11))) (q (q (w 0x28cc3db817f0cd1 0x277c3464a75895e 0x289c336873f02e6 0x1cb4327874f1466) (w 0x1d2a4efc1590f02 0x29d60ac877314ea 0x29fe3aa84450e65 0x8724f2c9e510d9)) (q (w 0x1d2c3aa874d0f3a 0x5c05387510e9e 0x213412987c2843b 0x21362748559096a) (w 0x2f2a489c9130c9d 0x56c3324a8382f2 0x12fc17d8c70950b 0x15b451b4a8d84c6)))))) (q (q (q (q (q (w 0x1d2c3a987550e6a 0x2a5e5a1871e952b 0x146448b89490b3d 0x160c2748d088b3f) (w 0x160e0538e4317ee 0x92410b8c6513c9 0x213437549e5848a 0x1bd437886ef0dda)) (q (w 0x29d2426cc65039a 0x30bc3764a758f3e 0x16e40e686f10dde 0x2ad663282e31557) (w 0x29c7228c651555 0x16f43e14aab85c6 0x1dec3b98ca9096a 0x29c63287850f02))) (q (q (w 0x1bbc4c786ea8f87 0x16e40e686f50de2 0x2afe1ec8d90931f 0x2b4e3c38d130de5) (w 0x124445988bf1c21 0x1dfc31982450492 0x2b6640a861c917f 0x18723dfc7bf0e95)) (q (w 0x2b6e31f86e71716 0x14e2573c19516dd 0x15b46894af588f6 0x1d4428f811a9603) (w 0x5e43a686650e92 0x5642d88d2b0182 0x72c402411b802e 0x150a0e5cb411096)))) (q (q (q (w 0x147c45148058ab2 0x2a0c3a486e70e9a 0x1d3228fc0c102f2 0x1994373868318c6) (w 0x1e6e121879a9507 0x2a92541ca830ea9 0x1d443a6870f0ad6 0x2c26682874c954b)) (q (w 0x19f2589c2491acd 0x2c56341861717c2 0x189c39a8cd70e1d 0x2c5658a8d830dce) (w 0x2c6636180170ea9 0x29e2250c4a10e69 0x2c6e1fb89a713a6 0x2b9a595c52f0e29))) (q (q (w 0x224c3484ae7856e 0x202c34548938d1a 0x1bac2cd873a9017 0x73450f86f2965b) (w 0x1bbc29386ea943f 0x1d3c293874a9667 0x185c7468612966f 0x12441e48bf10c46)) (q (w 0x11146834623895e 0x19e259dc8711166 0x1fbc3154b3f9c1e 0x1cb4222874e968f) (w 0x3174370472d8efe 0x1b8c3794b618dce 0x29c61f38a708dc7 0x2dbe37385990e99))))) (q (q (q (q (w 0xd1421c825312cd 0x18fc25a80bf0572 0x378437886eb0dda 0x1afc2748b0e896b) (w 0x235436086b90d7a 0x259e0538b190b02 0x2424587cae91ac5 0x130440986b5043a)) (q (w 0x5f431d490992ce 0x12bc242844f0cb2 0x18ea4b3c1590b3a 0x60432c8b719866) (w 0x259c1ec861902fe 0x1ad435d85590a32 0x1b0416b86bd0d7e 0x56458c8591043a))) (q (q (w 0x1d2c68a85b8843b 0x2dce05380171a56 0x259c28b81fb0a19 0x145e16b85ab0d6a) (w 0xf241e7836d0d5d 0x1afc35a85590a2e 0x8745b986c10d7a 0x2c643cc84c11212)) (q (w 0x1af45af86b4843b 0x56458c858111aa 0x46c0338aa486db 0xa940d884d5180a) (w 0xc3c58c80c102e6 0x15ac14e80170e9e 0x1d3c3a887530b12 0xdb410e8b19002e)))) (q (q (q (w 0x1aec28c89668237 0x1afc2ac82d70b56 0x145e35e83d90d82 0x135615281b109a9) (w 0x135405f89a90305 0xc3c18486190a2e 0x303431d44d58d6a 0x13540bf81810cb2)) (q (w 0x46c36086b51026 0x56458c821d06da 0x12a208dc309155a 0x1af458c8aef103e) (w 0x1fac169421d8d6a 0x156435b8b990c32 0x1af435f8a350cb2 0x1ad410e86750d82))) (q (q (w 0x2c642c08a6911aa 0x32cc198421d8236 0x22f41a287111b72 0x113c31d80bf0572) (w 0xa743a7436d887e 0x1d4c3a8856b0b12 0x46c3f68b19002e 0x2e6430c429d843a)) (q (w 0x1ad435e86b705a6 0x19643f587ed0cea 0x15642d886b5146a 0x1fb433a8b190d7e) (w 0x1adc35a836d05ae 0x46c10e829d0d82 0x2c7425987c0843b 0x1ae441189f509d2)))))))) (q (q (q (q (q (q (q (w 0x16d435e86c1151a 0x1f8c2598b76853b 0x1aec5278c710a32 0xa74745833905f6) (w 0xb5c35e85ab0b6a 0x98c58c85810ff6 0x34ac54a429d843a 0x148c19080cd002e)) (q (w 0x6344de802d0a22 0x2a3474787ed03f6 0xa7410e811b0f32 0x33610e826309be) (w 0x14ac3a989ef0ea1 0x339c00b86e70e9e 0xc4a08dcb19019a 0x2c043a5421d849e))) (q (q (w 0x1b9c3a7852b0ea6 0x2c640668ce7002e 0xc3c406851e853b 0x86e051821a85a7) (w 0x86c15182530b99 0x199425e8b1b0437 0x2c64373858f1506 0xb4c341830f02b2)) (q (w 0x5c2c0811b053a 0x1b9a17dc0cd19ce 0x107219cc6271612 0xbec0bf86270f16) (w 0x56418782d30d06 0x7343a7852b0b02 0x33467380170dce 0x86a169c29d0236)))) (q (q (q (w 0xb4458d864702b6 0x163c5418665097a 0x1fb43418b190dce 0x160414e811b05a6) (w 0x56e0668ce7002e 0x86e3a7878b0671 0x1cd402b87270e1d 0x7343a48a53028e)) (q (w 0x262c1b38cee85f7 0x52402280570e1e 0x343c6da4339839a 0x11bc0148b2319d6) (w 0x3fc39a83f71312 0xbec19c80f3027e 0x339c051821b006a 0x1d3428c86e70e92))) (q (q (w 0x1e2c45142fb8e9e 0x2ce412f819f1b12 0xbec15282a30362 0x1d243a78ce70e9a) (w 0x340c21242fb8dce 0x2ebc5bd43398c4e 0x362429188dd0642 0x250454982130672)) (q (w 0x5c32384bd0e92 0x67c6c485ec8673 0xa9415181b104be 0xbec25e82d10672) (w 0x7343a48b1902b6 0xb4c3f686830dce 0x5c2c0829d0236 0x39f20adc0cd19ce))))) (q (q (q (q (w 0xae4159801b004a 0x2a0c10d803f056e 0xadc63f81b70606 0x1fb4341815b061a) (w 0x1d2408d829d05a6 0x33467380170b02 0x46e0fa81fe819b 0x29140fb8cbb0625)) (q (w 0xa8411482d882b7 0x7a42c188b28363 0xc3415b83031a6e 0x33620dbc2a90566) (w 0x6b444382eb05da 0x7ca10dc263163a 0x98c10d83030846 0x1d7c636875a8437))) (q (q (w 0x56c62188530ed2 0xc4412282490362 0xc4c10d80a70982 0x33542cf88748363) (w 0x6b401489211c86 0x7d454482351502 0xc1c17782eb05da 0x56c2c881b105c6)) (q (w 0x33410d84c10236 0x56e10d81b68237 0x46a0d8c1ad1511 0x21aa08dc0cd02b6) (w 0x6cc1508d6704ba 0x28740f48d3682b7 0x132c0ad830d0606 0x46e066811b105e)))) (q (q (q (w 0x29c0e6884d0de5 0x46c70c8c650b72 0x7e465d415b814e 0x56e26080cd02b6) (w 0x6de62a8c891125 0xf9c56984450855 0x97c61e85550146 0x46c04987f313ca)) (q (w 0x319425f815b019a 0x22cc2b689e48437 0x97612482450bc2 0x192a14ecc6507c5) (w 0x15b43b6862b1806 0x22fa14ec24b053a 0xa7431986531ce2 0x9746de80b7039a))) (q (q (w 0x46c25f821b0fda 0x56c066824b0622 0x17840f38e428437 0x85c12f89c310da) (w 0x33f212ec249048a 0x4ea05dc0bb16a6 0xb4609a829d803e 0x12a423a80bb14ca)) (q (w 0x15442d7828b095e 0x10ac21683e7065e 0xa8c12583110146 0x8a444f8bfd045a) (w 0x56c3f9825d0542 0x924122821b0236 0x2ee0498445019a 0x1dfc3b881e70de5)))))) (q (q (q (q (q (w 0x46c3f980bb0f0e 0x17842b688b28177 0x924122825f04ba 0xf242048bf083cf) (w 0x1e8c3d084d684bb 0x2be4145c4af0f3e 0x2d2420442d3895a 0xfdc74a42fb8702)) (q (w 0xce440887428673 0xb4c0e68dcd0936 0x39cc17d8791016e 0x8a444f84b304ba) (w 0xa8405181a1045a 0x1fb40f382a3068a 0x92c0ad821b0176 0x46c0668311048a))) (q (q (w 0x2b6c0be8a3c816f 0x5640e686f30dde 0x14fc0be86048177 0x1dc20adc0bb02b2) (w 0x56c0f3c77f0a4e 0x25e463287911662 0x2ee2608e190176 0x12bc21f85c50969)) (q (w 0x187456d83d90196 0x29c26086f30dde 0x86e48384ae82b7 0x56405d8d2d02b5) (w 0x29c06680b70626 0x319205dc11b1c32 0x33405b80bb0b8a 0x28d432e40bb8982)))) (q (q (q (w 0x73472981cd0dea 0x336c29385b902b7 0x5e40c081b704d2 0xc4c12980bb02fe) (w 0x29c08d8e19016e 0x9762ea8778845b 0x12ac4f6855b181d 0x15bc4b8819d14fa)) (q (w 0xac017815b0286 0xbdc02d85c5046a 0x5fc0bc8181036e 0x8b415180a30176) (w 0x33408d8ae70982 0x2ee05b831302b2 0x5cc0be862313bd 0x56445081cd0e52))) (q (q (w 0x3194392879082b7 0x125c222815a836f 0x56e0ac80930fe6 0x2fc403489990785) (w 0x20743d1422d8792 0x17140be8a751b9e 0x2744197854b11b2 0x12b421f843b0872)) (q (w 0xa7c0d08159095e 0x46c1898a8902b6 0x33405b80bb045a 0x343440a874284d3) (w 0x18cc45981eb1502 0x9a43b287870efe 0x2a240d6829f02b6 0x564066811b04be))))) (q (q (q (q (w 0x56e05d80b70626 0x28c375872516c1 0x18d2134c7f30126 0x334134858f0922) (w 0x287c2dc8e45088a 0xa8c04987f302b2 0x46c05b831302b6 0x46c50f85b91b66)) (q (w 0x1fcc05b831302b2 0x125c05b80cd036e 0x9a605b831302b2 0xa2c62a84b313f5) (w 0xe0c25f429f895e 0x3cc39d89891176 0x15b46e68a9b0936 0x6dc1a6829f1d0a))) (q (q (w 0x12fc1c18988853f 0x126c3a188bb0212 0x8b414f86f30d22 0x9a41a280c10306) (w 0xa8c15080a30342 0x564066811b02b6 0x30605d80b70626 0x97c17b82cd17a9)) (q (w 0xa8c0c080c482b7 0x5e454481ad02b6 0xc4c05d80c102fe 0x316066811b016e) (w 0x155421a83c71cdd 0x309c01784bf181e 0x31402d823503f2 0x2a240d6815b0546)))) (q (q (q (w 0x3040bf81790302 0x2dc18981590176 0x216205bc11b019a 0x2ee0e6853b0dd2) (w 0x24c222822d095d 0x30606680b7060e 0xbcc17881b1033d 0x18cc1ec84ad1cbe)) (q (w 0xc1c06087650efe 0x67a060c0cd016e 0x3160d688031c42 0x299417982f11512) (w 0xc1c18489910182 0x2ad2060c0cd016e 0x113c08e86550b8a 0x3864184821b087e))) (q (q (w 0x30405384c115ce 0x33408d80b7060e 0x1e042e28aaa82b7 0x46c05b830702b6) (w 0x397a0adc4c1019a 0x18cc1ec84ad10b2 0x2b9c0ad87650efe 0x56e05b811b019a)) (q (w 0x394c05f8db90661 0x46c0e68a15087e 0x60e06080b70612 0x309c11a8a811849) (w 0x86e2b685868363 0x191431c86550c96 0x12bc21f844f023a 0x6dc18487ed0306))))))) (q (q (q (q (q (q (w 0x6c454481ad045a 0x2dc18380c102b6 0x2054319411d819a 0x4743a187870efe) (w 0x334183815b0362 0xa9208ec0b70182 0xbcc17880bf018a 0x1fb408e8a651ce6)) (q (w 0x2dc18480cd0182 0x12bc0108dd28183 0x1cfa062c05b046a 0x286c3c08c4d0b42) (w 0x1c2c63287911662 0x1fcc17184450176 0x17146ad40bb8982 0x2ec37981cd0982))) (q (q (w 0x2dc183811b15ce 0x321205dc093019a 0x56e722811d80b6 0x24c18484450189) (w 0x33405b83070182 0x12fc12f8288818b 0x1d9417b811d033e 0x2ec54481ad018a)) (q (w 0x30406680b7060e 0x46c55587c28177 0x2dc18380c1023a 0x47412e40c5819a) (w 0x3143c3877f0de6 0xc1c060811b014e 0x86a062c0cd016e 0x21d45ea8e51039a)))) (q (q (q (w 0x36f445989c31a12 0x6c411a80210036 0x31417b805b036e 0x2ec3f68a89035a) (w 0x2dc18383090236 0x338205dc0c1019a 0x27f4277865d19d2 0x1f5404583df0652)) (q (w 0xac01780210022 0x273411a81db11d2 0xc1c17182f700b6 0x3160af81630612) (w 0xbc56887d50cf9 0x8d465286890d1a 0x1a44183805b018a 0x264454481ad018a))) (q (q (w 0xc1c184811b02b6 0x2ec06080cd016e 0x6c2de83448177 0xc2402d82350042) (w 0x3161838a89035a 0x2f544e181ab1ca1 0x76c010801b1b7a 0xbdc02d81b1046a)) (q (w 0x2a240d680c502b6 0xc2406080bb0fda 0x33405b82e3060e 0x2b243a740b78236) (w 0x163c3a9874b0ada 0x2dc3aa811b0dce 0xd0405f8b14816f 0x13dc23888a7181e))))) (q (q (q (q (w 0x29942918321073e 0x9401481310a22 0x29640fc82d5003a 0xc44589811b135e) (w 0x9f4183824b048a 0x132c435825f0986 0x20bc1508d6712ae 0x2ee05b80cd0366)) (q (w 0x1d4c3a8856b1009 0x97c70c80bb0eaa 0x94c25984cb10d6 0x6cc150882f1ace) (w 0x2de08d80cd016e 0x33470c81b7131d 0x1fcc18682a90236 0x1a1c53040bb816e))) (q (q (w 0x2a0410981cd1cfa 0x2094392820f1ce6 0x7cc25f82f703d6 0x2a244c8829917b6) (w 0xc3c18682b30552 0x2ec15c8c4b0606 0x2ee05b811b019a 0x29c3de8b470c95)) (q (w 0x2fc6268584817f 0x149c3d140a7814e 0x7b453940bf8f3e 0x2fc0538063046a) (w 0x29544bc8c650f22 0xaa408d80cd1c32 0xadc15c830d0566 0x46c19b40a7816e)))) (q (q (q (w 0x2fe05b82b90552 0x373440888f70fb5 0x84c14580451cfa 0x8b473982351502) (w 0x12fc17b81eb104a 0xa645ed81f30966 0x2a240d889910342 0xacc15480cd036e)) (q (w 0xc0c15c830f061a 0x2fc05380bb016e 0x149c0e68ad6814f 0x81c00d40bb8ee2) (w 0x2ec3bf401b846a 0x2ee053811b0de6 0x2d8a05fc3cf0945 0x1a42060c7710a4e))) (q (q (w 0x26440f587430bae 0x22cc187830d0362 0x18cc0b682b70566 0x1e1c2c780c10ca6) (w 0xbdc15c877f039a 0x29c37988b30176 0xadc159811b019a 0xc346b340a7816e)) (q (w 0x29e05b80cd014e 0x163c3a987bf0e9d 0x29c37381cd0eaa 0x2dc1868d670236) (w 0x49c04440a7819a 0x83446e40b7811a 0x1a411a85110786 0x281a05dc1f90702)))))) (q (q (q (q (q (w 0x4245ab40c180be 0x46e0bd8240818b 0x4c2093c1f91aa5 0x2444073415b82f6) (w 0x44043418381d6 0x7ce2c68786835b 0x83e379858f0f0d 0x151a109c37d0fa9)) (q (w 0x1e920c4c1890316 0x32ec2e2421b805e 0xdfc38b422d83f2 0x976595876a8483) (w 0x9a6649858f1249 0x97429685330e2d 0x1a24296868a84bb 0xb401287d48513))) (q (q (w 0xa662c7871e8517 0xa7e5c48e0900ae 0xb82150c9d30915 0x44c23842a383ea) (w 0x1ebc5aa42a586f2 0xade1d1897a8567 0x274c53c899f1581 0x13e02787ba859b)) (q (w 0x1e22169c0c702ad 0x17c436242f7871e 0x1a52187c6d50cb6 0xd4421b433183ea) (w 0x1ac3088152866f 0xd163af832c8673 0x54a1a6c3830f91 0x15c436a43519282)))) (q (q (q (w 0x1c7c24f874486db 0xe4c1c243a38ef6 0x35d42948774870b 0x1b1441b86ea87c7) (w 0x10760f08a2e8813 0x296a211c04d0c69 0x2ac43a944258ae2 0x180434144978d9e)) (q (w 0x191c6818682896b 0x3cc24f44d59ce6 0x145e0f08a8a89bf 0x147e0f085cb0b71) (w 0x7840e68de70b71 0x14ee0f08d128a5b 0x12aa29fc0bd0fcd 0xdb43bc44ab83c2))) (q (q (w 0xda4162849e86db 0x15be15785b2858b 0x16060f081cd146d 0x160e19083230915) (w 0x2f8229fc16f0a7d 0xe7c150458583c2 0x1602150ca3b097a 0x127c3a6459f8ada)) (q (w 0x167c3a545a18e1e 0x15ec366459f8ea6 0x16ce0f08a908b5f 0xf8e6ba83e30e2d) (w 0x16f671c891706d9 0x171643d8cf306d9 0x21722e6c3e30a75 0xb122ebc1e1014e))))) (q (q (q (q (w 0x16f471c836d0a32 0x17342eb81e1014e 0xf8c161884308ea 0x784053852c858b) (w 0xb0c42183e3058a 0x14b60f08d2c858b 0x288a2dec243106d 0xb0c42182c50542)) (q (w 0x20022e6c1e1039a 0xb1415085cd014e 0x15ec36442c583c2 0x58c59345cd8e2a) (w 0x178659386828baf 0x17b63b6857b0dad 0x12b2300c57b0c35 0x784578460583c2))) (q (q (w 0x1d54150877b06d2 0x1d14161884308ea 0x1866162871f0f02 0x20fa311c41d0d25) (w 0x20f40518931034e 0x3cc0a98151008a 0x299c36e857b08c2 0x1dcc0e6847502e6)) (q (w 0x26ac1f3862303c2 0x11d430c848f0b06 0x14a43a282c31086 0xb16162871f0f02) (w 0x14ea30cc91f0e9d 0x137c0a846238ada 0x1c3c0b98457017a 0x29c44a44df8e9a)))) (q (q (q (w 0x137c25a467583c2 0x1d341b4841308ea 0x160c24787350e1e 0x29c42e8580896b) (w 0x171429d44df83c2 0x115c29f80a709be 0xb1424785830826 0x1cfa26fc1e108ea)) (q (w 0x1c346f385c5958e 0x210c0e680a709be 0xb0c1f182c5096a 0x295c2cf42c583c2) (w 0xf3c39f44b58e6a 0x20042c044df8e1a 0x167c2e2870c8b3f 0x29c40084b50f22))) (q (q (w 0x7841618843039a 0x1cea162c2c50542 0x2b1c3c044b58b5e 0x210c0e680a71c02) (w 0xb143aa871f0586 0x15ec36e42c583c2 0x11860f084608b3f 0x296c3a68a250ef1)) (q (w 0x2c9c44a45af83c2 0x78473745c59c72 0x50e0f081428d0f 0x1abe33e83cf0d19) (w 0x1b3a20ec59b0839 0x379c56346b98af6 0x9944158c668d77 0x1c4c52d875a8d7b))))))))) (q (q (q (q (q (q (q (q (w 0x1c9e42e85b88e17 0x98e5058263162d 0x1ca61cf83931381 0x1d2631581a70c35) (w 0x296a3b4c1e1142d 0x360a3d0c74d112a 0x78424b47a583c2 0x5160f08144892f)) (q (w 0x23aa22fc1e108bd 0x1ae43a541038206 0x16be2e285ae8d73 0x7922e2c3cf0ee9) (w 0x13fa0f2c6070bb6 0xf8c38f87171b96 0xedc1b485c489ff 0xcbc2e2c1e10772))) (q (q (w 0x1b1467884248bb7 0x1b8437686f319ce 0x8040f2442583c2 0x245c27e85010972) (w 0x1bd437783690a32 0x14f423a86e10dda 0x79610b84d307c6 0x79425cc2ef0afd)) (q (w 0x339c00b842483cb 0x1712212c1e10dce 0xcbc388824f10a2 0xf8c6168437057e) (w 0x14060f0888905ae 0x93c21e88510bb5 0xafc098871101aa 0x1404209845702fa)))) (q (q (q (w 0x12cc2a584ff0f42 0xb740ed82db07c6 0x78444482d705de 0x7841f1872688af) (w 0x5640be85ae89ff 0xafc6f487108a03 0x98416e80211cfa 0x1404177810705b6)) (q (w 0x8423a845709fe 0x13c4444810705ba 0x1c2a22bc2ef155a 0x67c4598b930ae2) (w 0x2ab4278888908ae 0xb6c13082dd03de 0x79421282ef020e 0x123c1628c770b06))) (q (q (w 0x5c60486ba83cb 0x1cfc39a84b90d66 0xb140f2870d0dca 0x5e0f08c77091e) (w 0x1bd20f2c0f30289 0x11d437086ed0b66 0x115e15f8710884b 0x98c4008c970b71)) (q (w 0xb1421284f10972 0xf9c1f18c77091e 0x5c25f89d314f2 0x282c640426383c2) (w 0x16745fd85570206 0x15b439a8ac7176a 0x1cfc3a1873b0a32 0x1c343a286e50e7a))))) (q (q (q (q (w 0x123c162847504c6 0x5e00b84bf18ee 0x18fa131c1e1014d 0xe7430e893f0a7e) (w 0x161a212c6e70dde 0x1bd42128679192e 0x3a1405386ef0a52 0x5c24784750542)) (q (w 0x78416286f30dc2 0xe7c1c98890814f 0x103420989aa884b 0x104c394848a8827) (w 0x5c1508583014e 0x13fe0b28e1e814f 0x14063b681a70dad 0x122c21289a30d65))) (q (q (w 0x1cec20984e90966 0xa843c8873f059a 0x5c3a18de70b06 0x1b3416286e50e72) (w 0x21144de42a1814e 0xb14150848f0dca 0x202200bc0a7002e 0x34c09840a783c2)) (q (w 0xb1602b81448543 0x22d2166c1e1104d 0x15dc3c14425817a 0x15ac36d448f8ae2) (w 0x12b229fc48f0db2 0x78423181e10752 0x51e0f081468753 0x12ba214c1e10851)))) (q (q (q (w 0x7840a444ad83c2 0x12be0f087ee8293 0x12a2231c1e108c5 0x78421644a983c2) (w 0x10be0f0842e885b 0x1192215c1e10855 0x7841da446583c2 0xede0f083b6876b)) (q (w 0xee21d9c1e10765 0x78424843b983c2 0x16be0f08ace8923 0x2a822dcc1e113ed) (w 0x7843c645c583c2 0x160f080048bb7 0x2bf2359c1e11641 0x78450846bb83c2))) (q (q (w 0xb5e0f082d68e17 0x29b2393c1e111c5 0x7845b5472983c2 0x1e860f08ce68f1b) (w 0x23ba2eac1e10ba9 0x78456647af83c2 0x1ef60f08a188f77 0x5823dfc1e11cc9)) (q (w 0x784501416183c2 0xf760f083dc8f83 0x1f4a3e1c1e11465 0x7841c447d383c2) (w 0x3360f080cc8713 0x19da0f0c1e11705 0x10aa15bccf9056e 0x11fc28b47db815a)))))) (q (q (q (q (q (w 0x1f8e0d3887888ff 0xed223fc36908fd 0xccc21647e786ce 0x1fb602284a28fd7) (w 0xb5a3f7c04b028d 0x1acc33742338466 0x1fee05e8a468fe7 0x50a053c0f7014d)) (q (w 0x1140a3480581e6 0x20360b281469013 0x98c36c48118096 0xf24302448f891e) (w 0x20760fd84c29027 0x17aa40fc3c90959 0x12b2202c405012e 0xf2425445eb887e))) (q (q (w 0x209e2958d2e9047 0x12a2417c48f1a5d 0x20fe3c1883d888a 0xfec23d846d0e81) (w 0x11d4554809d0f0a 0x194405e872f107e 0x19c014816d13ba 0x5641ce8b530c62)) (q (w 0x20fe1e4883e87f7 0x73441348458116 0x209c35f484d891e 0x7343be88450496) (w 0x7c719847d0de2 0x1ed40a98741021a 0x18c405e80590e5e 0x19bc0b4816b0ca2)))) (q (q (q (w 0xfee0ac848f07f6 0x26c2422c9db0c61 0x26c0428d89049e 0x1df2429c0d101a6) (w 0x38d442286bf109a 0x41c084802b0de2 0xaf44d84845804a 0x21b6563871a909b)) (q (w 0x19ba426c2bf1099 0xd43374845908a 0x26c41278daa90f3 0x214c09882f305e2) (w 0x3c2429c66f10f2 0x14ea43cc1330f26 0x16c02e86bf1b1e 0x522449c785091e))) (q (q (w 0x224c37848a181fe 0x2d92449c84d149a 0x1dc12789b10136 0xa846c440779126) (w 0x214c03b803f05e6 0x1944318866f108a 0x1a3c0b1816502be 0x1cba03bc15907f6)) (q (w 0xe641968819107a 0x37c3c1808f0792 0x4dc09884750836 0x93401f82f31b12) (w 0xf6c43642a18ec6 0xd6470c832d0efa 0x1bc4077808f039a 0x26c41278457001e))))) (q (q (q (q (w 0x123c3b1809d0136 0x3a221fdc2a1109a 0xfec0738131001e 0x26c21fdc2a1109a) (w 0x26c094821d843a 0x26d44d84845909a 0x2114073800f00fa 0x19bc150884d07f6)) (q (w 0x1a3c0b2815f0c62 0xa8603b815902a2 0x47c189807d01cd 0x2384563411f824a) (w 0xf0c0668c910e36 0x1e40408b230c16 0xbc4189813b0496 0x3ac00780111362))) (q (q (w 0x1df4247876301ce 0x26c10e40cd909a 0x213408f80cd0242 0x47e06f82a6819b) (w 0x8760748793011d 0x20fc04580450291 0x39421c872f0172 0x4ec23a8bd3043a)) (q (w 0x290415c86d9023e 0x93401f82f31b12 0x19bc0798763019a 0x5640b2815f0c62) (w 0x1a3a066c2a100ee 0x56415080cd1486 0x354431840cd80ee 0x19440b1816d0d1e)))) (q (q (q (w 0x1de0ac8077019a 0x52203fc07f0275 0x1bc2066c30100ae 0x1d4208fc1cd1192) (w 0x4344b9407780ee 0xa9e07f87408543 0x1bc4247853b0f09 0xfee2948d2e8573)) (q (w 0x20fe09980e1011d 0x13da15ac2b51361 0x37404f4845832a 0x4e409b841704fa) (w 0x41c16e82db0042 0x3760ba87fa813f 0x344209cc1a71035 0x5dc0a8441780ae))) (q (q (w 0xd641a989d690a7 0x21b621f84aa86a7 0x4f4695852b0f35 0x224e08884708f37) (w 0x67a451c3d3076d 0x229e0fa896312c2 0x2cd22c9c5931a5d 0xd9c55e42818502)) (q (w 0x22ee0178c18916b 0x102245ec04b0289 0x3394697440990b6 0xf7416b485b85ae) (w 0x7342ca8d2e917f 0x2386711877291ab 0x238e1f184bd0f21 0x34ba475c1ed1b09))))))) (q (q (q (q (q (q (w 0x14bc3b448ef8ffe 0x15f436a452f86d2 0xbbc16e47698e56 0x241e1ec860491ef) (w 0x7a4176824516d1 0xf141b88bc083d3 0x34ba1b8c7d10786 0x14c469749098a4a)) (q (w 0x103423483f89223 0x247e2c5891088d3 0x1b123ecc5350fb1 0x2152490c1cd1192) (w 0x78e112822703c6 0x1b3a492c3f704cd 0xbc1e3493f8b0a 0x145e23e851692c3))) (q (q (w 0x1a024b3cc651a5d 0x127624e842d1b46 0x1b6434780770ff1 0x1cfc07f86ee92e3) (w 0xa840fd8a2c92e7 0x25e62bb852c8543 0x16f22b9c573091d 0xddc5ab45bd8096)) (q (w 0x263e22284aa92f7 0x1144d1c7cb0e5d 0x14c429649b58146 0x28c05c89a2937b) (w 0x7e428a49a38ec6 0x2e421749c18702 0x276e17f8ca4939b 0x2776046801d011d)))) (q (q (q (w 0x2d0a4efc37d13c1 0x5ec1a749e1888a 0x8d40e287d6869f 0x11f448349e583ee) (w 0x13ce279836493db 0x39c07583611325 0x264e0fd8a9886c3 0x12b203fc08300fd)) (q (w 0x6040474083888a 0x1d542fb871e93df 0x11c448e84728bef 0x27d61808146923b) (w 0x192a4fbc7991a5d 0x27ee344874b02c6 0x184a45cc8b90e95 0x31cc2154613888e))) (q (q (w 0x16243284a038956 0xe445974a078caa 0x284603388b09417 0x14421ddc3bb0e9d) (w 0x178433e4a1586f6 0x1a0c2f0cc290d1a 0xf7e50583de942f 0x1d3a505cc290d05)) (q (w 0x130a4a9cbf112a6 0x2866425898b0702 0x286e3ad81f70a19 0x25a243bc8770e7d) (w 0x149c3114a1d8ada 0x1bac2c787728c47 0x288e3c88d2e943f 0x1bbc37a8ad90dc9))))) (q (q (q (q (w 0x28be2cd8d2e944b 0x28ce3678b250d91 0x28d609e89db0291 0x249e0e686e9124d) (w 0x224c08883991239 0x1ac4658997124e 0x1b9c3718a6a924f 0xac34a898b0126)) (q (w 0x16c441c81550146 0x26cc197806b051e 0x18143734a37839a 0x28dc0ac8173153e) (w 0x249c4cb83c9039a 0x13ac0634927994a 0x23240bb806b03ea 0x26cc4478ca5051e))) (q (q (w 0x20e2275c927194a 0x1ac4cc8311005a 0x11aa275cca509d6 0x12b20a6c14d0296) (w 0x5e40ac8bf11c9a 0xa3c69e81770e1e 0x2dc2235cca509d6 0x5cc32c81590b6e)) (q (w 0x73435588c90d6a 0x1b0417e86c3051e 0x116c652846b05fa 0x20e2235cca504c6) (w 0x13ae0bc824b193a 0x1aae01588a90515 0x325a360c8d90955 0x11ac09e888f84c6)))) (q (q (q (w 0xf1c1c883c488d7 0x265e0bc8b74924f 0x78251bc46b1a5d 0x20c0494a3b805e) (w 0x290645e8630947b 0x822487c90f01dd 0xafc1894209899e 0x100c39a4a43849e)) (q (w 0x19ac0af874c8807 0x42c7018c6f0b16 0x31dc0ac82db182e 0x1ed43164a459c8a) (w 0x1d340af816b1c06 0x293e63b81590cd6 0x5ac52ac7b50c69 0x162c339875518de))) (q (q (w 0x56452282ef149e 0x290a522cc771c8a 0x6dc3cc4a438302 0x1f6617e87d8836f) (w 0x228a20bc537082d 0x28a423548a38a52 0x206e293881a9453 0x298a48cc56b1231)) (q (w 0x2abc2354a4f9576 0x29865eb846a94af 0x1f4a1eec30107b9 0x14d449847d3827a) (w 0xbfe17f81429263 0x164a209c3230825 0xb445d45938aea 0x298e2ba842c9177)))))) (q (q (q (q (q (w 0x1faa3f1c57b0fc5 0x9435547eb8af2 0x101618c84048d57 0x1272453c10d114d) (w 0x64c00d449d883e 0x206e2b6881a8037 0x24c248cc5891231 0x14ac3e0493185fa)) (q (w 0x229e03288a694cf 0x6a24ec5750939 0x17a4049401b848e 0x29a60898e44848f) (w 0x35ec36a4a6b98ee 0xb6c262846e94db 0x31dc72285910aa2 0x107c53f81c094e7))) (q (q (w 0x29ac3c38a7307ce 0x2d0a539c26314da 0x156c38b4a759cd6 0x9c0178ab300ae) (w 0x391452285ab05c2 0x98c5368a6b18ee 0x29ce539858b0eb6 0xb5c7228a6b0545)) (q (w 0x2622151c5ab14e6 0x391463b8591125a 0x16ae63b8e450226 0x1542151c2a30126) (w 0x162c3c3492d898a 0x291451d4a6b8ef2 0xa8c701811105c2 0x29ac2228e4518ee)))) (q (q (q (w 0xa8e68b85ab0126 0x16ae38085990dbd 0x1b3a51dc5e90db5 0x3762522c6d71686) (w 0x2d741e14a738136 0x3e43324a7d8f2a 0x2a2e07c84649507 0x2572211c4230d25)) (q (w 0x1cd24aec6270f16 0x2a363aa86e70b02 0x12b473586b30cc1 0x1d542c786e69523) (w 0x15cc45c84d69527 0x12aa2b9c74b0ea2 0x13ba052c4ad014a 0x30fa45cc0250052))) (q (q (w 0x11ec3224a95895a 0x12b430284471cd6 0x2a143234a99883e 0x32ec11a4a859c82) (w 0x2a862c686dc953f 0x2a9632280a90d99 0xe8e34988170745 0x6208ac29d0229)) (q (w 0x3b607680eb0302 0x1b8214ec5711a5d 0x2aa633e870d01fe 0x18aa555c1ed17bd) (w 0x2a417f46018c02 0x2ab6627874485ff 0x17de38f87810bee 0x2abe33e85870e19))))) (q (q (q (q (w 0xa5c14a826f04b5 0x2ace05488e69563 0x1d0a2cfc59f0ee5 0x1a3255ac6f314a6) (w 0x19dc3488639161a 0x1dfa55dc6830d12 0x2af638e87531686 0x2a72564c4150ad1)) (q (w 0x15ec3754acd84c6 0x20dc3444acf8d8a 0x2b4e4218d2e95a3 0x1c7a56bcd230d05) (w 0x15c38c4ad988f6 0x2a844764adb8d1a 0x1a4a550c8e1034e 0x4d2573c6810b1a))) (q (q (w 0x2b643864115822a 0x11c41c3847295b3 0x142c1048514870f 0x3161bf80c48413) (w 0x22c044817b13d5 0x2bc62bd8d2e95df 0x2be63c085270ee5 0x2bf636285950db1)) (q (w 0x18fa2cbc1630b2d 0x2c12580c6550b1e 0xa643704b058706 0x2c261e786ee8533) (w 0x2c4e30e858f0c69 0x2c5632e858f0ce5 0x1d2a58bc4bd126d 0xf344b74b199a2a)))) (q (q (q (w 0x290a4b7c4ab095a 0x35743454b1b916e 0x2c866ae868c963b 0x2cae34182ef1c81) (w 0x15fa597cca51a5d 0x39043414b2b9656 0x2f42595cb2b1673 0x2f525a3c313057a)) (q (w 0x2c6c5a382eb05da 0x2c6e0ac8b2b0496 0x1d5a595ce03165d 0xaf418947578a4e) (w 0x1bbc29286ec965f 0x3bc14180e8968f 0x3dc680865c8507 0x277207bcce90dca))) (q (q (w 0x1b32009c24f0026 0x98c32d49dd9b6e 0x262400b4b55855e 0x2d565aa863696bf) (w 0x189c2428b270c5d 0x15c43194b6182b2 0x186c5b088c914b6 0x11fc30e4a5b84c6)) (q (w 0x2cc12b447f94b6 0x164413082a28167 0x70c0df84d684af 0xfcc22884388387) (w 0x2d141a9832c94b7 0x2d8629e8a3e968b 0x25025b1c16b0c09 0x14d426d4b65897a)))))))) (q (q (q (q (q (q (q (w 0xbac6e344db834e 0x2dae1758bac96d3 0x20d6167883519c1 0x2e9a1b1c1d706c5) (w 0x2dce19f8b718702 0x2dd62ac82591b35 0xd7e5d2835f0659 0x10a25bbc3c9188d)) (q (w 0x85c4fb4429888a 0x18bc025868c96f3 0x2df60a1868e96f7 0x10c10a839f026d) (w 0x19142c686548087 0xcc60348330842b 0xdd401c821b0061 0x34ba01cc05d131a))) (q (q (w 0x35743354b819cea 0x1836197860c9707 0x20b62c6858b1059 0x198c0fd8a510319) (w 0x16242c68b150cde 0x19cc2c5866b0ce6 0x2e561c186629717 0x19aa30ac5850c29)) (q (w 0x2e444534b95972a 0x2e2a5ccc1f5021a 0x2e562c6858b172a 0x2e7613185cb07f5) (w 0xbf432e8b990cb1 0x196c33381cd111e 0x2e545ce4b9984c6 0x2e2a5cac6731732)))) (q (q (q (w 0x20b65ca8673105a 0x11ac28fc2630a3d 0x2e2e292882d172a 0x11c4288839f1239) (w 0x2e2c3358025004e 0xb5c295851e9733 0x144417d820d0d36 0x199c5cc855b0056)) (q (w 0x20b45ca865f08d6 0x2702106cb8b0cd6 0x19ac33482d509ba 0x14ac29285270cb2) (w 0x19a228fcb950cbe 0x270426e84b307de 0x2e5432f867105aa 0x172c2c342d5865e))) (q (q (w 0xb5c295865704c6 0x197c235806900ce 0x19cc1068663172a 0x161e5338670841b) (w 0x161c334898b1701 0x39d416a8b828b0f 0xf1c28f85870cb2 0x197c4168673041a)) (q (w 0x2e0a16acb9508d6 0xcfc33480bb0ada 0x147c2c3865905aa 0x19c4339820d078e) (w 0x20b45ca865f08d6 0x14944168a36841b 0x197c10683810cd6 0x98c2e5420d972a))))) (q (q (q (q (w 0x6e2106c66d041a 0x143216ac1c904c6 0x2c84349450d8bc6 0x326c26282dc8a3f) (w 0x161e1fb846f0bf2 0x22522f1caa31259 0x11bc23a80bd0d0e 0xa40a9815906fe)) (q (w 0x1f141fb810f08e6 0x15f40498577091e 0x10d42fc4659851e 0x2d9424746679116) (w 0x1f1614788010aee 0x20b625e893702ad 0x1f14416822d0ccd 0x15dc2478801097a))) (q (q (w 0x199e147857d0126 0x123c25e810d161d 0x199c14788010aee 0x1de41b485168ccf) (w 0x19646f385710cce 0x172c3e2c895051e 0x55c08686f30202 0x15f404987cb0e3a)) (q (w 0xa3c2b887651002 0x5c43df8894905b 0x2f432c8de70ce2 0x24c1d3857102b2) (w 0xa3c3e2828f0afa 0x5c62b886f3105a 0x119c4208c5b1881 0x7d45c747c59682)))) (q (q (q (w 0x18ca420cb85114e 0x2261e483d30112 0xc2416e80210bb6 0x2f403084f703a2) (w 0x379c333877906d2 0x222c19e832f0cb2 0x5c43b2814b1082 0x200441687c50e3a)) (q (w 0x1dfc147857d0126 0x2241d945db8ae2 0x72418482dd0042 0x176c59484e1038a) (w 0x1de41b485ad0efe 0xcbc32c8de70cce 0x1d940a588411116 0x20b43e2871d02e2))) (q (q (w 0xa3c2be80931002 0x12dc70040898ae2 0x172c6f387790efe 0x4342b886f3051e) (w 0x19640448b5302a6 0x20546f340898cce 0x5e4319414b851e 0x56444a8e010296)) (q (w 0x15c43bf8659051e 0xa3c27e8e008297 0xb44c5871d06d2 0x12cc3bf814b02a6) (w 0x20042be80930112 0x1de414786591bce 0xf82044c5710cce 0x214a0a5c63307a6)))))) (q (q (q (q (q (w 0x1640444171817a 0x19c38e877f0296 0x199c3bc8089008a 0x16b434886591bce) (w 0xcb2044c28f0ae2 0xcdc4d5414b924e 0xf4e1478800866f 0x8b21f0c13d0111)) (q (w 0x2f340a544b7897a 0x1e5c1f9814b867e 0x13f622d888e89c3 0x24822edcb270dcd) (w 0x1e8232cc8c914be 0x161460f466799e2 0x5cc0bc8c0b11b2 0x223c22c865902b2))) (q (q (w 0x2dfa3e2c26308d6 0x12dc3e2482d82d2 0x18740b584aa90a7 0x1f1448d80a30182) (w 0x73423d882d0c7e 0x73437886e3111e 0x53416e40c1883e 0x7dc55b8c8f05f2)) (q (w 0x223c42980c11192 0x192a060c7c504c6 0x1bac4648177105a 0x98c44781cd0182) (w 0x5dc3df40c188f6 0xe9c464815902f2 0x536447826308d6 0x1b140bb88f10c7d)))) (q (q (q (w 0xabc14d42f984c6 0x73437986c51876 0x107e5de88328537 0x1bcc2ac82f90536) (w 0x734378888f04c6 0x53437584b70f8a 0x1f140e680c10126 0x19740b98caa8183)) (q (w 0x223c0e680c1029a 0x7e434a40c18f8a 0x1f141318bbd029b 0x47214dc0c109a6) (w 0x2dac26042f98496 0x7dc4a6886b153e 0xa6c6478065096f 0x1f1444780c109a6))) (q (q (w 0x253418289928183 0x98c44788c900ca 0x1f140e680c10dce 0xa6e0ac85da8183) (w 0xc440a98a010dcd 0x92c30e8a61008a 0x11ac1b487c5111e 0x176e0e680c10dda)) (q (w 0x1b9c23d829b1321 0x73423587c5111e 0xa6e0e686ef0bb6 0x61c22f809708c5) (w 0x298452b82010092 0x189c37e8369122e 0x7342c6874d0c32 0x236406087c5042e))))) (q (q (q (q (w 0x11ac0bc845902e6 0x223c131829b1192 0x5cc46c8159164e 0xa6c464846b08b2) (w 0x18b2024c88f04c6 0x5e4060846b08fe 0x223c131829b1192 0x23640ac846b0b0a)) (q (w 0x98c14d88c902e6 0x11ac30a8459111e 0x5cc46c817902b2 0x223c131829b1192) (w 0x126024874f08b2 0x1b3c32385a90ea5 0x50c02387b0812f 0x28fa023c1cd028e))) (q (q (w 0xfec3be40c184c6 0xbf449c86be830f 0x73437882630db2 0x18c44f687408403) (w 0x5e408887510cde 0x47c4ed815902e6 0x73437882630db2 0x20bc08fc77d0402)) (q (w 0x324408882a08403 0x14ac69782630b22 0x1afc08f848f0efa 0xfee08f81468543) (w 0x1c6a23fc8d31a5d 0x1142c88c9118ea 0x14ac4fa8d2f11ce 0x123c3b180770efa)))) (q (q (q (w 0x98c36c80a9023e 0x161635f82a10d1e 0xfea2d4c4450f85 0x14ac3be43fb80ee) (w 0x68c11e81908bb7 0x13ec0ed82270446 0x1a941fd85db147e 0x1b6408f87610e0a)) (q (w 0x1a3c318804b04c6 0x207464f423d8302 0x8840d081a70ede 0x28fc3be81db0a56) (w 0x194411e83130476 0x1b6435f811f0b0a 0x9b40ca8a210542 0x886131826704f2))) (q (q (w 0x39c38d80811319 0x5140c080570626 0x50c05180a90ca2 0x3cc13186d9023e) (w 0x1afc08f8a4100ee 0x9e451082a10d1e 0x3cc131826704fa 0x22f2110c0770442)) (q (w 0xc1c583415d82ba 0x1f0211ec9870606 0x8f416d81131922 0x1f2c3b783550376) (w 0x15c39780a30e36 0x17a40a1852b008a 0x18c403b877d028a 0x1afc08f876302ba))))))) (q (q (q (q (w 0x1e0c11082630db2 0x19bc177888682bb 0x23a20aec22102ba 0x76c3cd8631001e) (w 0x1df44c38309060e 0x57407982db05c2 0x3020aec2210d7e 0x4340bb8153004e)) (q (w 0xb320aec15d0d1e 0x194413186d9023e 0x19bc3e18784847b 0x1e0c3a8844f0bfe) (w 0x8f434786510442 0x50a11ec07702ba 0x29c33782ef0f56 0x1b640548221023e))) (q (q (w 0xa84347807704c6 0x29e3a0815d0ca2 0x168a136c11f1009 0x1ddc28c88bb1292) (w 0x31d417182eb0b22 0x29c3c2826d05b6 0x1143be82210ec6 0x1c6c13186d90152)) (q (w 0xa84347805700ee 0x57432886bf047a 0x5760858548814f 0x14ea110c0010b8d) (w 0x1df43c2823d8a56 0x1afc24780a70de2 0x9b60bd883e814f 0x7960f287e708e5)))) (q (q (w 0x1df2150c1131745 0x5bc65542cd92d2 0x1d8c4204355814e 0x3021fdc0a7021a) (w 0x47c40280a703ea 0xfec34780a300ee 0x1ddc292877c8183 0x47c2478d2f0b0b)) (w 0x5c78b22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950939722170374),(1,1188999232510689289),(2,8295777898883607280199393268129810),(6,14027440272),(9,7822356348136871690385),(11,1094496220117393614),(13,6457139636505010118798),(28,114363102503057),(33,507612242114560930430376452250),(35,963137300016918435932225585169),(36,8389353535),(39,4169446089253156413457),(42,8043483056850581823504),(48,15637610633),(59,16241279009),(63,66498631664601462463430801),(65,544988887064903712),(68,7986405406),(73,1753174),(75,6715299442756034215974),(79,990911227651121309),(80,534854176828936409132123234440),(82,7600761199081552543776),(83,16241770610),(89,35666521691356002297102355),(91,62871116281940435107168392),(93,15772278959),(95,4169428084752130891790),(96,133053457555570),(98,1026941125456887965),(102,355810211166109718),(110,118208171548817),(118,65289373785574159936569492),(123,8043618172539943247899),(129,968376734893449369),(138,544759510679549847462653173908),(141,6936682921528952782993),(142,129204428857489),(143,16241279039),(147,129207784661167),(156,299617156988200271333158215727),(161,279240771163602966),(162,279240771163602958),(163,279240771163570190),(164,279240221072211982),(165,69823399137573463825432678),(166,1058472368484507790),(173,56825306493165181198278796),(174,120409074057373),(176,220377507796802436481744510990),(184,118208171557017),(193,55616786528941771532173456),(195,8928773635708799279166),(196,549504033443430435),(198,129208053096635),(199,1393957206962846245367628086171025980195725326),(200,14315123789751604543522),(212,10847144907794660253702),(213,4501415414540529909791),(214,62871558931738411075223692),(216,1094495120404119727),(219,15436480623),(224,396364601467789343),(225,4353927053985890902057),(229,1089998118585032911),(230,516155),(240,8080583716078418067488),(241,579412158749327772184790482958),(242,4442367671264627556832459066957838),(243,15436021871),(244,12550791341),(249,8255373403),(255,102816082641057),(256,133049095176302),(260,1058470170803470504),(262,1277980),(263,12483256440),(265,8671005662968670707854),(266,119856968982552),(269,13960339627),(270,37887480728195765903539943364824760456),(272,1193490187418746886),(278,15772434607),(281,6494019617151410225198),(286,563014832191135791),(287,995364245313847356),(288,1053962722951905358),(291,963800558974787610),(299,128655411290235),(301,34456821090472030252523526),(302,128658297176175),(305,183),(308,8486430117692468551751),(310,4462667441651053929332178511077516),(313,4612235508163488981045),(314,170161456621576387110593497139729249402946),(320,8929070911222122463402),(321,7969808679346279465096),(323,14832607381),(324,1053968767246000158),(325,126458200187035),(332,113262180917326),(333,102262970736703),(334,549505682375163959),(335,7600896314768699547663),(336,1058466321573306543),(337,15704932475),(338,120960977576123),(339,8929205979070312210459),(342,1094498968896454834),(345,127008761389254),(346,73146838206245638688153714),(347,963870386419859479),(348,133053390143598),(354,2914864812663677116442),(358,8928773635708799475774),(359,549472143847866394),(360,990895282853224596),(361,7896026206101379940494),(362,15436406921),(363,11677450286),(379,601708682971479263127449272524),(380,15772016785),(381,1058459723429658766),(383,247715573772009497),(389,8707854096425366560916),(391,579412160151487522004661559322),(399,14794739153262386675778),(408,1035941726299537583),(410,12027736546106405347334),(411,8486475169637500330190),(412,8486434619096562925727),(418,116561924391024),(422,1094503916833038551),(423,65289410557456870878118033),(424,1058470167984726170),(425,1058466323519627465),(426,1089958531535413362),(431,8966176092744169758924),(432,564567458592767445992035500180),(433,15637545097),(437,1035927976296177703),(438,128655075237994),(439,1486246157188956235),(440,69823878784447326914224270),(450,1053963823470985419),(451,1089991520709853338),(452,4178562661588183828366884579508286),(455,8523422700980582056135),(459,66498484158208914712928410),(462,10671595665),(465,70730204155715732508737628),(468,302090920856209824533436432410),(473,495439944778072134),(474,495439944778072078),(475,495439944778039310),(476,495439394686681102),(477,117657945636953),(478,113812742340767),(489,15436013623),(494,65893320006336896987029526),(495,1058460825223233706),(496,10671284279),(497,15705161839),(502,15369650290),(503,544997684231815238),(509,133053457621106),(512,995409880751382670),(513,128657491189856),(514,247616118444883924500303011846),(516,70730646787499302584705038),(521,1035949424760234190),(523,355825057190502431),(526,414381199000559647),(527,64986625812833088214081599),(529,711647914283884559),(530,8486470663288825045145),(532,4464643543925894299718),(533,531473140380483606),(534,531473140380385302),(535,531472590289027094),(548,4612235490020875804698),(555,842269898684211353),(557,12215115830),(559,549489738181656650),(560,549489738181656602),(561,549489738181591066),(562,549489187821797402),(563,8523413693780991590574),(564,121510397894811),(565,639039),(566,990912328639266973),(575,1053937978504560702),(576,810742502201974899),(583,16241320050),(584,508960090112655377),(586,73446855664506345412321311),(587,819722209773486142),(588,544988886527975456),(589,3579078210303484485654),(590,65893172495472089247703110),(591,481935743771074586),(592,8043212794139332829198),(593,463918595744325646),(594,3210012709596625575950),(595,2914864812663677116438),(596,53332488683600),(597,53332488683552),(598,53332220182560),(599,508960090112598033),(600,119310770569368),(602,1035947773277429850),(603,8671005667914660831374),(604,12550791325),(605,194621209395299),(607,15705358563),(608,16242229475),(609,16242262243),(610,16443482301),(616,12550774941),(618,86871620321313),(620,3837386685927263756335),(621,4353895526037841174575),(623,981897974974726225),(624,601708682528739386011101020262),(626,702640713217220636),(629,113811198828689),(630,1058466322915647630),(631,8412701700842472407194),(632,12550660253),(633,69823436013043914066174088),(634,15638249672),(635,15638003880),(637,14351864157160289329175),(638,12214329398),(639,8043429002110180794399),(640,1035927977369919527),(642,562999985160208413),(646,129207784415402),(647,119309226336310),(649,119310837670039),(651,436899196600541213),(654,16242098299),(655,711633619491733534),(656,15906717868),(657,15906472108),(662,67078129041467),(663,3948040130970779901969),(668,309521584070648515997811310680),(669,68727396483131),(671,16241836151),(676,102816283861146),(681,98967925956720),(685,8412701699742960402574),(686,128658095792295),(688,129206576603281),(690,16443654356),(691,16443654324),(692,16443408564),(695,571996609764109536384212213782),(697,73148646198799955554730022),(703,103366643802269),(704,563014831990071355),(705,14832845001),(706,133056611369071),(707,73450582456316567190061210),(712,16242262139),(713,517974436394754110),(715,3579060206901097914393),(719,126456052023415),(720,8634004020802041372698),(724,4612231007314452414493),(725,128655343706179),(727,563016481593212990),(729,4612167954171159003215),(731,100067236323391),(732,265729972281516054),(733,1751936541212688390),(734,4169428061659701960721),(735,114363102445583),(736,1823994135250616326),(737,1842008533760098310),(738,549499633517707319),(739,16242262130),(740,2203913),(741,100066028085276),(742,1035941176207663182),(743,297135834677144667480610062360),(744,562982392370028573),(746,563014832191529019),(747,4169401060405050335257),(748,544999332425162777),(750,14352080331592878678034),(751,119854821285981),(752,8043708244528531243038),(753,8966113030801896980662),(756,391843406298734618),(757,119303521828896),(758,126456051982448),(759,122408351372412926619615298),(760,4612167936026263920666),(761,15052993570294320398402),(763,1053962173397565454),(764,1094498968359354550),(765,819754100107386934),(768,1035927979517992976),(769,396364600662482975),(770,53332488618016),(772,4464621029226963206169),(773,1026942225639629000),(774,896269657999597593),(775,113810192195741),(776,1035927981598662798),(777,5608458770086332391440),(780,128651249950816),(785,563016481458937915),(788,810742502202245148),(801,517946946456313882),(812,100067236380735),(816,7895909108658951888924),(819,102266796621887),(826,974944),(835,927825092632346656),(842,1035927981598785678),(845,113811266068650),(853,963884131993116827),(855,927828391167139870),(856,995409330659524750),(857,563003285104230429),(860,126456051982432),(861,149741855744620889021833260342896732192834),(862,534846318737317434148089176200),(864,981870487184015392),(869,126458199982199),(881,117660227149882),(901,63229301415995),(904,842274297200484505),(912,111611168940177),(913,8486430102296889712670),(914,129206509240495),(915,63229100089406),(916,64878568890427),(918,14362214489),(932,8486322008206566809616),(939,126459206049903),(948,1053959972763656298),(964,1094495120471548102),(965,783705507583754289),(966,5940540711204524138526),(967,508960089509019718),(968,15436726383),(969,125359158403281),(970,113813011112078),(971,1040450275608510671),(972,15436464239),(973,508932599234945041),(974,126451421356128),(975,126454038577241),(976,12483674158),(977,10201464921),(978,8043708241233151008800),(979,1058459725644046478),(980,1058459725644292241),(982,837722313356206107),(983,73448811145479500027363354),(984,117570471193471488694116358),(985,1026940026482163865),(986,120407261962385),(987,1035907085978312785),(988,711647912471961630),(989,517972786858672175),(990,2914864804417272725521),(993,563003285641101341),(995,1040456873416392902),(996,1094495670428688586),(997,8523422700980246069390),(998,8412692695292820635790),(999,1040449725382910150),(1000,1026937277300465809),(1001,65894058065251029718654998),(1002,1035945575932575886),(1003,1058448728514674830),(1004,463901001410535466),(1005,4353827965996921970713),(1006,129206509420689),(1007,481935193277063238),(1008,4243021385370123362333),(1009,463901001544753174),(1010,981870488190722141),(1012,8670739917045080899614),(1013,463919145969901590),(1014,644071377401937999),(1015,2287607951916737413137),(1016,128657491705979),(1017,73145768033848694544138272),(1018,15435948139),(1019,126458401571015),(1020,391843406298734606),(1021,118208238706841),(1022,1058448728716075162),(1023,14362787959),(1024,15436529783),(1025,851272699154243614),(1027,1058470169796755610),(1028,644048833722179606),(1029,579412159856348615777823473678),(1030,3578947590520456749070),(1031,1044962121573064870),(1032,3578947599317153792017),(1033,114905475416096),(1034,4612194978517701885969),(1035,981886981669904411),(1036,118211527385238),(1037,544997684231585830),(1039,114905475383328),(1040,562982942729912346),(1041,114905475416152),(1042,129758144102575),(1043,549504033309048879),(1044,436879402505281550),(1045,102266998014131),(1048,125356742115481),(1050,2474701579602850766449388749643802),(1051,463901001410535438),(1052,932341340871843994),(1053,1040450275608486038),(1054,544988887400505424),(1057,14631256187),(1058,15638003893),(1059,436899747497443360),(1060,1040449725382910154),(1061,1040455773166624934),(1062,1089972826193207410),(1063,129207784546474),(1064,927828394320977935),(1066,837748699420827695),(1067,1099011915513651410),(1068,125357010518173),(1069,8634112150076065235006),(1070,113261912449102),(1071,963870386419589150),(1072,247607957310063223078939590662),(1073,117659958714422),(1074,4169243410226689130510),(1075,3579078211952684802070),(1076,113812004143263),(1077,125356406612143),(1078,119303521927200),(1079,563016481593065532),(1080,963869287847886934),(1081,14315123807345938333762),(1082,98967590600828),(1083,65890700424590733704093718),(1084,37887237359087562859652910133361606792),(1085,100066162303006),(1086,113260301770782),(1087,129206509420686),(1088,96218006151322),(1089,10671595662),(1090,16309330098),(1091,12617998514),(1092,100067236364351),(1093,1040455772025569454),(1094,96217939001494),(1095,1294399),(1096,1062978718233223343),(1097,990912328102273183),(1098,12214788192),(1099,1094504467595583658),(1100,981888633891168346),(1101,968388282987126926),(1102,13960339654),(1103,129207784276138),(1104,3357586677029708939278),(1105,508950193299922958),(1106,128653464559646),(1108,1040432130981970062),(1109,1094487969752801310),(1110,391843957598208031),(1111,56220880265119100404219918),(1112,102816082608270),(1113,98967590600824),(1114,7489927596308643373082),(1115,103916399476766),(1116,1026941125591105679),(1117,1089982722804727988),(1119,539798078599153370196915511318),(1120,66196252509633430609363084),(1121,981870487116439579),(1122,604188189532360959080641560635),(1123,102816149790879),(1124,102816552321087),(1125,120407194837134),(1126,15704383591),(1127,517946396499173398),(1128,977394931881607310),(1129,15704899695),(1130,64878904459323),(1131,128654538301536),(1132,14631010397),(1133,129206173802669),(1134,15906513068),(1135,14295900304),(1136,126458467934310),(1137,133605898174575),(1138,101717040799896),(1139,355810211233259542),(1140,792727553399988360),(1141,1058442131310518414),(1142,8486484158686758821927),(1143,963870384003596350),(1145,4612235521361185693788),(1146,7674638252319962153096),(1147,102815746990234),(1148,113812742193233),(1149,8929070911222122463386),(1150,1040455773099507878),(1151,6826015962937036996744),(1152,292188609688972200265315115030),(1153,1089990967060856892),(1154,69521609981137527501488166),(1155,508960090381090833),(1156,549504033309417534),(1157,122406174417886809864421391),(1158,86869271273502),(1159,455616342022563348727372882056),(1160,549504032906395695),(1161,711654513232969761),(1162,4612231017210325721117),(1163,563012083009683516),(1164,563016481592983602),(1165,517963990832963606),(1166,986400482137440410),(1167,563014831788507183),(1168,100066296062006),(1169,3800421136337515962385),(1170,8080642294215360282803),(1172,1067450430144184464),(1173,990912328639144095),(1175,37783396506510983275405337),(1176,463901001343385614),(1177,8966135553749580988598),(1178,7449870383),(1179,15772434587),(1180,1089973926376104090),(1181,725166957623975991),(1182,1058466322848465038),(1183,6715029217430328311825),(1184,15772434575),(1185,62871706577752443885592712),(1186,7600896314770914394139),(1187,1053921486031511568),(1189,102816082567322),(1190,1058448728581857422),(1191,128652525133840),(1192,981886983012835344),(1193,13825605713),(1194,36876591447815424003498039),(1195,1040432681274695830),(1196,120410617757855),(1197,4464643520833666670617),(1198,3529495831922917963484482056347686),(1199,8080642289268698595479),(1200,113812742430862),(1201,96218677321870),(1202,96218408771726),(1203,1053968764830138430),(1205,4612231017210728341529),(1206,6161743979463571816470),(1207,1010196854678518973768973959200),(1208,8929043873676674129934),(1209,981886980864598043),(1210,129207784661199),(1211,981902378725728346),(1212,549502383840256055),(1213,71032804604058107328569498),(1214,8043618138446761287702),(1215,1058466323049865370),(1216,7416487435123968778406),(1217,1040449725315416223),(1218,1103448437078949944),(1220,1094495120404332698),(1221,1040449725315760270),(1222,13960339611),(1223,544988887400505376),(1224,96768768606367),(1226,120409073991837),(1227,113810125013137),(1228,111612242813070),(1229,118211594494102),(1230,120410617782426),(1231,1026942225236975816),(1232,851274898848587872),(1233,599232802117798418224710410263),(1234,120960977617099),(1235,14765744338),(1236,129205234262173),(1237,8486475169637500305608),(1238,1089968428347703312),(1239,129204361674894),(1240,1089970077414260850),(1241,932356186829086879),(1242,599232802892854403298370969615),(1243,779210707002671252),(1244,87971601793169),(1245,65894057876123486882488358),(1246,549504032906371119),(1247,102815948423322),(1248,129207784562863),(1249,837768498281513018),(1250,36876296263881447094837295),(1251,1040455772025569327),(1252,986391134678106271),(1253,981886985562701887),(1254,4353823459647710224415),(1255,113812742299790),(1256,1094495120471548054),(1257,133605831188693),(1258,129206173704365),(1259,1058466322915647686),(1260,6715398548333900587023),(1261,10603716663),(1262,8043618185727237677083),(1263,1058471271926030543),(1264,4464621025927757422624),(1265,133056142303399),(1266,1058448728514699406),(1267,127007620407462),(1268,4169428079254035619857),(1269,109412682498185),(1270,4169401059852140388369),(1271,7674638252319962136712),(1272,65889999335702848554131485),(1273,4612167953620597465117),(1275,1035923579995078718),(1276,4464643547774855872537),(1277,1035914785915191329),(1278,8412544056711290527897),(1279,1040449725517127830),(1281,542264285204920222572702072854),(1282,3357699267022003896351),(1283,133051108515864),(1284,968387730009694353),(1285,119857371389982),(1286,7896026206651471315096),(1287,986376289995956366),(1288,932347938948300959),(1289,16443408573),(1290,129758144340138),(1291,981897979067891742),(1292,8929264581400738447502),(1293,8707894651362940936298),(1294,549505682576826430),(1295,126456320450662),(1297,1035941172181123134),(1298,8043618164839402651680),(1299,563003285842886688),(1300,436897546594680849),(1301,4464630033127280664598),(1302,8929066404873313271962),(1303,531485235276660795),(1304,113810125045910),(1305,62266394888008314709786656),(1306,247715023680618510),(1308,1040450275608436886),(1309,6715155322616464793626),(1310,963836847220981792),(1311,1089973926376063130),(1313,103365435662481),(1314,819703515995095072),(1315,10738720918),(1316,6715330998190666883126),(1317,113813011087519),(1318,842274297200484497),(1319,1035945575999725768),(1320,1094503917571096746),(1321,409860003831472150),(1322,986376289995685904),(1324,129204361674911),(1325,1094492921246458006),(1326,508950193568473105),(1329,517962341498273814),(1330,86871888756769),(1332,128657558560891),(1333,15704481912),(1334,128655075270710),(1335,1094504467595583690),(1336,950326047667380249),(1337,68915302635643861933957269),(1338,64683139718089551261589536),(1339,8560329705974331457736),(1340,133605831114962),(1341,8966176092744169717970),(1342,8744783628215493673102),(1343,117656066662489),(1344,96768768688283),(1345,702614324535320603),(1346,711654513232322591),(1347,120410617757883),(1348,11812593830),(1349,4501415426636164587549),(1350,981886981267898464),(1351,101716369547318),(1352,7895909108658951815200),(1353,12483256416),(1354,73148055830919906572107798),(1355,7600617066851046457376),(1356,8043465016612877893664),(1357,3578947591070816616470),(1358,102266796490815),(1360,8486484158688973414439),(1361,103916332564659),(1362,8043600154838469697559),(1363,563014831990071358),(1364,8043708259925788049435),(1365,71032878224385271357874344),(1366,1053962167894270027),(1367,539804122637870095382723805246),(1368,19608425295949151091703738587020443654),(1369,2914833287466285522969),(1370,8043618151640900821014),(1371,1058472918575866025),(1372,36876591447815424607707186),(1373,1035927980457787422),(1374,113257751445536),(1375,8043428996612623147089),(1376,129207784677578),(1377,1094503917571113162),(1378,1058470171944542412),(1379,4501537040870077489214),(1380,16443449524),(1381,1058472370632253582),(1382,12483543103),(1383,1035930181091385402),(1384,69519064046692840702722062),(1385,981886981267898430),(1386,6604483882421463040082),(1387,927828391099752463),(1388,981897974974750798),(1389,927828392173494287),(1390,87971601694743),(1391,129207382007995),(1392,4353895520541424107599),(1393,698105774689484831),(1394,562999986703556637),(1395,119857371635742),(1396,129205167038618),(1397,8929264583050610270409),(1398,563016481593196636),(1399,515043206896254627164032450700),(1400,549499634591449143),(1401,8929206035155875692742),(1402,309521584070648515997811302488),(1403,222108463186019),(1404,15436054639),(1405,1026924630433398941),(1406,1089973376619864118),(1407,129207382007965),(1408,102264782938136),(1409,7785075503138941591602),(1410,1094503916765896861),(1412,837722862441324602),(1413,129207784521915),(1414,4464621029226963197977),(1416,127008761258150),(1417,102264246067216),(1418,102265051373596),(1419,133606435250331),(1420,15436046432),(1421,6899870500373311791134),(1422,70727990181597931129782302),(1423,990912328639144093),(1425,1026942225773822109),(1426,4612194978517702271008),(1427,508960090381475872),(1428,8560329705972183711912),(1429,1053929182143037470),(1430,1035947773545898086),(1431,846776247560437913),(1432,8929282601847367581903),(1433,126456320352314),(1434,8929070911221921120426),(1435,15435948128),(1436,711654513232322590),(1437,963869287847886937),(1438,53199119357155448965939336),(1439,1089973375009251358),(1440,1044962122311327951),(1441,508960090113040416),(1442,8670996655769617293516),(1443,128655343607866),(1444,1058460824954568874),(1445,114363102445713),(1446,6715425585332479049791),(1447,4612194978515822813201),(1448,127008023118031),(1450,702645112874147868),(1451,8412701696994047139994),(1452,1058472920455176334),(1453,7342335626572550955106),(1454,1067478470241165512),(1455,8966113033551817031834),(1456,842273197286178931),(1457,436899746758762513),(1459,972895731106570441),(1460,133603213615258),(1461,133603213615274),(1462,8375353294700285845542),(1463,128655343706208),(1464,129206509420719),(1465,1058472920455176367),(1466,309521584070639497802768932919),(1467,941321048107474976),(1468,1035894992423862319),(1469,711647913478316047),(1470,73145841771256801816428566),(1475,927841585306673206),(1476,102265185591326),(1478,123615100291544634567647238),(1480,102816485294234),(1481,819754099772031030),(1483,124807925784691),(1485,56221765636780341953028118),(1487,113261912383542),(1488,4612185971318447603792),(1489,1058449279075868826),(1491,113813011087535),(1492,12214255646),(1495,62871485144761566481203340),(1496,851280396406726710),(1497,553996086655254608),(1499,1040428282691272873),(1505,711654512695975969),(1508,36876591452328370083913778),(1509,95667176079409),(1510,125908511481958),(1512,465521978694990563564387024926),(1513,133055739748507),(1514,810742502202261534),(1516,537328847096122237376208683148),(1517,133605830893746),(1521,16242221173),(1522,68613144909146062205116446),(1523,1094503917571063974),(1524,1094503917638443174),(1525,8375664084311025746090),(1527,121510666354899),(1529,85768417288283),(1530,87421577068602),(1534,124806650757288),(1539,986391685037899935),(1541,100067235856447),(1543,119857237205085),(1549,100067235987519),(1551,819750799357239312),(1552,4353868498392762753046),(1553,15638143144),(1555,133605361377451),(1556,981871586695684126),(1557,8523233530552564129959),(1558,7969961829223346978968),(1562,102816149790865),(1565,819743103312715800),(1570,10201276503),(1572,5829855740962542395422),(1573,14362542169),(1576,7896134288640320413774),(1577,1058472916629209118),(1580,1058445978594369566),(1582,35667112144808293027143702),(1583,8634098642579275219111),(1586,15705358447),(1587,65288783476248604570755208),(1588,7600878300365559554063),(1589,977391082450165909),(1591,86871888592929),(1592,133605830852786),(1593,120406858768467),(1594,8670996655768945770638),(1595,15705260155),(1596,927820696397815889),(1598,8634058124475139063920),(1601,4612231017210392829981),(1602,129204428857486),(1603,129204428857503),(1605,111613048217770),(1606,1058449279075877039),(1608,16242131067),(1612,5571448188348534546502),(1613,1099011914909573335),(1614,11812593819),(1617,4612194978516896579613),(1618,10603716638),(1620,126452159619177),(1621,96218006151325),(1624,129207314825403),(1626,103366643761295),(1627,8412710711340798935190),(1629,129207784317098),(1630,711647909250457630),(1631,37783396492999086157029405),(1632,1040455770481934478),(1634,5829734140473732726814),(1635,127005338452137),(1636,133601266884638),(1638,1040418382992457758),(1639,1040418383730794526),(1640,120410617364623),(1641,810742502202212376),(1642,1053941280395296874),(1647,8486430115490425069607),(1648,549472143847800858),(1649,4243233079294842822703),(1650,128658296397871),(1653,481917598943272974),(1658,96768768655403),(1659,128655343706227),(1662,702645114417979425),(1663,517946396499173414),(1667,98967590600800),(1668,1035926881885814886),(1670,8966144560948835467414),(1675,15704481888),(1676,14630740064),(1679,299617156619161784526542594073),(1680,15704481904),(1682,16443654361),(1683,539805937133561809179447034001),(1687,67078129041470),(1689,128656685785135),(1693,34155954712645875041427470),(1700,3210089283434741751825),(1701,644064778452729887),(1702,8043600124601765904416),(1707,788217906391654545),(1708,129207784399023),(1710,563014832191529022),(1714,113811198918825),(1715,127005875372207),(1716,1058458625931321514),(1718,8966176086145354850458),(1720,119854217388122),(1721,644062579161038879),(1722,13825335403),(1723,126457662529583),(1726,6715047236225407901710),(1728,4169401059855294529565),(1732,101166680875153),(1734,8633607704034765561918),(1735,13825335343),(1736,981863890114289680),(1738,981870488190181403),(1740,65889999335705049120899103),(1748,66497856833787026402918545),(1749,53198971783200660266270860),(1751,133605897912431),(1752,6715051742027816812576),(1753,12483256432),(1760,7674566196924947480712),(1761,55616823422429918951276689),(1764,14630740080),(1767,1053962166686457949),(1768,63173938086708093874684044),(1773,819742001586921502),(1774,126456051982451),(1775,6862891410292029530143),(1778,36574359938868021761269782),(1779,119858982215770),(1781,1053944577990287390),(1783,1040455770951762088),(1786,128655343706218),(1788,6862837367096501084191),(1789,12483256427),(1790,1053944579600900150),(1792,12214829175),(1793,128653464657950),(1795,99517682008208),(1801,981886983952359454),(1802,837768498281513083),(1804,16241868923),(1805,7600770206280807202849),(1806,102266796171322),(1807,119856432111632),(1816,3579078210303417303057),(1819,981886983549706264),(1820,12214788208),(1821,1035927980054863896),(1822,981886985562972214),(1824,711654513232846881),(1826,15704998011),(1831,981886981401468955),(1832,981883686357368922),(1833,837753100084912186),(1835,810742502202146832),(1836,1094503917571096749),(1838,83571206004825),(1841,927827291655610446),(1843,85769423954013),(1845,963853891463290969),(1853,702645112270495777),(1859,86868868063262),(1873,8154384211972057055372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c29480c10571 0x3045ac86948183 0x30c063806503f2 0x31d43a040c1814e) (w 0x3e63b180f301f2 0x5522edc1450d1d 0x1ac2ed40c18182 0x176e053811f008a)) (q (w 0x1c6c08f848f030d 0x2bfc3a041878b1e 0x50a2ffc47508f6 0x176c08f86159346) (w 0x1fcc2ff86048d4b 0x1df41ec8d5d0eee 0x29c08f848f135a 0x21344f545ff8ea2))) (q (q (w 0x8d41e2820703a6 0x18c045808d0626 0xf241ec863102fe 0xba43378605014e) (w 0x17fc3a8882105c6 0x1854347417f830e 0x98c36c811f1196 0x11ec33787410bb6)) (q (w 0x61c3a8817f090a 0xb343b7417f8efa 0x163c08f848f02fe 0xaec15a417f8f0a) (w 0x2edc13d89b0830f 0x74e05381f70ffa 0x194436c818712ad 0x29c05180ab0172)))) (q (q (q (w 0x61e0bf86f08157 0x11436c81ed1151 0x2df40a280b90156 0x2ae09e80a7023e) (w 0x9ec13381b30319 0x7dc54082310ffa 0x164464882b9191a 0x26c20f6c0a70402)) (q (w 0x29c17582078492 0x29c15081ed0416 0x38641008c910b22 0x278c28a41ed8402) (w 0x145c3a042019366 0x8e4100836706fa 0x1df2150c0a700d6 0xae638d82b58a52))) (q (q (w 0x7b42c281ed0542 0x5cc060877c8543 0x171c053806b04c6 0x76c150866f06aa) (w 0x7b415c807702fe 0x5fe15a81ec8183 0x1c6c07c81730cdd 0x171c032815302fe)) (q (w 0xfec37880c101e6 0x31d415c40c1814e 0x253437880ff0e82 0x1d8c2f48971008a) (w 0x1a3c0f68077014e 0x3e636c85c70182 0x47c3de811d0c61 0x1c6c060868f00ee))))) (q (q (q (q (w 0x5fe2e380a716e6 0x8d44a681db030d 0x1dc05380450282 0x2bfa0c3c0c10d1e) (w 0x3fc33787411646 0x1ff2150c76301ea 0xa8437881f7145a 0x10ec19e8187028a)) (q (w 0x29c08f817f0146 0x171c060868f00ee 0x74a0bfc0f90e5e 0x171c0538c8d03d2) (w 0x19bc4bd8740830f 0x61c37880f501fe 0x20a432887b308a6 0x1dc08f8763028a))) (q (q (w 0x1b642e380c10d1e 0x3e60bf80f90e5e 0x7b403b83b10959 0x31d415386a4830f) (w 0x1c6a0e9c0770ec6 0x253437881d3030e 0x5fc21f80f9008a 0x171c060868f014e)) (q (w 0x3e60538d670db2 0x3e43b785270ef9 0x3e60538c9d03da 0x5145be80ab1369) (w 0x1a3c03b811f0ec6 0x1dbc294871b0182 0x1de0f6877d0a4e 0x3fc3a0837d13a9)))) (q (q (q (w 0x29c1058ba30de2 0x3cc07c80c10d1e 0x9ec10340ab80ee 0x29c0fb8ba305c2) (w 0x2ac03b80f301f2 0x12242918510823f 0xdf463a84710456 0x3d407f866f0e82)) (q (w 0x1d8c055811f0de2 0x3e4060868f014e 0x7b415c807701e6 0x1de3a881ed0b0a) (w 0x2352053c06b11f9 0xfdc46240ab8a52 0x3e62b58d5c8183 0x47e20c840d0aa1))) (q (q (w 0x1ca20bfc7df0c99 0x2c0469741878a4a 0x7b65f3807683a7 0x81e23b847910e5) (w 0x18ea115cc3b1a5d 0xc4c31f824b047a 0x195413f828502ba 0x1054616423d8c9e)) (q (w 0x159c2b4827b87ee 0x18f43298571047a 0x8f60ac839d04c6 0xbc4509827b0acd) (w 0x8f61ce8263047a 0x19241fb80c3196d 0x2b1c320427b84c6 0x2c0c616427f86a6)))))) (q (q (q (q (q (w 0x1dc31f82590543 0x15c43248b2304fe 0xa9e323863d0ca6 0x42c16d82530541) (w 0x23cc326827f054e 0x9ec03b8a070ab2 0x191c32a839d1876 0x18f432985710c9e)) (q (w 0x1924591847504c6 0x564115427b8912 0x281c131863d0ae2 0x18c1be898a84ff) (w 0x18ec326864b0c82 0x14ac29285270a52 0xfdc58f81d28543 0x194c2b8827b04fe))) (q (q (w 0xa841318c3b0c7a 0x3020e9c1590c9e 0x30617183f70bc6 0x21bc2a280f318e5) (w 0x1dc2ac82590c86 0x2c0432985710182 0x74c17182ef0c7e 0x1954131863d047a)) (q (w 0xf9c48c86528183 0x28fc31f825908e6 0xa44c4865500ee 0x13544658105004e) (w 0x306131863d0182 0x39040e9c7b519f9 0x30632381590182 0x92c31d88270c9d)))) (q (q (q (w 0x98c61d8061010a 0xf241ef817e80c3 0x138c197833d175e 0x30ec4c5896d0c82) (w 0x18f403b82590aee 0x127c326417f84c6 0x9ee23e8515047b 0x18ec28a89bd0c99)) (q (w 0x130413d864109d6 0xac079872102fe 0x43431f81550146 0x18f403b857700c2) (w 0x1640a9801f04c6 0x38ec11540618c8e 0x1a5431d417f84c6 0x98c325817f0a6a))) (q (q (w 0x19020bfc1530056 0x5fc4c58a51047a 0x191c322847d00c2 0x38dc01580f30e42) (w 0x390402c8153021a 0x30432381590c6e 0x5fe24a807680c3 0x3043228c3b145d)) (q (w 0x18f40ac86530ae2 0x13438e422b84c6 0x24fc364423d8c66 0x5943a9427b8c36) (w 0x1c3a13fc6910c66 0x1ad43a586271246 0xdac04b42a192a6 0x193c05686d6812f))))) (q (q (q (q (w 0x124402a84aa854f 0x1d3c153887680ab 0xad62aa8076854f 0xae662583e70fb5) (w 0xaee33b8b9b0d99 0x2e9a166c10f1101 0x1d4a1a9c33f005a 0x28ec1aac67102be)) (q (w 0x1a4408386ab0e62 0xd4e079810d06a6 0xd4e1a982630661 0xb74459820b0d35) (w 0x82e1a98d651722 0x1a321a9cae71a5d 0x19521d8c693163a 0x1c5a1efc64d0b16))) (q (q (w 0x1bd21fdc71f0b16 0xa6e0e689cb0536 0x6220ac4a311c1 0x11de0ca8c6706ba) (w 0x123e53d856310ad 0x11b61bf8b2308d9 0x1c7a24ac89700ed 0x3124348449f8b1a)) (q (w 0xfde1fb80768a2f 0x1da12fc25f00ed 0x153c03b426184c2 0x15362a680768a8b) (w 0x1da2a7c55100ed 0x14f42b244bd897a 0x130e29e84c28aa3 0x99a2a5c54b00ed)))) (q (q (q (w 0x14f41fe42678a7a 0xfce1f9807687fb 0xffa1fac3f500ed 0x14f413543ff8a7a) (w 0x15564c4807684d7 0x1da260c53d0981 0x29ec03b456394f2 0x159e29e8af28acb)) (q (w 0x1da2b5c9d300ed 0x14f4575458594de 0x176e3c480768b8f 0x1da2ffc53d1661) (w 0x2b0c03b46159266 0x192629e89388c63 0x23ea328c53d17a5 0x2f6c03b466f8a7a))) (q (q (w 0x1a9663880768d1f 0x2f8a355cc9b00ed 0x17e403b46b58a7a 0x1afe61380768bf3) (w 0x1da36cc9d100ed 0xab403b46f19a1a 0x1c163d78076855b 0x1da38dca5100ed)) (q (w 0x332403b47219156 0x1cc66d780768e5f 0x72a3a0ce5900ed 0x14f448141cb8a7a) (w 0x1d8629e8e188ea3 0x14723b1cd6d00ed 0x14f459f451d8a7a 0x6c60d880768edf))))))) (q (q (q (q (q (q (w 0x1da29fc53d0a7d 0x1f2403b4017802e 0xbde17b80768eef 0x2cd2140c53d0501) (w 0x14f445d477d8a7a 0x1e165f480768f07 0x15ca3c4c53d1a49 0x14f464845738a7a)) (q (w 0x164629e85908f57 0x1da3d7c53d1431 0x14f41c347bd910a 0xd361a68076870f) (w 0x2bf23dfcb5f00ed 0x2c1403b47c18a7a 0x1f265b480768f8b 0x1da3edcb6b00ed))) (q (q (w 0x2c5c03b435f86be 0x178e2f180768fbf 0x1da270c4e100ed 0x14f454a47e794b6) (w 0x161e2c380768fe7 0x1da100c53d0401 0x238c03b411f823e 0x1de24780768a7b)) (q (w 0xdcc1a287570659 0xd1663287910412 0x1c3a0f1c85103c5 0x1d5439a80491b1a) (w 0x1d3c2948a8c86e7 0x1cd40248754891f 0x16862d087348093 0x1d523abc94b1101)))) (q (q (q (w 0x4343ab48058c0a 0x207625e822c8eaf 0x34ba0a6c0650299 0x1eac69748218a7e) (w 0x1cd422287429053 0x16d429882d6905b 0x20be6b8873c8b6b 0x1a2a419c04511f1)) (q (w 0x1b7241fc66b02be 0x143c41048418b5e 0x214e0b487c2909b 0x210242bc4ab0d9d) (w 0x13f636d84fd0a1e 0x5c21ebc3d70959 0xc842584841821a 0x21de2428c828963))) (q (q (w 0x2132442c5890db9 0x2ea2426c8851242 0x5945d4488582c6 0x57c33b48978d9e) (w 0x229e32d845b0d9e 0x22a6193841b06c1 0x22ae45381591b81 0x17ea45dc035114d)) (q (w 0x3c43c9807f05e2 0x1fe45381590da2 0x21403f809b0bf5 0x229c0ac88ab1176) (w 0x1b5438d880080ff 0x11ec48b886f154e 0x9c01484710d9a 0xb8c09681210db6))))) (q (q (q (q (w 0x1b2436b85290626 0x1b74490809d0fa2 0x229c367807f00f6 0x21e203dc6d102b2) (w 0x1b4445d807b004a 0x1ee03f88a702b2 0x324099884d0f7d 0xd402e8029004a)) (q (w 0x56407880e700b2 0x23a03fc07f114e 0x1ec0ac80350bf6 0x1ee453807f0136) (w 0x17ec5d8821d0275 0x56436882bd057e 0xfc07180db114e 0x1fe03d88a7151e))) (q (q (w 0x2ec404280250261 0x56415e82bf0bf6 0x22ec03d80d3114e 0x206441e8092843b) (w 0x10c09b832d08ea 0xf243678027004a 0x1b6c5d8808f010a 0x27415f8a8f0bf6)) (q (w 0x22ec10e80e90506 0x564368807b00fe 0x9c021407b914e 0x1b44098809d065a) (w 0x229c5d888a702b2 0x26c178815a8087 0x9445380431726 0x1d403c800f0022)))) (q (q (q (w 0x2ec4453404380f6 0x46a03ac07b001e 0x564080814f01a2 0x1d4021807b114e) (w 0x3cc634814880ff 0x92c09886a9131a 0x344189808100fa 0x19dc49080a301ae)) (q (w 0x229c03a815900fe 0x218c254407f80f6 0x93404584390792 0x213432880eb151e) (w 0x1fc23a86cf0086 0x56403a88a70262 0x153c083882a8237 0x22c1cc832d0832))) (q (q (w 0x5643688a8f049a 0x22a422a414f914e 0x1b44234814f01da 0x3b60ac88a70262) (w 0x1f9c19687d10801 0x3c08d80ed002e 0x229c59180750086 0x1fc03d80110da2)) (q (w 0xfc54783608087 0x56436880430082 0xc4a021c07f114e 0x56404d80df0bf6) (w 0x2a3c189407f914e 0x10c09d803f00fa 0x56403d807500fe 0x225c30d4043914e)))))) (q (q (q (q (q (w 0x221436740438086 0x24a03ac0430c7a 0x14ec36e407b94e2 0x1fe1bb877680fb) (w 0x3b63ff853f002d 0x51a08dc10908dd 0x35620a7c67700ea 0x100c697421d897a)) (q (w 0x1006079864286c3 0x1a6a201c7f90125 0x2a0c39a446983d6 0x194617e8d2e8bf7) (w 0x222a28dc51b0b45 0x14ac4bc438f871e 0x19ac0b5862c8b47 0x65464381b4910b))) (q (q (w 0x198c0af8734912f 0x22ae2ca85a2914f 0x161a45dc1130c29 0x1dda2c3c8bb0d7e) (w 0x215a45dc3f7134a 0x22ec23a843f00ea 0x43c54d867690af 0x12fc367897f01e6)) (q (w 0x1d41d3879708d6 0x1b64051858707ee 0x16e432d48bd90ae 0x43c3e286c50cee) (w 0x1b6405180751962 0x15522dcc3f710ae 0x8fa2dcc5b90706 0x2c8c32d82e914da)))) (q (q (q (w 0x161c25f833d0dba 0x22ec36888570bb6 0x19dc52484aa847f 0x155c2a782530ba2) (w 0xfdc03a86c5047e 0x2c8c32d86d908ea 0x12fc19e86dd0d9e 0x1b4442b85db0b0e)) (q (w 0x1aa211fc5b91176 0x1afc01484a70472 0x116c33b888f150e 0x16e425f84dd047e) (w 0x176c2c383f700ea 0x1b2442b86d90146 0xe2c593423f917a 0x1e3c00285fd06de))) (q (q (w 0x116403a86c70d2e 0x1b5c1e7852909f2 0x1b3c11f80930162 0x14a403e86c4800b) (w 0x8fc04984270dae 0x119c6ee4005800a 0x2c63ab888e80fb 0xb6c09a827d04cd)) (q (w 0xdbe29486ee85b7 0x29da213c48f0e1d 0x1762247c325099a 0x31e45b144a78ab2) (w 0x1b222abc7550c6a 0x1b3a2c3c075148a 0x218c2c345b99b62 0x176608686488b0f))))) (q (q (q (q (w 0x1c3a2fec4cb091d 0x184c313469798a2 0x1aa62ef87528c27 0x2842053c0a71981) (w 0x22020d9c5d90366 0x130c05345d982ee 0x123a053cab7035e 0x6cc053819f17fa)) (q (w 0xa0418940a785d6 0x2d0c23541b384c6 0x1f1607f8642891f 0x133c265837d0a15) (w 0x22ee5708d0890af 0x22f60ce82650f79 0xb5c59485351a11 0x66c0cb84cb033a))) (q (q (w 0x286a462c263099a 0x133c26588c50a4a 0x22ea267c75f1a5e 0x21c459d87130bfa) (w 0x1d6c1f3892510ae 0x162c3de83ed0e72 0x98c26784810b1a 0x6740cd819710ea)) (q (w 0xbf43ab86b687db 0x65c13186d1169a 0x1d92240c19d0336 0x133e13186d10ae2) (w 0xfb6267848107d9 0x1494374853b10e9 0x66c1f6875f099e 0x1c2a240c197033a)))) (q (q (q (w 0xc945a08bcd068a 0x22f437484cd0656 0x65c265826307da 0x2f244384325833a) (w 0x132c5628739064a 0x66c70a84cf0652 0x1b4412c8197033a 0x1ad4240875b0dd2)) (q (w 0x65e13183ed117a 0x22f40cb80ab0e25 0x1d7c26783ed0dd2 0x1f445a540ab84c6) (w 0xf020cdc0ab032f 0x33920cec05d0fa2 0x279c27043258702 0x51a194c4d30f5e))) (q (q (w 0xb4099432b8b7e 0x20241e343458046 0x676055819c87db 0x186c3158ce30c59) (w 0x132e53f87868903 0x133639f85270e75 0x65a267c2630191 0x2ac26783f3086a)) (q (w 0x32f44508854832f 0x236c16f8ad28b7f 0x59441b862a8bfb 0xe9c23581470086) (w 0x34ec3464043808a 0x11ac02186770d12 0x762021c045074e 0x67c021823b1062)))))))) (q (q (q (q (q (q (q (w 0xe6c196835b0bfa 0x152c39882d70376 0x9401383bf0a22 0x20041c0894100d2) (w 0x2ac1f983a708d6 0x2dcc25e888a8087 0xd745ae85108737 0x2ac44e80270702)) (q (w 0xdac3c588648bfb 0xb5c2fe80430e9e 0x28c1d3846b00d2 0x10d41cd819707e6) (w 0x10e0228263099e 0xe040138b49077d 0x133c21a80430332 0x10e267843510fe))) (q (q (w 0x1cdc372804710e5 0x11ec24186fb0d3a 0x12b42038d91102e 0x30a023c6050286) (w 0x30a021c2630086 0x5f4099419784c6 0x236407b84608267 0x11ac1c083ec81ef)) (q (w 0x2ddc1df439b874e 0x1a0c34086930702 0x74099439b8736 0x29941c083c7004a) (w 0x104405181970736 0x10d40218567081a 0x18fa021c4cf0862 0x19120cbc67902c6)))) (q (q (q (w 0x10a1cdc68102c6 0x10e26784350fba 0x279c0da819311b9 0x9c45c84c10a22) (w 0x24f41be89df16e2 0x10c1fb80ab13ae 0x10e267843504c6 0x18bc3a78b7b1019)) (q (w 0x18ac408874a87db 0x234c03e8d2e880f 0x98c1d3846b174e 0xfdc2618591086a) (w 0x1f61bf8043099e 0x98c33b8af10d11 0x10c144807d18ee 0x1772144c3a708d6))) (q (q (w 0x254103826f058e 0x119422f8295052e 0x2d0425980890a06 0x6841b3834706b6) (w 0x11ac194898b0296 0x19ec34283e7074e 0xfcc26986810d06 0x245c17182de812b)) (q (w 0x152c6148693115e 0x9c16b8467197a 0x254022802500d2 0xfcc3e888a50d1a) (w 0x31dc05183a708d6 0x1a2c131867700fa 0x10c43e786830086 0x2ac2678289086a))))) (q (q (q (q (w 0xe9c235851e812b 0x98c04a8ddb0d16 0x258434a40958086 0xb7e23381ba8513) (w 0xbc16f824b0d35 0x227446f805d078e 0x159c02184c304c6 0x1f42678431086a)) (q (w 0x1a44b0823885bf 0x31dc1d3846b10b6 0x212c6ee807d086a 0x10c26184cf05be) (w 0x1d2455842df84c6 0x276402580510c3e 0xe9c235833105ae 0x1fbc30043298586))) (q (q (w 0x50c19481468823 0x11ac19882d70822 0x152c1704329874e 0xbc1ad8b410823) (w 0x1f3c26983c709c2 0x9c2088466878f 0x273a1e3c3c700d2 0x66c19483c7004a)) (q (w 0xfcc04a84310146 0x98c267843505be 0xca601389608337 0xd40bd81ad133d) (w 0x2ac3e8805d033a 0xe9c235832a82f7 0xa2416b432b8146 0x11ac0a3804507ba)))) (q (q (q (w 0x11c4be4289874e 0x11ac034814b068e 0x1f4414484d3074e 0x22fc05583f30792) (w 0x11ac0cd832b0fa2 0x25403e80a3074e 0x133c21a82df07e6 0x18b2023c0ab04c6)) (q (w 0x33ac373414b9222 0x59402582430e9a 0xa261f6814b0337 0xd1434d809b10d5) (w 0x2ac0348ba712c2 0xcac14482d68657 0xe9c23587d114ca 0x10c03e8c770146))) (q (q (w 0x10d416f83f3012a 0x11c0ac80c3099e 0x52a144c0ab04c6 0xb5c20383ed0b7a) (w 0x11ac0ac8a650656 0x6b4196414b874e 0x1740ce83750046 0xa245a8814b035b)) (q (w 0x10c03e8c770146 0x10d416f83f3012a 0x1d40ac80c3099e 0x52e0558263008e) (w 0x6740bd83750919 0xa261ba848a82f7 0xcae30e841d0c49 0x2e9c16b83ed0336)))))) (q (q (q (q (q (w 0x52c23a817b0512 0xf9c05183a708d6 0xfcc04a804300fa 0x30c267843505be) (w 0x23da021c04704c6 0x1f653281070652 0x25605587d10359 0x1f4021857104fd)) (q (w 0x11c0ac8075012a 0xfcc21a82630186 0xef2021c4cf05be 0x259a023c0c7086a) (w 0x31a03ec3a708d6 0x2a2c373414b84c6 0x196a0bdc7350cca 0x1b5c30d86cd13da))) (q (q (w 0x18140bd419b8d9e 0xf2418488d905ba 0x54c0b9807d16a2 0xf9c033802d005e) (w 0x52c1bf8c7706ce 0x22422d407d8086 0x10c131813d00fa 0xf24527407d8702)) (q (w 0xc941b088d90c0a 0x11ac365869505ae 0x52e0178067074e 0xcbc44e88d91025) (w 0xe9c235842f06c2 0x24c2be845a82f7 0x5ee1f3817a835b 0x137414b82530a89)))) (q (q (q (w 0x237c44e42898342 0x11ac11c845b0512 0xbc033840f074e 0x52c0d6817b11a6) (w 0x28c0a9817502de 0xc8c1ff82630126 0x2f4016806707f2 0xdfc1c0804300fa)) (q (w 0x19c055855b00fb 0x10bc049414b8086 0xf9c051832f086a 0x10c087814a82f7) (w 0x19c40983c28297 0x15f436786dd08f6 0x10d4049817b12ee 0x52c03e82630086))) (q (q (w 0x1f6021807d1496 0x1f40ac8263008d 0x5641de40478086 0x2f4049857d02f6) (w 0x1f403a8043008e 0x11dc10d404384c6 0x221c16e866f04ce 0xbbc08380c302fa)) (q (w 0x1f60338882808f 0xe9c23587ab12cd 0x52e02187971bba 0x27f20bdca530d99) (w 0x92c54480850392 0x7ac418802102fa 0x52c2fc41ad8156 0xcc434a81f9097e))))) (q (q (q (q (w 0x1a402182630f2e 0x10cc22887cc8297 0x11b40a541eb8156 0x1e5c34a802f0f2a) (w 0x10c131806903d6 0x424239414b8156 0x10c5b3421b86fe 0xb7e02184368513)) (q (w 0x98c09985e30261 0x38c4315430982fa 0x1a243a5873b0dd6 0x9646fc86e6864b) (w 0xf7403a81a7052e 0x19e2194cddd080e 0xca434486771202 0x168c37543299bba))) (q (q (w 0xd163d586d30eda 0x964377881b0de5 0xaea1a3c1a7052e 0xd141a382bb80ea) (w 0x56a1a2c2631bba 0xc4c01a82dd14e6 0x11c0838a430cde 0x5f4051834505de)) (q (w 0xcbc1d3846b05ae 0x10c10d87970296 0x2ac13180c90186 0x158c20c8136808f) (w 0xb7425f80210a9a 0xd1617781071352 0x26c2b486bd0a9d 0x4dc098841b01a2)))) (q (q (q (w 0x8400e82fa868f 0x35c59e43618076 0x27546b489fd07ca 0x263401582fb0326) (w 0xbee055817d004a 0xc1c06881d9033d 0xc2417888db0606 0x12fc1b082fb068e)) (q (w 0x5f427a83450bf2 0xa240a587970376 0xa26055804304c6 0xbc42b4809d0611) (w 0xbee1318aa30a9e 0x30c16f80470511 0x10da144c2630192 0xb447b85f9008e))) (q (q (w 0xa241c084bf005e 0x98c06480430f2e 0x212419485e2808f 0x4c4099887905de) (w 0x11ac16b817d04c6 0xf41ba821b074e 0x940f5421b8156 0x11441ba819d0436)) (q (w 0x35406d80d90f66 0x10c0a580470866 0x98c06180c90146 0x284c2a740478156) (w 0x98c00b81151546 0x93c57d8114833b 0x362404380850732 0x41c0848025007a))))))) (q (q (q (q (q (q (w 0xbcc290421b8156 0x1d4a144c115074a 0xe8c254861915da 0x130428a828908ea) (w 0xaca16fc953001a 0xac1cf8a150986 0x190c51a86788613 0x6bc4d7434590a2)) (q (w 0x14345fe834505ae 0xa2417182f105e6 0x213416f8309022a 0xf421f8263033a) (w 0x424016802501e6 0x340838acd0056 0x1ecc228817d0436 0x16fc39a419d8156))) (q (q (w 0xc40ed82230952 0xb5c0368d8f10a2 0xdca10dc953159a 0x86c12488250952) (w 0x3b423a843f12a6 0xe7c229860b04c6 0x67c17788c10266 0x5f409882f105e6)) (q (w 0x3b605587b3007a 0x67c076824f13dd 0x4c443c82f105e6 0x3643d9803d033a) (w 0x144c21880d501b6 0x30c0be80c90146 0x356055804704c6 0x21441a283b71551)))) (q (q (q (w 0x2a2416b40d99b1e 0x2b3421b832f01b2 0x73c4a982bb01b7 0xff4078800f0392) (w 0xbcc00b8831033e 0x4cc17182f105de 0xc9c01e88c10262 0x3b6055817d04c6)) (q (w 0x8400e83290465 0x10d420684e30266 0x36c56680a304c6 0x2b34569401d8146) (w 0x379c13f849a81b7 0x21ec2b88e1d0cea 0xfcc2fc853d01b6 0x3b419682bb003a))) (q (q (w 0x35402380a30192 0x7605582630186 0x741f88b23134d 0x1c4418982e312a6) (w 0x75c0e481cf065a 0x3b40be8015001e 0x28c064804701aa 0x2ac13180c301ae)) (q (w 0x36e0558858803b 0x176c13585510519 0x6761fe801681db 0x160c1318b6101d9) (w 0xc8c1ab80230f7e 0x5f409a81310032 0xec010819f006a 0x35c00e80db0262))))) (q (q (q (q (w 0x98c061817d0192 0x7605580d5008e 0x7407889b71061 0x35413180c302fa) (w 0x171c194401d8156 0x5c1c28ae901db 0xe3c204421b84c6 0x8ce05582d70986)) (q (w 0x8cc30a82f7097d 0xcb410d838311ee 0x4dc42880310726 0x362432c82d700da) (w 0x98c122803b0406 0x2ac0be83130476 0x23dc01183468407 0x98c1fb85550d7e))) (q (q (w 0xe0c119421b82fa 0x98c0be865906f2 0xa2609584708467 0x2c8c006895f06c9) (w 0x5741198289026e 0x274068821b04ce 0x9240e88a430476 0x34c189809b033e)) (q (w 0x86e055826302fa 0x8ce01e8ea3026d 0xb7411980ed0659 0x28c131822303b6) (w 0x892076c0ab02fa 0xcf4119c3b719be 0x254c1968365065e 0x5c09b803d001a)))) (q (q (q (w 0x363c428821b01da 0x92432c82d700da 0x80c0cf8a4303a2 0x32405183130476) (w 0x34c06a804702fa 0x7404e809b01a2 0xf605582630186 0x7441b2832f0465)) (q (w 0x210a076c2630476 0x1e6a101c2a315fe 0xec424085010432 0x2bfc2ed81e30812) (w 0x78e5668d8f10a2 0x20dc0d385bf1375 0x78c15d8219864a 0x26040ec84e71002))) (q (q (w 0x28c13181bb01da 0xb5c4288d8f01b6 0x254c00682ef159a 0x3b419e84f281db) (w 0xc2076c00d01b6 0x78e57f837903fa 0x21746f3852f0c65 0x21ec2b8836d112a)) (q (w 0x17dc1da8aae8437 0x7f401883670436 0xb5c4288d8f00da 0x3620fec953159a) (w 0x141c35287c7065e 0x7f41bd8031074a 0x340368acd05ae 0x2ac13189530576)))))) (q (q (q (q (q (w 0xcb40f182bb0432 0xb5c036885101da 0xbcc17180a304c6 0x1b605582ef159a) (w 0x6bc3c8880115a5 0x4a403682491512 0x354068809b013a 0x34c06d80c9008e)) (q (w 0x2a8c00e812d0186 0xf41778acd04c6 0x11c4014899881b3 0x324036824901b2) (w 0x34406980d5008e 0x2a8c061809d0136 0x4b406d826305de 0x1b600e803d0252))) (q (q (w 0x3666c78acd1a5d 0x379c70085df0b65 0x15c41b6889510ba 0xaec17d83e701b2) (w 0x1444410826305de 0x23741778acd04c6 0x363c179824f13de 0xa402d847105ae)) (q (w 0x93c47480850406 0x4b40948acd00da 0xf41778aa301b6 0x5f4051801d01a2) (w 0x7602382630186 0x214451a8cbd1015 0xaec56683e305ae 0x2b3451a8352807b)))) (q (q (q (w 0xf4a036c8511b1e 0xf403685770f0a 0x73c15d822f05ae 0x3c400781d70392) (w 0xbcc06d81211062 0x94079817d04c6 0x41c566802b0212 0x98c01e406d8156)) (q (w 0x3b6566814e81b3 0x19f2096ca3515a1 0x138c1978a35076e 0x254c13180ed025a) (w 0x2b3416b8d8f10a2 0x7140a7c3130476 0x290c18981d10492 0x75e079817d057e))) (q (q (w 0xc2c0f1c829002d 0x41c566810901a6 0x5f41288929029e 0x41c0eb81b501e6) (w 0x4520a7c2630146 0x34e56680d303c6 0x26c00c85830229 0x9140f1c19f18ce)) (q (w 0x5f40698313029e 0x424083806d03ae 0x30c02380d5003a 0x2ac05182630192) (w 0x319c2e38018829f 0xb5c11a886b057a 0xf8c3c88d8f0e36 0x53c0fec0ab02fa))))) (q (q (q (q (w 0x2b34051806d03ae 0xb4084802b020e 0x11c06a801d004a 0x53e13180c90186) (w 0x8d4122883103c5 0x3620f1c0ab02fa 0xe9419685c70e82 0x2740cf812d001a)) (q (w 0xd8c0788c670246 0x24a411d801f029e 0x7f407680d30626 0x3cc56682d710a2) (w 0xb40eb81e302fa 0x28c023806d0192 0x9408481070056 0x98c06180d5003a))) (q (q (w 0x10642a8400d8156 0x45400b826b051a 0x93418680d1033e 0x940be808b010e) (w 0x41c03681d7003e 0x11c06a801d0212 0x28c13180c90186 0x319c0cf40878156)) (q (w 0x5f41898d890102 0x35c47f40818156 0x940be80870102 0x41c03681d7003e) (w 0x30c02380d5003a 0x3400fc0a304c6 0x78c38d803c801b 0x3400f88010a7e)))) (q (q (q (w 0x41c015806d03ae 0x3cc012802d0212 0x30c05180d5003a 0x34ba006c04704c6) (w 0x12240ce401f8ec2 0x373c423403d864e 0x95c72240478e7a 0x206055832c80db)) (q (w 0x1592043c0ab0f65 0x2ac0cf40d18156 0x356055879281a7 0x1f2a06cc0ab1645) (w 0x2ac27740ed8156 0x4b6055855a8247 0x1bc20a7c0ab10d5 0x2ac5ab419f8156))) (q (q (w 0x78e05582f683af 0x29f20fec0ab0fa1 0x2ac06242038156 0x8660558370818b) (w 0xd7a10dc0ab18e9 0x2ac25b422f8156 0x9460558b448467 0x22a203bc0ab00ed)) (q (w 0x2ac41842678156 0x1b3c1f08d2e8157 0x1d3c2928b6f04c6 0xa2637381cd0e9a) (w 0x25940d08add0529 0x98c36786e7039a 0xaee440810d00ca 0x8a46ae8c070091))))))))) (q (q (q (q (q (q (q (q (w 0x1d344638755060a 0x22c433a82bb0e9e 0x1b3a114c0650512 0x8a611482631276) (w 0x34bc0e688c90dcd 0x345c114874f0a4a 0x8a6131874d0cea 0x98c36789db092d)) (q (w 0x1d3c29282291a2e 0x2edc40142898e9a 0x52c06442bb8626 0x9145ea809b0306) (w 0x5f415d82490496 0x2f9416c414b84c6 0x1a2c3f48d590fb6 0x329410b86931aba))) (q (q (w 0xbac346826310f6 0x9241228bd50cf2 0x51408c80328577 0x884001403380e2) (w 0x1cc0c2800b0122 0x5841128147028a 0xca005c2430922 0x181406780030b92)) (q (w 0x77c03981470922 0x2c18e82250f36 0x90c10b85b50602 0x16d44e24003808a) (w 0x16ac18d83170f42 0x20ea005c6df09f2 0x1c22019c7970086 0x16544aa40718b16)))) (q (q (q (w 0x1c22039c3190636 0x15ac4d340918b1e 0x10a2067c3f70ac6 0x1b7a08cc319062a) (w 0x139c4c2416180e6 0xc6c18a84da83bf 0xb7e3ab89da8443 0x1c0c17bc52b0ca1)) (q (w 0xc062c4870885f7 0x1ab2110c2210dfd 0x2a1a17bc70305ee 0x1c0437d837d07ee) (w 0xbec2c585890b1a 0x15c438342fb8e12 0x46217dc2fb060b 0x1be438386fd0afa))) (q (q (w 0x1bf208cc6ad05f6 0xc5c18a82fb8f1e 0x46608c86f70e06 0xc262958a2f0df5) (w 0xc2430a84bd0441 0x1c0c35682fd051e 0xc1400587010dbe 0x1b7c18280730232)) (q (w 0x15f417b400b8232 0x1b7c048800b0df2 0x12f44ba400b8232 0x46625e846680e7) (w 0xc6c18a83ef0e0d 0x2a110c7030dfe 0x24436f42df85be 0x4b2048c00b043a))))) (q (q (q (q (w 0x1c4380421d86fe 0x1c611083010122 0x2460e682df0dbd 0x1bea16fc4bd1381) (w 0x1ff407984650226 0x1c0217bc319062e 0x1c0c17b83019212 0x2b5400580710122)) (q (w 0x58403883190636 0x12f44e0800a82c3 0x1bda005c22102c2 0xc5c18a800b05f6) (w 0x1c0c03883010e06 0x1b1a005c3050122 0x2122005c00b04c6 0x2ca2038c03301aa))) (q (q (w 0x24625e819504be 0x1e140488c2b0411 0x44c5b04091897a 0x5863d5876104c6) (w 0x582104c1630ea9 0x5862c8876103f6 0x2aaa110c37d0aa9 0x101421541938326)) (q (w 0xcfc301809284bf 0x303c2ab42f7865e 0x5a43aa42fb8ce6 0x13c442143018ce6) (w 0xc141048692860b 0x77c2a242098602 0x68415184bd0f0a 0x15c4149829504a6)))) (q (q (q (w 0x31dc534819e83bf 0x2041178a388603 0xc2644a8426860b 0x24613288450121) (w 0x24435281951bdd 0xc84427839503f2 0x12f42fc83f3060a 0xc141f984388123)) (q (w 0x2c2c0484305845e 0x98c18284bd072a 0xc14427802f0b0a 0x2c27d4091897a) (w 0x24c05180ec860b 0x18ec17e863c8617 0x2d3c36143158b6e 0x302c106845b05fa))) (q (q (w 0x19640bc8173183e 0xbf613188891836 0x107c54e40b18162 0x394c497431784c6) (w 0xc5c31f86e70de6 0xbf405886c50dea 0xbf613185b1039a 0x18fc37a84a70de5)) (q (w 0x73436282fd0126 0x43c2ec41cd84c6 0x98c333829b039a 0x328c33041cd911e) (w 0x28a218bc46b091e 0x29d218cc62f0776 0x11ac1148319062e 0x5cc0bb817902b2)))))) (q (q (q (q (q (w 0x223c13181cd1192 0x29c260422985fa 0x8a46ac8ba315d2 0x73417e888f0222) (w 0x302c22384ae814f 0x29c60d8315183e 0x73446481790126 0x29e17e888f04c6)) (q (w 0x254c0538a990091 0x23240ac817902ee 0xbf44478093039a 0x126131846b074e) (w 0x31a053c4bd024d 0x220444683110362 0x199c08785d904c6 0x98c0588a9d0092))) (q (q (w 0x12605882630536 0x12455340b19a5e 0x2941e88612839b 0x13ec10342299522) (w 0x12b425583cd0537 0x12414942fd8016 0x1d3c51387808527 0x3842a9808e862b)) (q (w 0x41c0ad40e198d6 0x19b4177804101c2 0xf24420868d02be 0x1cfc3c0847b0952) (w 0x21c229843f0e9e 0x40c33640e182b2 0x18bc0b2816b0d1a 0x1d3c39f831501c2)))) (q (q (q (w 0x26a446940e1887e 0xace19f82b2862b 0x3724697857f0629 0x1241318e3905de) (w 0x3641cb81d6862b 0xbbc0be83150216 0x67218ac08708a6 0xf43b6891903c6)) (q (w 0x24c41f3840d0d62 0xb5c21c813716f6 0x9c0068021005e 0x23dc12981db03ea) (w 0xbbc0be81030a92 0xc54131877f0dae 0xbe08380490f02 0x7ec56f839f1429))) (q (q (w 0x12f40168806807b 0x1d3a081c1fb0e36 0xc56336868d02be 0x11fa18bc6b30f01) (w 0x12439343198092 0xc766b9821a8637 0x2c2192c2af0efd 0x124511432998ca)) (q (w 0xd1602485c4865b 0x2e425683ad0859 0xd4e3d184aa868f 0xd7e3f28e7b0955) (w 0x2c21b0c0491a3d 0x2b6c51a43659b92 0x1240a143718d1a 0xa6e005829a8287))))) (q (q (q (q (w 0x88a112c0490449 0x12411342238092 0x51e0248146844f 0x5220a2c0490289) (w 0x12414a41498092 0xa460248290852b 0x16ba14bc049052d 0x12454d437b8092)) (q (w 0xe3e0248ac6870b 0x170a1c9c00b0b81 0x2c18f43958016 0xe5e0058872863f) (w 0x16ea1ccc00b0be5 0x2c000439f8016 0x9d600582748003 0xb5a1d1c00b0d75))) (q (q (w 0x2c5c642d78092 0xeb602484a4874b 0x63a1d8c0491ab9 0x2c2f7418f8092) (w 0xeee005890a876f 0x1ec21e3c00b10c1 0x1243dd43cd8016 0xf96024886687bb)) (q (w 0x287212dc00b04b5 0x1241c443ed8092 0xfe6024856e8713 0x164a1ffc04910c9) (w 0x12448f44078092 0x103e024895c8813 0x125a14ec0490539 0x12405944118092)))) (q (q (q (w 0x106e005896e8167 0x209a20fc00b1069 0x1244fb44278092 0x79602481e48853) (w 0xb12217c0491221 0x2c10342c58092 0x25e02480968017 0x208207cc04901f1)) (q (w 0x12400f42078092 0x10ce02488ee803f 0x2de20efc04903bd 0x3cc0a140498092) (w 0x117e47382d6888f 0x1b5c16b85010529 0x3484058446b8bda 0xb5c29b810308db))) (q (q (w 0x11ce01987190eae 0x105c6ca84b905ad 0x1cfc1f3836908ca 0xcbc36c84390602) (w 0x119619f87750e32 0x11de0fa814f0461 0x11dc16b831511cd 0x98c36b82970342)) (q (w 0x28c346871904a6 0x984089819f003a 0x53c61a401d867e 0x105c02682d70c5e) (w 0x7439f83690772 0x1a3438c832f04c2 0x7619f83e30eea 0x1d3a1dcc379150d))))))) (q (q (q (q (q (q (w 0x19b4239843f10a6 0x5c4327441789e2 0x740868781082e 0x761318e390206) (w 0x40c3ab88d308d9 0xf941dc873e882f 0x28c04384310e9e 0x1afc00e82e08773)) (q (w 0xf961fb84370226 0x50c16b815f0511 0xcc1f28d9506e2 0x34061866d0772) (w 0x1a3413186d70206 0xcc43c843b98146 0x17b405883e58f32 0x3724131813d0772))) (q (q (w 0x1b5c192846a8863 0x38e420b432584c6 0x1d5c192441784c6 0x28c05e864f082e) (w 0xdfc2098492864b 0x44c543846f133a 0xee4218800d07ee 0x67a192c3250d1a)) (q (w 0x17b41b283b98226 0xd96192826307ca 0x3b404f83f30339 0x74013843b087a) (w 0xd94177854911ee 0x1e021f2c3250772 0x7421e83e715ca 0xc941dc83650e7e)))) (q (q (q (w 0x31f200ec3e50cda 0x74170802701da 0x4f41b2810307ca 0xe2200ec3250772) (w 0x19c3f28e390f46 0x13c40b881570e9e 0x3724131801d0d1a 0xbfa00ec3250772)) (q (w 0x98c36b864f1226 0x119421d41578d1a 0xd94081815701c2 0x3cc083810d0d1a) (w 0x7619283b9003a 0xb5a070c2530525 0x4f454241578662 0x15f405942939672))) (q (q (w 0x6760ce8bee8167 0x379217fc26316c1 0x15dc4de43258ada 0xd862b683608663) (w 0x103a1b2c57918b9 0xec40c743898a52 0xee667280b0831f 0x18421f2cc450959)) (q (w 0x98c034837f1316 0xfce034837f025a 0xa2422a828307c9 0x640498311029e) (w 0xf243ca81fd14ca 0x43c06481090786 0x25d464e896304c6 0x2e9c015823909ba))))) (q (q (q (q (w 0xdfc03483f30faa 0x8e412588de8473 0xdfc0348c9d0786 0xa0e292866a8473) (w 0xdfc03482390259 0x8e62c580b0825b 0x1b5c36789070c35 0xf962c880b08623)) (q (w 0xf063fb80d50781 0x2a4a1f9ce450161 0x103e5898b8902ca 0x15f401388f70852) (w 0x299413180750126 0x4b410e806700ba 0xd761ae889c8827 0x3bc15f81b513cd))) (q (q (w 0xcec1df835d06b2 0x104c26a8a65018a 0x4b4131837f0192 0x56410e806700ba) (w 0x119c57f84c2818b 0x4b4131837f00e2 0x13044ba83b88677 0x299417f87610676)) (q (w 0x9c02e812d05ae 0x15542bb821d00ce 0x98c03a837f018a 0x25d467283e4818b) (w 0x377409682d70982 0x1c4131837f0aaa 0xa038c37f08e2 0x186c36b86d507b2)))) (q (q (q (w 0x1a3448386168007 0x1746b980028677 0x1c404980c5043a 0x35f409682d704c6) (w 0x24c062821d008a 0x1a2a001c26300e2 0xc349885f0812 0x874033812d05ae)) (q (w 0x1a0a001c07104c6 0xc74188433b8676 0x11d4001833b0126 0x19c062807108e2) (w 0xdfc131821d00ba 0x9940cc88dc8007 0x13041018777023e 0x25d428884ed1596))) (q (q (w 0x94015826306fe 0x1a4a033c0030226 0x1c634186570d66 0x3166ee86150d95) (w 0x1b5436b81870d89 0x185404981430172 0x19c25f80c501e6 0x47e13180030226)) (q (w 0x424079830f0db9 0x19c13180030226 0x1baa0c3c12d05ae 0x80e67b83310636) (w 0x61c10189790dd9 0xb5c672811f19ee 0xc0898067025a 0x19e46f5852c823f)))))) (q (q (q (q (q (w 0x31625f80c519ca 0x19c25f86150515 0x61e13180030226 0x33dc2d182030dd9) (w 0x47c03a8315030e 0xb5c1318067018a 0x43c0898109025a 0x57c37340678006)) (q (w 0x44c3b089790cba 0x42408783150a56 0xc03a812d05ae 0x20ac2a740c584c6) (w 0xfd44d3841904ce 0x42453282930432 0x944c580c90226 0xdfc0ac810f04c6))) (q (q (w 0x1a4a08fc0670006 0x19e43b782590892 0x1d408f80c50cae 0x43c089810901e6) (w 0x1a0a062c2630006 0xf0c1e486930d66 0x195c012837f018a 0x47e001810f0212)) (q (w 0x24c08f80c515c5 0xc012837f1316 0x1acc36e406780ce 0x314033865b0d9e) (w 0x42401283c30792 0xe1bf82630006 0x19e0a383af0859 0x11ba062cb430f01)))) (q (q (q (w 0x14dc058411f87ee 0x61e42180b0825b 0x2b43998e6b06c9 0x2ab2101c7330caa) (w 0xb5c0a9814d021e 0xa3c26983d11246 0xf4425183b3008a 0x86639983330a66)) (q (w 0x5bc03783a705f5 0xe840fa803080df 0xc60888893123a 0x15e429987290ef5) (w 0xe2c402421d8dea 0x1d9c22184410746 0x14cc39983330766 0xc410e84f9095a))) (q (q (w 0xecc1b3806f08b2 0xb5c0b785330666 0xf4410182191246 0x1ccc1e887ed0e66) (w 0xc46a486928063 0x98c36e40318e66 0x3cc1c240318062 0x5be294878080df)) (q (w 0x2c2101c0450289 0x1eac058421990fa 0x99e46680b0843b 0x2c2145c5e90615) (w 0xe3c327428f87c6 0x1d43298571042a 0x19408e84d485f7 0x12f4347430b990a))))) (q (q (q (q (w 0xc4617c8634861f 0xc444b588970d21 0x98c0ca81b9061e 0x6e629582d704f2) (w 0x17e02f806b0c41 0x18ba188c60f0c41 0x56467e83110a52 0x355a188c16d0196)) (q (w 0x5a4106831102b2 0x8dc031887c8623 0x6e4346431b8496 0x34c4018313114a) (w 0x18c06581af0036 0x1a3200dc24b10fa 0xc6c00d89fb0a4e 0x1354149826300ea))) (q (q (w 0x5b406581590622 0x3a1c16b401b82c6 0x14dc30787188373 0x56473d82d70a56) (w 0x6e416b852b0196 0x183a00dc1630036 0x14a432741b982b2 0x1946c782d68623)) (q (w 0x18820dcc1b91106 0x21f40b2862f0a52 0x594346431b8372 0x340c1431d8c5e) (w 0x56404d82bd0663 0x914234433389aa 0xc7429582d70636 0xccc72b433b8372)))) (q (q (q (w 0xccc12487248667 0xc6c0b2862d0676 0xc7429582d70a4a 0x7e40a543338372) (w 0x52c18687248297 0xb5c19988a50d12 0xc6c18e852b0a4e 0x1c6a0a5c1b909aa)) (q (w 0xb401589af0402 0x18b4310805f1072 0x149429482d70c56 0x564317852b0a4e) (w 0x832015c14b1786 0xae0a5802b02d6 0x79202fc4bd0bf1 0x6e602b814b879e))) (q (q (w 0x942100c0b91455 0x1cfa128c0330962 0x2b6218dc70d0a52 0x5be18d847b02de) (w 0xa6a199c25912b5 0x11ec35387670932 0xcee07e81428537 0x241a5839f0015)) (q (w 0x3f422e83b3076a 0xbf422583968017 0xb1416b40fd860a 0xd766ef867885fb) (w 0xb8c17787c50c7d 0x22400d80b086cb 0x380a1bfc16300ea 0x39041bf8b891352)))))))) (q (q (q (q (q (q (w 0x2c21c5c26302c6 0xe2c17783979712 0x58c044801b1c82 0xdfa1c5c26300ea) (w 0x3344465437f84c6 0x5640e983f7020a 0x16342788662820b 0x4141bf82091086)) (q (w 0x18ca082c38b02d2 0x1d40b0839d053a 0xe2c0b6801b04c6 0x1ed410e416d820a) (w 0xe2c082816d19fa 0x58c044801b02b2 0x7a082c26300ea 0x74e161816d8aee))) (q (q (w 0x1d2104c577084d 0x19521bfc2631156 0x5fe171863f02fe 0xe2e13188e51b11) (w 0x14d432681190c95 0xc4a08cc2d70b6a 0x19141278a4d02fe 0xe7e295829c82ff)) (q (w 0x92c1d1c42705ad 0x334c178864f0626 0x1d4329857102fe 0x564060863904c6) (w 0x41472084d50716 0x5fe08280c1042a 0xebe08280c10429 0x98c18881190c81)))) (q (q (q (w 0x1d432985710162 0x46608283af04c6 0xc2c2a2855d12c1 0x71c160828504f2) (w 0x92c0318235046e 0x5fc26a82630232 0x190418880b08233 0x1d432985710232)) (q (w 0x46608283af04c6 0x8aa0bfc31103a5 0x203c327864b0a4e 0x5fc3204285820a) (w 0x98c03a8119050a 0xe2c66981c703aa 0x5fe08284d51c82 0x23cc32681f70745))) (q (q (w 0x193c32a847b0ab2 0x5640bf81970366 0x4641b287ab0ae2 0x30432286390ca6) (w 0x334c127826300ea 0x13540828e410716 0x564669824f0626 0x4641b284d50716)) (q (w 0x3043228e410c72 0x5fe1318075020a 0xc4c125839f05ad 0xd9432784d502b2) (w 0x98c03a8e410c72 0x1494185864c8367 0xdfc16b824b0456 0x193c082811909aa))))) (q (q (q (q (w 0xd9444341f7820a 0x9e413180750c72 0x194c08c87ab0366 0x65c0bf80c10c8a) (w 0x4660828e4103ee 0x872030c06119f9 0x65e03a817f8aee 0x18403e82fb0c81)) (q (w 0x98c08280c10232 0x1d34027874e80c3 0x2f2c41b404f8dce 0xb5c13180750e96) (w 0x3040e9871a8183 0x98c03a86e7009e 0x9c022839d0c4e 0xb5c29b81530052))) (q (q (w 0x1f438781011956 0x9c47b806102b2 0x13e0ac810102a6 0x1f61618bf51371) (w 0x1d343ef86b90399 0x199417486430be2 0x14ac37385fb0e6a 0x1d3c13180750eaa)) (q (w 0x92c08e82888183 0x1f43da80c0820b 0xb5c0ac805902a6 0x19940b38627020a) (w 0x13e0308647009e 0x1f6379837b0de9 0xf1a060c0890161 0x4661678ce103ba)))) (q (q (q (w 0x13520b3c9150419 0x6ce0278061020a 0xc3c0fbc36b0529 0x1d4c157875506f6) (w 0x13c34180a900ea 0x6cc16b874f0a56 0x98c03a86470cea 0x1841c58d0704f2)) (q (w 0x1d34151842e843b 0xbc41898279043a 0x56433a838b1a0e 0x87603081b305ae) (w 0x8ae1898d891341 0x235c1318d170821 0xa16131841084f3 0x9e60d9806104f1))) (q (q (w 0x2a4c49a80610509 0x6cc16b8061149a 0x1c3c407874a8583 0x2c62167c5370a6a) (w 0x1d5420885890f0a 0xb040ea81c7059e 0x184131821d04f2 0x221a0e3c1b305ae)) (q (w 0xbc401a813104fa 0x93c68381d5820e 0x98c0fb421d849a 0x10ba0fbc67505ae) (w 0x1d4a13cc74d16de 0x191c1318075055e 0x10d40f642c180c2 0x7dc13c80770122)))))) (q (q (q (q (q (w 0x6d416081d30cea 0x2a4295821d0dce 0x934341874f1a0e 0x1d40ac81c7049e) (w 0x13c030864704c6 0x2c2030c1b305ae 0x18414941b398ee 0x42fa4061809e)) (q (w 0x71e6c780b08003 0x13e027806109a9 0xf6c02d81c705ad 0x21c0208085011e) (w 0x16e2bb8761001e 0x1863a985df0951 0x1820e9c3051469 0x210c2a2853d053a))) (q (q (w 0xe44091805b1592 0x114c04383c907b6 0xa1c094826d087e 0x34073812101de) (w 0x3c15f845704ca 0x13c0ca824f1486 0x16e0ac826300ea 0x45406f8b3d0155)) (q (w 0xfc43a40618626 0x48e1898137057a 0x7b617882f310e9 0x48c0fbc02500c1) (w 0x564027805b03da 0xfc0fb81368247 0xc4c15e8e5103ef 0xbcc0fb421d9132)))) (q (q (q (w 0x11ec11582bd1a0e 0x5640278123043a 0x424091c47500b6 0x87601a813683ef) (w 0x7de23a815903ee 0xf9c12c89191165 0x8ac200846e8457 0x7b45fe89c30c2a)) (q (w 0x7dc17182f105e6 0x98c03a84750246 0x21bc459412380b6 0xbcc0f68bfd0c2a) (w 0x16c13182e305e2 0x2ac18941f78246 0x8ae027815903ee 0x36406f8819011d))) (q (q (w 0x3408481370262 0xc4c027822b007e 0x2bba01fc15903ee 0x7f40208d27004a) (w 0xd3c206819d0102 0x7de08a84390876 0x21c07280d51285 0x23a08ac11503ee)) (q (w 0x4ae095819d03fa 0x1a940128da917f9 0x10e41fe812b00c2 0x45404e80e301be) (w 0x98c18982bd1056 0x16c0ac804f001a 0x1f143824061807e 0x270a071c9c301fe))))) (q (q (q (w 0x38c0f64115883a 0xbcc40188991546 0xfc03082e305e2 0x16c13180750246) (w 0xaf426880d2807f 0x16c027803f0e22 0x5640ea80d2807f 0x18601f824d00b6)) (q (w 0x38e06a898d002d 0x38c13587890519 0x3ac098813b0212 0xaf404d800d006a) (w 0x22ac30a40e384c6 0x2ff44e1826300ea 0x18407180d28247 0x93402d8159009e))) (q (w 0xf9c15a4061807e 0x394423d837f022a 0x154c5fe8d070246 0x200c55181ed1386) (w 0xb5c03082ef05e2 0x16c01f824b049a 0x57c683403f84c6 0x2dc62917aa)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,179772432990214),(1,1794255),(2,4766908530817115286564888622915607),(5,149740858762784251280161513721583334842395),(6,10604486807),(9,7822356348136871690385),(11,995415378846400626),(13,61029405171737),(14,118210050277488),(15,102262501171310),(21,79172287078433),(23,7932942211147357094000),(24,64682106605837034050551825),(25,127008090284239),(28,114363102503057),(30,129207314784443),(31,968360791840530465),(33,14161666199),(35,8634058069495463477280),(36,126452025442351),(39,14429650977),(42,65892213201728762660192288),(45,6641602578040927518753),(47,8671010161618616500338),(51,292180448849479570546172878870),(54,15704957051),(55,698111270704111638),(56,711654508400476190),(57,1058472920723611762),(58,12214255649),(59,1058472920119418994),(61,963886326854443033),(62,102262299803706),(63,8670960626972464095346),(64,14228750536),(65,544988887064903712),(67,119311441690777),(68,7986405406),(72,1058472920454709362),(73,1753174),(74,7822351841238105399441),(75,8486322012607902048303),(79,990911227651121309),(80,534854176828936409132123234440),(82,7600761199081552543776),(83,1058472920723349618),(85,12416549017),(88,8188248174),(89,391845606865551379),(91,62871116281940435107168392),(93,15772278959),(95,4169428084752130891790),(96,67077591719966),(98,558499686014115872),(102,355810211166109718),(103,124259512541298),(104,1058472920253874290),(105,12081004712),(106,14832836817),(108,121510733349021),(109,12684951709),(110,118208171548817),(112,806209208243904534),(118,1040449725315334286),(123,539798078008911636023046979615),(124,563016481593237611),(126,1349331213576606419231832020547063060069867543),(129,129208119943282),(130,11745239136),(140,2474701577789425125520500542619654),(141,120960977617053),(142,129204428857489),(143,990912328974418034),(147,129207784661167),(150,67078128787503),(153,8117274542246364086412),(156,299617156988200271333158215727),(161,17594266632214),(162,17594266632206),(163,17594266599438),(164,17044175241230),(165,4442367672172428807261992662589454),(166,1058472368484507807),(167,12081045679),(171,1035941726299537454),(173,56825306493165181198278796),(174,120409074057373),(176,1007731),(179,5755947167478973161531),(182,102262299803703),(183,981897975914307677),(184,118208171557017),(189,65893172049582187274821654),(191,119854485848119),(193,55616786528941771532173456),(195,119859250643054),(196,549504033443430435),(198,129208053096635),(199,20771581038276309987872421551614058510),(200,14315123789751604543522),(201,8671005642625155195053),(203,981884782043316257),(205,8043600157041117020192),(207,986406526230118514),(212,10847144907794660253702),(213,4501415414540529909791),(214,6457130627656555045006),(216,986406527706718322),(217,128657491148910),(219,15436480623),(220,4442367672172428807261993669230623),(224,396364601467789343),(225,4353927053985890902057),(227,113257885909039),(229,1040455773166624883),(230,68727396483163),(233,14351814606019314794510),(235,986399382491603098),(239,69820004526785198222139414),(240,8080583716078418067488),(241,69823546729544850863652978),(242,542281209871170356056636514318),(243,15436021871),(244,12550791341),(245,8006855315719552426126),(249,8255373403),(254,116562259992721),(255,102816082641057),(256,36574249231378683204657183),(257,78617229123610),(259,100063746351214),(260,549502384041549871),(261,932347938948333688),(262,1277980),(263,12483256440),(265,8671005662968670707854),(266,119856968982552),(268,927828392845164574),(269,1058466322848104590),(270,8117414157133615939729),(272,8670956121173276180594),(273,495422350444281870),(274,495422350444249102),(275,495421800352890894),(276,4340945733631358471138594226036768),(278,15772434607),(279,1058472920589369458),(281,1058472368820052110),(284,68727396483179),(286,927820696128839695),(287,986406528108871734),(288,1053962722951905358),(291,963800558974787610),(296,8671010166568365187224),(299,128655411290235),(301,4206118886174890352646),(302,128658297176175),(303,160629894423112263086584494646779797749766),(304,102816485367922),(305,183),(307,128651048697959),(308,8486430117692468551751),(313,4612235508163488981045),(314,20771662185251023817211120256314605640),(317,7600878292671528353824),(319,86871083253793),(320,6936818046562150465651),(321,1053928082295873564),(322,8188182624),(324,15704907872),(325,571990865300133776570471104535),(327,128656685875318),(328,531455546046693414),(329,86871888822305),(330,531455546046595094),(331,531454995955236886),(332,113262180917326),(333,2454411750520356454347100565790743),(334,67078330368055),(335,7600896314768699547663),(336,8486430111096808144983),(337,15704932475),(338,120960977576123),(339,65893172468450493094101079),(342,1017933376915914866),(345,1040455773300908239),(347,963870386419859479),(348,64685316559993786662838297),(349,797233351915683870),(354,355810211233259546),(358,120408268603551),(359,8560257615388031582255),(360,990895282853224596),(361,7896026206101379940494),(362,15436406921),(363,1425454),(365,544750443698991235197847158899),(367,1058472919918043250),(379,8523328116583991533599),(380,15772016785),(382,783669768019501082),(383,102815746965619),(384,1053960520372019314),(388,981897980948168800),(394,86871888494625),(395,504456489948413981),(396,128654538391670),(397,119860592762970),(398,711647913478725665),(399,1805998431794724936),(402,4464575989931483717654),(404,128658296488054),(405,65893320006361639354097680),(406,126457662619766),(408,455612715245113514238328078480),(409,36574359992890324420911129),(410,12027736546106405347334),(411,8486475169637500330190),(412,8486434619096562925727),(413,409845160357314579),(418,67077591982135),(419,2393599185239316608915135606816799),(422,1058466873409724530),(424,1058470167984726170),(425,684608722521784352),(426,85769960300575),(430,6862900449929494741025),(431,8043483061249635000408),(432,4464575984431777832985),(433,15637545097),(437,1035927976296177703),(438,128655075237994),(439,102262031114298),(440,62265509385714092705267734),(441,1053962173397516384),(445,68727597850734),(450,436866758121570326),(451,986405979695562867),(452,52593586324489137203568678),(455,549504033309335631),(457,222653386473478),(458,224852409729030),(459,837756400029253662),(460,1837523629186318408),(461,8043492068447883051041),(462,10671595665),(463,549505682576433199),(466,15089702383366206349318),(468,302090920856209824533436432410),(470,391830761847857166),(472,68727396507755),(474,495439944778072078),(475,14942425704640249831496),(477,14942074387581001416719),(478,113812742340767),(480,69521389066120537944178830),(486,14351832620417824284678),(489,15436013623),(491,508960090112991264),(494,63229099958319),(495,128653062004760),(496,10671284279),(497,15705161839),(498,128650780237934),(502,67078330392679),(503,544997684231815238),(505,128655343665262),(506,120410819158130),(507,120410953375858),(508,69823804902845401920643094),(509,128656685883470),(510,119860996235379),(511,508933149326360590),(513,963800558974787598),(514,247616118444883924500303011846),(515,63229301317719),(516,68727396458543),(519,837756401774190625),(522,69521277962247903201845262),(525,123315045737123898165157920),(527,302087594944998184267639218202),(529,711647914283884559),(530,8486470663288825045145),(531,67078129066031),(533,531473140380483606),(534,531473140380385302),(535,67078129016879),(537,117659958984814),(547,85214298890262),(555,842269898684211353),(557,12215115830),(559,783669768019501078),(560,549489738181656602),(561,549489738181591066),(563,8523413693780991590574),(584,508960090112655377),(586,1062978720179241074),(588,544988886527975456),(590,65893172495472089247703110),(591,113257952796750),(592,8043212794139332829198),(596,53332488683600),(597,53332488683552),(598,53332220182560),(602,1035947773277429850),(605,194621209395299),(606,129208120270962),(607,15705358563),(608,15436898419),(609,15705333875),(610,16443482301),(613,14362312793),(614,126458467835994),(616,12550774941),(620,3837386685927263756335),(623,981897974974726225),(626,702640713217220636),(629,113811198828689),(632,12550660253),(634,15638249672),(635,15638003880),(638,119309226369078),(639,8043429002110180794399),(640,1035927977369919527),(642,562999985160208413),(647,119309226336310),(651,711652310518538270),(653,4612235508164629856301),(654,14362304627),(657,15906472108),(668,309521584070648515997811310680),(669,68727396483131),(670,124808395112559),(671,12214788211),(676,102816283861146),(677,124808731189362),(679,134154512908402),(682,986406529451376754),(688,129206576603281),(697,70730646467704150381297702),(704,563014831990071355),(705,14832845001),(707,117661570089014),(712,15704481907),(715,3579060206901097914393),(719,126456052023415),(720,8634058124470977789978),(724,4612231007314452414493),(730,11677851755),(732,819705165866516512),(741,100066028085276),(742,1035941176207663182),(743,297135834677144667480610062360),(744,562982392370028573),(746,563014832191529019),(747,4169401060405050335257),(752,8043708244528531243038),(756,391843406298734618),(757,119303521828896),(760,4612167936026263920666),(763,1053962173397565454),(767,8670987648570161225843),(770,53332488618016),(772,4464621029226963206169),(774,896269657999597593),(775,113810192195741),(778,8338914727845095194738),(785,563016481458937915),(792,1058472919716937842),(801,517946946456313882),(804,842273197621723251),(826,974944),(835,927825092632346656),(843,963883580156223566),(850,124256894992498),(852,14630715485),(853,1099002568590942322),(855,927828391167139870),(856,995409330659524750),(857,563003285104230429),(860,126456051982432),(863,120410953048178),(864,981870487184015392),(869,126458199982199),(876,986407080079573106),(881,117660227149882),(904,842274297200484505),(909,1058472919582457970),(912,927828392308236318),(913,8486430102296889712670),(918,14362214489),(919,86869069914142),(920,124806247628911),(932,8486322008206566809616),(936,981870488392040508),(939,12550791327),(944,12483256435),(945,8670956114024571551858),(948,1053959972763656298),(951,837756400364838942),(958,6936818044912748806259),(961,914333540908695667),(966,5940540711204524138526),(968,15436726383),(972,15436464239),(974,126451421356128),(975,126454038577241),(977,10201464921),(978,8043708241233151008800),(979,1058459725644046478),(980,1058459725644292241),(981,14630740083),(982,837722313356206107),(986,120407261962385),(987,1035907085978312785),(988,711647912471961630),(992,837769594504372278),(993,563003285641101341),(996,102816485163122),(1001,65894058065251029718654998),(1003,1058448728514674830),(1004,463901001410535466),(1005,102816485294194),(1008,4243021385370123362333),(1009,463901001544753174),(1011,968391028141899890),(1013,463919145969901590),(1016,128657491705979),(1017,65894352893423178737778710),(1018,15435948139),(1020,391843406298734606),(1021,118208238706841),(1023,14362787959),(1024,15436529783),(1031,1044962121573064870),(1034,4612194978517701885969),(1035,981886981669904411),(1038,129208119844978),(1039,114905475383328),(1041,114905475416152),(1045,102266998014131),(1046,119852807954519),(1047,128657491091546),(1049,113812741693455),(1051,463901001410535438),(1054,544988887400505424),(1055,8633787881006215995425),(1057,14631256187),(1060,1040449725382910154),(1064,927828394320977935),(1065,563003285641076761),(1070,113261912449102),(1073,117659958714422),(1076,113812004143263),(1078,119303521927200),(1083,4612231017210728374301),(1085,100066162303006),(1086,113260301770782),(1090,8633778867209891487777),(1091,12617998514),(1096,1062978718233223343),(1100,981888633891168346),(1101,968388282987126926),(1103,129207784276138),(1105,508950193299922958),(1106,128653464559646),(1107,981870486713802783),(1110,391843957598208031),(1114,7489927596308643373082),(1115,103916399476766),(1121,981870487116439579),(1126,15704383591),(1127,517946396499173398),(1128,977394931881607310),(1129,15704899695),(1130,64878904459323),(1131,128654538301536),(1132,14631010397),(1136,126458467934310),(1139,355810211233259542),(1140,792727553399988360),(1141,1058442131310518414),(1142,8486484158686758821927),(1146,7674638252319962153096),(1147,102815746990234),(1154,69521609981137527501488166),(1158,86869271273502),(1159,455616342022563348727372882056),(1162,4612231017210325721117),(1163,563012083009683516),(1165,517963990832963606),(1166,986400482137440410),(1170,8080642294215360282803),(1173,990912328639144095),(1176,463901001343385614),(1178,7449870383),(1179,15772434587),(1184,15772434575),(1186,7600896314770914394139),(1187,1053921486031511568),(1191,128652525133840),(1192,981886983012835344),(1193,13825605713),(1196,120410617757855),(1205,4612231017210728341529),(1209,981886980864598043),(1210,129207784661199),(1212,549502383840256055),(1217,1040449725315416223),(1221,1040449725315760270),(1222,13960339611),(1223,544988887400505376),(1224,96768768606367),(1226,120409073991837),(1227,113810125013137),(1229,118211594494102),(1230,120410617782426),(1235,14765744338),(1236,129205234262173),(1237,8486475169637500305608),(1244,87971601793169),(1247,102815948423322),(1248,129207784562863),(1251,1040455772025569327),(1252,986391134678106271),(1254,4353823459647710224415),(1262,8043618185727237677083),(1264,4464621025927757422624),(1266,1058448728514699406),(1268,4169428079254035619857),(1272,65889999335702848554131485),(1273,4612167953620597465117),(1276,4464643547774855872537),(1279,1040449725517127830),(1281,542264285204920222572702072854),(1282,3357699267022003896351),(1284,968387730009694353),(1285,119857371389982),(1286,7896026206651471315096),(1287,986376289995956366),(1291,981897979067891742),(1295,126456320450662),(1298,8043618164839402651680),(1299,563003285842886688),(1304,113810125045910),(1305,62266394888008314709786656),(1306,247715023680618510),(1310,963836847220981792),(1313,103365435662481),(1315,10738720918),(1321,409860003831472150),(1322,986376289995685904),(1324,129204361674911),(1326,508950193568473105),(1329,517962341498273814),(1330,86871888756769),(1333,15704481912),(1334,128655075270710),(1347,120410617757883),(1348,11812593830),(1353,12483256416),(1355,7600617066851046457376),(1360,8486484158688973414439),(1361,103916332564659),(1362,8043600154838469697559),(1369,2914833287466285522969),(1370,8043618151640900821014),(1372,36876591447815424607707186),(1373,1035927980457787422),(1374,113257751445536),(1375,8043428996612623147089),(1376,129207784677578),(1380,16443449524),(1383,1035930181091385402),(1387,927828391099752463),(1388,981897974974750798),(1395,119857371635742),(1396,129205167038618),(1402,309521584070648515997811302488),(1403,222108463186019),(1404,15436054639),(1407,129207382007965),(1408,102264782938136),(1412,837722862441324602),(1413,129207784521915),(1414,4464621029226963197977),(1416,127008761258150),(1417,102264246067216),(1418,102265051373596),(1420,15436046432),(1421,6899870500373311791134),(1426,4612194978517702271008),(1427,508960090381475872),(1429,1053929182143037470),(1430,1035947773545898086),(1431,846776247560437913),(1433,126456320352314),(1435,15435948128),(1441,508960090113040416),(1443,128655343607866),(1450,702645112874147868),(1453,7342335626572550955106),(1462,8375353294700285845542),(1463,128655343706208),(1464,129206509420719),(1465,1058472920455176367),(1466,309521584070639497802768932919),(1475,927841585306673206),(1476,102265185591326),(1480,102816485294234),(1483,124807925784691),(1487,113261912383542),(1488,4612185971318447603792),(1492,12214255646),(1497,553996086655254608),(1505,711654512695975969),(1509,95667176079409),(1512,465521978694990563564387024926),(1516,537328847096122237376208683148),(1525,8375664084311025746090),(1529,85768417288283),(1534,124806650757288),(1539,986391685037899935),(1543,119857237205085),(1552,4353868498392762753046),(1553,15638143144),(1556,981871586695684126),(1562,102816149790865),(1573,14362542169),(1577,1058472916629209118),(1580,1058445978594369566),(1582,35667112144808293027143702),(1583,8634098642579275219111),(1586,15705358447),(1588,7600878300365559554063),(1591,86871888592929),(1595,15705260155),(1605,111613048217770),(1606,1058449279075877039),(1612,5571448188348534546502),(1614,11812593819),(1617,4612194978516896579613),(1620,126452159619177),(1624,129207314825403),(1626,103366643761295),(1629,129207784317098),(1631,37783396492999086157029405),(1634,5829734140473732726814),(1635,127005338452137),(1638,1040418382992457758),(1639,1040418383730794526),(1642,1053941280395296874),(1647,8486430115490425069607),(1648,549472143847800858),(1658,96768768655403),(1663,517946396499173414),(1668,1035926881885814886),(1675,15704481888),(1676,14630740064),(1680,15704481904),(1689,128656685785135),(1701,644064778452729887),(1702,8043600124601765904416),(1722,13825335403),(1723,126457662529583),(1728,4169401059855294529565),(1732,101166680875153),(1735,13825335343),(1736,981863890114289680),(1740,65889999335705049120899103),(1749,53198971783200660266270860),(1753,12483256432),(1761,55616823422429918951276689),(1764,14630740080),(1767,1053962166686457949),(1768,63173938086708093874684044),(1774,126456051982451),(1779,119858982215770),(1783,1040455770951762088),(1786,128655343706218),(1789,12483256427),(1790,1053944579600900150),(1792,12214829175),(1793,128653464657950),(1795,99517682008208),(1801,981886983952359454),(1805,7600770206280807202849),(1807,119856432111632),(1820,12214788208),(1821,1035927980054863896),(1822,981886985562972214),(1826,15704998011),(1831,981886981401468955),(1838,83571206004825),(1841,927827291655610446),(1843,85769423954013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3944748dd1011d 0xc22030c037010e 0x17401489bf0aaa 0x98c4748085004a) (w 0x229a01bc037049a 0xdc06b86d9039a 0xde027867502b2 0xdc02ec1610161)) (q (w 0x41416b852b00c2 0x93402783130cea 0xde0af81590e9e 0x31ba030c06311d5) (w 0xfc521805b006e 0x3dc4534037809e 0xfc10640d787ee 0x18416b4037806e))) (q (q (w 0x1a3443e88a50a56 0x1a2c666819280c3 0xd741748877122e 0x38e32b848517a2) (w 0x7c416c82530521 0x1a240d386230cf2 0x396348808918a6 0x1740728409107d)) (q (w 0x1a3463780e305ae 0x1d404486830552 0x934189869104c6 0x16c0ac803700c2) (w 0xde01f804f1486 0x302030caa30d49 0x2e242428cc50e5e 0x98c03a82ed18de)))) (q (q (q (w 0x195c341803705c6 0x22dc17a40e3807e 0x38e01b803f01c6 0x148c0fd87830a21) (w 0x1d42050c0a1064e 0x1d340508087007a 0x57c3a9874f01f2 0x98c63782f5041a)) (q (w 0xafc0ac800f05c6 0xdc071805b009e 0x20fc3a6403d807e 0x19943f086e68143) (w 0x3de0af820c81cb 0xbb407280e3007e 0xfc1318075007a 0xf6071803705c6))) (q (q (w 0x1d3424a890500c1 0x2a4c33a842f083e 0x98c03a82050422 0x1b9c07a874705c6) (w 0xb5c29580e30cca 0xfc01b803d020a 0x39601b803f05ea 0x3e627a81bb03b1)) (q (w 0x282072c0e50e9d 0x45663786650be2 0x38c01f80f701c9 0xc8c1ad801281cb) (w 0x6ec07c81d90642 0x93c13181050206 0xafc106815f001e 0x282009c159009e))))) (q (q (q (q (w 0x57c33a80130762 0x74637805b041a 0xdc01f80e505da 0x35a009c03d01c6) (w 0x21dc348403787ce 0xf439780b0807b 0x1d434186790112 0xfc637820d04c6)) (q (w 0x227c03b8904807b 0x107c67081db006e 0xc540cc852b022a 0xb5a01bc6e70e8e) (w 0x98c03a8037020a 0xba407a86750026 0x83401e815f0dce 0xba4321803f18de))) (q (q (w 0xf40af86e701ea 0x98c03a820d18de 0x57c5c44037807e 0xfc01b8b151526) (w 0x2b9c667818c806f 0x1d404480b104ae 0xb5c2958c6f04c6 0x56417583130496)) (q (w 0x4c15e8037062a 0x37ba01ec03f009e 0x221c12985430966 0x76c65d405b832a) (w 0x1e741b587d90ae6 0x156402d84c10e96 0xb5c295823b02c2 0x984443405b8ea6)))) (q (q (q (w 0xf40af867500b6 0xc4c18a824b041a 0xaf401b82eb18de 0x1d40ac803f0026) (w 0x74a009c04f04c6 0x68c0d28191079a 0xde111822503ba 0xf607681eb0065)) (q (w 0x26c15e81950661 0x4c532804f02b2 0x5640848134807f 0x724544405b94ca) (w 0x5640c180e70492 0x4c0068a6480ef 0x35c181807681af 0x16e009804f00b6))) (q (q (w 0x59430e81ab0c49 0x1b9c0d5873480ef 0x282c254407780ee 0x76c03b86830f72) (w 0xc4c118884305c6 0x9240e4843f08ae 0x5640c180e701d6 0x35c0098a65009e)) (q (w 0x1dc18182d080ef 0x16c0098a6502b2 0x29940ac82d080b7 0xac16740e38026) (w 0x12c05a8a3481cb 0x1a0c37386270232 0x3e607280b081ef 0x724082c27f0ae2)))))) (q (q (q (q (q (w 0x98c03a836301b6 0xbbc421805b05ae 0x16e0098a6501c6 0x35c02d830301cd) (w 0x16e027815901c6 0x75a06dc10914c9 0x5406d81330046 0x35c181818301ce)) (q (w 0x4c532804f02b2 0x36c09a401580b6 0x29940ac805b002a 0xd5c21d40158026) (w 0x36422980d701d2 0x4c532804f02b2 0x210c082405b802a 0x73c03b871105ae))) (q (q (w 0x160c00c82bf0392 0x13c131807506c6 0x16c00a801314ca 0x4c406a898c80ef) (w 0x5407480870742 0x1dc073830314ca 0x564027801301ae 0xb5c0da80f881b7)) (q (w 0x36c00b87ab193a 0x9fc2b882bf00b6 0xe84098826300ea 0x299400a80e9010e) (w 0x35c03b80e70606 0x308c027801302b2 0x1dc07480e7057e 0xc3402780d702b2)))) (q (q (q (w 0x56406b807701ce 0xac0584015809e 0x20203bc57100b7 0x59434940db867a) (w 0xcaa071c7550c6a 0xde40eb40e99b22 0x3a60b280e881f3 0x282c34489171999)) (q (w 0x3a618e83ef01d2 0x3dc6708cf505ad 0x1cd407f86e70e8e 0x12cc07486830dce) (w 0x48407c83fd00c2 0x724189840f05c6 0x640de81cf08ae 0xf9c19783570102))) (q (q (w 0x27401f84390876 0x3bc131807504fe 0x13c00a815901ae 0x9da00cc01314ca) (w 0xaac12a855f05ca 0x1d3c373852b006e 0x12c34f87470d06 0x134420780b0806f)) (q (w 0x1d42b88a6501d3 0xb5c0da80e504c6 0x13dc1798313048a 0xfc131815901a6) (w 0x64229827f14ca 0x189a072c013009e 0x15c402d8683006e 0xde207826300ea))))) (q (q (q (q (w 0x2f2a03bc40f00ed 0x264207803700b6 0x98c03a827f0ae2 0x5610b80150026) (w 0x98c03a829d04fd 0x2994027802f0a56 0x36403f40378026 0x5847018ae700ff)) (q (w 0x387c03f862c8133 0x5842c5809902ca 0xdd4358809e80ff 0x266532804510a2) (w 0x54229807f006d 0x29940278019010e 0x228c38740378026 0x1d2c271880f065e))) (q (q (w 0x26401b8627106e 0xbc11d81d1038a 0x299400a871105de 0x64043826300ea) (w 0x560728013009e 0x2a240d781b70a75 0x1d413f85710dce 0xb5c124871104c6)) (q (w 0x299402780e5002a 0x1dc13f40198026 0x6413180750026 0x5416b82490e22) (w 0x4c532804f01ca 0x9fc2b880e8802b 0xafc069826300ea 0xac01f8a65009e)))) (q (q (q (w 0x1d3a00cc0150026 0x24458c402f873e 0x33fc048403782c2 0x2a240c986e70342) (w 0xdc01782d703d2 0x35c131807504fe 0xafc06980190552 0xc340278013007e)) (q (w 0xec43a64015802a 0x4c13f8571002a 0x643a7826300ea 0x1fea009c01301c6) (w 0x4e027801302b2 0xc0200ac3d30161 0x37741f240198122 0xde0df8296805f))) (q (q (w 0x221201fc0250115 0x13e0ac84f10f6a 0x13443168a4301a5 0x1a2c050816505de) (w 0x1b463b8e45009e 0x1a2c278866a809f 0x13c326816302d2 0x164064404f9c8a)) (q (w 0x1c5c1c7877480ef 0x39c04e807f83fa 0x13c042808f00ee 0x3c00982630ed2) (w 0xbc466a82bf049e 0x1cf2042c15905e6 0x102c237854f1236 0x1dc05b83590102))))))) (q (q (q (q (q (q (w 0x98c00980931546 0xbc466a824f05de 0x2b24051843f05e6 0x49402080f101ce) (w 0x3c042812f0252 0xbc41798cd5057e 0x1dc5ec404182b2 0xf0417b83c480ef)) (q (w 0x39c4cb80790d16 0xb413186d500ee 0x3ac08080c8805b 0xe3c38b407784c6) (w 0x1dc21f80d5005a 0x26c3ba815b0276 0x5646c4831319aa 0x4c1318769009e))) (q (q (w 0xb601a80411486 0x4ec23a8823007d 0x111401a815902b6 0x93400980930ef2) (w 0x290c01682bd19aa 0x1fc047403f8082 0x93401f809d01be 0x56401682bd19aa)) (q (w 0x4c1318769009e 0xb601a80411486 0x6c13187690161 0xb43268013009e) (w 0x98c3b4804f00b6 0x13ac18c401b8026 0x13c3ba838f0e2e 0x18b400982630ed2)))) (q (q (q (w 0x6c335883f02d6 0x1cac50487168037 0x1dd43bd84451946 0xe74335801b0ef2) (w 0xe74335847d0956 0x5dc00d87b50e7a 0x1c5c0018dce805b 0x6c25684ab07a2)) (q (w 0x552016c02d0c5a 0xb5a01ac06b0086 0x5dc3fd403f8672 0x13e22287788083) (w 0xb4020805b8e56 0x1ae131836c805b 0x319403bc5910162 0x1e401983e280f3))) (q (q (w 0x2d0c38b407780ee 0x6c3ba81cb00f3 0x1de03b843f0986 0x1dc3b583ed0ee9) (w 0x1c5a03bc5910ef2 0x31dc1fb80030372 0xb434580b10036 0x23343ba807700d6)) (q (w 0x99c3b5407f8ed6 0x18b400888f4810b 0x11402689ab066e 0xf3c25681e5087e) (w 0x53c1fb80030e2e 0xb5c0428c7704ae 0xb4345801b00fe 0x23343ba807700d6))))) (q (q (q (q (w 0x18540d940118ed6 0x12fc3b588cd0022 0x4603b806b04c6 0x19ac38b8ca30ef5) (w 0xb400d800d0006 0x10fc03c407f8eea 0xfdc03f86d913fe 0x4403b87750036)) (q (w 0x2c07e814280ef 0xf3c226860508f2 0x1a8438b83e31686 0x2e3ba801b0eb2) (w 0x2c019843f008d 0x1de400880770e7a 0x1a2c13186d50036 0x289c3bd400b805a))) (q (q (w 0x1cac027873d0036 0x6c2f440118016 0xb4345800b0e56 0xc7a023c2630daa) (w 0x173c2f282e70a36 0x9c4139404f8562 0x1104215404f809e 0x110c255407787d2)) (q (w 0x1e6005872b0036 0x32c03c8037009d 0x1bb412c877b00ee 0x2c39580b90b22) (w 0x1b54016868b00d6 0x263c350875904c6 0x22b400d800b0e56 0x98c36a86ed04b2)))) (q (q (q (w 0x2c395802d0d16 0xd240048404806f 0x2c02d404f895a 0x704027842c80b7) (w 0x1ac00d805b0bd2 0x1a2c005872b0172 0x1b543ac86a1005a 0x1dec01b848304c6)) (q (w 0x2c395801b0ff2 0xb434582630daa 0x1e0038296806f 0x13e00d805b0955) (w 0xb6a035c01b0955 0x1214335817d05de 0x11c079804f08ea 0xde13180370ef6))) (q (q (w 0x42c16e8021026d 0xc4a010c17d05de 0x3352023c2bf0492 0xee0be80470076) (w 0xb5c473824108e1 0x4dc04d803b008f 0x1cac05c801b026a 0x1a2c13186d50016)) (q (w 0x1214335817d005a 0x11a01dc01108ea 0x11d439580b90036 0x2a2462f8060808f) (w 0xbc466a80470492 0x98c36a803b05e6 0x84005802d0d16 0xdc23a84850cd6)))))) (q (q (q (q (q (w 0x2e400d84470022 0x98c36a800b0e56 0x280a005c02d0d16 0x2c3bd401181e6) (w 0x1de2005c05b00d6 0x2e005864d089e 0x2c00d8b430ee9 0xa8a010c0030e2e)) (q (w 0x846e7402d81c2 0x2e005801b0956 0xb5a010c2af0059 0x279416b402d83d2) (w 0xee57380b0806f 0x2c2023c2af1159 0x18341fc404f8fe2 0x19c256405b897a))) (q (q (w 0x241c6825e80c3 0x50c0a384ab0692 0x1cdc3f9873514c6 0x1d52004c91b0d3a) (w 0x64a033c735039a 0x289c39d406b848a 0x98c03540778e96 0x6a41c985d280d7)) (q (w 0x1fe3d6873480f3 0x1cb422285250ef1 0x21e502882e810b 0x2c2045c76f0161) (w 0xe3c38a408f9666 0x26e05c8ab48133 0x1b2204ec2830cd9 0x1c72002c0b9000a)))) (q (q (q (w 0x2c204fcb27131e 0x1b2c05840a196de 0x12ec1ca8606816f 0x35624f870c8197) (w 0x118a06bc3450125 0x1b7206cc6050756 0x364354847b0536 0xea206cc1450286)) (q (w 0x169c36786dd08f6 0x2e4048809281bf 0x32407540e18146 0x39e502809281cb) (w 0x3a607f87ab01b1 0x3ae21f80330dc5 0x2732077c0330125 0x14ac20340f187d6))) (q (q (w 0x3f6101803c81ef 0x30a080c2b30065 0xf603180ed007a 0xe2082c0130865) (w 0x120c302403987b6 0x49c16b41158796 0x1be03781e08233 0x1e1a090c3f500bd)) (q (w 0x27c3bf41238a76 0x112c20d409f931e 0x45608a84990732 0x18cc11e83d103c9) (w 0x3cc08f41258e3a 0x49e255814308ea 0xfdc21f89ff0146 0x67c04941298066))))) (q (q (q (q (w 0x4600881428257 0x4be3ff8571047d 0xa5a008c4450021 0x23543734131858e) (w 0x36607f80d88267 0x1e42018c0310c69 0x2e409540bb8176 0x2e1c041412b8146)) (q (w 0x7f444d8080826b 0x4ee40080b0826f 0x56e59384750699 0x266c21e80030685) (w 0x56c049419187ee 0x2c2437040838106 0x65656084708327 0x1e207cc10901f1))) (q (q (w 0x137a03cc1bf030a 0x8d20c2c4ad144e 0xb5c125819d835a 0x172c319804500ae) (w 0xda46c08a5d076a 0x38405487790ca6 0x38e472783cf0286 0x19d42b8885d1bce)) (q (w 0xb5a0d1c18704c6 0x36436241a58512 0x38f436786cd0d92 0x5fc06cc2630346) (w 0x1b3407486ce8347 0x68c13186c50d92 0xfc406d40d981b2 0x269a06dc4390876)))) (q (q (q (w 0x10fc14484ab08ea 0xbf405183f70db2 0x3640cf80f301c2 0x28c05c809302da) (w 0x42473184aa81d3 0x1b6421f80e90e1e 0x28c05c8093033e 0xa22074c0d902da)) (q (w 0x340cf40a7814e 0x18422281228213 0x3d410681090126 0x29c09e814301e6) (w 0x92c0d8406181b2 0x4bc3ff83f7024a 0x364053826300c2 0x11d408f86e280c3))) (q (q (w 0x50c30284ad01e6 0x36405380610326 0x186074816d08be 0x267421f848703c5) (w 0x24c1fb8127023e 0x50c07989450022 0x1c74387885d027a 0x98c0b680e900c2)) (q (w 0x1e414b406181b2 0x15dc12c88cf01f6 0x1843e0820680f3 0x8fc2c340a784c6) (w 0x98c06c8061014e 0x184001817e80c3 0xf1440f807e814f 0x1fe019833f087e)))))))) (q (q (q (q (q (q (q (w 0xbdc0a388330959 0x3a6001806081b3 0x24c2ba88d50d89 0x98c03084fd0066) (w 0x1cc6fe40a7814e 0x10ca039c2631c7a 0x184053807304c6 0x3b46a586cc80e7)) (q (w 0x1840518073047e 0x1ce13186c5014e 0x50c4ee80110d9d 0x4636d80930ffe) (w 0x1cc008823f02f5 0x4613186c5014e 0x2e4030844501b1 0x1d0c39a801100e7))) (q (q (w 0x24c05c80e914a6 0x1cc04940a78022 0x1b9c05386f30022 0xa44244073814e) (w 0x12b405183c901da 0xcc21f801101b2 0x1282008c06100e6 0x29e05180ed008a)) (q (w 0x51c0a1804500fd 0x3a40398011014e 0x44373406180c2 0x98c367401180c2) (w 0x1ce14488d680c3 0x9643fc821f052d 0x98c29b86c90172 0x98c2c3407f8b5a)))) (q (q (q (w 0x1c03c85e8814f 0x96426980e98ff2 0xc03f85ad0172 0x24c00180a70022) (w 0x1b14371834680ff 0x16b4131807f0dc2 0x1fe04980030022 0x1d3a053c263173d)) (q (w 0x1e2076c70f0a52 0x16b405c8259000e 0x29c6c787f90bd2 0x134c03f86e70126) (w 0x462003c0030022 0x1e61f18d8f0a7a 0x14e4106847515fd 0xf8c38c871f10ee))) (q (q (w 0x440018abd00f2 0x1e041ca811480ff 0x1fc29486a30eba 0x98c5cf80af016a) (w 0x29e0088003157a 0x51c02983a50709 0x1a8c3ae8781022a 0x2af4053807f0a52)) (q (w 0x3e2029c0110006 0x3406d807f8642 0x1c7c053c5d1041a 0x98c5cf8259027a) (w 0x29c3c040af887e 0x14c21f80af0a52 0x4f403c800704b2 0x98c0088003173e))))) (q (q (q (q (w 0x14e1b786e0800f 0x3b40018011000e 0x3532003c0110006 0x1dfa03cc26310c6) (w 0x3a2053c73f0402 0x29c29582590172 0x29e2d6809300f2 0x1dfc19980fd0c9d)) (q (w 0x2dc416b40af92e6 0x143c26180af0a56 0x29c019833f0396 0x442d684d304c6) (w 0x2bd437a40a7800e 0x1b9407586ef015f 0x1c00880a70de6 0x1e60038078814f))) (q (q (w 0xb5c29589730bd1 0xb7c04340b58126 0x1c0498079016a 0x234203cc0a70022) (w 0x404398803d00d2 0x98c03c8033067e 0xf60538011027a 0x12f429589c105ad)) (q (w 0xf45a386ef00d3 0x1d1201ec011014e 0x1e63a1864512d6 0x1b2436689dd01bd) (w 0x1c7a043c01104c6 0x5bc1d487190a72 0xc6c07f85a7157a 0x29e0038011007a)))) (q (q (q (w 0x59a04dc4450135 0x11841f38439001a 0x5bc1d4871d0e3e 0x29c21f809b0126) (w 0x21c2d3813d01fe 0x1c008803d0636 0x14e01e801100a6 0x34cc36480e10fa5)) (q (w 0x27c04940878a6e 0xf8c29e822c8137 0xf4029808705ae 0xf6003801104c6) (w 0x4416b852b0e9e 0x21e49a82d680a7 0x130c5a381cb01cd 0x2dcc04940a7905e))) (q (q (w 0x18405380531b32 0x1b9c0088007007a 0x36640494061807a 0x98c003803d0d9e) (w 0x40425e8288800f 0x18401e8053000e 0x3b2003c03d0dce 0x1e0088007007a)) (q (w 0x1a008c01301ad 0x235201ec263020a 0x65c00340538afa 0x1cb448d406184c6) (w 0xc030852b0e7e 0x24c13180750172 0x29e16b80070026 0x1d400980530125)))))) (q (q (q (q (q (w 0x1d205ac263000e 0x4c049826300a6 0xa24042891a80a7 0x4c04980b9105e) (w 0x2cba042c26300ea 0x8dc0d780d31132 0xe6c125806311d6 0x35e0ac87350056)) (q (w 0x23ac29188b50a15 0x4c04980630f52 0x9fc5ba80e281bf 0x21407f813d01be) (w 0x1d400980930f56 0x21409e80d704c6 0xd540b38c6e81bf 0x37e09e80df114e))) (q (q (w 0x3ac37780af0dcd 0x229a057c6f30dca 0x12cc55c813d01ae 0x2bc12c808501be) (w 0x4c049857d00c2 0x29c131800700ea 0x2d2030c0030f56 0xe3a042c0611b1e)) (q (w 0x1b9c3b080a78afa 0x1d404286e10dde 0x1c009809304c6 0x14c03e408580c2) (w 0xbe40154053800e 0x1c02980ed07c6 0x14e04282d700c2 0x1862da801b11ad)))) (q (q (q (w 0x37d200dc01b0e99 0x21601e807d8b32 0x1c13188430209 0x39205ac003015f) (w 0xab4132882b04fa 0xac3278039045e 0x234c043852b02c6 0x4f413182d70e62)) (q (w 0x14c003801302b2 0x92c0ce864e8073 0xac292809d00c6 0xa2400d815f02c6) (w 0xc05a8039103a 0x6a01cc053000e 0x24c2be8087885e 0x1d403e82d70026))) (q (q (w 0x89a04ec263000e 0x2c440d08297058e 0x4fc0ca83770102 0x24c2be80b901e6) (w 0x1fc31840818026 0x2b5c0af865f0706 0x4f40408a35019a 0x24c25e82d70172)) (q (w 0x1c09080750026 0x98c029809d0072 0x2074042407f815e 0xb5a03fc05300fe) (w 0xf8c6c7802b05f2 0x1c01c807f01da 0x4c05380928073 0xe4373826300ea))))) (q (q (q (q (w 0xc3708e45000e 0x1fc401e407f8072 0x18401c86ef00fe 0xe0c0ca403d800e) (w 0xf425e8937097a 0x14ac057403d80a6 0xe401e82d70dde 0x15f41d886ec807b)) (q (w 0x1bbc13180750126 0x1c00980390dea 0x187401e824b023a 0x1c01c86e702ca) (w 0x2e005874c800f 0x1c01ccc650275 0x2da01ec26300fa 0x4ea029c01304c6))) (q (q (w 0x2ec003807d84c6 0x83203fc03d000e 0x3609e819f001a 0x1e042658003152d) (w 0x165442180f3001a 0x3607a807f0b1e 0x34040c0071631 0x2d6c21e400d80fe)) (q (w 0xfdc2d285a70146 0x36cc6548143010b 0x98c30a84b3143e 0x2764218247000e) (w 0x1b6c04980030269 0x27436786cd047e 0x16542cd858f001a 0xa5a006c26300fe)))) (q (q (q (w 0x62c065407f99be 0x2be3d38136813b 0x4ea05ac44d07ad 0x98c00680070f32) (w 0x4ac4768226816f 0x51a05dc0f30282 0x32e09e8221053e 0xc3fc805700fd)) (q (w 0x3cc2d280cb0126 0x166c16580bb0592 0x1f8c596407f8b2a 0xb2416580bb00fe) (w 0x64203fc59b0b2a 0x2e404980a3000e 0x32e162870c8177 0x11402580af12a1))) (q (q (w 0x2a943f380cb028a 0x28c05c80930176 0x2dc03f859b0b2a 0xf400682d70f32) (w 0x1fc0a18263000e 0x1e6416b803d04c6 0x1fe05b8007001a 0xc364800511cd)) (q (w 0x1fc71e823f0126 0x3416b80b70b2a 0x1e42002c03d04c6 0x130400989790bfe) (w 0x1c52006c26300ea 0x1203fc76d014e 0x84a053c00700a6 0xac3c880af80c6))))))) (q (q (q (q (q (q (w 0x4c01e8007014e 0x4c449840b7800a 0x1fc04940bb834e 0x1c131801300ea) (w 0x2e409f80bb0006 0x2dc16b80750126 0x98c00280130d96 0x13a4158407f800e)) (q (w 0x2742f384d70386 0xa5405982550776 0x1c5434c8cdf052e 0x33409e826306e2) (w 0x84c05c8a3500a2 0x1e6403f8a35008a 0x58c00680b705ae 0x1c365803d09f2))) (q (q (w 0x1d400980930172 0x14a006c263000a 0x1c0068053966e 0x2e8457c400d800a) (w 0x111416a808d0792 0x92c031823703ce 0xac3c88799099a 0x24c0038159014e)) (q (w 0x14c00680050026 0x1dca006c005000e 0x2fc14c4053800e 0x1fe09f80130126) (w 0x1fc031821b102d 0x4f4029840f1b66 0x3cc006858f007a 0x1f8c50f4053800a)))) (q (q (q (w 0x2e4003805305ae 0x98c03a80130126 0x20400682c9000a 0x9a42164053801a) (w 0x83c3a280af088a 0x2e4365813d081e 0x98c03a80130126 0x1fe0038b19000e)) (q (w 0xa7c040c2131085 0x1c09e8149008a 0x1d400980930172 0x1fc16b805304c6) (w 0x14006859b0b1e 0x9bc12d4005807a 0x69c0288297052a 0x1c567808e801b))) (q (q (w 0x21201ec00504c6 0x14e42186150966 0xf403fc0031085 0x2363b0803c810b) (w 0x1b1405c809300a6 0x1bac37784e904c6 0x1401e86f3000e 0x1b9c0ad884280a7)) (q (w 0x1401e80850dc2 0x24c3718c5c811f 0x1b84029808d011e 0x1b9c1318acf010a) (w 0x1400386eb0dde 0x25d2029c03d1c8a 0x340a3408596da 0x18c040400d8286))))) (q (q (q (q (w 0x59430e8013000e 0x18e01e80050dce 0xb5c0d380851085 0x13a42d38acf00c6) (w 0x1bcc00386eb0dde 0x1402982630d8a 0xc943704063807a 0x1bcc00386eb00c6)) (q (w 0x1b1400980930172 0x14373805304c6 0xa8c0368264800b 0x1601e8263000a) (w 0x1d2428088150ee5 0x12443c04007834e 0x22201ec6350996 0x3bc3444053800a))) (q (q (w 0x14e4293843f088a 0x1a4434686931416 0x2c400286830e5e 0x18e001807f00a6) (w 0x1dfc48a860f0419 0x20639f87810dde 0x216131814d0f31 0x8b452c8b9716e1)) (q (w 0xc4a01ac03500be 0x99455189971c0e 0x17c15680431056 0x14ac0408983097a) (w 0x98c042803505ae 0xc03f80530162 0x1cb464c408180c6 0x260c0aa832f0126)))) (q (q (q (w 0x31942928065077a 0x204039800b11a6 0x1fc02980b100c6 0x98c0028ba880c7) (w 0x98c0318ba880cb 0x140454063800a 0x1e4400f407f8aee 0xd4200fc57700c6)) (q (w 0x24dc1a84081821e 0xedc57b8542810b 0x2d43028693121a 0x1a4434686af04b2) (w 0x1434286790ede 0xb5a045c4d30aee 0x5b46c7808d859a 0x7c27c80630116))) (q (q (w 0x3b42bb8132803f 0x7e031801f0117 0x23e0878383070d 0x1e4343839d17e5) (w 0x178452380bd0f4a 0x1e600f800500c6 0x1aa422281850189 0x276049809f15b2)) (q (w 0x7e031801f00f2 0x3b43aa837b0ea5 0x86200fc063003e 0x1e6002876f0aee) (w 0x16442bb8063051d 0x20c709401f803e 0x98c62c87210162 0x14357868d0cfa)))))) (q (q (q (q (q (w 0x7c03186830d22 0xfdc2124083800a 0xf3c5868b01147a 0x210c1078db3143e) (w 0x20c00f80630532 0x5600a8b19002a 0x5404fc4bd0109 0x21200ac083003e)) (q (w 0x5404180630a7a 0x140604015803e 0x391403183e3003f 0x2c943664015802a) (w 0x98c00a8ba880c7 0x5f428b4015800a 0x30a434881670a72 0xc340807f0d26))) (q (q (w 0x1433c86830d1a 0x1f0c01e407f802a 0x944106803d9896 0x5e40bb89750982) (w 0x20e00a807f02e6 0x189202ac05506bd 0x1cfa042c6350a0a 0x2141ec87810a0a)) (q (w 0x18142728a2504b2 0xcc3cf4085981e 0x20c04240a7887e 0x5403f817302f2) (w 0x1cd428287548107 0x1b9c33282590006 0x5403f81730106 0x72c15380928107)))) (q (q (q (w 0x1fd429280030f46 0x15dc13180b10986 0x5dc04185910016 0x1e403fc01500fe) (w 0x8346518e5c80f3 0x2943028e631cce 0x5e44a9817302ee 0x22c03f801500f2)) (q (w 0x314c55d407980fe 0x2d54304407f84c6 0x20e31b86690ce2 0x1a34349878d00fd) (w 0x1fe0028079002a 0x21625686b31cb9 0x2141ec8b130161 0x1e8c429408b8106))) (q (q (w 0x22c327866d0f02 0x1fc0bb817902e6 0x1fe0028089002a 0xf4042810112a5) (w 0x5dc0bc8173041a 0x5403f8c53097a 0x1dca01ec00500f2 0x1fe29380830d66)) (q (w 0x19b43c087a30f85 0x149c3db807e8107 0x8b416b407f8106 0xc5c25e852b0107) (w 0x312c02a4085841a 0x2144a9810112ea 0x5e40b9807f097a 0x1401e872f02ee))))) (q (q (q (q (w 0xfb201ec079002a 0x1d4c3a7874b1526 0x34415c809280ab 0x160439a81210c2a) (w 0x98c02a84bd0eaa 0x1a0c0bb86470dce 0x1a40764055800a 0x1d3c0298055166e)) (q (w 0xf603c8015007a 0x14e002808907e6 0x5dc0b98c0f06a5 0x14941f1872f0006) (w 0x1e400a800500a6 0x28200ac03d0016 0x54341807307c2 0x236200ac005007a))) (q (q (w 0x1a5a01ec4ab0006 0x82029c0a50452 0x29c6254055815a 0x1e612582d680d3) (w 0xb5a03fc1f905ad 0x85c3cc408583ea 0x28612482d68117 0xb5a052c21711a5)) (q (w 0x192416b40a79122 0x2be10b8466815b 0xb5a059c14f05ad 0x264416b40b58fae) (w 0x2ee5f582d6816f 0xb5a05ec1ff05ad 0x323416b40c1986a 0x32e10b8388818b)))) (q (q (q (w 0xb5a066cb1b05ad 0x8cc16b40d18eae 0x37e10b82a081af 0xb5a070c20b05ad) (w 0xaec16b40e5829a 0x3a666382d681cf 0x182035c06b05ad 0xd416b4061842e)) (q (w 0x3ae0098092806b 0x149c075857d072d 0x5400286890d1a 0x3bc13180e481df) (w 0x22c001818681cb 0x54075857d01ca 0x540ac87b481cb 0x1e4400840f581de))) (q (q (w 0x3ee0ac808c81f3 0x36cc14c89e91625 0x287c04c876c81fb 0x210c00840998e96) (w 0x3ec07e80f881ff 0x3bc00a80eb01ea 0x3ac2be809901ca 0x1e4407f80e5002a)) (q (w 0x3ba04cc01501ca 0x13c00a8159011a 0x564131803f04ba 0x3bc00a80eb0afa) (w 0x37ec058403f8132 0x264005803f0a62 0xfe00a80eb0afa 0x18ca027c38f0cf9))))))))) (q (q (q (q (q (q (q (q (w 0x564506408d907a 0x15f402740998026 0xdea027c0eb0d1a 0x282c2ea8ccd0a72) (w 0x2e24222804f0006 0x1a0c34686910d26 0x3ac2be80050cf2 0x1c6a002c03f002a)) (q (w 0x283c1c1808f004e 0x2952027c01302b2 0x254c046408f82b2 0x5ac04784850f6a) (w 0x3ac0ac804f041a 0x13c0768344809f 0x202027c00b01d6 0x2c0278761097a))) (q (q (w 0x1401f801502b2 0x35d4058404f8006 0x54075857d0006 0x7a027c04f1bf6) (w 0x17a00fc04f1086 0x1cb405180431236 0xac29589970e7e 0x13c0758013003e)) (q (w 0x1400a8159006a 0x27a021c263007e 0x1d543a7852b06f6 0x2c01a80430ea6) (w 0xfc00a815904c6 0x1e405b4035800a 0x7c298802b8056 0xd4002801502b2)))) (q (q (q (w 0xfc03980b0807f 0x3ac2be803509f2 0xd60278843002a 0x56400f8d8f0055) (w 0xc2401a8005002a 0x19401a804f04c6 0x56131845a800b 0x54200fc79d09b1)) (q (w 0x294058402b8146 0xfe2ba8426806b 0x1dca021c3f70295 0xb0c00240318062) (w 0x17e0ab8004809f 0xba032c18d0009 0x57c066402f98ca 0x265400240739786))) (q (q (w 0x1ce03980048103 0x12046c0ad0009 0xbac002408f84c2 0x2b60f88004813f) (w 0x1205bc1fb0009 0x42c00240cd8226 0x3b6088800481cb 0x12077c10d0009)) (q (w 0xbbc00240f5820e 0x3ee16c800481f3 0x1207ec2dd0009 0x21400240ff85c2) (w 0x4060f78004810b 0x12083c9a90009 0x29c002410995d2 0x42e5438004814f))))) (q (q (q (q (w 0x12086c2ff0009 0x26fc002410f980e 0x2d605a80048223 0x12089ccb10009) (w 0x2ec00241159916 0x2f605e80048177 0x12060c0c10009 0x115c0024119854a)) (q (w 0x47e2788004823b 0x12090cb0b0009 0x1df400241238502 0x49e4958004824b) (w 0x12095c8f70009 0x31400241318a92 0xde01b8004818b 0x12016c02d0009))) (q (q (w 0x1f240024133996a 0x4de3ed8004826b 0x12068c0d10009 0x57400240d781ae) (w 0x5265c88004827f 0x12070c0e10009 0x21a4002414b9392 0x39e02780e6829b)) (q (w 0x12081c1030009 0x13c0064005803a 0x76032802e801b 0x1b6c36e85a90cb5) (w 0xfec4f08a6a805f 0xca2027cd211a2e 0x12fc067414f8d96 0x53a00ec01d00ca)))) (q (q (q (w 0xc00e8093009e 0x45c039401d80ca 0x20411c8c6e809f 0x194042801b18ca) (w 0x98c00e80130d96 0x1d54018871e8037 0xc6400832c803b 0x6c03f8c770071)) (q (w 0x19602f80308073 0x286050811d0419 0x303c30280c112a5 0x17c00d812b0166) (w 0x832059c0390292 0xe4059804f0256 0x6c02f879100ce 0x80c06b40399002))) (q (q (w 0x6c0328ae701e6 0x200400d81b30072 0x2ff2032c05f0f22 0x58c09b82150142) (w 0x2b9c03f893700d6 0x13c01887ab18ee 0xe400d805f00ca 0x2cdc58c813a8037)) (q (w 0x101c340401b8036 0x1324263859c8063 0x6e131801a8073 0x6a027c1f30e85) (w 0x251c211401b81a2 0xfec53687f9009a 0x3c4431404d9c06 0x14fc049849d105a)))))) (q (q (q (q (q (w 0x19604280fe80bf 0x1ae2c8853f051d 0x34a03fc0850221 0x194047807f01d2) (w 0x19600d8085011a 0xc2017c02f0d9d 0x27cc6f34031914a 0x69203fce0110ba)) (q (w 0x192039c20d00e6 0x9401b408d819a 0xb404f8bfc804b 0x1940128937006f) (w 0x10f40c182b6813f 0x2f407381430146 0x148c19383fd00f2 0x9f405a80a7172e))) (q (q (w 0x48c09981150332 0x27c062812501f6 0x24dc04280f3004a 0x1b32012c065011a) (w 0x1b5c36a86dd197e 0x3d410680310bd2 0x6c07081cb0126 0x130c042806501e6)) (q (w 0x94035808d004a 0xc607a8072804b 0xc4c03c80f514c9 0xb404180bb006e) (w 0x1940ac801b01d2 0x9201bc025010a 0x9603280370062 0x3a409b802d01a5)))) (q (q (q (w 0x98c01280850036 0x9659286ce8037 0x1b5c36e8a330d99 0xc646185a0805b) (w 0xde30283b50e1d 0xdaa00dc0d10035 0x6a003c8ed000e 0x6046e140658092)) (q (w 0x3774032406b857e 0xa2c0a1406582c2 0x1e6057801a80e7 0x1b5a041c0350035) (w 0x432042c093007e 0x15dc02e408d816e 0x2c202ec01b1b1e 0x1e0204fc693199e))) (q (q (w 0x2860b0801b0412 0x1d4a053c2090035 0x94c2ac8131007a 0x10fc1f385470a82) (w 0x1e401989ff0966 0x2e40a2809301e6 0x5842bb81470146 0x4ac461403d8142)) (q (w 0x262c21f850901b2 0x3cc10d80790066 0x624000407980e6 0xd2c210833b066a) (w 0x24c004805f105a 0x3cc0a0821b00f2 0xe9c2bb84d300e6 0xf4028804502c2))))) (q (q (q (q (w 0xd4032801b00ba 0x600d857702c2 0x2e426580d90ea9 0x333c05340098126) (w 0x1a3400080650d26 0x11d408c40018002 0x15d404980db0c0a 0x2e1c47380a3025a)) (q (w 0x6c364858909fa 0x94366403d8d9e 0x1b2436e86d7007a 0x96000867700ca) (w 0x162427e80330109 0x194012801b0dba 0x482000c2630002 0x4c28e40258702))) (q (q (w 0x3ac2ba80b10002 0x6c6c7803d8002 0x3dc18a40458006 0x182028c0eb114e) (w 0x14407c803d020e 0xf602280010036 0x3ac3498589007d 0x6c000803d0d1a)) (q (w 0x5d402c82d28003 0xec42fb403d9372 0x1160778000807f 0x34cc2c88263040d) (w 0x1c3a028c08d0036 0x1814003874f0196 0x1e4a988d90336 0x14600080ef00a1)))) (q (q (q (w 0x98c6ee85910069 0x98c00d84c3015e 0xd60228051011a 0x28c40a68177018d) (w 0xf74005404584c6 0xd4049808d0036 0x242000c00101de 0x85405840358186)) (q (w 0x166006871480a3 0x3202ec3fb0161 0xfdc089405f8152 0x1ce000810280cb) (w 0x49a03cc6bf021d 0x24943558079098a 0x1b6151806d18ee 0x191c3a983610e95))) (q (q (w 0xf7a042c01b00f3 0x26202aca6b00aa 0x12f4012408d81da 0x2a402840258002) (w 0x4bc09487528123 0x26600082630ffe 0x2b9a050c00d11c1 0x109c00240a78006)) (q (w 0x8541b0804e815f 0x6e43a540b391c2 0x2d600d86890e2a 0x190205bc8e70e39) (w 0x2b5c1d640bb91ce 0x4629801b00b6 0x16c47386c880b7 0x24c15b80b70176))))))) (q (q (q (q (q (q (w 0x400d8c53006a 0x402f403584c6 0x1a0a02dc01b0af6 0x4002867d02b6) (w 0x191c0dc864080bf 0xfdc05a805f00b6 0x1400d80351aee 0x239c02c405b8002)) (q (w 0xd402cc01b0002 0x11ec2eb405f8152 0x17342cf84b50d72 0x1401a826300be) (w 0x16c50b805b0002 0x17c71d805080bf 0xd46bb826300b6 0x8fc016405b8036))) (q (q (w 0x16e000826300b6 0x17e13186cb00b1 0x18e43918c210d05 0x31a41d6863c816b) (w 0x24c00d80b500be 0x98c02d86cb056e 0x10c3224035806a 0x6c02b8001164a)) (q (w 0x24c11f80628087 0x16e000801b0b2e 0x2acc32a80430c8d 0x6c0008d33000a) (w 0xd400d80570806 0x10c42e805c8087 0x6c01a8d3304c6 0x1b5c02d86ce8087)))) (q (q (q (w 0x10c364863d0dba 0x21ec595404384c6 0xd469982630086 0x2a40ef40358036) (w 0x20c53583df055e 0x379a021c00100e6 0x380402dc099144e 0x1a413180430cea)) (q (w 0x27a021c03509a6 0x294131804310f6 0x280a021c01b00e6 0x8fc0728093056e) (w 0x16e442986cd0cb6 0x16c36786dd0c7a 0x10c33b86dd0d9e 0x98c00084d300d2))) (q (q (w 0x2c3410a4043806a 0x2c6400188e1009e 0x401a80050086 0x25c1be806e80b7) (w 0x24c02180350036 0x2846258263056e 0x10c40080010036 0x17602d8263056e)) (q (w 0xa8c1ef8253008d 0x16c049805d14d6 0x1da023c035014e 0x3202dc77300d2) (w 0x22c001805b0122 0x200401a80010036 0x12006c2630086 0x1a441b0867f07da))))) (q (q (q (q (w 0x11c00686390d12 0x3602180010036 0x1b3408d823f00f5 0x1f0c51384750cb6) (w 0x1b74367844f0956 0x3433b863d0db6 0x37a006c2630002 0xabc4fc40358c0a)) (q (w 0x13c10a8d1909d2 0x40328dc911c2 0x782021c0730b4a 0x312c00680ed0706) (w 0x24c03980850086 0x10c04980b30086 0x29aa021c01b00e6 0x6405183df0042))) (q (q (w 0x6602185a50002 0x862d280550125 0x840368019097d 0x400682630086) (w 0x4057801a8033 0x3409e80890032 0x6c01281c68043 0x3409e80890032)) (q (w 0x280c0bc802a804b 0x3b4049811f00a6 0x340768045001a 0x312c01280790d82) (w 0x6c04480210126 0x86006811f027a 0x20a012c1010221 0x64006813d0112)))) (q (q (q (w 0x3600680150042 0xa4c00ac0f9020d 0x58c1ef4019801a 0x1840588e031a2e) (w 0x3ac2be801b0032 0x66131800d00ea 0x22c04b816900a1 0x3ac2be801b041a)) (q (w 0x64046811f00ea 0x860398263001a 0x6400682630119 0x15f4043801a8033) (w 0x98c006807501d6 0x36010801918ee 0x16200cc00100c9 0xae04980218172))) (q (q (w 0xca021c0d50161 0x3bc01e404590da 0xf406e800c807b 0x1dfc4f4871c808f) (w 0xc1c6d5404f8ee2 0x444014802301a6 0x1afc085813501fa 0x60400083f7019a)) (q (w 0x4d40694023801a 0x243a028c001019a 0x290c007806b01f2 0x4d401280510156) (w 0x98c00080c9019a 0x8c007c00d0302 0x11d41b380368047 0x4c1fb89a70216)))))) (q (q (q (q (q (w 0x254c00d88511b1e 0x2c2012c0010046 0x24c00d8d8f009a 0x38a01bc2630ffe) (w 0x1ffc01b804d8812 0x1cc0058023004a 0x4e2011c2630036 0x1a24348868d0e46)) (q (w 0x200400d8d770cee 0x161a012c2630046 0x8c40080250042 0x8613180190126) (w 0x121434884451765 0x2c458c815f0d5e 0x640074025841a 0x12fc067800e80a3))) (q (q (w 0x3e02880010046 0x2b4069823b0239 0x4fc040818f011e 0x299418e8e1b088a) (w 0x37c01080e304fe 0x3400080190126 0x200400d800f10a2 0x7200cc2630046)) (q (w 0x2c00d800f0812 0x8c25f80cf1002 0x7613180190002 0x74071858b0091) (w 0x3c00c800b1002 0x3e131801b0046 0x35dc0588b2701a9 0x200400d8d7700ce)))) (q (q (q (w 0x5400788d904c6 0xac0398001000a 0x3c4008a17005a 0x31ba00ac26300e6) (w 0x200400d8d77004a 0x342200cc26301d6 0x3cc05f8109026a 0x7605c8001146a)) (q (w 0x1faa008c0d50021 0x1d2a010c76d0e5a 0x15c010801d003e 0x3ac009801b0172) (w 0x4401d826300ea 0x1d400c80f91486 0x6c6bb800d002a 0x98c039800f1002))) (q (q (w 0x6c13180068033 0x2a8412183fe800f 0x76131801b1c3e 0x1d400884150161) (w 0x1cc400801501d6 0x3c1318d8f12a6 0x4600d801910a2 0x1fc2fb8ca30085)) (q (w 0x15c42e8042802b 0x34cc1318031002a 0x2364008800b0036 0x26c0008005001e) (w 0x285c46c8031041a 0x87200ac00f0022 0x3d407c800d0302 0x3c04e8001002e))))) (q (q (q (q (w 0x19d41b94015802a 0x4140078011002a 0x31dc00d8d3304c6 0x379a00ac00f0022) (w 0x19d4700885d164a 0x401b8005007e 0x44005800f04c6 0x3e00a801b10a2)) (q (w 0x1ffc00580150099 0x6c00782630026 0x271c00d400f8022 0xd0401a801184c6) (w 0x11c4190854b08ea 0x254c0a5891d12b2 0x24c3da80270052 0x47c076817102a6))) (q (q (w 0x3c00681770002 0x98c02340158036 0x1040064017801e 0x15f413d4019801e) (w 0x6c6c78c770162 0x3c08f801511b2 0x98c00c8093002e 0x6403980068033)) (q (w 0x3c08f8015002e 0x5ac4a780b0800f 0xd0400880df041a 0x25642a583211282) (w 0x9c014814b123a 0x47c07681530f6a 0x3400781770002 0x15f4009801b1b1e)))) (q (q (q (w 0x1c075826300ea 0x4c131803c8023 0x363c03981b2802b 0x98c03a857d0036) (w 0x5e003801101d6 0x37c41e804f0c65 0x236400a8953002e 0x6c00380eb0022)) (q (w 0xc003c00f023e 0x1c435980088007 0x98c0498007005e 0xcfc22880948013) (w 0x3e00681810066 0xf5428c803904e9 0x1cb426584450886 0x24c00580090956))) (q (q (w 0x26000820d00e6 0x2401789f10d05 0x3c049820d11b2 0x1c0398c7704c6) (w 0x40406940098006 0x3e07a81350256 0x400480f91486 0xf242b04009801a)) (q (w 0xc46c80070c0a 0x200400d808b00ce 0x6cc00182630012 0x24400801b0116) (w 0x3a004c2630006 0x3e07c8a430002 0xea004c00d0012 0x4c3ff806702be)))))))) (q (q (q (w 0x83400d852b04c6 0x3c0018009062a 0xdf43b14009801a 0xcc55f85ea801f) (w 0x10cc0038001000a 0x31dc00d80a504c6 0x114003400580e6 0x2941318433000a)) (q (w 0xa140398c770036 0x6c03980a518ee 0x72002c0030012 0x2b9c70f8dc90096) (w 0x1400180090036 0x6c045807c8007 0x2a001c0050006 0x38c00d80058812))) (q (q (w 0xc13180130ffe 0x4fc072800f0012 0xc53280070002 0x1cc00240018012) (w 0x1ffc00480e30036 0x1600182630026 0x12457384ff1a31 0x4c3ff8001000a)) (w 0x98c00d80090006 0x40bb814c8003 0xd000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h69 h95 h96 h126 h128 h184
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u18 Z1081 18),Z2117,Z3756⟩,⟨Z398,(R u82 Z1325 82),Z2341,Z3971⟩,⟨(R u69 Z646 69),(R u63 Z1573 63),(R Z2724 u181 181),Z4093⟩,⟨(R u96 Z820 96),(R u69 Z1894 69),(R (R Z3092 u64 64) u188 188),(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1151 u151 151),Z2172,Z3906⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1389 u95 95) u123 123),(R u63 Z2398 63),Z4007⟩,⟨Z703,(R u98 Z1735 98),(R (R Z2801 u120 120) u126 126),Z4114⟩,⟨Z917,(R u98 Z1949 98),(R (R Z3200 u64 64) u190 190),Z917⟩⟩,⟨⟨Z288,Z1189,Z2224,Z3928⟩,⟨Z557,(R Z1444 u124 124),(R (R Z2538 u81 81) u97 97),(R Z4032 u124 124)⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),(R Z2933 u185 185),Z4130⟩,⟨(R u18 Z973 18),(R Z2006 u111 111),Z3325,(R u18 Z973 18)⟩⟩,⟨⟨Z335,Z1268,(R Z2299 u173 173),Z3950⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4053⟩,⟨Z782,(R u98 Z1840 98),Z2989,Z4147⟩,⟨Z1032,(R (R Z2061 u112 112) u120 120),Z3561,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1109 82),(R u34 Z2131 34),Z3823⟩,⟨Z402,(R u82 Z1332 82),Z2364,Z3975⟩,⟨(R u69 Z653 69),(R u128 (R u96 Z1648 96) 128),Z2745,(R Z4101 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u63 Z3125 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1156,(R Z2191 u171 171),Z3911⟩,⟨Z518,Z1394,(R (R Z2456 u64 64) u176 176),Z4017⟩,⟨Z714,(R u98 Z1740 98),(R u63 Z2814 63),Z4118⟩,⟨Z940,Z1961,(R u63 Z3239 63),Z940⟩⟩,⟨⟨Z307,(R u96 Z1213 96),Z2233,Z3933⟩,⟨(R (R Z564 u67 67) u73 73),Z1466,(R u34 (R u18 Z2561 18) 34),Z4038⟩,⟨(R Z750 u143 143),(R u34 Z1800 34),Z2947,(R Z4134 u112 112)⟩,⟨(R u82 Z999 82),Z2011,Z3353,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1286 u73 73) u81 81),Z2309,Z3955⟩,⟨Z613,Z1510,Z2652,Z4058⟩,⟨Z790,Z1866,(R (R Z3017 u124 124) u126 126),(R Z4152 u126 126)⟩,⟨Z1051,Z2067,Z3613,Z1051⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1120 82),(R u98 Z2152 98),Z3868⟩,⟨(R u1 Z417 1),(R Z1363 u155 155),(R (R Z2379 u112 112) u126 126),(R Z3979 u124 124)⟩,⟨Z660,(R u128 (R u96 Z1652 96) 128),(R (R Z2750 u119 119) u125 125),Z4106⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R u63 Z3135 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1177 u95 95) u119 119),Z2200,Z3915⟩,⟨Z525,(R Z1420 u32 32),(R (R Z2461 u64 64) u176 176),Z4023⟩,⟨Z718,Z1751,(R u63 Z2821 63),(R Z4122 u124 124)⟩,⟨Z952,Z1968,(R u63 Z3243 63),Z952⟩⟩,⟨⟨Z317,(R Z1231 u120 120),Z2253,Z3937⟩,⟨Z593,(R Z1471 u157 157),(R u98 (R u82 Z2587 82) 98),Z4043⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4138 u112 112)⟩,⟨(R u82 Z1009 82),Z2020,Z3496,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z377 u136 136),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),(R Z3959 u124 124)⟩,⟨Z617,(R u96 Z1538 96),Z2664,Z4062⟩,⟨Z805,Z1880,(R u63 Z3025 63),(R Z4156 u124 124)⟩,⟨Z1058,Z2091,Z3639,Z1058⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1130,(R u98 Z2160 98),Z3900⟩,⟨Z459,Z1369,(R u63 Z2390 63),Z3993⟩,⟨Z680,(R u34 (R u1 Z1668 1) 34),Z2755,(R Z4110 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u63 Z3139 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3919⟩,⟨Z531,(R u96 Z1426 96),Z2512,Z4028⟩,⟨Z722,Z1777,Z2862,Z4126⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1984 u167 167),(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z328 69),Z1248,Z2276,Z3943⟩,⟨Z600,(R (R Z1495 u95 95) u125 125),(R Z2619 u179 179),Z4047⟩,⟨Z777,(R u98 Z1836 98),Z2966,Z4143⟩,⟨Z1021,Z2031,Z3524,Z1021⟩⟩,⟨⟨Z385,(R u82 Z1316 82),Z2331,Z3965⟩,⟨Z628,(R u63 Z1568 63),Z2700,Z4081⟩,⟨(R u96 Z811 96),(R u69 Z1887 69),(R u63 Z3035 63),(R Z4160 u124 124)⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3661,(R u69 Z1065 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1103 82),(R u34 Z2119 34),Z3765⟩,⟨Z399,(R u82 Z1328 82),Z2343,(R Z3972 u112 112)⟩,⟨Z647,(R u128 (R u96 Z1645 96) 128),(R Z2726 u181 181),(R Z4095 u120 120)⟩,⟨(R Z825 u112 112),(R u69 Z1898 69),(R (R Z3093 u64 64) u188 188),(R Z4165 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1153 u151 151),Z2174,Z3907⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),(R Z4009 u120 120)⟩,⟨Z704,(R u98 Z1736 98),(R (R Z2805 u120 120) u126 126),(R Z4115 u112 112)⟩,⟨Z922,(R u98 Z1950 98),(R (R Z3201 u64 64) u190 190),Z922⟩⟩,⟨⟨Z293,Z1192,Z2228,Z3929⟩,⟨(R (R Z559 u67 67) u73 73),Z1447,(R (R Z2539 u81 81) u97 97),(R Z4033 u126 126)⟩,⟨(R Z747 u143 143),(R (R Z1795 u67 67) u97 97),(R Z2934 u185 185),(R Z4131 u124 124)⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3327,(R u18 Z985 18)⟩⟩,⟨⟨Z336,Z1274,(R Z2300 u173 173),Z3951⟩,⟨Z607,Z1500,(R (R Z2645 u119 119) u123 123),Z4054⟩,⟨Z784,(R u98 Z1841 98),Z3001,Z4148⟩,⟨Z1038,(R (R Z2062 u112 112) u120 120),Z3582,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1113 82),(R u98 Z2145 98),Z3848⟩,⟨Z403,(R u82 Z1334 82),(R (R Z2376 u112 112) u126 126),Z3976⟩,⟨Z654,(R u96 Z1649 96),(R (R Z2747 u119 119) u125 125),Z4103⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u63 Z3126 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1158,(R Z2193 u171 171),Z3912⟩,⟨Z519,Z1398,(R (R Z2458 u64 64) u176 176),Z4018⟩,⟨Z715,(R u98 Z1742 98),(R u63 Z2815 63),Z4119⟩,⟨Z941,Z1962,(R u63 Z3240 63),Z941⟩⟩,⟨⟨Z308,(R u96 Z1216 96),Z2235,Z3934⟩,⟨Z565,Z1467,(R u98 (R u82 Z2577 82) 98),Z4039⟩,⟨Z751,(R u34 Z1801 34),Z2958,(R Z4135 u112 112)⟩,⟨(R u82 Z1000 82),Z2013,Z3375,(R u82 Z1000 82)⟩⟩,⟨⟨Z346,(R (R Z1287 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3956⟩,⟨Z614,(R u96 Z1527 96),Z2653,Z4059⟩,⟨Z792,(R Z1874 u5 5),(R u63 Z3019 63),Z4153⟩,⟨(R u69 Z1052 69),Z2076,Z3632,(R u69 Z1052 69)⟩⟩⟩,⟨⟨⟨Z186,(R u82 Z1121 82),(R u98 Z2154 98),Z3895⟩,⟨(R u1 Z420 1),(R Z1364 u155 155),(R (R Z2381 u112 112) u126 126),(R Z3980 u126 126)⟩,⟨(R u69 Z664 69),(R u96 (R Z1653 u95 95) 96),(R Z2751 u125 125),Z4107⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u63 Z3136 63),(R u82 Z906 82)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z1178 u119 119),Z2205,(R Z3916 u124 124)⟩,⟨Z528,(R u96 Z1421 96),Z2488,Z4024⟩,⟨Z719,Z1763,(R u63 Z2823 63),(R Z4123 u126 126)⟩,⟨Z961,(R Z1979 u167 167),(R u63 Z3244 63),Z961⟩⟩,⟨⟨Z318,Z1235,Z2258,(R Z3938 u124 124)⟩,⟨Z594,(R Z1473 u157 157),Z2594,Z4044⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1827 98),(R Z2962 u123 123),(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z1010 82),Z2021,Z3505,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z378 u136 136),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),(R Z3960 u126 126)⟩,⟨Z618,(R u96 Z1540 96),Z2683,(R Z4063 u124 124)⟩,⟨(R u96 Z806 96),Z1881,(R u63 Z3029 63),(R Z4157 u126 126)⟩,⟨(R u69 Z1059 69),Z2093,Z3641,(R u69 Z1059 69)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1132,(R u98 Z2161 98),Z3901⟩,⟨Z497,Z1370,(R u63 Z2392 63),Z3995⟩,⟨Z691,(R u34 (R u1 Z1669 1) 34),Z2773,Z4111⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R u63 Z3140 63),(R u82 Z912 82)⟩⟩,⟨⟨(R u69 Z281 69),Z1182,(R (R Z2221 u111 111) u123 123),Z3922⟩,⟨Z544,Z1428,Z2513,Z4029⟩,⟨Z723,Z1778,Z2871,Z4127⟩,⟨(R (R Z969 u67 67) u81 81),Z1985,Z3317,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z329 69),Z1260,Z2281,Z3944⟩,⟨Z601,(R (R Z1496 u95 95) u125 125),(R Z2620 u179 179),(R Z4048 u124 124)⟩,⟨Z778,(R u98 Z1837 98),Z2971,Z4144⟩,⟨Z1023,Z2041,Z3525,Z1023⟩⟩,⟨⟨Z389,(R u82 Z1319 82),Z2332,Z3967⟩,⟨Z630,(R u63 Z1569 63),Z2719,Z4083⟩,⟨Z814,(R u69 Z1888 69),(R u63 Z3036 63),(R Z4161 u126 126)⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3665,(R u69 Z1069 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1107 82),(R u34 Z2122 34),Z3773⟩,⟨Z400,(R u82 Z1329 82),Z2345,Z3973⟩,⟨Z648,(R u96 Z1646 96),Z2732,Z4097⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1899 u97 97),(R (R Z3094 u64 64) u188 188),(R Z4166 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R Z1154 u151 151),Z2179,Z3908⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),(R u63 Z2401 63),Z4011⟩,⟨Z705,(R u98 Z1737 98),(R u63 Z2808 63),Z4116⟩,⟨Z934,Z1955,(R u63 Z3237 63),Z934⟩⟩,⟨⟨Z300,(R u96 Z1210 96),Z2229,Z3930⟩,⟨(R (R Z560 u67 67) u73 73),Z1455,(R u34 (R u18 Z2551 18) 34),Z4034⟩,⟨(R Z748 u143 143),(R (R Z1796 u67 67) u97 97),(R Z2935 u185 185),(R Z4132 u126 126)⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3328,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1282 u73 73) u81 81),(R Z2302 u173 173),(R Z3952 u112 112)⟩,⟨Z611,Z1507,(R (R Z2646 u119 119) u123 123),Z4055⟩,⟨Z786,Z1850,(R (R Z3012 u124 124) u126 126),(R Z4150 u124 124)⟩,⟨(R Z1044 u5 5),(R (R Z2063 u112 112) u120 120),Z3585,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u82 Z1115 82),(R u98 Z2148 98),Z3854⟩,⟨Z404,Z1337,(R Z2377 u112 112),(R Z3977 u120 120)⟩,⟨(R u69 Z658 69),(R u128 (R u96 Z1650 96) 128),(R (R Z2748 u119 119) u125 125),Z4104⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),(R u63 Z3127 63),(R u18 Z894 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1161,(R Z2195 u171 171),Z3913⟩,⟨Z522,Z1403,(R (R Z2459 u64 64) u176 176),Z4020⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2817 63),(R Z4120 u120 120)⟩,⟨Z948,Z1964,(R u63 Z3241 63),Z948⟩⟩,⟨⟨Z309,(R u96 Z1222 96),Z2240,Z3935⟩,⟨Z571,(R Z1469 u157 157),(R u98 (R u82 Z2583 82) 98),Z4040⟩,⟨Z752,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),(R Z4136 u112 112)⟩,⟨(R u82 Z1007 82),Z2016,Z3488,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z351 u67 67),Z1288,(R Z2324 u111 111),(R Z3957 u120 120)⟩,⟨Z615,(R u96 Z1528 96),Z2654,Z4060⟩,⟨Z795,(R Z1875 u5 5),(R u63 Z3023 63),(R Z4154 u120 120)⟩,⟨Z1053,Z2083,Z3635,Z1053⟩⟩⟩,⟨⟨⟨Z187,Z1126,(R u98 Z2157 98),Z3896⟩,⟨(R u1 Z423 1),(R Z1366 u155 155),(R u63 Z2385 63),Z3981⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4108⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u63 Z3137 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1179 u95 95) u119 119),Z2211,(R Z3917 u126 126)⟩,⟨Z529,Z1423,Z2499,(R Z4025 u112 112)⟩,⟨Z720,Z1769,(R u63 Z2824 63),(R Z4124 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1982 u167 167),(R u63 Z3245 63),(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z319,Z1236,(R (R Z2270 u112 112) u124 124),(R Z3939 u126 126)⟩,⟨Z595,Z1479,(R Z2615 u179 179),Z4045⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R (R Z4140 u112 112) u126 126)⟩,⟨(R u82 Z1011 82),Z2025,Z3506,(R u82 Z1011 82)⟩⟩,⟨⟨Z380,(R u18 Z1306 18),Z2329,Z3963⟩,⟨Z621,(R Z1551 u126 126),(R (R Z2694 u120 120) u124 124),(R Z4064 u126 126)⟩,⟨Z808,(R u69 Z1882 69),(R u63 Z3030 63),(R Z4158 u120 120)⟩,⟨(R u69 Z1063 69),Z2096,Z3644,(R u69 Z1063 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1140,(R u98 Z2163 98),Z3902⟩,⟨Z498,Z1375,(R u63 Z2394 63),Z3997⟩,⟨(R Z694 u142 142),(R u34 Z1715 34),Z2789,(R Z4112 u124 124)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R (R Z3198 u64 64) u190 190),(R u82 Z914 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1185,(R (R Z2222 u111 111) u123 123),Z3923⟩,⟨Z545,(R u96 Z1432 96),Z2525,(R Z4030 u120 120)⟩,⟨Z724,Z1780,Z2912,Z4128⟩,⟨Z970,Z1997,Z3318,Z970⟩⟩,⟨⟨(R u69 Z330 69),Z1262,Z2285,Z3945⟩,⟨Z604,(R (R Z1497 u95 95) u125 125),Z2636,(R Z4049 u126 126)⟩,⟨Z779,(R u98 Z1838 98),Z2972,(R Z4145 u120 120)⟩,⟨Z1025,Z2044,Z3553,Z1025⟩⟩,⟨⟨Z391,(R u82 Z1322 82),Z2333,Z3969⟩,⟨Z631,(R u63 Z1571 63),(R Z2721 u181 181),(R Z4085 u112 112)⟩,⟨(R u96 Z815 96),Z1892,(R u63 Z3037 63),(R Z4162 u120 120)⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3670,(R Z1071 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1108 82),(R u34 Z2128 34),Z3774⟩,⟨Z401,(R u82 Z1331 82),Z2362,Z3974⟩,⟨(R u69 Z652 69),(R u128 (R u96 Z1647 96) 128),Z2733,(R Z4099 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R Z3096 u64 64) u188 188),(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1155 u151 151),Z2190,(R Z3909 u112 112)⟩,⟨Z517,(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),(R Z4015 u126 126)⟩,⟨Z711,(R u98 Z1739 98),(R u63 Z2811 63),Z4117⟩,⟨Z935,Z1958,(R u63 Z3238 63),Z935⟩⟩,⟨⟨Z305,Z1211,Z2230,(R Z3931 u112 112)⟩,⟨(R (R Z562 u67 67) u73 73),Z1464,(R u34 (R u18 Z2560 18) 34),Z4036⟩,⟨(R Z749 u143 143),Z1799,(R Z2938 u185 185),(R Z4133 u112 112)⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3352,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1285 u73 73) u81 81),Z2307,Z3954⟩,⟨Z612,Z1509,Z2647,(R Z4056 u112 112)⟩,⟨Z788,Z1852,(R (R Z3013 u124 124) u126 126),(R Z4151 u126 126)⟩,⟨(R Z1048 u5 5),Z2064,Z3586,(R Z1048 u5 5)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1119 82),(R u98 Z2151 98),Z3866⟩,⟨Z405,Z1341,(R (R Z2378 u112 112) u126 126),Z3978⟩,⟨(R u69 Z659 69),(R u128 (R u96 Z1651 96) 128),(R Z2749 u119 119),(R Z4105 u112 112)⟩,⟨(R u18 Z896 18),(R u34 Z1922 34),(R u63 Z3128 63),(R u18 Z896 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1176 u95 95),(R Z2196 u171 171),(R Z3914 u120 120)⟩,⟨Z524,Z1404,(R (R Z2460 u64 64) u176 176),Z4022⟩,⟨Z717,Z1746,(R u63 Z2820 63),Z4121⟩,⟨Z950,Z1965,(R u63 Z3242 63),Z950⟩⟩,⟨⟨Z310,(R u96 Z1225 96),Z2242,(R Z3936 u120 120)⟩,⟨Z574,(R Z1470 u157 157),(R u98 (R u82 Z2586 82) 98),(R Z4041 u112 112)⟩,⟨(R Z772 u111 111),(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1008 82),Z2019,Z3489,(R u82 Z1008 82)⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3958⟩,⟨Z616,(R u96 Z1529 96),Z2655,(R Z4061 u120 120)⟩,⟨Z804,(R Z1877 u5 5),(R u63 Z3024 63),Z4155⟩,⟨(R u69 Z1057 69),Z2088,Z3637,(R u69 Z1057 69)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1129,(R u98 Z2158 98),Z3897⟩,⟨(R u1 Z424 1),(R Z1367 u155 155),(R u63 Z2388 63),Z3983⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2753,Z4109⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R u63 Z3138 63),(R u82 Z909 82)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3918⟩,⟨Z530,(R u96 Z1425 96),Z2511,Z4027⟩,⟨Z721,Z1770,(R u63 Z2826 63),Z4125⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1983 u167 167),(R u63 Z3246 63),(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z320,Z1247,(R (R Z2275 u112 112) u124 124),Z3940⟩,⟨Z599,Z1490,(R Z2616 u179 179),(R Z4046 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),Z2965,Z4142⟩,⟨(R u82 Z1012 82),Z2028,Z3521,(R u82 Z1012 82)⟩⟩,⟨⟨Z382,(R Z1311 u154 154),Z2330,Z3964⟩,⟨Z622,(R u63 Z1566 63),(R (R Z2699 u120 120) u124 124),Z4079⟩,⟨(R u96 Z809 96),Z1886,(R u63 Z3031 63),Z4159⟩,⟨Z1064,Z2102,Z3645,Z1064⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1148,Z2170,Z3904⟩,⟨(R (R Z509 u66 66) u73 73),Z1381,(R u63 Z2396 63),(R Z3999 u112 112)⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R (R Z2800 u120 120) u126 126),(R Z4113 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1948 98),(R (R Z3199 u64 64) u190 190),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z287,Z1186,Z2223,Z3924⟩,⟨Z548,(R u96 Z1437 96),(R (R Z2537 u81 81) u97 97),Z4031⟩,⟨Z726,Z1789,Z2920,(R Z4129 u120 120)⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3319,(R u18 Z972 18)⟩⟩,⟨⟨Z334,Z1265,(R Z2297 u173 173),Z3949⟩,⟨Z605,(R Z1498 u125 125),(R (R Z2641 u119 119) u123 123),Z4051⟩,⟨Z781,(R u98 Z1839 98),Z2978,(R Z4146 u120 120)⟩,⟨Z1027,(R (R Z2058 u112 112) u120 120),Z3560,Z1027⟩⟩,⟨⟨Z395,(R u82 Z1323 82),Z2339,Z3970⟩,⟨Z634,(R u63 Z1572 63),(R Z2722 u181 181),Z4091⟩,⟨(R u96 Z817 96),(R u69 Z1893 69),Z3074,(R (R Z4163 u120 120) u124 124)⟩,⟨Z1076,(R (R Z2116 u73 73) u97 97),Z3706,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
