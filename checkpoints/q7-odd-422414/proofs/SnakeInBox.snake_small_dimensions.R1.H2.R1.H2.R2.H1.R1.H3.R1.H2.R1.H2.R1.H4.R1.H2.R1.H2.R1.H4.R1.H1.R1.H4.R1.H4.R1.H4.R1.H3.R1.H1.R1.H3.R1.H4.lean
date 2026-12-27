import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s390224 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15705047146) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695639569) (lf 16443482325) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 138553901154406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 9150418326558640242840) (lf 68725987057693) (lf 3440993)) (node (lf 12416393365) (lf 1646665) (lf 136904835915945) (lf 117657408552976)) (node (lf 1482921) (lf 114363102478534) (lf 16443662515) (lf 1425571))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (lf 8855234388183685070992) (lf 48934106603545) (lf 3162407)) (node (lf 5570453523) (lf 139101174472861) (lf 15101305049) (lf 3342697)) (node (lf 981871590655615114) (lf 50033081294923) (lf 15906726059) (lf 113259898847256)) (node (lf 2751782921) (lf 62128917192721) (lf 136905641320661) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 123159664394326) (lf 10403029131) (lf 10403029131)) (lf 93091568025198314593337364) (lf 136904298930391) (lf 3293509)) (node (lf 954848893111279762) (lf 1728707) (lf 958565) (lf 3391859)) (node (lf 87421510402190) (lf 120410416439435) (lf 139104396091627) (lf 12886179868)) (node (lf 7181017131) (lf 50033618231379) (lf 1693419987324829752) (lf 1425509))) (node (node (node (lf 918828892453707914) (lf 15369764960) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617260679318) (lf 121510733439131) (lf 3277139)) (node (lf 118208171532423) (lf 56630687899719) (lf 127558852821158) (lf 3391869)) (node (lf 15101075609) (lf 13758980237) (lf 132507057856721) (lf 1573022)) (node (lf 15906218155) (lf 133605092909203) (lf 2072701) (lf 1876150)))) (node (node (node (node (lf 1597575) (lf 16913006716) (lf 1597575) (lf 1597575)) (lf 132503030849709) (lf 1540279456911474758) (lf 3514795)) (node (node (lf 26939175837705) (lf 136355683172466) (lf 26939175837705) (lf 26939175837705)) (lf 352283) (lf 139103322218715) (lf 3539297)) (node (lf 1269787) (lf 5973352521) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 1026919682631073954) (lf 1712209) (lf 1099011914909499570) (lf 1573027))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (lf 11289920812058490978322) (lf 66526426882073) (lf 3211569)) (node (lf 14161191059) (lf 1135012671898615964) (lf 1859683) (lf 3457387)) (node (lf 10478020865789331144716) (lf 58829979639883) (lf 1062978719843958954) (lf 15369175064)) (node (lf 7046766601) (lf 123709085573321) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 136904298930389) (lf 3490121)) (node (lf 47830433718291) (lf 11953940565911115726914) (lf 2007269) (lf 3309941)) (node (lf 15100797085) (lf 8043708269824413548682) (lf 130307900154029) (lf 117658213859356)) (node (lf 129204361715851) (lf 50033618214931) (lf 136904835801273) (lf 16107552880))) (node (node (node (lf 43431850270727) (lf 133055940280416) (lf 43431850270727) (lf 43431850270727)) (lf 1405154423310975000) (lf 14698504347) (lf 3408215)) (node (lf 7896026202252887867526) (lf 56630687883271) (lf 66528037642343) (lf 3506557)) (node (lf 319523) (lf 15906611405) (lf 132506990739632) (lf 14362591318)) (node (lf 8707709976289488486540) (lf 8929206034056095482002) (lf 1711436585662906428) (lf 16241836146)))) (node (node (node (node (lf 1335443) (lf 14631329882) (lf 1335443) (lf 1335443)) (lf 106114751783057) (lf 119311441748119) (lf 3277079)) (node (lf 10035389090457605750792) (lf 4094009373) (lf 139103053652125) (lf 3359079)) (node (lf 6107144219) (lf 14564270279) (lf 59930565173323) (lf 138548129792016)) (node (lf 127005338443943) (lf 53331750412305) (lf 66528306159669) (lf 14362001443))) (node (node (node (lf 22541666230281) (lf 15369617486) (lf 22541666230281) (lf 22541666230281)) (lf 1089970077883973778) (lf 66526963769417) (lf 3211577)) (node (lf 12013756563) (lf 12953526449) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 10478164998020038557708) (lf 99740291179273090748661770) (lf 62129722712109) (lf 133051108442136)) (node (lf 11342766217) (lf 132506252353741) (lf 9298262528114529304756) (lf 1491118))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107957927) (lf 8265118743802991411352) (lf 3490125)) (node (lf 100615582834835) (lf 1876169) (lf 1612345848116297766) (lf 3424633)) (node (lf 12953313425) (lf 7315497035) (lf 9298226494919463764140) (lf 126454307012636)) (node (lf 1417261) (lf 102158438002440724053245970) (lf 136904768684216) (lf 1573046))) (node (node (node (lf 96217938911371) (lf 16108003440) (lf 96217938911371) (lf 96217938911371)) (lf 106115288719529) (lf 53332555816989) (lf 3359067)) (node (lf 48932092846101) (lf 127008023109831) (lf 66527500754985) (lf 85771570872336)) (node (lf 1368227) (lf 1695823) (lf 64329148555347) (lf 1876126)) (node (lf 96218744414351) (lf 5704933397) (lf 16980484285) (lf 1597632)))) (node (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 118761685926038) (lf 3195173)) (node (lf 7674638247921714299016) (lf 106115557138589) (lf 193520556802136) (lf 3506535)) (node (lf 120407194820755) (lf 15638077641) (lf 1630362445917470762) (lf 11678187544)) (node (lf 127005338427527) (lf 62127843418129) (lf 68727597867061) (lf 15033720928))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 4094107701) (lf 123709622509781) (lf 3178821)) (node (lf 1220629) (lf 680003) (lf 8929278099347788546210) (lf 3457393)) (node (lf 10671579287) (lf 113813212455051) (lf 68727060930605) (lf 10469269532)) (node (lf 12416524425) (lf 8855446076609906966672) (lf 66528306077753) (lf 13825851470))) (node (node (node (lf 42334217707533) (lf 131956025983066) (lf 42334217707533) (lf 42334217707533)) (lf 101167352135846) (lf 1558296054712647706) (lf 3457359)) (node (lf 100615985488019) (lf 1026937276964864194) (lf 128108608643239) (lf 3539321)) (node (lf 12953297041) (lf 7315496973) (lf 1657386792527921232) (lf 1294371)) (node (lf 7315234829) (lf 118211795902611) (lf 1990891) (lf 14362787926))) (node (node (node (lf 113810124955783) (lf 128658296356966) (lf 113810124955783) (lf 113810124955783)) (lf 136901614297257) (lf 68725987057749) (lf 3490139)) (node (lf 10330573028832560971784) (lf 7896134315035445444742) (lf 108807751456828358694338600) (lf 12214992912)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 1666395641519685682) (lf 16241639538)) (node (lf 96768768655502) (lf 16443416787) (lf 3195139) (lf 15033958496))))) (node (node (node (node (node (lf 1138823) (lf 16107700336) (lf 1138823) (lf 1138823)) (lf 1369121227708629008) (lf 16443416725) (lf 3416479)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 9150449853405299277976) (lf 68725718556701) (lf 3473761)) (node (lf 12416393353) (lf 5973286983) (lf 136905372803273) (lf 119856431841296)) (node (lf 1482925) (lf 114363102478478) (lf 134706483585203) (lf 1490979))) (node (node (node (lf 13355835527) (lf 16241942642) (lf 13355835527) (lf 13355835527)) (lf 8855301943827363070096) (lf 66526963769431) (lf 3211559)) (node (lf 10134659219) (lf 139100905906333) (lf 15101305041) (lf 3359083)) (node (lf 981870491076804746) (lf 58829174317131) (lf 130307900137643) (lf 117657945423896)) (node (lf 7046766631) (lf 123709085573325) (lf 136905641320629) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 12416622771) (lf 136903762043081) (lf 3342661)) (node (lf 954862087519248530) (lf 1859779) (lf 1876195) (lf 3424627)) (node (lf 10671595673) (lf 129206509461643) (lf 132507057873101) (lf 10469531676)) (node (lf 10994736873683535806474) (lf 63227757764691) (lf 136905641238745) (lf 1876142))) (node (node (node (lf 918828892453732493) (lf 126458870415456) (lf 918828892453732493) (lf 918828892453732493)) (lf 1515577) (lf 14832853195) (lf 3342675)) (node (lf 118209782210711) (lf 56630687948871) (lf 127558852591782) (lf 3416479)) (node (lf 15101075601) (lf 14832771277) (lf 132507057660081) (lf 1294403)) (node (lf 12685025453) (lf 8043744303020015894674) (lf 68727329366077) (lf 15436529766)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (lf 106114751783081) (lf 1540279456911474710) (lf 3547567)) (node (node (lf 44533509398541) (lf 138555109113976) (lf 44533509398541) (lf 44533509398541)) (lf 1414163271698956314) (lf 139103322218709) (lf 3162467)) (node (lf 1946378259) (lf 7047028745) (lf 9150634525732254580904) (lf 131951059927056)) (node (lf 1368103) (lf 62127843434573) (lf 2007157) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 117661569302606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617462112403) (lf 66526963769429) (lf 3162419)) (node (lf 10403111059) (lf 1135011022027194524) (lf 63229100089443) (lf 3178861)) (node (lf 10478164980977407000588) (lf 50033081278475) (lf 1941613) (lf 126454038577176)) (node (lf 89464347826477860678582280) (lf 132505178595529) (lf 136905641074869) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 16443187381) (lf 136903762026649) (lf 3162443)) (node (lf 47830433718279) (lf 1646787) (lf 1892455) (lf 3252619)) (node (lf 10671562897) (lf 8634004080183119200394) (lf 139104396091565) (lf 119857237147676)) (node (lf 783720904639398026) (lf 63227757748243) (lf 136905574121688) (lf 16241770610))) (node (node (node (lf 96216999387271) (lf 136354475212896) (lf 96216999387271) (lf 96216999387271)) (lf 106115288719541) (lf 990912328639266970) (lf 3424599)) (node (lf 13745439023113) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3539325)) (node (lf 352291) (lf 14832738445) (lf 132506990543024) (lf 14631026778)) (node (lf 97318524510375) (lf 1744981) (lf 1711436585126035516) (lf 16644489336)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 119311441649815) (lf 3522841)) (node (lf 10035389090457605734408) (lf 8389107741) (lf 9298154428528259072156) (lf 3408231)) (node (lf 87421711769747) (lf 15638012103) (lf 59930565173291) (lf 85772107743256)) (node (lf 127005875314855) (lf 62127843434513) (lf 68727329415253) (lf 14362632278))) (node (node (node (lf 40133852274697) (lf 126457662455886) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 53332287234073) (lf 3522875)) (node (lf 14161240211) (lf 106115490054320) (lf 133606435250403) (lf 3375473)) (node (lf 12684861595) (lf 99740291233316286277107722) (lf 68726792478797) (lf 136349643374616)) (node (lf 15637749927) (lf 132506252353737) (lf 9298276040562678857908) (lf 1573038))) (node (node (node (lf 15944059559947) (lf 123159932829786) (lf 15944059559947) (lf 15944059559947)) (lf 101717107859607) (lf 9150593986187708924056) (lf 3359055)) (node (lf 100615985504407) (lf 1745101) (lf 1612345848116068390) (lf 3449251)) (node (lf 15100797073) (lf 5167996941) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 7315234859) (lf 102158438020455122562727954) (lf 2072819) (lf 1491011))) (node (node (node (lf 113810124955787) (lf 16643981413) (lf 113810124955787) (lf 113810124955787)) (lf 106115288719513) (lf 51133398294557) (lf 3391835)) (node (lf 10330573011789929414664) (lf 118211393151111) (lf 57731273269289) (lf 10604380176)) (node (lf 1400995) (lf 44535523139655) (lf 64329148424243) (lf 15436333158)) (node (lf 792729753094504590) (lf 102762974726248130400632852) (lf 1139544861982818492) (lf 13825998926)))) (node (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 118761685827734) (lf 3227941)) (node (lf 1204243) (lf 139101174472885) (lf 193520556802128) (lf 3539303)) (node (lf 120407194820747) (lf 15638143177) (lf 1630362445917274154) (lf 12215058456)) (node (lf 8486285992611741450374) (lf 62128917192777) (lf 112434528969722038816768052) (lf 1876131))) (node (node (node (lf 5033271307) (lf 136353267253326) (lf 5033271307) (lf 5033271307)) (lf 3825639445) (lf 136903762043093) (lf 3195205)) (node (lf 15944596496403) (lf 811075) (lf 827491) (lf 3482023)) (node (lf 10671579279) (lf 120410282221707) (lf 62129722466349) (lf 10940022812)) (node (lf 15637881001) (lf 8855446076609906933904) (lf 1693419988130267224) (lf 14362722390))) (node (node (node (lf 112711552835723) (lf 136354072559706) (lf 112711552835723) (lf 112711552835723)) (lf 101167352135830) (lf 1558296054712582170) (lf 3490127)) (node (lf 118208171532435) (lf 1630279) (lf 128108608413863) (lf 3187075)) (node (lf 15100780689) (lf 100344827939109294114947084) (lf 1657386792527921200) (lf 1335454)) (node (lf 11879686315) (lf 133604958691475) (lf 1990875) (lf 14631223386))) (node (node (node (lf 113811198697607) (lf 131956831289446) (lf 113811198697607) (lf 113811198697607)) (lf 136901614297241) (lf 53332555767837) (lf 3318163)) (node (lf 10268893321) (lf 8486430125394151096454) (lf 136905372803303) (lf 12886081552)) (node (lf 1417379) (lf 1504245711217672206) (lf 1666395090623021106) (lf 16644292728)) (node (lf 96218677297294) (lf 14295916693) (lf 3260675) (lf 1572965))))) (node (node (node (node (node (lf 1204359) (lf 16241918066) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 9003002018649834406036) (lf 3449251)) (node (node (lf 9346855575561) (lf 136355548954736) (lf 9346855575561) (lf 9346855575561)) (lf 499763) (lf 123709890978005) (lf 3490145)) (node (lf 14564139161) (lf 7047028807) (lf 136905372803241) (lf 123154966773776)) (node (lf 1876141) (lf 114363102445710) (lf 16309313715) (lf 1491107))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 53332287348761) (lf 3457321)) (node (lf 10403094675) (lf 1135012671898681516) (lf 15101272273) (lf 3391851)) (node (lf 981871590588432522) (lf 43435877294091) (lf 15772442795) (lf 119856968712216)) (node (lf 3825606697) (lf 132505178595533) (lf 134706483601589) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 15369683030) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 119311441666201) (lf 3162439)) (node (lf 954862087519273109) (lf 630857) (lf 1908965) (lf 3473779)) (node (lf 10671595665) (lf 129207314768011) (lf 132507057873069) (lf 13087506460)) (node (lf 96218878664843) (lf 63228026200147) (lf 136905641238713) (lf 15436464230))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 66524279119897) (lf 14832853147) (lf 3391829)) (node (lf 118209782145159) (lf 47834057990151) (lf 127008761233574) (lf 3441021)) (node (lf 1008893188419813520) (lf 15906513101) (lf 132506789224625) (lf 1597598)) (node (lf 15906250925) (lf 8929188018558074372242) (lf 1711436585663037532) (lf 15704965226)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 97318524493969) (lf 1540279456911376406) (lf 3383707)) (node (lf 44533509398537) (lf 1548349) (lf 123709890928797) (lf 3309923)) (node (lf 50029725442067) (lf 99135754527527676485877768) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 1324080283297005574) (lf 44535523123217) (lf 68727597867123) (lf 13825064995))) (node (node (node (lf 1122313) (lf 119860592590926) (lf 1122313) (lf 1122313)) (lf 133602945179827) (lf 53332287332377) (lf 3506485)) (node (lf 12013723795) (lf 12953559225) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 10478164998020038606868) (lf 58829174300683) (lf 68727060930667) (lf 128653061865496)) (node (lf 11879653543) (lf 132506252353743) (lf 139104664330421) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 16443220149) (lf 136904298930377) (lf 3244363)) (node (lf 1252047976952643590) (lf 1679561) (lf 57731273482311) (lf 3375481)) (node (lf 12953313433) (lf 8634058123378647646346) (lf 132507057627309) (lf 123155772080156)) (node (lf 1053936882281627786) (lf 63228026183699) (lf 136905574121656) (lf 16644423800))) (node (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 101717107974297) (lf 1810525) (lf 3473751)) (node (lf 31337759301653) (lf 118211393167559) (lf 62129454243881) (lf 3383707)) (node (lf 417827) (lf 15906480269) (lf 132506722107568) (lf 15033679968)) (node (lf 97318524510351) (lf 6241820755) (lf 16980549853) (lf 16912924796)))) (node (node (node (node (lf 873787397950750854) (lf 15033983072) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849681) (lf 118211661586583) (lf 3522845)) (node (lf 14026940559) (lf 68723570810909) (lf 1843297) (lf 3424615)) (node (lf 87421711769739) (lf 13490512009) (lf 59930564976683) (lf 10604445720)) (node (lf 100617059360903) (lf 62128917192781) (lf 68727329415221) (lf 14631067738))) (node (node (node (lf 900812294115631238) (lf 128656685744206) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825639475) (lf 66526963769369) (lf 3350935)) (node (lf 14161436819) (lf 581699) (lf 8634112179769926238370) (lf 3408241)) (node (lf 14832345243) (lf 120410416455883) (lf 68726792478765) (lf 138548666662936)) (node (lf 12416589993) (lf 8265082710607389065360) (lf 2039929) (lf 1425475))) (node (node (node (lf 24740957921293) (lf 15369715802) (lf 24740957921293) (lf 24740957921293)) (lf 100617327796375) (lf 1794139) (lf 3408207)) (node (lf 118208171548823) (lf 1876173) (lf 1612345298024710182) (lf 3473785)) (node (lf 15101075615) (lf 6241787981) (lf 1974385) (lf 136349911810076)) (node (lf 7315267629) (lf 120410953392339) (lf 2072811) (lf 1597622))) (node (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 136902151184567) (lf 51133398229021) (lf 3440987)) (node (lf 10330573028832560988180) (lf 127007486173319) (lf 66528037642313) (lf 10939924496)) (node (lf 1466531) (lf 1504246261309063238) (lf 1666395641519816786) (lf 15704768618)) (node (lf 96768768688294) (lf 14564368595) (lf 3162371) (lf 14362869846)))) (node (node (node (node (lf 13355786375) (lf 15705071722) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 118211594469526) (lf 3309861)) (node (lf 5570224147) (lf 106115557073053) (lf 193520556769360) (lf 3211625)) (node (lf 711654513434574986) (lf 15638012041) (lf 1630361895557480490) (lf 12886147096)) (node (lf 8486322021408760414342) (lf 53331750363153) (lf 112434676543674628493180980) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 7852204085) (lf 119311441764505) (lf 3227973)) (node (lf 29139004497941) (lf 1630403) (lf 860261) (lf 3506545)) (node (lf 10671546511) (lf 129206375243915) (lf 110016382146554406048989228) (lf 11678220316)) (node (lf 8560118009301034123400) (lf 8855446076609772716176) (lf 1693419988130267192) (lf 14631157850))) (node (node (node (lf 112711552966797) (lf 138553095848026) (lf 112711552966797) (lf 112711552966797)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3539279)) (node (lf 118209782145171) (lf 47834058006599) (lf 127008828350631) (lf 3219847)) (node (lf 15101075613) (lf 14027432139) (lf 1657386792527724592) (lf 1425566)) (node (lf 12684992683) (lf 133605361377491) (lf 1925339) (lf 15033876576))) (node (node (node (lf 113811198828687) (lf 133056342933606) (lf 113811198828687) (lf 113811198828687)) (lf 136902151184565) (lf 68725987057741) (lf 3375457)) (node (lf 12416393367) (lf 8486466154191170060422) (lf 132506789404873) (lf 13087408144)) (node (lf 1482915) (lf 114912858300615) (lf 16443662563) (lf 16912728188)) (node (lf 1450033) (lf 14832836821) (lf 3293443) (lf 1876160))))) (node (node (node (node (node (lf 1335431) (lf 16644571256) (lf 1335431) (lf 1335431)) (lf 97318524526737) (lf 1761367) (lf 3482023)) (node (node (lf 26939175854093) (lf 138554572243056) (lf 26939175854093) (lf 26939175854093)) (lf 417835) (lf 123709890977997) (lf 3514795)) (node (lf 7969822186296669536392) (lf 4899528713) (lf 9150666052579048063144) (lf 15369109520)) (node (lf 1876149) (lf 113813011087502) (lf 16309182643) (lf 1572899))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 7717953587) (lf 48934106505241) (lf 3162411)) (node (lf 12013707411) (lf 1135012671898681500) (lf 123709823844560) (lf 3441003)) (node (lf 1286173) (lf 58829979623499) (lf 15772246187) (lf 123155503644696)) (node (lf 7046897705) (lf 114912858316945) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 136903762043033) (lf 3424585)) (node (lf 1237015) (lf 696393) (lf 1941733) (lf 3506547)) (node (lf 12953313437) (lf 8634058124478226456770) (lf 139104127639725) (lf 113260167282716)) (node (lf 129204361732267) (lf 63228026216531) (lf 136905641107641) (lf 15704899690))) (node (node (node (lf 43431850270731) (lf 131956428636256) (lf 43431850270731) (lf 43431850270731)) (lf 66524279021593) (lf 14698569883) (lf 3359063)) (node (lf 7895918115861830975622) (lf 56630151012359) (lf 1908841) (lf 3473789)) (node (lf 1008911880117485712) (lf 14027432077) (lf 132506990739664) (lf 13825720398)) (node (lf 15906349229) (lf 8929206032956583854226) (lf 1711436585663037500) (lf 16107618416)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 132503030849705) (lf 1540278906820018198) (lf 3522833)) (node (lf 10035389073414974177288) (lf 4094074909) (lf 139103322218701) (lf 3342691)) (node (lf 1946378251) (lf 14027399367) (lf 1925227) (lf 136349106503696)) (node (lf 100617059377319) (lf 62128917192783) (lf 66528306159701) (lf 13825761358))) (node (node (node (lf 13745036271623) (lf 123159127523406) (lf 13745036271623) (lf 13745036271623)) (lf 133602945163411) (lf 66526426865689) (lf 3522869)) (node (lf 14161207443) (lf 12953559217) (lf 106994141352965631956762658) (lf 3342701)) (node (lf 10478164998020038606860) (lf 58829979607051) (lf 62129722712141) (lf 131951596797976)) (node (lf 12416524455) (lf 132505178595473) (lf 9150688575524852891828) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3342667)) (node (lf 87421443301523) (lf 1745097) (lf 1612345848116297798) (lf 3408249)) (node (lf 15100797081) (lf 6241755211) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 1053937981793255562) (lf 102157552558725185994768402) (lf 136905573990584) (lf 16912859260))) (node (node (node (lf 113811198713999) (lf 15436914790) (lf 113811198713999) (lf 113811198713999)) (lf 136901614297269) (lf 68725987057755) (lf 3490135)) (node (lf 31337759301641) (lf 127008023060679) (lf 66527500755017) (lf 83572547584016)) (node (lf 811043) (lf 8707854109071898132620) (lf 1990771) (lf 1294437)) (node (lf 97318524477583) (lf 7852433491) (lf 16980549821) (lf 1572931)))) (node (node (node (node (lf 1543626759) (lf 1876163) (lf 1543626759) (lf 1543626759)) (lf 106114751766673) (lf 118761685926086) (lf 3178789)) (node (lf 14027202705) (lf 68723570745373) (lf 1585320401323098192) (lf 3457383)) (node (lf 120407060603019) (lf 14564335817) (lf 1630362445917470794) (lf 10939990040)) (node (lf 127005875364007) (lf 53331750395921) (lf 68727597867093) (lf 15033172003))) (node (node (node (lf 900812294652502150) (lf 131955220676686) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852171315) (lf 66526426767385) (lf 3547567)) (node (lf 7748434236364146507923) (lf 614467) (lf 8929260084949279064226) (lf 3441009)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 68727060930637) (lf 10604478492)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 66528306077785) (lf 1597614))) (node (node (node (lf 42333143965709) (lf 126458467762266) (lf 42333143965709) (lf 42333143965709)) (lf 828762948696850582) (lf 1558296054712647754) (lf 3440975)) (node (lf 118209782161559) (lf 1876181) (lf 128108608643271) (lf 3506553)) (node (lf 12953297049) (lf 7315628109) (lf 62129722695729) (lf 138548935098396)) (node (lf 7315365933) (lf 133605092925651) (lf 2072795) (lf 13825917006))) (node (node (node (lf 96217938911367) (lf 16913309820) (lf 96217938911367) (lf 96217938911367)) (lf 101717107875993) (lf 68725718605853) (lf 3473755)) (node (lf 10330573028832560988168) (lf 127008023044231) (lf 66528037642281) (lf 11678122000)) (node (lf 1859747) (lf 1504246261309063182) (lf 1666395641519816754) (lf 16107421808)) (node (lf 96768768688270) (lf 14832804051) (lf 3187075) (lf 14631305306)))) (node (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 1777753) (lf 3326245)) (node (lf 5570256915) (lf 139101174472877) (lf 1585320401323098192) (lf 3309929)) (node (lf 981871590655615122) (lf 1663051) (lf 15906726091) (lf 13087473688)) (node (lf 3825541159) (lf 62127843385361) (lf 139104933028083) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 119861129461846) (lf 9597722763) (lf 9597722763)) (lf 7852171285) (lf 123709622509769) (lf 3260741)) (node (lf 46731190542357) (lf 1663171) (lf 893029) (lf 3359091)) (node (lf 87421577519247) (lf 129207314800843) (lf 110016824868412175078228012) (lf 12215091228)) (node (lf 1400875) (lf 1728595) (lf 1693419988130136120) (lf 15033811040))) (node (node (node (lf 918820095555379338) (lf 15033213024) (lf 918820095555379338) (lf 918820095555379338)) (lf 101167352037526) (lf 14832853203) (lf 3162451)) (node (lf 100615985488007) (lf 56630151028807) (lf 127558852821190) (lf 3375485)) (node (lf 12953264273) (lf 15906480331) (lf 1657386792259289136) (lf 1491102)) (node (lf 11611234445) (lf 120410953375891) (lf 138554707362010) (lf 1491045))) (node (node (node (lf 7600770206283894702214) (lf 136354877866086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 136902151184553) (lf 53332555702301) (lf 3408225)) (node (lf 14563877015) (lf 8486466157489704943750) (lf 136904835915977) (lf 113259361976336)) (node (lf 1417385) (lf 114912858267791) (lf 16443662547) (lf 1425443)) (node (lf 62125695672337) (lf 16443449557) (lf 3326211) (lf 15436611686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa446c3dd082d 0xe3c1ba488f897e 0xad415d84ce9123 0x5a40b784d09127) (w 0x225e18b82d8912b 0x22661c3830f0705 0x21aa44dc6ed0d21 0x1caa44ec86309d2)) (q (w 0x10d4397489f886a 0xe0a397c88510ce 0x218a442c06f074e 0x1b4244fc87f113e) (w 0x1b4c35b48a18da6 0x22962af88a38da2 0x137a453c31708a5 0x111416c48a98966))) (q (q (w 0x1b443698680888b 0x16fc456c49d1157 0x22c627485ba915f 0x1c22459c89b0d99) (w 0x1bca45ac87b0742 0x19ec30e48b78742 0x22e616481790c82 0x135434bc6070d2d)) (q (w 0x22f61ae88969177 0x1b5a45fc6ed0d65 0x1b2c35648c18c12 0x14fe164853f0c7a) (w 0x127231ec8a51161 0x1b6c31546ad8742 0x8a60bc82290c2e 0x142a315c0e30281)))) (q (q (q (w 0x15a2452c31309b6 0xda461c56d06ca 0xc5c20d401b8036 0x22fc34848c5861e) (w 0x134c463c5590d23 0x156a464c52d09d2 0x13a42e088cb9146 0xe9416c48cd8a5a)) (q (w 0x15a2467c30f05f6 0x122440448d18412 0x15a2244c7f70ff2 0x1b8c33f48d389f6) (w 0x235e24d88d58dc2 0x203e40787930029 0x23663d8807d0fad 0x1e1446dc0710029))) (q (q (w 0x237e3d888dd8faa 0x1ebc41488db0f9d 0x183630686de91b7 0xa863b082a10ef9) (w 0x1962470c6870d09 0x1a1c32d46598d76 0x19c637686708cb7 0x1e5400a48e38cfa)) (q (w 0x19c436f47959022 0x1ebc41480149023 0x1fc43c480149053 0x1e6440a80148f13) (w 0x205624d876c8f33 0xb62472c2f10701 0x1112247c48f0916 0x65c0fa443d887a))))) (q (q (q (q (w 0x1ef403e882c888b 0x20bc03e87be91cf 0x484005811e91d3 0x4861d182d8823f) (w 0x52475c7fd0fe6 0x23042df479b8f36 0x19ae369866a9183 0x52476c6ed0ccd)) (q (w 0x19ba3c2c7d50f0a 0x19ac32b48c19182 0x23c6476867c91df 0x1b82479c49b081a) (w 0x6cc0c448f58dc6 0x1e2408d87f691ef 0x23e61df80b308b2 0x182630486850935))) (q (q (w 0x1f3c47dc2050311 0x1f3a3d7c8770f5e 0x6223d7c7af0416 0xb223c9c8450f26) (w 0x180430f48778c72 0x199c206460182f2 0x23ee10588fa8c3f 0x174426485a311ed)) (q (w 0x1ee247bc1710b9e 0x98247ec07300e2 0x107247fc17102ea 0x502480c2bd0582) (w 0x84c159490380fa 0x18363068652920b 0x194a483c1190029 0x242e33e89098dda)))) (q (q (q (w 0x1b8c339490d86f2 0x1164334c6690ce7 0x1f3c1098886921f 0x244634b866c910f) (w 0x2456206891389a6 0x96248bc2bd05f9 0x1b4c32b4919848a 0x247647783789237)) (q (w 0x7ea48fc19709c5 0xbf40278921832e 0x248e03a83850706 0x249643e83c710ad) (w 0x249e3fb83c71009 0x24a615e82c309c9 0x8242b581e103e9 0x1764493492b875a))) (q (q (w 0x13a426949278bba 0x24be3b98777125b 0x13a449786910abd 0x52497c7730eee) (w 0x523c0c7810f6e 0x103247fc90111fe 0x24763fa87f3123a 0x1e3e405878f0029)) (q (w 0x202e3bc84ab0ee9 0x30a498c4ab10c9 0x24bc3bd40c3848e 0x15262a48528925f) (w 0xa8e24882a3026d 0x142a0cdc1710335 0x12462b585690632 0x24ce12485810461)))))) (q (q (q (q (q (w 0x24d60c7820b03f1 0x24de26284c90b99 0x24e618b831b0ad9 0xe1c18b835d0779) (w 0x181c35c493b870a 0x21b423b88528c0f 0xd942a9493d8e9a 0xb4c1de4553898e)) (q (w 0x1bb4351493f859e 0x228e45185c09283 0xe124a1c89d0ab2 0x60c140494585ea) (w 0x1b4c361428182fe 0x1a8e45f86a28d87 0x146a35fc6ed0d7d 0x1b9228dc55d0d46))) (q (q (w 0x181636885e90c0a 0x1b3a2a8c4c70aa1 0x1b6c2fa46a391ea 0x5e400086170da3) (w 0x251e2c785be917f 0x1b024a4c58d0ef5 0x1b8c349494b8dc6 0x25243be46c18d82)) (q (w 0x17dc2fa80009293 0x17de18789168beb 0xe124a6c8f50d69 0x4643cc494f804e) (w 0x17de2fb838292a3 0x25561a08953870e 0xaca4abc1db0399 0xeac16c49598556)))) (q (q (q (w 0x182e305863292b7 0x1204319c2930bd1 0x257e063814092bb 0x12de0bb84c3096d) (w 0x127e24f88ab0b81 0x16ba451c8a30abd 0x84c3bb496187fe 0x1aa635d86a892c7)) (q (w 0x25960ee81e303ed 0x7ea4b3c1ad03ed 0x1b8c35249698096 0xf961fc83e48d4b) (w 0x159a2b1c5630a9d 0x1b6c32f44fd89fa 0x13a424f465f8c72 0x1b6c325449f8742))) (q (q (w 0x216c41389068c97 0x25ae1d684a6920f 0x1e603c807d0f01 0x17aa4b6c4e70b81) (w 0x10e416c496f8a5a 0x25c620e841905da 0x106a4b9c5890bbd 0x106a4bac43f05da)) (q (w 0xfd41fb84a706fa 0x25d64ba897105b2 0x15724bbc3850fe5 0x1b4c34a49798a5a) (w 0x66c0d7825a92f7 0x25fe178838692fb 0x1fcc3f883a911d5 0x2606022838291d7))))) (q (q (q (q (w 0x129a4c1c48705b1 0x10724c2c439090a 0xb624c3c0250052 0xd8c462841907fa) (w 0x262e03e83829313 0x201a4c6c4ab1175 0x172c403498f8ba2 0x142a4c8c58b0b1a)) (q (w 0x264e2b3856b036e 0x10fe21c843f05b1 0xb624cac2f30839 0x92c2d84997889a) (w 0x260a4ccc5cb0ba2 0x1b843194983890a 0x175440446038c06 0x7ca4cec8011337))) (q (q (w 0x139c2e8499f83ba 0x173c0dd85089343 0x6dc2e849a38b96 0x7ec0e28223036a) (w 0x7240fd49a583f2 0x4861d48120934f 0x9821d4c07d070d 0x1c5c00a497d92fa)) (q (w 0x1b4431c47178e3e 0xbc368c2c90002 0x3dc05f80bb0066 0xecc16c471f81ea) (w 0x20fc08887489353 0x26b623b85ea9357 0xbe225ac4c30969 0x1a1c35e49af8622)))) (q (q (q (w 0x26ce19f83809363 0x23ea4dac21103ed 0x8ac12d49b784d6 0x23ee47d89b71373) (w 0xc4c0dd82750a19 0x65c270825909ca 0xc8419586d0936f 0xc6418784e29377)) (q (w 0x129c0ad83b6937b 0xda0adc2d3059e 0x760dc801d062a 0xde20688f10939) (w 0x6e61e483c10da1 0x26a2478c449132d 0x153416c49978762 0xf9a4d4c9390ad2))) (q (q (w 0x17024dfc5dd0bb2 0x22b62748435115a 0x116a4e0c2f10839 0x259c0fd49c388de) (w 0x2606026898092cf 0x271622c88e30931 0x133a4d8c9b10d09 0x12624e3c68d0962)) (q (w 0x272637086e30cfe 0x1bda30fc6ed0c3d 0x190c16449cb82a2 0x273601484e08c87) (w 0x13a426788b30b81 0x231e46384ce939f 0x19ba348c691099d 0x31c206466f8d0e))))))) (q (q (q (q (q (q (w 0x274e149873c93a3 0x275620b80270831 0xe024ebc2e30f71 0x17aa4ecc3830046) (w 0x105a370c6e30dc2 0x126a4edc9d505f6 0x276417e49dd871e 0x110425342fd8702)) (q (w 0x1d740aa87b293b3 0x2786471849a93bf 0x235c2f549e388b2 0x1aec341849a93cb) (w 0x1a0c24e49e78d72 0x156435cc6b90d76 0xda41b284a693d3 0x27ae1fc89a286d3))) (q (q (w 0xb2434586db0c71 0x14040c984e08c73 0x27b64a685e48a03 0x19ec4e349ef8ab2) (w 0x40dc85fd09d6 0x103419583c9002e 0x199c44883790812 0x1a1c37686990ca6)) (q (w 0xb8c24b86850cfa 0x6cc2844653871e 0x190632082c88ccf 0x16ea29fc1d50a7d) (w 0x11044ed46859156 0xddc485849a8ddb 0x197e32f82c8938f 0x19e2486c90d0939)))) (q (q (q (w 0x246c34a46798d0e 0x246e17183748d2b 0x13424f8c2f1082d 0xb6c1bc49f38316) (w 0x27de13a85ce93eb 0x6a25bc2c3096d 0x29c061401b8362 0x30e0bb84b4814f)) (q (w 0xf8a0d8c1750461 0x13242d742318582 0x12d626485b087c7 0xbfa25cc1770971) (w 0xaf417c42ff857a 0xf9e16083e685f3 0x7320e5c1730395 0xafc1a441cd82e6))) (q (q (w 0xfa616083e88693 0x22920cec1710339 0xaf417d45af898a 0x16c626485b285f7) (w 0xd320e7c173039d 0x131c2a7434d857e 0xd2e15f834a8a9f 0x22f21a3c2bf068d)) (q (w 0x131428345b3857e 0x142626285088a0f 0x142a286c4c50a19 0x5d4499450b898a) (w 0x1ce0398078914b 0x258203cc2c107c9 0x5cc4ab43e58992 0x22f615e89ae8993))))) (q (q (q (q (w 0x70a499c2c1137d 0x13042ce416b82d6 0xbae15a82ea8387 0xcc2199c2b70665) (w 0x12f427c4331856e 0x166e260859a89f3 0x14f20b4c1690319 0xae41e9418d897e)) (q (w 0xf3e15c83ce87a7 0x12ba1e8c2b907a1 0x5bc25644af82de 0x12c60b784b0895b) (w 0x158a02ec05d0545 0x1c44d342a3898e 0x158e15e88ce8a7b 0x8a22cec7ab120d))) (q (q (w 0x24044c4416d82da 0x233e00888fa8453 0x248a0adc48d02b5 0x24044b8448d801e) (w 0xade15b89ba91f7 0x25d20dcc2b90371 0x1c44d242b99202 0x17f62fe8000920f)) (q (w 0x22ffc5ff0001 0x17ec00045f98bf2 0x17ee30b81788003 0x5e230bc61902f1) (w 0x18740bc46198c36 0x6ae31281aa82f3 0x90230dc62d0481 0x18ec16442418c5e)))) (q (q (q (w 0xb2631f82c88c3b 0xc32312c6490619 0x19441ad430d8c8e 0x1b8c33283f286b7) (w 0xc36369830c87e7 0x18920d5c6bb0355 0x1a1c1ad46258d0e 0x183e31b860e86b7)) (q (w 0x1852309c6370c25 0x18dc12046158c6e 0x18b636d868a8483 0x1882317c6db0c89) (w 0x1b6c31346218db6 0x17e636e85f88c4f 0x187230bc6dd0c2d 0x1b2c30c461d8dba))) (q (q (w 0x635880008c33 0x17f2164c6b10591 0x19ec32045fd8cf6 0x17fe31a85fe8c6f) (w 0x520b8c1710029 0x5dc00a417d82fa 0x5ce0b9801482ef 0x520bac1750029)) (q (w 0x1d6c00a417b82f6 0x18ee3cf80148c6b 0x5231fc7a70029 0x1cec00a46418f4a) (w 0x191e3d580148c8b 0x52324c7a10029 0x1c0c440158dea 0x360068188800f)))))) (q (q (q (q (q (w 0x622008c0110311 0xaec25741898f16 0x12b615d84ac895f 0x12ba258c2bb0961) (w 0x12ec25644af8976 0x12c625d84b0895b 0x30a328c8170f35 0x130c25c46658586)) (q (w 0x16be0d985ae8973 0x6220bbc2c302ed 0xd941514189902e 0x18d63b286348547) (w 0x18fa31dc81b0c75 0x2084320463f9046 0x19163a286448c83 0x1922323c8270c8d))) (q (q (w 0x1bf400a4649903a 0x1236001848c802b 0xe0233dc10911f1 0xca448d468785b6) (w 0x19ce33986548d17 0x7940bf850b0ad9 0x1ec2358c9930aa2 0x1ec235dc7b304ea)) (q (w 0x5d2365c75d01c6 0x22e2369c00d000e 0xbf236dc4ef09e2 0x23bc1bd4335866a) (w 0xe04024834c8dbb 0x7942a846e3870a 0x116a37ac5670ada 0x4442f586fd9022)))) (q (q (q (w 0x270239dc29308ee 0x2bc1184745877e 0x1e2e4a685e68eb7 0x1c3c0479b8aba) (w 0x96a3cfc00d0022 0x1e9611787a181b2 0xefc20547a784ea 0x205e17b841c8f57)) (q (w 0x195a40dc94d0ab1 0x20762ba86c38d86 0x208603482e706f1 0x1a4a1e6c3cd056d) (w 0x204422c482391ea 0x1164334840a9023 0x23e633c86bc904f 0xa4c08888110bd1))) (q (q (w 0x246e32c837a9023 0xc491c9170709 0x15142b549578092 0x37c06c878092c3) (w 0x25d627b88b892e3 0x5c24c4c2630565 0x18142df49a58042 0x1a7e31b869e8c0b)) (q (w 0x19b24d7c8ef0811 0x12ac20485170d52 0x26ee1e3832905c6 0x22e2408c4771021) (w 0x1e024dfc5390a6e 0x15623c0c11b0232 0x15142b449f98a5a 0x27f62c585ce93f7))))) (q (q (q (q (w 0x1e7a4ffc2750ba1 0x197c1e8479f8f86 0x280606a84188cbf 0x280e16d83bf082d) (w 0x106c20b80af07cd 0x1f1c2ea87ce940b 0x28262568576940f 0xf42505c5d50f8d)) (q (w 0xc642b443d18cc2 0x35420d4a0d8ad6 0x283e2ec87c681ab 0x1f2a508c21f0ad9) (w 0x238424c4a138bb2 0x285e0b484d4942b 0xdd401e80170bfd 0x175c3de45ff86f2))) (q (q (w 0xf4c2ff86629433 0xf4e204840d013a 0x15dc2ba80a1079d 0xdd401e83328143) (w 0x39440b433386f2 0x157c1ab853e879f 0x106a29fc4e90ab2 0x1804350466385b6)) (q (w 0x205e4e485e88d43 0x13824e4c0a7020d 0x106a50dc4e50626 0x2c412d42f785ee) (w 0x287e1718408943b 0x2886167830f1409 0x288e16782ef1409 0xaca34fc69f09f1)))) (q (q (q (w 0x23542f54a2584ea 0x120414989e491ab 0x97c12181b093cb 0x1944fa4a2784c2) (w 0x16ca4fac1410836 0x10ec16c4a2987ea 0x39417b4a2b8886 0x113c22582d885ef)) (q (w 0x28b62008998889f 0xd8e1fe8363112d 0x225e2d4826f0b99 0x28be16783191331) (w 0x1742518c26f0b9d 0x60425a4a3384f2 0xe243044a358a12 0xe2425346098dd2))) (q (q (w 0xf361e283cc946f 0x238e24c88e308b5 0x287a51cc3890ad9 0x168c5184a1f878e) (w 0x27e61c789f89463 0x17ea31cc6390961 0x1a1a51dc4b10c5a 0x19c42048457063e)) (q (w 0xbc426f468791da 0xe0418882fc947b 0x21dc3258330947f 0x29064d8855c8c97) (w 0x290e16782ed1409 0x1262522c58d0bd1 0xa6c3cf48ab9156 0xf1c3434a47853e)))))))) (q (q (q (q (q (q (q (w 0x29260ac873c8d0f 0x166e31b86c90b35 0xe0a525c4e709c5 0x37420c4a4d8686) (w 0xd7c2b34a4f87c2 0x256e1d2895a94a3 0x1b8a529c21d0f3d 0x51c39e4a5585da)) (q (w 0x1b8c18986f494af 0xeac16685db0bb2 0x296e16d840c94b3 0x297605980ab1381) (w 0x1562342c6850939 0x26c42af4a5f8c0e 0x298e1e3840a94c3 0x102206ac43d01a9))) (q (q (w 0x19a42074a65878e 0x44422c445788ae 0x1f2a534c67914cf 0x8645294a6b8ba6) (w 0x29b61d188f094a7 0x15cc195816b0515 0x17ec22c845b0c4e 0x1cf42ca82010222)) (q (w 0x5440a385e90dee 0x1ef43e5875d08de 0x1f1c0ea85dd0bb2 0x23d44fc855f0ab2) (w 0x19fc30586710c0e 0x1274344867d0d06 0x29be3bf87c1071e 0xcdc12f88e50ccd)))) (q (q (q (w 0x1eec3d88a2b0d96 0x1f1c2ec87cb0d0e 0x19fc47a85eb0a5a 0x1edc23784990cfa) (w 0xc6c20f87c90f86 0xe844f246878b92 0x51c37b873d11cb 0x1f1c3ae852d02a2)) (q (w 0x7f41594a718bba 0xe3c537855f051a 0x11bc24c86830c0e 0x2922537ca710f7a) (w 0xe842f186f70c66 0xacc0fe855f0ab6 0x14c1984a49851a 0x180422d812f0c9e))) (q (q (w 0x1bdc39e82010222 0x1d742ca8151028e 0x157c3e385d90f96 0xe2429685390a6e) (w 0x292434385eb0bd2 0x181c47a8a6f0f72 0x1a0c33f86150ce2 0x11bc24c86890cfa)) (q (w 0x1dfc3e08a710f7a 0x1724273841f0f92 0x1a1e0a3875c8b2b 0x235624088d50931) (w 0x16563df85950f9d 0x14b42c68a130f8d 0x19fc47a85eb0bd2 0x1a1c39e84810932))))) (q (q (q (q (w 0x6dc0dd82b3051a 0x1f3c3e487cd0a1a 0x165418d841f0f7e 0x17342c586328b2b) (w 0x29261ff84b48c67 0x29061d08a410d59 0x126433f88f50c65 0x1f3c343873d0902)) (q (w 0x120440b4633883e 0xa34343873d102f 0x165431987be94df 0x180c33f45958d76) (w 0x1a1c39e84810932 0x18ce530849c8c07 0x29ce301858d1425 0xa5c45c4a75883e))) (q (q (w 0xe541cd84f70b2e 0x15742ad85e50bd6 0x1a0c33f860711ea 0x1e7c24082330932) (w 0x86c0ac82170e7a 0x1ed43e08a410dee 0x1f1a10dc1fd0efe 0x86c14bc52d14ea)) (q (w 0x1f3420f87bf0566 0xe6e274863c8437 0x19fc47a82970bd5 0x1a1c39e84810932) (w 0x107c3df821b051a 0x1634301421b8f9a 0x86e10d87c8852f 0x180425781c10a31)))) (q (q (q (w 0x165c43b86430c5a 0x13dc27a83950b32 0x22842ad855d0b7e 0x1a0c34089410c0e) (w 0x1dfc3da87c10cfa 0x17aa0e0c8cd0a5a 0x16642cb89bf0526 0x17042df84f709ea)) (q (w 0x19fc34088f51142 0x1a1c39e84810932 0x107c3bf87b50f82 0x155c2e0439584c6) (w 0xe5410d44af8bd6 0x1f3c3e485950f9a 0x165c4df421b8f7e 0x8d450443958b32))) (q (q (w 0x14b443b89bf0c5a 0x179c23c847d09ea 0x17a42df85bb1162 0x23d433e86bf0b1a) (w 0x8d634088a10cfe 0x13dc23cc2670b81 0xe844d0855e88fb 0x181c3ae81510dee)) (q (w 0xacc0fe84990d06 0x155c53987cc8aaf 0x1bdc520852d0f8e 0xacc0fe875d02a2) (w 0x1f3c3df821b0f92 0x1f2c2968a0e8aaf 0x162c2e787cd052e 0x155c1468a6f0bd6)))))) (q (q (q (q (q (w 0x1f2424c867f11ea 0xa5e3e787bf0436 0x174430384e70abd 0x1bdc1d0849b0d06) (w 0x155e0fe875d02a2 0x16dc4df82950bd1 0x23d42af855d09ee 0x126c341867f0c0e)) (q (w 0x57c39e86f70742 0x10c421a871902ae 0x7f42ab87cd0856 0x1dfc3da87c10566) (w 0x16564fe85e88aaf 0xe8437b81510eb9 0x165437488e10936 0x1d722abc557051a))) (q (q (w 0x10d438c8595829a 0x1f2414b85570f9a 0x86e3e787bf0436 0x86c2378a710f79) (w 0x86e3df87cf0f92 0x1f2c2ec81c10f8d 0x1a0445085bf0b1a 0x23d445084ae8383)) (q (w 0x70633f86810382 0x12640e0868713a5 0x1f3413187cf0f92 0x7063df821b0d76) (w 0x70424086870e79 0x1f320e0c7cf0f7e 0x1c640e084350d76 0x7063df821b0b2a)))) (q (q (q (w 0x86e01280af02e1 0x26fa14bc90906f1 0x2212257c4f509ee 0x343c24557866e) (w 0x1be22cac7e10022 0x17543f245e58722 0x147e28f85668c07 0x165231ec4711389)) (q (w 0x17543f64595800e 0x221624e87dc8d0f 0x1e12466c52703ed 0x268620e80e101b6) (w 0x33e08c80cf0281 0x7ea4e9c5dd0fc9 0x125a4fec967033a 0xf1c4874a0988de))) (q (q (w 0x13240fd490f94ca 0x7340fa4a0f83f2 0x29c6290856a94df 0x22842dd4a7383ea) (w 0x29de03e838494eb 0xd323adc3f50eb5 0x15a43f34a7986ba 0xb8c36e8a1e94f7)) (q (w 0x117433484088dbb 0x242e48583768cd3 0xcc24e830d0d01 0x16563f0859494fb) (w 0x22ce2e088b309a5 0x6cc0ce4a7f89d2 0x126c240873e9503 0x6440fa4a83828e))))) (q (q (q (q (w 0x1be41c887dc950b 0x236403685e4950f 0x189c0b545e58f62 0x15cc0c6828b0d56) (w 0x17a40ec83590076 0x23d4097845b0bd6 0x19fc30a860b0ce2 0x271424c86890cfa)) (q (w 0x17643f482930222 0x17543f685dd0fb6 0x235c2f4403b8fca 0x1204149858d02d7) (w 0x7661fc83e2831b 0xe2c1ba83510ab1 0x226c35986990cb6 0xf8e0c581fa8717))) (q (q (w 0x11aa313c2930e6d 0xe041c38363008a 0x28b42e543638682 0x266451a89a28d57) (w 0x1b06360857491af 0x157230cc6190c99 0x86c20d464d8a56 0x177425c421b882e)) (q (w 0x7c0ba49a389ca 0x8242484a2d815a 0x15940fb4a3582fe 0x2a2e46183b49513) (w 0x502546c2130ada 0x283a547c0db0232 0x2b40ba4a918bba 0x6740bf81cc9527)))) (q (q (q (w 0xea254aca0f13fa 0x12c54a446988d2 0x29e41c249fd93fa 0x9d40b34a798752) (w 0x2a661588166952f 0x12c5074a9b84f6 0x28a420d4a9d83f6 0x26541d48a29870a)) (q (w 0xc4417d42f385e6 0x2a8620e8419153f 0x25ba551c1ff02f1 0xa4c4bc8481129a) (w 0x2a961a5846a929b 0x97a553c195141d 0x5c40fd4aa9832e 0xafc1d44aab82e6))) (q (q (w 0x38417942bd857a 0x26454b42f380fa 0xd84082801d08a6 0xd34264825b05a6) (w 0xbb41be8527152a 0x2a560828a9886c3 0xea254bc21302cd 0x6bc027819d05e2)) (q (w 0x2a6603e81f903ee 0x158c4c9835f0705 0x264e274885a8ac7 0x6c24a8c11b12a1) (w 0x2ab6130825f04d6 0x156a557c1b104b5 0x173c273858b0f16 0x24dc43a478b8ba2))))))) (q (q (q (q (q (q (w 0x176425b85289563 0x6ae01881aa9567 0xbc44bf8a291381 0xaec25d88be9453) (w 0x12ee18f851c8577 0x2ad618d83130835 0x176c2338987144d 0x14743528692956f)) (q (w 0x8c54f4ab989aa 0x22e254fc41d0832 0x8c2724abb8b22 0x114c20c40238042) (w 0xb344628a54957b 0x37c06c880e94ab 0xc00580e8957f 0x21244a688509583))) (q (q (w 0x5024a6c5dd0bae 0x37c5494ac3957e 0x179a562c25f04b2 0x6b44ac46a38d46) (w 0x37c0cd818102fe 0x245a4acc25b04b2 0x10d430243ab8756 0xc4c48b4ac78b1a)) (q (w 0x2b2e25285d09593 0x22fe0298055117d 0x43608680bb0259 0x1bfa566c2e306f1) (w 0xe4c2af4acf871e 0x27a61c789e895a3 0x242e1c7890b0939 0x4d625381350925)))) (q (q (q (w 0x11c4569c9e108b5 0x82c102800695ab 0x82c10286d295af 0x116c339837695b3) (w 0x7d2339c3290726 0x34003817302e2 0x108c4e24adb8312 0x7d402289a495bb)) (q (w 0xf1c4e249a583ee 0x9cc0a6875e95bf 0x2b6e0088ada84e7 0xfde23083f707cd) (w 0x1dc4003800d0c69 0x25ba570c7710022 0x16f237ec3290dfa 0x443c446a38d46))) (q (q (w 0x2b8e3fe8007001a 0x1a8a572c2091349 0x1d82351c52d09d2 0x1dc3c44ae784e6) (w 0x15b41b2855095d3 0xe4456a4aeb8ad2 0x9cc3e84aed8652 0x7d40f0849095df)) (q (w 0x16f427488030412 0x12ac2bb86bf0d9a 0x89411788050b1a 0x2b8c3ff87fd04c6) (w 0x9ec403827704da 0x1ecc130827315de 0x9cc5778ae701a6 0x2ba60388ae895e3))))) (q (q (q (q (w 0x7e40e2807702e5 0x502579c20903ea 0x239437d4af595d2 0x14b40a1814b0e82) (w 0x1fc43d98af31006 0x2bde0a787f891cb 0x9dc5718af111ca 0x9cc5738aef04da)) (q (w 0x1fd433184d284ef 0x19dc21185b70d2e 0x11dc0888459138a 0x53c08287410ff2) (w 0x176c1df87f70286 0x2b9c06982510b12 0x1634402858b0316 0x9cc3ff87d104e6))) (q (q (w 0x16de13b850f0cca 0x1fe4472c11115d9 0x52c0a787410df6 0x9cc5738af18286) (w 0x108c45585be95f3 0x1fe450084770fea 0x50c0a781050e82 0x22ae573827304c6)) (q (w 0x2bee010807d0335 0x13c41cb82951171 0x1b7c2de849b0bd2 0x10c421588a10cfa) (w 0x11644e286750ce2 0x11dc57d81410212 0x1d0437d87f9077e 0x50c0a5814f1156)))) (q (q (q (w 0x1fbc1318af90fe6 0x2b9c06987870ff6 0x6bc1368ae303a2 0x1ffc2db827715de) (w 0x6543d9429584e6 0x33c0a0811b0f12 0x108c3fa40cf81a6 0xa4c1ef8817072f)) (q (w 0x4043a087f9016e 0x2ba408c8143029e 0x1fdc06780210336 0x2bbc0698251052a) (w 0x6bc1398ae70b6e 0x9ec3e840cf84ee 0x9cc0678101900e 0x9de0cb87b2819f))) (q (q (w 0xca44e342958fa2 0x9dc577442b8722 0x1eca13bc0cf04e6 0xa2a218c7f300fa) (w 0x1f4428a8261044a 0xe0c1c4829313ca 0x182c33889c3063e 0x50408486890cfa)) (q (w 0x1eca278c7f30862 0x19d64c085b7941e 0x46c3c482f50055 0x126c27887f70232) (w 0x10c40a086750712 0xbd6240850f0fe6 0x2bb43fb811b0b6d 0xbd40a0850f0212)))))) (q (q (q (q (q (w 0x50c3a0814b0df6 0x12e2278c14f0ff2 0x2ba42728261045e 0x16de3f887d10f66) (w 0x13c4032837905b6 0xe4424d867d1212 0x1bec3fc848105ea 0x53c07e81030e82)) (q (w 0x2b9c13981430296 0x33e13b80cf0a1e 0x1eca07eca1b05f1 0x120457b410384e6) (w 0x27d41cb85be84ef 0x19f434089091142 0x4143fc83910936 0x2b9c1398263029e))) (q (q (w 0x1bec03e87f304ee 0x9cc0818ae700da 0x9dc0a1874084ef 0x201213bc27315ce) (w 0x200413b858d0bb2 0x9cc0808273019e 0x1f42080cae70282 0x6d413bcae304da)) (q (w 0x9cc0fd81f9038e 0x9cc0e3827685eb 0x200c1d0818c84ef 0x9ec57188070412) (w 0x1bec3fc87d104da 0x50c0a5814f0e82 0x9dc0fb85d9100a 0x40c57382f5035e)))) (q (q (q (w 0x33e13980cf1002 0x33a081c3c71021 0x33e57381010276 0x9cc06780d30fa1) (w 0x6bc0fa40cf95ce 0x33c4cd4101836a 0x226c268418d84e6 0x2bd213bc4ab04db)) (q (w 0x16da17acae9153a 0x2b72278c7ff01fa 0x22ec33b4675878e 0x106c33d82db1157) (w 0x11c433a87f51402 0x41408487410ff2 0x2b9c0a08143029e 0x9cc0c688010956))) (q (q (w 0x1f457887f2820b 0x6543ff81050ceb 0x634400818b032e 0x9ec4038ae701a6) (w 0x283a082c2730f66 0x41417a800b0cea 0x175c40287f70f66 0x202457380d30ba6)) (q (w 0x9cc0c68801019e 0x283a067c2730fa2 0xde2082c1fb038e 0x152c51a418d935e) (w 0x9ee1c8890c84e7 0x1be217ac0770281 0xefc4e2442b8856 0xe441d088368ceb))))) (q (q (q (q (w 0x11bc23887568cf7 0x24364f3855e9177 0x266e0c285450921 0x7e21e7c3cf153d) (w 0x17540e049af80ee 0xa5426d81550ad2 0x73c4be81db03c2 0x984059841d0396)) (q (w 0x73e07188ff0162 0xd844e1c93f1315 0x9d40aa849108a6 0x65c17d81eb035e) (w 0x61418880e304c2 0x1104141436183c2 0x6bc1b089c782ce 0xd860c180e304c2))) (q (q (w 0x26414183a71455 0x6140ef836102a2 0x740d789010306 0x9840cb82fb03d6) (w 0x200a1b0c31101c6 0x201c1c483af115a 0x18451587f90132 0x54c38e87fd0ffe)) (q (w 0x262a1d3c1510aae 0x1ff447d84a5066e 0x155e071841902ce 0x55456d82d708a5) (w 0xe9c2ab827504d6 0x7ac17d8361039a 0x240413181cf032e 0x106418881190226)))) (q (q (q (w 0x4ec059841d003a 0x23fc0588261035e 0x158a0e7c0e3019e 0x85454a88fb0872) (w 0x107420c831105f6 0xd8453f880286c3 0x1ff4571826f100e 0x62c08982630ffe)) (q (w 0xb6c20c841f035e 0x9840cb80b3083a 0xd8607182b10162 0xd840c18207138d) (w 0x44c06781f70562 0x10640588261035e 0x38c0e788ff0166 0x1ab4567849c839f))) (q (q (w 0x7045768a0a86c3 0x1ef439e87b90dee 0xed42b687bf074f 0xac40a8845305a6) (w 0x297426d827502aa 0x33c0e7897d052a 0x98408c81130212 0x107420c83110162)) (q (w 0x73e07188ff0166 0x155e54f81970101 0x25f20e7c13b039d 0x1cea2b1c0e3052a) (w 0x174c40088090652 0x12841b7852b1266 0x10fc1fa8741094a 0xfd41f3863d0ff2))))))))) (q (q (q (q (q (q (q (q (w 0xefc0718901083e 0xdbe3fb87410ffa 0x2b8a09ac5d30269 0x81c40384a184de) (w 0x59c31e8099086a 0xc3c1f381350ff2 0x7417d82cd059e 0x1d043fb836f0836)) (q (w 0x42406787f30e3a 0x10408a804d0016 0x6bc0e780450236 0x158c0cb8aa1077e) (w 0x48200ec0e304a2 0x60c0c2828313d6 0x12941d684190446 0x22644d2809702ce))) (q (q (w 0x158c0cb801d1302 0x12c0058901019e 0x73c0228115009a 0x7612881af01c6) (w 0xed457282f112f9 0xb5c169893f001a 0xeea09ac04b0016 0x66a16bc97f1516)) (q (w 0x106c2d782d703ee 0xfd422942d7918a 0x27a216bc8c505ae 0x1d4c3a3836f89d2) (w 0x215a2b1c7550ea2 0x216c416885906de 0x1cf21b7c5630c7a 0x7dc3df87bd0c7a)))) (q (q (q (w 0x46c08a8109083e 0x27ae022804b077e 0x1efc4bf856d074d 0x55408483a792fa) (w 0x38c20d85af02a2 0x13a41c7883a94bb 0x1a5c33e84d30936 0x2a2e22c86770ce2)) (q (w 0x2a563aa84350e25 0x2972545c4711515 0x33c16b89eb03ee 0x46c08a804d0096) (w 0x55413a8251035e 0x11400e81510562 0x2a8216bc0e3039e 0x27ae07181971316))) (q (q (w 0x16bc2298135074e 0xb5c20c841d0622 0x9ac0aa82b102a2 0x6bc128801d04ea) (w 0x1340848901019e 0x73c022811b022a 0x2bb43e3401d81c6 0x1cf43dc86f7026b)) (q (w 0x1efc08485d90f7a 0x74513811b022a 0x73c3d981510016 0xe244f242d781c6) (w 0x1f242a589810f9e 0x11c421a852b093e 0x1c6437b87c503d2 0x1e7c3e687bd0e7a))))) (q (q (q (q (w 0x5543df82d712fe 0x9c41588151055a 0x33c13187b304ea 0x10408a804d0096) (w 0x90c0e780450236 0x7ec071801d04c2 0x73c022804b003a 0x172c2f68998803b)) (q (w 0xbec5108ab5094e 0xa0c0b389c70836 0x73e1c988ac8083 0x15b216bcab50a15) (w 0x175440043a7932e 0x11bc26a88090956 0x51c40287f70ffe 0x11c44c984d2893f))) (q (q (w 0x15b454a889f0e5e 0x126c24f816704ea 0x195c484897b0cfa 0x33c1c8827b13ea) (w 0xf7c527862b00ca 0x9840c5841b05b6 0x127e0718419016a 0xe4c269869513e9)) (q (w 0x15b4435886709d2 0x127c43187f904ea 0x9840c5841b05b6 0x127e0718419016a) (w 0x19ec41d88ad106d 0x20cc47482750ada 0x98c24f87f30e42 0x2a2a24fc62b019e)))) (q (q (q (w 0x15b4378870b0222 0x1c0c384814704ea 0x2ad424f86fb0e0a 0x65c0f782fb1442) (w 0x2d416d82610316 0x106c52783bf07be 0x23fc03e806d0832 0x127e071862b00e2)) (q (w 0x1c0c44fc1110c79 0x177a4c9c3bf07be 0xd2e2f9834b08d6 0x71c16983ff07fa) (w 0x7d4229822f03c2 0x10742ab831104c2 0xab437880111326 0x9d413582710562))) (q (q (w 0x1bec3828707028e 0x23fc03e806d019e 0x107c071862b00e2 0xd2a4c9c01d093e) (w 0xb4c1fe81e1038e 0xf94229801103ea 0x9d413882b1055a 0xc4413d87f31062)) (q (w 0x8bc05a841d05b6 0x33c0cb82610486 0x73c392434b883e 0x216c473885910ae) (w 0x14ac1b785630222 0x15b402f801103d2 0x98c0a3826b055a 0x24e4401436f819e)))))) (q (q (q (q (q (w 0x1fcc3ff8807039e 0xb34168836f0e3a 0x98c22982d7114e 0xf7c1df841f019e) (w 0x2d413081af07b2 0xdbe071862b153e 0x242c2ef831f0a91 0x26a416c880300ba)) (q (w 0x59c3fe87f315c6 0x9d413785c90886 0x6bc0f881ef06de 0x2d405484b704c2) (w 0x2a7c1ef83e107b2 0x19448080cf0696 0x1c403e806d01c6 0x250a02ec41f0c56))) (q (q (w 0x7a4433852b0726 0xb340f8805f0ada 0x2d422988a704c2 0x98c54f82d707b2) (w 0x21ac417841f019e 0x2184135801104ea 0xed42b5405f84e2 0x114c28680a985a6)) (q (w 0x107425c831109c2 0x8bc05a81e1038e 0x17c0cb826103ea 0x9c415882ad0022) (w 0x1fe40a3827504d6 0x127c4c9805d10c2 0x1f40368901019e 0x74315807111fe)))) (q (q (q (w 0x14940e6405d81c6 0x6d40dd8a8509c2 0x984121828302fe 0x11dc29f405f832e) (w 0x116419482df08e6 0x19c4303837706f2 0x170436686d51212 0xe9c401839309d2)) (q (w 0x4440d781ef05ae 0xf7c05a87f704c2 0x17c54f87ff077e 0x107c21c8441100e) (w 0x19448080cf04c6 0x1fec3f787fd00e2 0x1b437d807d0fe6 0x5240aa87410c56))) (q (q (w 0x1a5c269434b81c6 0x200c22c84e90cee 0x1ff425383a708da 0x9bc020436f8222) (w 0x288455a836f100e 0x65c0f787ff05f6 0x1fdc130818b035e 0xf7c1ec80b505b6)) (q (w 0x106420d8a4f077e 0x5543fe87410696 0x1c447f805d0292 0x2404067806d00fa) (w 0x106071801d0c56 0x1c643df8435113d 0x1763e687bd0e7a 0x1721a5c43504f5))))) (q (q (q (q (w 0x2d40d8836f87ba 0xd2c47e43d9877e 0x1f3438c86f70f7e 0xf644be82f10102) (w 0x38c20c841b05b6 0xefc02e434b80ca 0xf6603989c107be 0x11f419189471575)) (q (w 0xf743e487c70f96 0x1742a58547060a 0x1f3c1bb85c10b7e 0x279448488a1077e) (w 0x14ac33e8681083a 0x9ec0f4849d05b6 0x1ee401f80470722 0x1f0403282630102))) (q (q (w 0x1cf43e6877f0f6a 0x1efc37b80cf0e32 0xe84456403f83a2 0x15b41f0c7c90103) (w 0x1f1405a841d06fe 0x1cc1ec897d05ae 0x1c6437b87bf007e 0x33c131879f0f9a)) (q (w 0x9c4135827501c6 0x544156834b083e 0x9d413581550562 0x18ac02087b3028e) (w 0x98200ec0cf003a 0x1ecc14181950486 0x26bc3d9403f819e 0x10613881b5035e)))) (q (q (q (w 0x48a1a5c3bf06dd 0x26541e78141156e 0x55415889af0696 0x2ab400180cf028e) (w 0x140718041007e 0xf843df436f803a 0x1f3438c86f70f8a 0x51c233805c879f)) (q (w 0x261c0a08155077e 0xfc1b781950042 0x7402080e3019e 0x1dc0828ae280bb) (w 0x9d413787b3032a 0x74001804100ba 0x1c44b48140803b 0xdbe03b88dc80bb))) (q (q (w 0xdbc3e882b103f1 0x2c08243d9803a 0x12e42c280b687c3 0x10ec2e484e1018a) (w 0x4c00284191542 0x1f5c21587dc87cb 0x11c439f43fd8fca 0xf7c3ed83fd0fba)) (q (w 0x19403e813b07ca 0x51c0a8815507c2 0x1f4413e80cf038e 0x7d41ec80db003a) (w 0x9f413f8595040a 0x9ea1ecc01d0fa2 0x106420e841f05b6 0x44423889e287c3))))))) (q (q (q (q (q (q (w 0xf841df83df0fb6 0x55439f87dd0bca 0x19406d87d1028e 0x1b437c83e191b2) (w 0xdbc0fb43e583ee 0x165410283e587ca 0x743e8827d04fe 0x504233812287fb)) (q (w 0x10ae0b98025130e 0x28a421cc8e50fad 0x36c547819d0fb6 0x1be43ee842b000a) (w 0x51c0a881550e7e 0x7140f881c70fca 0x1f843ea859507fa 0x743e8827d04fe))) (q (q (w 0x7da06dc6bb07b2 0xf8446f41f180ee 0xac40f881f707b3 0x1ec43e881510df2) (w 0xf6437c41f1803a 0x2b1a1ecc7d102a2 0x1fb43f482930902 0x29ea1fec5d70bb6)) (q (w 0x16642f5852b095e 0x1e0c3ef87d30526 0x2a6421c442b89ce 0x17540e687e50006) (w 0x16fc1f7842b0fda 0x1a0447a88a10b82 0x11c431e84990cfe 0xa041fe87db0222)))) (q (q (q (w 0x10d40a3873f0562 0x54437c81550fba 0x36c3f587b10fa2 0x98c00e80cf0e36) (w 0x18dc55140db83e2 0x1b4038801483e3 0x38417a401580ee 0xa0648d867681c3)) (q (w 0x1ee439e81350f7d 0x2af209ac6f70f7a 0xbd616682d307ce 0x21721fec8f908b1) (w 0x10ae45d874b0902 0x16443d686db1101 0x21f221cc4bd0b1a 0x1cc4441870d0102))) (q (q (w 0x98c2e085bf0872 0xa0422d4439819e 0x10ee2e687ea8503 0xc8619583210371) (w 0x114e19483930a35 0x124e16682cf0925 0x24f224fc3931005 0x12bc530442b8856)) (q (w 0x205c52086ad0b2e 0xc6c333451b8742 0x174229fc5cd0b9e 0x12d41ff82cf0cce) (w 0xb341dd45478a7e 0x108c45743b98772 0x11c0e643bb8ed2 0x6bc0bf810103f2))))) (q (q (q (q (w 0x23bc1ba4101836a 0xf1c3b445498812 0x19de4cb84a68ac7 0x1d2e2828a330ebd) (w 0x16a42e7827d0ec1 0x24123a5c74b15c2 0x1eb63ae87610536 0x1d2c28285c915c2)) (q (w 0x1d7c13587ac8b93 0x17c42f5877c8e97 0x2a4a3eac52b051a 0x96412f807500f6) (w 0x9d40cb885d83f2 0x1d9c3b287610ebe 0x129a44fc75d0652 0x48417e8a3f0926))) (q (q (w 0x162406e81650b42 0x18d411780b701a2 0x1dc43b2807500de 0x245c220881481a3) (w 0xe0c44c88f70712 0xefc068838712ca 0x23840968a670172 0x1b7c37486150ce2)) (q (w 0x115408f81110dd6 0x592068c195024e 0xeb41d785cf089e 0x1ddc2c5856b074a) (w 0x3443ea896f0bd2 0xc7c194876710ba 0x11dc14981270ee2 0x30c2f084550bbe)))) (q (q (q (w 0xacc3ae87650a1e 0x1db2068c76104ea 0x162c56a85cf094a 0x1b7c2b585e90712) (w 0x14ac29686710eee 0x9d4068873b08b6 0x11dc08882930ec2 0x113e4cb88d681a3)) (q (w 0x171415582b30ec1 0x17842e1844f0b56 0x6dc0bf87650ee2 0x205609383190a12) (w 0x16842d3877d075a 0x22ee3b887650242 0x22ec39b815d0ec1 0x20540ad87369177))) (q (q (w 0x16842d3877d0892 0x1a54267415b9176 0xb8c3ba880b0d16 0x1a5636084ce8893) (w 0x2b8429481c70eb9 0x16ac0ad85050ac2 0x56c2ea844e82b7 0x1dc43b28375063e)) (q (w 0x1d9c2e183190712 0x1d7a0adc4b71176 0x103c11280c704ba 0x9760c583c70af2) (w 0xf9c502800505f5 0x134a227c6ed07f2 0x252c335897b04ba 0x112212ec6550cae)))))) (q (q (q (q (q (w 0x1da4171825d02b6 0xe243b28779089e 0x171427384550b16 0x1d9c3b985c30632) (w 0x4dc313415b9176 0x9760ae8626826f 0x2764226833511e1 0x1d7c3bd825f032e)) (q (w 0x3e4063826304ca 0x1d7430080bd01e6 0x156c0ff8201011a 0x1bac37386130c0e) (w 0x190c3b3825d0bce 0x120c1cf83930ed6 0x1cdc38a86f308ee 0x107c0ae816102c6))) (q (q (w 0x1d941c48355094e 0x1dbc3b187590ee2 0x1ac549408d88da 0x9760fc825f04b2) (w 0x107c21185d10ef5 0x1860218060866b 0xa9e15381830551 0x14b43b585dd0ee9)) (q (w 0x17a42f3846f0553 0x1774215849a86ab 0x1564296877502ae 0x1b9c374860711c2) (w 0xa3427383a106aa 0x17bc3be876d0b16 0x5ae240816a86ab 0xa742b587370712)))) (q (q (q (w 0x141457081e703c6 0xa343b683550eee 0x17bc3be824d0b16 0x6dc570435582c2) (w 0x57c3794449842e 0x17bc155435586aa 0x27c4284444f849a 0x14222b0c2cf07f2)) (q (w 0x15fc20b89f105da 0x27743b38561096a 0x5fc0f3856b0eee 0xe242128769089e) (w 0x1ba4470849b0932 0x1db439b84810bd2 0xa34224816302b2 0x17bc3be824d0b16))) (q (q (w 0xd561aa87150b86 0x1db437981630ec1 0x1b8c3b389f90726 0xe2428482cd0626) (w 0x1ddc3ba852d0ab2 0x227c39d444989ce 0x17643ba85db0ed6 0x1cdc14e87608ac3)) (q (w 0x1dd429681e30ac2 0x1b9c30384490bb2 0xa343bb852d0bce 0x17643ba85db02fe) (w 0x17a4306868a8893 0x1d9c4ed846f0ed2 0xe244cb895b0eda 0x283427d856b0ee6))))) (q (q (q (q (w 0x15fc3b587750892 0x1d942ed85d90b42 0x79c2c5828d0ee2 0x170c2f7877d03c6) (w 0x1e1413a82588893 0x6240ba817115c6 0x115e1e384568ac3 0x1f722bfc1551081)) (q (w 0xf1c533460d82aa 0x1af44708a828c4f 0xe842d4855f0fda 0x84c10287e70b2a) (w 0x5543ee81fd0416 0x173a360c1510df2 0x1d7c3ec80db089e 0x113c0ee83e4889f))) (q (q (w 0x174427386c10566 0x10943ec80db0b9e 0x107c0a381550fba 0xf963af87b10fa2) (w 0x1832227c3190a19 0x1d7c1f287eb086a 0xaa1f2c7d10e36 0xae03b80df032a)) (q (w 0x1b0621184290e4d 0x1b04399842510d5 0x210421a87228d83 0x160c05a81b0902b) (w 0x249c40045838492 0x15e445dc4ab113f 0x134c349894b0aee 0x50403e87f305c6)))) (q (q (q (w 0x22943d280b1100a 0x8940c581970ffe 0x162c3b0825b04be 0x71412a81fa91af) (w 0x1d8406f80d90f12 0x19dc18c866691bb 0xb8c4bb48df894e 0x17a436f889b09a6)) (q (w 0xa4c46f846d0946 0x1ff42cf85a11012 0x1d840a487410fe2 0x1ffc0c584e70b16) (w 0x10042f684b491cf 0x2a2428448ef8b9e 0x23bc25348f98632 0x65c56488e711f2))) (q (q (w 0x2b8c0e288dd04b2 0x37c06c8789027a 0x173c2e884e711ae 0x1fca46ec7610fea) (w 0x12ac1718801149a 0x1b7c44d84d109a6 0x237c23684a30bd2 0xa4c0c581970ffe)) (q (w 0x16ac402880904b2 0x237451885a90492 0x36406f813d0f12 0x1fd43f887fd11ae) (w 0x162c3b081490e82 0x235e2e884e70b9e 0x63c28289071589 0x54c3f885d111ae)))))))) (q (q (q (q (q (q (q (w 0x2bcc48348d78ec2 0x237606c80df0f12 0x9e41378ae30fe2 0xac02e878891cf) (w 0x2bcc2848313063a 0x239c13081410162 0x9e41378ae30fe2 0x1fdc28189828057)) (q (w 0xe4c19484a71006 0x196c1bc837b0712 0x1ff425584cf0d32 0xa0202ec4e70fe2) (w 0x11dc0888ab3063e 0x7d440487f703ca 0x20040e385d50bba 0xb8c117880500ba))) (q (q (w 0x1f409e87f304c2 0x1ffc015806515d2 0x1bec0a487410fea 0x9bc571876102a6) (w 0x2b42015c8d704f2 0x15ec0fe86c50c0e 0x249c254880503ea 0x1394112822f038e)) (q (w 0x10c417c82610b6e 0x1dc574807d027a 0x13fc4838803020a 0x1fd4273802b09f6) (w 0x2b8c3b081530df6 0xae46b827904de 0x177440488110fed 0x12e402ec5d5124e)))) (q (q (q (w 0x162c3f884e10afa 0x129c19488ea8503 0x4442f685a708ba 0xdee40087f70bbe) (w 0x14ac29688d11005 0x175c40482930bce 0x1afc33c86df06f6 0x20142c585750d8e)) (q (w 0x14b43cd437b9002 0x10c60fe82091006 0x1c403e813b1549 0xb4c1c4843103f2) (w 0x1aac4cc8293094e 0xf1c3fb85d71012 0x12ac3fe837b077e 0x20142c5805d1002))) (q (q (w 0x1d042e582810ffe 0xeda140c7610292 0x266425382cf05a6 0x2074345437b8d56) (w 0x1fe21dbc4ab078e 0x982140c7f50502 0x172c140858111ba 0x1d840a987f10056)) (q (w 0x235c13c826f15c6 0xc7c4c5402b8ff2 0x1bf439d87f311d6 0x200408884770a5a) (w 0x16842ed85d90fee 0x502218c2930ec2 0x1f42ef891708d2 0x26641bd805d059e))))) (q (q (q (q (w 0x1fd43fe88030862 0x176404858b0ec2 0xb8c36f8065052d 0x7843f985e703ee) (w 0x15a41c483ad0a56 0xa4c02e82090ada 0x162c3ff87f51012 0xe241db88ea80bb)) (q (w 0x201425388010fee 0x17b42d385d50bae 0x162c2e2805d0b3e 0x1fca1bdc7ff0fea) (w 0xc7c19484318752 0x134434c867908ba 0x20142558111078e 0x175c2e988010fee))) (q (q (w 0x1422234c7610baa 0x1f41c28319075a 0x2cc05284048633 0x23e40a081c502e2) (w 0x128c1bc88df00ca 0xf1c2cd40a58712 0x1fdc11f805708b2 0x424232812d025e)) (q (w 0x8fe23687fb0fde 0x7bc1bc856b093d 0x14ac11f814100ca 0x129c23685e90bd6) (w 0x196c33c88f5014a 0x1a6c34c86930c2a 0xc643f982e309a6 0x2b2423488090526)))) (q (q (q (w 0x1ff41bd85cb09ce 0x1d0440387f50fe2 0x1d840a986fb0292 0x5c2052c7ff0316) (w 0x29211fc1190236 0xac0cb8253032a 0x235c13c826f15c6 0x109421388070ff2)) (q (w 0x107c3fa84290842 0xbea015c71d07ca 0x60c167822312d6 0x161c1fb81b107ce) (w 0x10d43fc8153134a 0x201c315811b0096 0x6542e78ae911fe 0x160c05a818f032e))) (q (q (w 0x106c20c825b04be 0x1c7401580e3003a 0xf9420f87610fe2 0x48c0a381248057) (w 0xb0405989a50096 0x1b0440a884e824b 0x96c202c2750633 0x106402581230162)) (q (w 0x55409d813903ee 0x496092841f028e 0xacc21a82750ef5 0x47c0ae81330eda) (w 0xff2092c1250e2a 0x139c3be855f08de 0x1dec4fb89ff0b52 0x5743b684350742)))))) (q (q (q (q (q (w 0x1c5408f8ae10eee 0x299a099c109083e 0x21ac23883a113c2 0x262c17d43fd8eaa) (w 0x161c1f382cf127e 0xff440a84190836 0x1344fb86c10e5e 0x6540588123114a)) (q (w 0x4e412f825b032e 0x107c099814702aa 0xac4109820b03fa 0xac1f28125040a) (w 0x27dc18c40838106 0x96c20c80b1114a 0x4ce20f81550272 0x1df42af846f13cd))) (q (q (w 0x27dc4ff85a909ce 0x1db421a83a10ef6 0x47c570877702ba 0x20c1df81330e2a) (w 0x84c10581fd083e 0xf9409282050562 0x27dc38740838056 0x1c1412d8583086a)) (q (w 0x1bcc0aa81390266 0xac404182110dde 0xac1f2841f024a 0x1c84212882a8107) (w 0x10642c1825a823f 0x20fc13a89f7024b 0x214c21a842510b6 0x1dac39281550272)))) (q (q (q (w 0xac1f2841f0106 0x4ce47f880e8107 0x97c06d8275109d 0x46408d8133032a) (w 0x26d40b241338272 0x18d408b804b008a 0x27dc09280e501ba 0x4cc3bd876904ea)) (q (w 0x45e20f8435084a 0x36c13a86c10e45 0x46c38b819504be 0x108638a81390232) (w 0x36c13a86c11081 0x4e44a8819504be 0x45e21081170eda 0x108612d80b11149))) (q (q (w 0x2ac07380030239 0x1dec13a89f70842 0x1c5420f87690852 0x105c18982d88843) (w 0x129c4c28461090e 0x63c10581f2884f 0x114213892111f2 0x39406e86350096)) (q (w 0x9d44fb89ff024a 0x231a0f9c7710eca 0x129c29682db0712 0x1df44058775082e) (w 0x176c2ee846708ca 0x84c3bb85d709d2 0x226c40584d0884f 0x156416d86b3111a))))) (q (q (q (q (w 0x13a43ba852d1192 0x1dcc21381f688b3 0x1dec02580451242 0x2cc20c442782aa) (w 0x7cc213811d01ba 0x45c0aa815d0842 0xac1f2841f0106 0x275406e86348107)) (q (w 0x39455641178832 0xf741ef8635032a 0x13a43bb411d822e 0x252440586770d2a) (w 0x1dcc2eb85dd08be 0x106c55682db032e 0x2c3bd87710eca 0x1de41ea83bf023a))) (q (q (w 0x11643bb41f387ba 0x1df425386770712 0x1d942eb85dd08be 0x65c3b983d50ee2) (w 0x14b452f44218316 0xe243bb86c509d2 0x202c25386770aea 0x117c3be89490eea)) (q (w 0x1dc43b285d70bba 0x109e3bc83bf0ef6 0x108421389a30ee5 0xf741ea81f3082a) (w 0x11aa0f9c77b0eca 0x231a19dc4870676 0x202c274852d0726 0x1bd43b987670eee)))) (q (q (q (w 0xc3c177831305da 0x10863ba877d05b6 0x11ac027804903f5 0x177421082d9090a) (w 0x1dc43b285d70bb6 0x58c379877b0676 0x12141a0846a884f 0x177421082d913b6)) (q (w 0x109c0cb85d70bb6 0x4740f984170676 0x1da43b681630de6 0x107c3bd8429086a) (w 0x1d94041802b07ca 0x1bb20f9c7150ee2 0xdf402780491242 0xb6424284a708d6))) (q (q (w 0x27fc20b833b0626 0x65c22f88de8677 0xcec1ea858304b2 0x9d43b88765023a) (w 0x39a08ec9ff13ee 0x96c12c80af032a 0x176c405433b8b06 0x11aa1eac4d10bba)) (q (w 0x11b414384218976 0x202c14985e90aee 0x17743be87790eea 0x252c47a85d70bb6) (w 0x1dcc1ea86930d4a 0x2292213c18b032e 0x109c12f8259015a 0x57439b811d0676))))))) (q (q (q (q (w 0x139c4fb858b04ea 0xd5c164433b93fe 0xa1433085190bd2 0x23d42bb80a1050e) (w 0x134434986a51296 0x62c0cb87731016 0x1df43bc877504b2 0x175c2ed85dd114a)) (q (w 0x10b43b4812501ba 0xcec3b68433084a 0x27dc4ff858b09ce 0x1dbc38a81f304ea) (w 0xac1f2841f0ec6 0x5c2050c4550106 0x106412f807107be 0x74480862b01c2))) (q (q (w 0x140c054401d81c6 0x27dc4ff8547096a 0x7ce41184d08153 0x120414984ab0bd2) (w 0x21244238851109a 0x1cb21abc8410e92 0x1cd2213c865084a 0x10b6212871312ba)) (q (w 0x15d414383bf0841 0x17a423684ab0aee 0x1d3443688690526 0x1a944a588f5085a) (w 0x1cc421288688843 0x1cac13b86de88ab 0x134213bc425085a 0x218c21084ab0d26)))) (q (q (q (w 0xd5c213845504ee 0x162c2eb85db0bba 0xc644ff84e713ee 0x62c0cb841f07ca) (w 0xf94041801d028e 0xac0508155083e 0x96406c88a484ef 0xc644fb827704be)) (q (w 0x2840aa8083003a 0x9d420f83e50056 0x2840aa801d0632 0x20c01583e5083e) (w 0x28606d8404803b 0x96c03880b511fd 0x38c31580e10832 0x16040f380a881c3))) (w 0x9241598adb0bde 0x1f40f7818f032e 0x24dc0a0825f04b6 0xa993ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,788217355763310608),(13,109962371203209),(14,120408268537945),(17,127008760782983),(21,105564861562969),(27,3579064714900986707990),(29,55010257340573031378649117),(31,74960485199097860952604807),(32,833266547720183943),(46,1544941851495387032546096728193015040566503753372813803549),(47,5030609568039029571890343912325258),(48,918828893460463757),(57,113810124980367),(60,1103514963975757970),(64,36574175471427282584936465),(65,96217670549593),(70,37388452277731099324008110658832539729),(80,67706967174898232719507545),(82,1410064282317896814776888244430227721372075256288901759048),(83,116560246309013),(84,338958460218615062115227382779722360602768),(97,128658297348290),(103,1515673),(104,5050889499042187423410017455005725),(106,68916704736828746720600217),(109,14429921439),(112,65289927187904619036795034),(126,69823804974949734867583110),(128,128655277023401),(129,4612208499212189098013),(130,788225053686874250),(134,85837127803408787347546131),(139,7969961829223414087818),(142,41376785453249355304201380304264609946),(143,7896134288640320413774),(144,8412728724089973891266),(146,9039877491847041835158),(153,542276074630089514597558976598),(154,579423646275164641215158288410),(155,544750442628953971534915936317),(173,5050926655077125077272603242250331),(180,161630893957126),(181,4612208489315846029341),(182,34458075442046894512341010),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(196,107214464712872),(198,26599578134329822517182478),(205,1035923583082487942),(206,1035927981128999046),(213,1052280467530134745602920226833),(216,133052988022930),(220,2028466291749516060052333485178886),(224,1135039062526664878),(225,13724936101522781667380),(229,95669055742090),(230,128654404575370),(231,299615645461932311582263681041),(236,1117027414004359348),(248,153824246902122092289668271055942659096593),(249,1715928639545819174),(269,7969961822627082592394),(276,8412710711340798976150),(280,981902380739747986),(282,3936251688831021646868734085245998621891297314),(287,8080547694432385982598),(288,130870499888155476302905364),(302,480376352582730880333418471562),(310,1860043827621675046),(313,76473708761179824573505709),(317,3579064710502268674062),(320,41377130286399058367120478409686564960),(330,15503720615),(331,1860030631871299598),(336,103914453311612),(337,1067481768574460076),(339,138551351550108),(340,711637468185469018),(347,2028466290842674116885172300431366),(348,68917073721254765286482070),(349,245127845437653925773738852358),(350,113812541137055),(356,14794739153262386675778),(363,9150634525731381903510),(373,12027736550504451858438),(377,8412683685342639022215),(378,5030636812392518036413970671386770),(379,1040450275608289415),(380,963883583378350214),(381,1035941177416278150),(382,69521130771167260737863874),(383,1035945575865442438),(390,127243279833567804797796360),(396,1117015867252736089),(400,2028466291749516073564784185065478),(408,12175328513094859710474),(409,827043686533867342118183862342),(410,8560117999400597004375),(413,41376785453249354492499600665583239320),(419,1053962173398221003),(420,981897982156300426),(421,614091709994199940024247746712),(422,1053962173263995018),(426,75264672225051612540027025),(429,129661279064764051601571852),(432,12987435648587183956056),(433,564566854609590104025751634059),(436,130307229155533),(439,819751350120366223),(445,186346302548755768541633669043863483951232680937439261),(453,13245271208861257801798),(458,20771641895413477735266988153133924386),(459,963875881494519897),(461,36574286196931021798768688),(467,72846340947976033335263408),(468,932356186829086879),(469,72846267097940547285344390),(475,287236849679589296934451019855),(476,1080987069898670224),(477,64683361065509286161547320),(486,2332724719933924086383570313297926),(487,614090803521236669991086063672),(488,14757908716609799348242),(489,3813882065134267505692918882532686877061300258),(490,13208855131962831855654),(492,968373986114265222),(496,7932919694248329207825),(497,96218677100583),(498,12215058521),(499,1089990970819895442),(500,1089990970954113170),(505,126034796753829742013726740),(507,1089992620019769490),(510,614085965087371680664928272401),(533,1135030266030686301),(536,7453376424069739831374),(540,281379624555351622623696464759050913061606885838831660),(541,1099005864776745080),(542,8412692696941886718105),(543,8412728726839155589314),(546,1040432131049119914),(548,75264672270109599046410398),(551,1117024664621293736),(553,279807093823638639888784769041),(554,8929233021562488823895),(555,34760011924705551143452694),(564,5131939912014325798206505291661341),(572,13872496536165005205529),(574,13872496541112807530521),(580,995401079087431770),(582,64685206127272410331078795),(583,9335079445721964413122),(584,74962293209726508034556072),(585,1135028616763613340),(592,9187343341552919740584),(598,194620672491619),(599,20771641885508748347590385332159676450),(600,194621209395299),(603,16242229475),(604,133056612294850),(612,128654740119690),(632,318541850469825070187335589193043858735206),(636,13282196222757367775272),(638,1085497268072218825),(640,1121523315976364201),(643,1117024664621465768),(644,1080992019110232232),(645,1117020816129196200),(646,1117024664621220008),(653,11419330890556437316989476551024201659409154416657),(655,1085496718383513803),(670,1058442130840871051),(671,75264635363109006095089831),(675,5111783787408652626005323712725159),(676,26599578134329822517215302),(679,1080994218401956012),(680,1135037413930401964),(681,1135039063399211180),(683,35727262202822991638791025948517023878),(688,75262273873588706247524486),(689,963857189394145363),(703,963876433800462422),(705,16443400371),(714,100067639132328),(718,74959267578856266007511130),(727,136355079839911),(728,1135043461982617780),(729,1026940026280878283),(731,579425761157416149075203637391),(740,9335174030111037292702),(754,819742552953200721),(762,14351864145614343323654),(763,69521130766660912129622150),(764,14499438098204019736582),(765,14315123789751604543522),(766,14942159955973048975366),(767,8296332496021207130562548075782162),(768,15089887040847405711394),(769,16980033642),(770,37783396497491139636985912),(771,3481969),(772,209470991638620),(773,3547451),(774,106115087196256),(775,3547409),(777,3547417),(778,3547421),(779,14499591230488700059682),(780,12212194965348715659298),(781,129359342613637189834522644),(782,14499591248083033849922),(783,1860035030454681622),(784,3186983),(786,129661131472797063147208712),(787,12765664863547799822365),(789,968374535870169230),(790,3187043),(791,3187015),(793,4169432588351825379376),(794,86871217619078),(795,14942313105852063088706),(796,282282369181081207639739269186),(797,1035908187906162790),(798,3579078226249758515226),(799,1089951383434608754),(800,1080944184179867760),(801,15052993570294320398402),(802,702641815480746012),(803,1116972981198831736),(804,1053922586415644778),(805,2150183031385254387290908018622474),(806,1657454962584191024),(808,125903880405126),(809,85315250605123499506184511839931206082456947326992418),(812,3481935),(813,3514703),(815,2312442308819152052944432278290450),(817,118761685434439),(818,15705358563),(819,8855486620552901755047),(820,27506309415048039130251290),(821,3449175),(823,3514711),(824,3383643),(825,279806791038781414018727944206),(826,7784962898852928225306),(827,72846193360509896266252482),(829,1080977166776803345),(834,4464634540575601393744),(835,15772074108),(837,100949254004974105169363023),(840,1661885444017373254),(843,3481959),(847,2434149150677748508063339809095720),(848,13318999609771288756258),(849,309521584107542001946609549368),(850,3416427),(852,3481963),(854,1585329197751664657),(856,5111781311226121239412233716990152),(860,202866405605456),(861,16711622830),(863,3383667),(865,3039567),(869,14429831319),(872,2028448957264014187361744988487686),(873,68915929865480813025755282),(877,20106703344301110340738612848971055138),(878,284757342233196325944452268046),(880,1878069771338743868),(881,8634058125577939419334),(890,9298244509318241714380),(894,309519165923766794971609792538),(911,3122240455364105195389349438561857214248787978),(925,563009333156724765),(930,1040449725315334227),(933,1139543209829376158),(941,981904030141407383),(960,986383986577334406),(962,100065357152390),(964,105562915291270),(965,616559428347343398083389521968),(967,927821796849270862),(969,963869287847886934),(970,981864992377716826),(972,1008886590141939808),(973,37783212016548399215509552),(975,98967724851368),(976,828762948696793235),(978,1094475876803010707),(979,9187573029531962040467),(981,1540347076943732758),(982,1139543209225396382),(983,1135013221050491004),(1002,1711498163213549660),(1029,1089999763288154211),(1031,963850593868234838),(1032,563013731203301405),(1035,4612208489316382900253),(1037,1715933587683737680),(1040,12322888955985366491143),(1043,27808651554922487624187926),(1044,1134987379708313724),(1070,62569069330520607659778214),(1083,14315123807345938333762),(1090,1585390226351259728),(1091,1135013220848730224),(1095,13429788191944845393964),(1096,12322934001327489499206),(1097,196819561537603),(1098,196819561537571),(1099,1139547610493149365),(1100,113813011112078),(1101,3383655),(1102,9150621011627119288416),(1103,105560230518867),(1104,3449209),(1105,36574175475925936020848688),(1107,9150593986187708997784),(1108,1094503917638443206),(1109,1562805702123634726),(1110,36574175471427284195803161),(1111,4464634536726706651192),(1112,13872496542763753201752),(1113,36573843430029008950460454),(1114,8855473062466563088465),(1115,711647913545834577),(1116,2028448957264014187371642338213922),(1117,7084067694893108748371),(1118,977398780709625990),(1119,16616688715103144019930474951534026758),(1120,1544801200426909752),(1121,132506722082992),(1122,118211527385238),(1125,1697919189174255664),(1126,1058457524674879630),(1127,68915892985502365178314899),(1129,1121528814205984944),(1130,4612172460519363936285),(1131,616562149611430015519090466991),(1132,100066229608526),(1133,9297875165764312416380),(1136,3514721),(1137,3579082731499056349210),(1138,3948040130970779885585),(1140,1008893737302753358),(1142,3383639),(1144,9187505493132019597506),(1145,29319845722928921377816598),(1146,3416445),(1147,9187573042176412975271),(1148,70428415436174596618125454),(1149,68917073721256414755258518),(1151,7932924192900087103622),(1152,14430003350),(1153,932341340804694166),(1154,1085473625686343855),(1156,3383631),(1157,4169401058206027431950),(1158,4169432588352093814832),(1159,34760011924706101771681818),(1160,2941271),(1161,1544791853705510950),(1162,31435871735624143372337174),(1163,1035945575462789254),(1164,851281496925184166),(1166,529900603577798996116161871886),(1167,1044962120432017583),(1168,1040432130981970062),(1169,69521130771167260603170950),(1170,8929260079443331440723),(1171,129205501878355),(1172,15503745190),(1173,8892344067255361183910),(1174,13208413754460270542886),(1175,614090803520939380733129392166),(1176,8634085096041432768608),(1177,129206845071506),(1178,869295345141883022),(1179,16711983288),(1180,132505715417264),(1181,72543814295617704243101838),(1183,1080987070167130256),(1184,3383659),(1186,1040445877024571527),(1188,1135043456143368307),(1189,3416435),(1190,542282418907747000173245890589),(1191,936862532081139847),(1192,8265127720761850642528),(1193,8486466158039661658246),(1194,69521315265629591570571398),(1195,69521130771167260804972683),(1196,5111736730875752244242743737704604),(1197,8892357580805304344770),(1198,1711436585662947357),(1199,87421510336535),(1200,1085496716772638893),(1201,869292046606909552),(1202,103915594293390),(1203,96218677321870),(1206,1693481561116835896),(1207,14020088508102268911676),(1208,824254399991963786),(1209,76171329700796180517765298),(1210,164715443065075300034506988143020549177378),(1212,13577366650333239574576),(1213,3449191),(1215,1040449725315760270),(1216,114363102093451),(1219,118211594215559),(1220,106115489988665),(1221,936862535503962271),(1222,15680250435441051353126),(1223,1044953873692164216),(1224,8560262133282249810035),(1226,968389382498336903),(1227,8892357587952331268290),(1229,74962293205222904917500072),(1230,12885917802),(1231,6973661989615506342030),(1232,7933045816480721264778),(1234,7158129430352400441490),(1235,1058442130840731787),(1237,981902376980627483),(1238,14020088505352415838237),(1240,3023201),(1241,1058466322915647686),(1243,594281042735798494028914639023),(1244,828762948898046099),(1245,284758853980834210783664201807),(1246,127007620407462),(1247,20771479616325677961960456857401491490),(1249,594278926562126282770917613712),(1250,3579082731499056414746),(1252,534854176828931903333271257224),(1253,106114550325264),(1254,1044962122311196807),(1255,36574175471427834488602680),(1256,1540314091594899526),(1257,14698332266),(1259,927837187662864455),(1260,1121520017039089872),(1263,1843374),(1266,563009333559427101),(1268,4169450606599229603919),(1269,4361238062473204929685562686955654),(1270,1661896989761962076),(1271,37783212016548400826384464),(1273,1612380482799722594),(1275,1121530462130938039),(1277,1085496718383251629),(1278,70730646769481062965952646),(1279,1121523865061171383),(1280,972895731106177177),(1281,118761684885575),(1282,8929206035155875692742),(1283,11677958250),(1284,12987070831177367224400),(1285,16979968106),(1286,132506990485680),(1287,1053938531213361290),(1288,1085495067505336465),(1289,15772008562),(1290,235851754471512),(1291,108209708004949294739423238),(1292,16979968090),(1293,127008761258150),(1294,828762947153215635),(1295,103367400792108542938767439),(1296,8929206035155875668169),(1297,8929264583050610270409),(1298,1121502422705299632),(1299,1089971726278901906),(1301,9187505488733838868674),(1302,873796744135172234),(1303,76171514204266814009647305),(1304,1121529912375042229),(1306,74962293209726508034547885),(1307,123709823844433),(1308,132506721845329),(1309,282282369181081190045405478946),(1310,1044962122311327951),(1312,4169450602750334599185),(1313,8929206035155875651785),(1314,14020088512500852293692),(1315,1139516821281816744),(1316,1135041812513890484),(1317,127006881923177),(1319,1094493471136735379),(1320,1085495067505434827),(1321,1085473625149415598),(1322,8634058129426230091926),(1323,106114550325276),(1324,1135040712935071945),(1325,1540340479873966102),(1329,12618090910408166268950),(1330,12618090910408166268998),(1331,1558296054712647709),(1332,1932094823784398877),(1333,16979968114),(1334,75264044999737504878420162),(1335,8633868956249298878602),(1336,1085496716772638891),(1337,8892389103801457828006),(1338,1896081971361939544),(1339,936862535235526815),(1340,579421832480570821402724253834),(1342,257520847869472037016447426577),(1343,36574175471422335722389542),(1344,1049465169229701254),(1347,1008906381753458767),(1350,596757224898160137502744502416),(1352,986384536802803850),(1353,873796744135131270),(1355,72846045570359781437407376),(1357,75263897245622236261613712),(1360,8486470663288824971398),(1363,8633900481444676976775),(1364,1040432681274695830),(1365,7158124910807975280774),(1367,8929052894624253919378),(1368,15369437304),(1369,1062978720112394410),(1372,32342566145363964701524006),(1375,7896030709700805869654),(1376,963870386017198219),(1377,64684283573870651220508758),(1378,7158165463547197513866),(1380,1049465171377447046),(1381,1121523865665282232),(1382,12322888959833724805134),(1384,13577312602188029493265),(1385,3579082731498519478298),(1386,3579078221851175133210),(1387,8412584591307564245127),(1388,564559297937638673671957897362),(1389,8412526042313250930856),(1391,34760196396652087829258266),(1392,98967590600862),(1393,105565197271208),(1396,864787346394071183),(1397,9298244509318241452204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s390224,get4 s390224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s390224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9de157899f0555 0x82c102818915b1 0x6c42cf82770566 0xaca13bc2550492) (w 0xd5e47b820512ca 0x84c482896515b5 0x115a202c9370a8e 0x47c392872b05c6)) (q (w 0x40c436411f884a 0x115408f88530e9a 0x19ec56a41038856 0x21043a487011356) (w 0x14418f8103107e 0x28bc0b88063070a 0x199c0f582cb059a 0x60c12689050566))) (q (q (w 0x63c063858b080a 0xd5c06f89ff1592 0x24dc13b8259032e 0x2a406c813d028e) (w 0x38418c89f702a2 0xf940aa80a10106 0x40e20f802b003a 0xacc102800d0ac1)) (q (w 0x40c2d489370bde 0x4f413b8259031e 0x51c05480d901be 0xc644fb893702a2) (w 0x55404180a101c2 0x20e20f83e50056 0x286102829f0565 0x84437983a11219)))) (q (q (q (w 0x2414159877703fa 0xe841aa86f281c3 0x79c56d41038936 0x40c3bb85050ad6) (w 0x1ba4470849b0712 0xa34157824d0bd2 0x162c3b8846f01c2 0x11c0fa410389ce)) (q (w 0x63c49a825d008f 0xa8414f816515c2 0x47e3be8765055e 0xacc105820515c1) (w 0x40c3be85a9023e 0x27dc4ff82750eda 0x107c3b684350ef6 0xde2081c76b0e2a))) (q (q (w 0x80404389bf0606 0x47e1c98ad113de 0x14b410086190661 0x1e2a12ec9ef0abe) (w 0xc24045864b0a5a 0x242420f811f04ba 0x17a437386070dbe 0x265c2d0815a8117)) (q (w 0x93415581e70ad6 0x1ddc109890509f6 0x15405e83f10116 0x299c22d805700a6) (w 0x1854338812f025a 0xa4c2f486eb0dbe 0x1dc43b285e108ee 0x4443b787630eb2))))) (q (q (q (q (w 0x22e273858b0e6e 0x47e2e4829f1209 0x97c12c80ad0361 0x63c0508ae084bb) (w 0x1df42cf85a904ba 0x107c4fb89ff0116 0x1bcc0ae876b0e2a 0xf9400e810302c6)) (q (w 0x2b82045c0830056 0x28da150c25d031e 0x62c0cb892f0bda 0x281412c81fd05b6) (w 0x9342d682490566 0x174c05082a10f5a 0x2842e982a08607 0x122c2a785f28613))) (q (q (w 0xa8c2f9431985a6 0x1a4456842a3894e 0x1dcc3b384e91016 0xa8c24782ef05da) (w 0x1d9418c8a0505b6 0x17540fe87770ee2 0x1eb414d82b30ba6 0x1dec05083030612)) (q (w 0x1544ba85bc85df 0x4b409780f100ae 0x1bac37286151142 0x1d8c3ac8949148a) (w 0x1dec21784370ede 0xf5c2c443038efa 0x93c0cb80c10cca 0x293c11685d904b2)))) (q (q (q (w 0x24143bb83030ef2 0x10a43b48737083e 0xc2611987150ef6 0xc7c03a81210705) (w 0x162439d876707ae 0x1dd4332852d0dfa 0x1d9418187790bb2 0x1dec21487690ee2)) (q (w 0x4443be84770526 0x15436d85bc8633 0x4bc4a480f100ae 0x18544508779025a) (w 0x154437586e50bb2 0x1ddc24883690faa 0x65c0b887730632 0x96c12c80e501ba))) (q (q (w 0x1d9418482af048a 0x1dbc3b187590ee2 0x1df423b8293085e 0x107c0b186f305de) (w 0x1dac0ae87370222 0x22c3bd84290ed2 0x7404181030e2a 0x60c0c083e50056)) (q (w 0x15c32f40f18466 0xc0c086812f14ce 0x1b7c3bb86150ce2 0x9342f489050dd6) (w 0x1d8c11980f10b16 0x11dc21784370ede 0x1da4177877d0526 0x22c38a877b0852)))))) (q (q (q (q (q (w 0x58c379876b0222 0x40c0ae8737083e 0x20c01583e5003a 0x4341e88a6681e3) (w 0xc9c30a86710592 0x25bc39d86eb0dbe 0x1de42ec87750a5a 0xa4c23b876f0ec6)) (q (w 0x2f411382408593 0x291418186eb04ca 0x10a408882c91292 0x11dc3bd842f086e) (w 0x1242120c77d0526 0x7740f381f5032e 0x84c48282ab02fe 0xbbc07882410eee))) (q (q (w 0x22c3bd84290ed2 0x1bcc38a8771083e 0x40c0ae873702c6 0x20c3b5802b07ca) (w 0x71403f408b803a 0x65c0fc81f51256 0x1d43b340f185ee 0x293c010817105df)) (q (w 0x1cec0fb81f50652 0x14ac0f087750bbe 0x1ddc0788a351336 0x1d9420f877d0482) (w 0x1cdc0b186f30ee2 0x2b84158876b02ba 0x10a43b4826b04e2 0x1c5404582750ef6)))) (q (q (q (w 0xac00e80830206 0x3c4139424187ca 0x1a641df8a6881e3 0x62c12984d10832) (w 0x45c0ec85f285ef 0xbea08bc1c503c2 0x84129841b06fe 0x288408b81f703ea)) (q (w 0x19ca08bc5d3094e 0x290c0fc876700ca 0x45c236848f05ee 0x1d943b984e91016) (w 0x1dec3b581110ee2 0x45e2ea87750ba6 0x65c511850d09c1 0x174c2ea84b9022e))) (q (q (w 0x45e3bb8ae10eca 0x19c41ba8a0308b9 0x3c408b41d99212 0x2b8421487690482) (w 0xab413582710ef6 0x1cdc04582750562 0x40c0b1815d0de6 0x7404187710e2a)) (q (w 0x761f2841f0056 0x1aec4fb80e30249 0x10d421287cd0f76 0x1d7438c81550f7e) (w 0x107c1f2801d0f66 0xae0a687b2803b 0x201c21180d50fe9 0xb3418e83150ba2))))) (q (q (q (q (w 0x97c0c78195006a 0x34c3f887fd083e 0x173c1cb88068107 0x29c1fd84031402) (w 0x52c0a18083020e 0x1fe4069825b083e 0xac0a680cf0fa2 0xae00e814f003a)) (q (w 0x1dec211841b0ed1 0x1db418e831513fe 0x1d8407d841f02c2 0x20e00e802b0ebe) (w 0x97c0c781950069 0x57c06780fb0106 0x1d7c00e87610eba 0x10643b440838056))) (q (q (w 0x100c4fb877b0846 0x96c08380a707f6 0x18242b5408b883e 0xaac24081e70bd2) (w 0x47c146824d0efa 0x162c39b8213120a 0x2840b5877c814f 0x162c146824d15c2)) (q (w 0x2b842d4877c81ab 0xacc07082050902 0x167c15540e181aa 0x5fc10582a10566) (w 0x1ddc1d080e10302 0x1dec27389f7014e 0x35c3b48423066a 0x1bcc39b80830116)))) (q (q (q (w 0x5843b6815f02ae 0x1d7c00e80cf083e 0x76015875d0ec2 0xae14e829915c1) (w 0x2b82023c04703f1 0x19a2041c27f04fa 0x1dac1df81110652 0x1d7a045c5db0b12)) (q (w 0x19bc20680c704b6 0x22c40584cf0d32 0xd7c17e876705c6 0x15ac39b84e70b86) (w 0x20c109815d1186 0x23c41d8844d083e 0x30c22087690ee2 0x1d843b987750eca))) (q (q (w 0x22e12e875e8107 0x30e0db81b303f1 0x38656488f90709 0x25c1de843d152d) (w 0x7942f985de81e3 0xfe411183d712ca 0x128c090815511f6 0x25c15e83ad0746)) (q (w 0xd3444c40fb80fa 0xe245694103859a 0x1f41d48385063e 0x105c18985d0822f) (w 0x50e1718036824b 0xca425588ab08b9 0x1354488840e82d7 0x1a7a120c4ab078e))))))) (q (q (q (q (q (q (w 0x9f625e82b505ba 0x12e213fc2d308a1 0x10443ad42b58586 0xbf605983f685ef) (w 0x1b4a181c0e3157d 0x61413943098022 0xc561b7875e84e7 0xaea18cc62b1585)) (q (w 0x110c092416f82de 0xaee49b853e824b 0x26fa13ec2e304f9 0x12f42574331897e) (w 0xd5625f8394866b 0xd8a1abc39d14f9 0x842ab435f801e 0x29e2e280a686c7))) (q (q (w 0x28d2184c1890611 0x1f453c436f830a 0xd5e2198356872b 0x289a070c96701c1) (w 0x23021cbc75f032a 0x22121ceca650b1a 0xcc21d1c01d02aa 0x292c2af43b18906)) (q (w 0x1fb21e8c1fd03de 0x19f41d143e58a5a 0xada1f8c75f0fa2 0xb941bc43f78782) (w 0x13cc50b43f980d2 0x139c45483fb8fc6 0x1a3417c830d0962 0xc0401982dd0c46)))) (q (q (q (w 0x1fa41fb85f90bfa 0x271422d83c70656 0x239423881110fca 0x1f7c3c187d3003a) (w 0x53438d889b0ce2 0x51c39f81550fba 0x101c1b883a30d02 0x1f440a886f907f2)) (q (w 0x141f889090ebe 0x1944af432b8136 0x21da1fbc27b006e 0x1fa44f283c30a66) (w 0x1f942eb85db0fda 0x1774201c7df0fa6 0x5042fa80c70816 0x1e0c3e9806500ce))) (q (q (w 0xfe40a3873f11da 0xb7404d83f11212 0xcac3ed811907ee 0x54437c81550fba) (w 0x103e00e875f0fa2 0x1f94201832d0be9 0x100e3c187d30bba 0x176c3f685930fd1)) (q (w 0x2fc208c3f30bae 0x53438d801d08f6 0x51c39f81550fba 0x1d7c3e883a30cfe) (w 0x4c4142857a882f 0x23c2ec80eb0fd2 0xd3c1a987e5095a 0x17f434688770646))))) (q (q (q (q (w 0x1f7c3c187d30bea 0x1be40a6871b0d7e 0x183c0a3873f02a2 0x1d7c1d186890c2a) (w 0xfc448483770fa2 0x3ac19689d281d7 0xddc201840b082e 0xfdc16e82e3081e)) (q (w 0x26c19587db0232 0x5543ee88ed003a 0x1be41fc81470e7e 0x24243af87d102a2) (w 0x66454840eb87e2 0x1f8c08d87850657 0x102406382e30282 0xfc4476801d0816))) (q (q (w 0x1d7c3d880eb062a 0xcae19587b0865b 0x3e40cf81a709a5 0x154042828f0bf6) (w 0x11ec05f812b025a 0x17743f2832310ee 0x9ec1ba80670bea 0x1e1419587e305c6)) (q (w 0x1f4c00e81090236 0x1c6c44d87df0f06 0x1cfc0aa87dd029a 0x1a2430a8613028e) (w 0x54437c83f90746 0xfc4484875f0fa2 0xd3e3d880eb062a 0x3a4560832b0fc5)))) (q (q (q (w 0xd3c1fb814105c6 0x5543ee814d003a 0x1f440a886f9080e 0x1d7c3d880eb062a) (w 0xd3e2ed87e881d3 0x3a619680e90796 0x2714190c32108b5 0x1f6c196c4710222)) (q (w 0x1f7c3c1801d01d2 0x1cfc0aa87dd0ce2 0x54437c83f9028e 0xfc4484875f0fa2) (w 0x12cc4e682f881d3 0x1fa425883fb1152 0x23b44728a650fca 0xdc40a3873f1136))) (q (q (w 0xc342738301080e 0x1a3c01983a30d02 0x19c2fc86230bfe 0x54437c83f904f6) (w 0x1e0c3e983f11212 0x3a416e80370192 0x1c6c0aa87dd003a 0xd4e3e8875f029a)) (q (w 0x1f8c27984ab142d 0xfdc08d87850656 0xd4c3ed83d30666 0x17fc2fc864f0c46) (w 0xdc18680670192 0xb1c01982dd04f6 0x3ac18a80e9058a 0x1f4c3d8801d07f2)))))) (q (q (q (q (q (w 0x226c47689090f06 0x1be40a6871b07e2 0x1a040aa87dd02a2 0x3a63e8875f0746) (w 0x139c2758a8d0fcd 0xc041b882df061a 0xb161268ada81d7 0x7dc159819103ba)) (q (w 0x25743f642c783f2 0x82c2ca830d8b52 0x17342c582c7040a 0x2a343f384f50fd6) (w 0x139c182827b00ca 0x51c39f87dd0fc2 0x36c1b8867f11ea 0x1f8c07487d90602))) (q (q (w 0x53438d803301d6 0x5541d186810df2 0x743e8875f02a2 0xa6c1f243058f62) (w 0x7742928adb0fca 0xf640fe81f70566 0x6640c8855f13d2 0x2a3427184df0fce)) (q (w 0xdc434186070fc2 0x3a43ec830101b6 0x1a0401980eb0fc6 0xb6c3d8801d0746) (w 0x54437c830506ae 0x5543ee814d0e36 0x19d20ccc75f0fa2 0x7243ed89a10222)))) (q (q (q (w 0x5543ee801d0bba 0x1d7c3e881470e7e 0x29143f5432b8f62 0x176c199c4fb0fd2) (w 0x239429687db0fce 0x2794240832b0fca 0x259456d829b0fda 0x1cfc3f080c303ee)) (q (w 0x1f8c33f88f5028e 0xe8c340803301d6 0xd5c16d87b1003a 0x1c6c0a886f9060a) (w 0x6640aa87dd029a 0x1f6406d82b3051a 0xce3af87d101d2 0x1be43d883e10629))) (q (q (w 0x3ae3af87d102a2 0x7f41098ad10fcd 0x1ec418280eb0066 0x1a0c30381510df2) (w 0x1f643e8875f0746 0x2fc07a403381d2 0x184443b81a7019a 0x1f4c00085f5117e)) (q (w 0x14c02b87df0f06 0x18dc23d84108003 0x69c31e81790fb6 0x2ec07980f9013a) (w 0x15403480010216 0x74049809100ae 0x1c6c3ef87830fa6 0x1f740a886f9029a))))) (q (q (q (q (w 0x19fc0a3873f02aa 0x3a434486130c1e 0x84c3f3855f0066 0xe8c341860703fa) (w 0x8142ca82330ebe 0x63e887b10416 0x11ec23f81d71171 0x42c05d812b0252)) (q (w 0x14e434387e480ab 0x1542fa40578a62 0xbac13d8067010a 0xc402b85fb0c5e) (w 0x742658001005e 0x1c6c3ef87830fa6 0x1f740a886f9029a 0x18540a3873f02aa))) (q (q (w 0x157401980e90d12 0x181c0fe82130fce 0x8cc3af83a30d06 0x1ec410582050b2a) (w 0x162c18640018fa2 0x1f8c27487eb0b9a 0x16542af84e70002 0x84c102820b0fce)) (q (w 0x5543ee87b103fa 0x1a0c30381470e7e 0x1f441d1867f11ea 0x1d7c07487d901b6) (w 0x205c2f787ec8003 0x13a43f585cd0b16 0x5543ee801d09ce 0xacc14681470e7e)))) (q (q (q (w 0x1d7c3e880db0002 0xaca018c0e90fb2 0x1f6406d80010bde 0x15e3af87d101d2) (w 0x1fac02b80c30b99 0x5543ee801d0d0a 0x1ec4050859501d6 0x36c00082b30536)) (q (w 0x1d7c3e880e90fb2 0x284061859480af 0x4159829b0f62 0x1f4407487d901b6) (w 0xd3c3ed40698ebe 0x54437c88e50956 0x51c39f81550fba 0x134430187d10ebe))) (q (q (w 0x9942fd862102d2 0x1a42e687eb039e 0x1f7c3c180570b16 0x36c0a6871b1136) (w 0x208407487d901d6 0x8040ff83f11212 0xe8c341860715a2 0x1f8c01881510df2)) (q (w 0x1d7c3e881550fba 0x1fac15d81f880af 0x12042f4858b06aa 0x27a410080570fda) (w 0x743f1803115a2 0x1be43c187d30f62 0x1cfc0aa87dd02a2 0x23d43418607028e)))))))) (q (q (q (q (q (q (q (w 0xa3401983a30cfe 0x1f4406d80010566 0x1f6407585550ebe 0x291421d403181d2) (w 0x176419587e909b6 0x2794240852d0fca 0x6442ca829b0fda 0xb1c0fc81f712ca)) (q (w 0x1f843d880eb0062 0x51c39f81550fba 0xa341d1867f11ea 0x1f6406d80010566) (w 0xc63af87d101d2 0xa6c2b480c315b5 0x672019c9650be2 0x1f6c00185db0666))) (q (q (w 0x15a428788e5039a 0x12040c0852b0076 0xcc3f682ab13ca 0x3ac0fc81f712ca) (w 0xacc14680310fce 0x3a43ec80db0002 0x1be43f087b1003a 0x1cfc0aa87dd02a2)) (q (w 0xe8c33f88f5028e 0x732000c7d10ebe 0xbc44bf832b009e 0x25941558181033a) (w 0x236415981f903ee 0x36c3d880010fae 0x5543ee87ed0902 0x1f443af81470e7e)))) (q (q (q (w 0x139c28d843a8063 0x1f9c2ca855f0466 0x7f410982050416 0xa4c2f4858b0062) (w 0x1f4c00e87ed0902 0x54437c87df0f06 0x51c39f81550fba 0x19fc47a86830c0e)) (q (w 0xbcc06d87d10746 0x1f5c3af87e10f62 0x13a43f340318002 0x7e42e882130fd6) (w 0x133c209818b09ce 0x27f4255814109aa 0xe1c4bf82db0fc6 0x11c4088845b063e))) (q (q (w 0x17543f487db0fca 0xbcc01885d30bae 0x226c33887e101b6 0x1cfc0aa87dd07e2) (w 0x1d7c46c87d1028e 0xc63d880010fae 0x11c401dc11115bd 0x175c2e987db0fd2)) (q (w 0x1cfc0aa87dd003a 0x1f643af87d1028e 0x7401d40578062 0x1f8c25584d08077) (w 0x7e427384fb0316 0x14b43f382130ad2 0xec3ed85dd0fca 0xfc444d8a450fd6))))) (q (q (q (q (w 0x23641d1867f11ea 0xc43ec87b10002 0x279429582930902 0x5543ee80570fda) (w 0x1f443af81470e7e 0x136c0148ac880d3 0x1f9c109856903f2 0x1f94088852d022e)) (q (w 0x1fa42ed85d90fb6 0x2794240852b00d2 0x1f7401880570fda 0x1f440a3873f02aa) (w 0x43eb875f11b2 0xe8430640018f62 0x84410986f90fce 0x1ec43e881f90063))) (q (q (w 0x2a1a02bc0010ebe 0x1d7c3e8815102aa 0x136c54040698002 0xe843ee40298052) (w 0x1f9c0a881550df2 0xe1401487d10ada 0x1a43eb80010712 0x1f4401880570ebe)) (q (w 0xa600087b10ebe 0x401485e50c19 0x1e7a000c7d10ebe 0x15ac26281e715b6) (w 0x120450a40298ada 0x152c2e087cf0dae 0x9d4135879f0f9a 0x400e826304e2)))) (q (q (q (w 0x15e2f887ce8063 0xc4159828d11aa 0x51c00e87bf0e7a 0x15ac295856d09ce) (w 0x29ba018c38902aa 0x1a649a818f00e2 0x2b6c135829b0565 0x1a62a5854100d2)) (q (w 0x21641e83910e21 0x27637883910e8d 0x274066c29311a9 0x732042c01d010a) (w 0x148c027809d83c2 0x3a603e898b03ee 0x142c315845113ed 0x73416682d30096))) (q (q (w 0x1e62075c1e10aa2 0x91407581c90f42 0x2b6c13582b3049a 0x30c0cb819503c2) (w 0x131400081f903ee 0x42e44d84d28187 0x17ac43183730dbe 0x10ac0c581970e76)) (q (w 0x29c42ee81f510a6 0x21b43a682930002 0x15b4273856b0a56 0x36c3d241298712) (w 0x12ac17188691082 0x11aa095c4d109a6 0xa1c18f857b077e 0x21a425585190a2e)))))) (q (q (q (q (q (w 0x17ac236842b0bb6 0x1a4c352894b11ea 0x62c0cb88630256 0x21b43a682930002) (w 0x4ac04e81f48257 0x1c43cc812910ca 0x20bc061813b00ee 0xc403480e9010a)) (q (w 0x15ac27384c50a56 0x5440aa81470ada 0xc61c48001029a 0x272042c01d0199) (w 0x1daa04ec1f5008e 0x202c23780c38bb6 0x226c47084d10932 0x1dec2e086cd0dae))) (q (q (w 0xac159826304ea 0x62c0cb818f0ee6 0x1d74000801d013a 0x1df4042873709ce) (w 0x9ac15940cd8a56 0x4a63b8802b15b6 0x4a40c7852103e9 0x21439b80cd0a8a)) (q (w 0x15ac295856d0002 0xc43be83890eba 0xacc48c82aa8257 0x9c41358ada8323) (w 0x67647889f68333 0xb3c4d984930ced 0xa1e29081f6839f 0x142c18d81cf00fe)))) (q (q (q (w 0x18d4009819d0b5e 0xaac0c0824d0a86 0x6440cb81950566 0x15ac2a287710332) (w 0x73e3ae80010ada 0x19dc163c5dd0925 0x67428582cf0636 0x6440cb81cf001e)) (q (w 0xacc155824d0302 0x42a285430332 0x1d742b5856d0ee2 0x73e16685508323) (w 0xb341b480830a15 0x79c15582450aa2 0x1b3c23686e08107 0xb3c18d85c10cee))) (q (q (w 0x98c13a850b0ef6 0x1dc400e80830566 0x1cdc149852b09ce 0x65c0c7877d02ba) (w 0xbae000875d013a 0xbac00780130c69 0x5740c8809d032a 0x4095876d02c6)) (q (w 0xc43ae856b0ada 0x63c56d412b8712 0x152c2a0874b013a 0x1d743b8856b0256) (w 0xc61c480010062 0x4ae00780130f11 0x36c40289bb0fe9 0x400e825b0ba6))))) (q (q (q (q (w 0x175c3fb42f38ec2 0x1e2406c822b05e6 0x1d843f988010002 0xbfc23487f485e7) (w 0x1c40fb804b0c56 0x1ffc0ca818b0ec2 0x1d043d98001032e 0x3a4295814905e6)) (q (w 0x1ffc2b684e70ec2 0x152c0c78ae3032e 0xe242b5809d032a 0xbce01887b30002) (w 0xc7400dc14b0035 0x7dc0e680430132 0x1fe41c886fb00da 0x2742a587f305e6))) (q (q (w 0xe242b5856d01d2 0x52e01887b30ec2 0x154404c82cd0035 0x7dc0f081cd0086) (w 0x93a00dc09d00da 0x142c06085c3054e 0x53c0a4825304aa 0x50416682d306d2)) (q (w 0x784025855115c6 0x65c005807103ee 0x96a021c09d031e 0xb34115850b04de) (w 0x235a060c55115c6 0x23c41f5821b014a 0x142c16c82fb0b6a 0x4ac0c781970ffa)))) (q (q (q (w 0x1ecc0ca878901b2 0x2912179c0010ec2 0x201414984ab03e6 0x52423687a50e82) (w 0x53c33b88070506 0xbcc167831b0a06 0x36406081830a9a 0xe343fc80430f12)) (q (w 0x4ac00d86fb0722 0x65c0c781950ffe 0x3a404e87f30316 0x42b6856b09ce) (w 0x1ecc3fe87610712 0xc40a588091002 0x1fcc1c886fa8037 0x77c0a280608087))) (q (q (w 0x142c18e8099059a 0xe4437d806d03ee 0x63c2d78a770fe6 0x10a030c389032e) (w 0x1840fc807d00da 0x1ecc1c48a728087 0x134a030c0310036 0x524163409985c6)) (q (w 0x4ac16789390cee 0x65c0c781950a16 0x1fe42b5854100c2 0x1d841c480010086) (w 0xc400d87b30ffa 0x18606c89b88087 0x7dc0ca81c90f11 0xc22060cae903f2))))))) (q (q (q (q (q (q (w 0x2b1412d818f12c2 0x364005801300c2 0x7ce4b08ae28297 0x15ac0a585450941) (w 0x30451c80430a0a 0x1d843fe87b30036 0x6e00083890062 0x1ff428284a10295)) (q (w 0xc62b585450ada 0x62c0cb80990ffd 0x1b34115889b04c2 0x6ec2e081f30fea) (w 0x740a5826301b6 0x15b427380d90ffa 0x201c2b580e90fe6 0x43b087b30062))) (q (q (w 0x10e00e849c8063 0x2b8c0dd85210ad1 0x2b1413081c70486 0x2c00987b303ea) (w 0x266000876101b2 0x287c26a868f0961 0x2424476889b0bfe 0x3a624b88f30cfa)) (q (w 0x134c57184e713f5 0x19b4403869704de 0x62c00e8409073a 0x40cb87ff031e) (w 0x36c3fa82630f66 0x23341c3414b8ec2 0xb6c17187f300fa 0x249c3fb88050296)))) (q (q (q (w 0x175440485dd0bb2 0x1ffc3b080db0fea 0x52e3d98001032e 0x2acc03e835d0691) (w 0x15140e385dd03ee 0x63c0a5806115c6 0x2c3d98099032e 0xc601880010ec2)) (q (w 0x1b7204cc2e30319 0x19403e87f30652 0x1fcc32d868a8297 0x2b2426883950d32) (w 0x1ffc203880109ce 0x1425585690fee 0x7e40c588010016 0x2cc0a0418d8ffe))) (q (q (w 0x15a42e281bb8b12 0x1e9411780cf0506 0x8fc0a041f381b2 0x7cc402818d058f) (w 0x734332818303c2 0x7e40fb8197031e 0x4c00287b30036 0x43b080d90016)) (q (w 0x2742b4418d8062 0x1354267818b09ce 0x25ec01888010956 0x6c03283790cae) (w 0x63403e87f305c6 0x1fe20f9c7b30ec2 0x16842e283a71412 0x176c14188090fee))))) (q (q (q (q (w 0x33c080824b0ba6 0x20143d2822f0b12 0x19f420483bf03e6 0xde432b89090cd6) (w 0x743ff866505c6 0x4c3fe801b0002 0x1f43f980650062 0x4063d98761031a)) (q (w 0xbe411782b51435 0x4040cb85b704c2 0x1ecc203818d00fa 0x43b080d9000a) (w 0x1f455040318062 0x2d405881970282 0x1fd406d825b158a 0x4c00580d90062))) (q (q (w 0x1ecc3b08001000a 0x4060a087608063 0x2baa0c6c0370ff1 0x134c3fb84e70bae) (w 0x19b432c86970d16 0xb8c08080c7081a 0x304400801b003a 0x7140cb87ff0316)) (q (w 0x1e24025862b0fea 0x40fb81f9032a 0x1d843d9803115d2 0x262c1d583a88203) (w 0x7cc08087f283e7 0x1e24025804f0c56 0x7e40fb8197032a 0x1d843d9803115d2)))) (q (q (q (w 0x139c57540318002 0x218434b803309a6 0x62c20680370cda 0x7dc0e281c903f2) (w 0x19f4273810a8203 0x2104019849d15d6 0x7e40c58101108a 0x4060fb81c50392)) (q (w 0x176c26884ab1099 0x19f441f84e71136 0xcc24e88e515d6 0x1d2442488410e02) (w 0x7408082e3108a 0x7e40c580310036 0x4060fb81c50392 0x28342e7827f0769))) (q (q (w 0x3ac085c4910ad6 0x2b6c019824d15d6 0x5540a3810110de 0x94c06982b302a2) (w 0x65c0188935018e 0x7140e4800103f2 0x239442b403383ee 0x21e443187090ea2)) (q (w 0x406122825a81d7 0x66456d82f38566 0x18ac019814085ff 0x289424840338002) (w 0x7dc0c281e112ca 0x6160fc8197126a 0x55431d81430f31 0x50418c80c701b2)))))) (q (q (q (q (q (w 0x7e40cb81950066 0xc400d8001003a 0x44423883208067 0x164c1e586d0860b) (w 0x21414988170a66 0x176c3e787c70f96 0xc143de85d70bba 0x19f447686710816)) (q (w 0xfdc24e82dd05ca 0x51c37b87bf0e7a 0x25c401c815102aa 0x1ed43dd8141018e) (w 0x74019877f0f82 0x431580310036 0x214295810a8067 0x51c41e882f0e8e))) (q (q (w 0x9340a6815102aa 0x66456d82b30536 0x7e449a8185032e 0x18ac01987b91062) (w 0x2142019c0310002 0x42e3a4884113ca 0x29c416882d50769 0xc40a8813905fe)) (q (w 0x73602581cd0002 0x96c47f80b51541 0x5540e642d181b6 0x40fb8935030a) (w 0x1f320e6c0330062 0x139c13182750b82 0x7840ee85690566 0xc4000801d0396)))) (q (q (q (w 0x152c4f287ce8397 0x11e43e642d58a56 0x2ec05e88bf13ee 0x205c096812f0b16) (w 0xa3414f87cf0902 0xb4c1b3845103d2 0x15ac50684e7076a 0xc400082d50ad2)) (q (w 0x1c643da87c10efe 0x1a0445086890c2a 0x127433e890907f2 0x1eec3dc87bf003a) (w 0xbca097c01b0dee 0x15a40d9879f04d6 0x15042eb813485cb 0xb9429589e50f9e))) (q (q (w 0x42400d8001025e 0x5440a6873d0f7e 0x72a172c1390062 0x9ac3cf41cb8096) (w 0x2c40d842f384e2 0x4bc179825e861b 0x1cf4084800105ca 0x4e40188151029a)) (q (w 0x127434088a10396 0x4be3df801b003a 0x72e3c083dd130d 0x6c40e585d90269) (w 0xacc12f80b1048a 0x4e409780db04b6 0x424018800102a2 0xcc0e6814702aa))))) (q (q (q (q (w 0x22844b640338062 0x127416a86810ad2 0x98c13a82f30f9a 0xc400d8001003a) (w 0x1454145412f8e7a 0x43456a816d0397 0x1f1c3de82670222 0x1f2c2ec85db0b82)) (q (w 0x205c2cc858d09ce 0x1f3c2b480850902 0xc40e8829f03ce 0x182c30a828d0f82) (w 0x127434088a10d12 0x4363e6801b003a 0x1f2c3dd87ab0b11 0x163406386cb09b2))) (q (q (w 0x9143e7825b04b2 0x743cf8a470922 0x1f3415987c30002 0x5b601885690b16) (w 0x6cc15585d304b9 0x23b42b4816d0302 0x6c00e849d0cfa 0xacc0a68719021a)) (q (w 0x1cf40aa87bf025e 0x5b60008031028e 0x15e29589e500ad 0xacc39e85bb02da) (w 0x4bc24e86811142 0x1efc00d801d028e 0x5b63e6803102aa 0x9740d880050335)))) (q (q (q (w 0x72c56a41cd848a 0x176c3e387bd0222 0x21411281cd0bb2 0x141452387cf12b2) (w 0x15a4273816d09f6 0x1274344860b00ae 0x1efc09782b3051a 0x6c00e81470e7a)) (q (w 0x15e000803102aa 0x38c555804f03e5 0x24d40fb82ff00c2 0x6540cb82bd030a) (w 0x15a20b6c18703f2 0x2b6a0e6c4c5098e 0x6140e6819902da 0x40198057126a))) (q (q (w 0x4f408040338062 0xcc000826b0566 0x9fc05440578062 0x4ec09e83b505a2) (w 0x142c13a814d02aa 0x7d42b48a0d032e 0x401481dd03ce 0x1b4038807700fa)) (q (w 0x73402b8adb0066 0x161415a40298062 0x139413fc1c702db 0xbe40cb826103ea) (w 0x2a3216aca0d06de 0xb8c44042e58a16 0xb8c3a34315907a 0x102418a80850ea2))))))))) (q (q (q (q (q (q (q (w 0x7424e867d11da 0x23a404c88628633 0x31405b83bf0632 0xb9416582cf02e2) (w 0x42c04e819704a2 0xb5429580690a8a 0x4ec09e80db04ea 0xacc0a68155028e)) (q (w 0x7402b8adb0052 0x734032801b0002 0x1c403b807d0062 0x97a014c03300da) (w 0x9c40c78057827a 0xc401980010052 0xcc09780568053 0xa40008031028e))) (q (q (w 0x2660aa803080d3 0x1e7c0d985f10ad1 0x4bc15980b78556 0xacc39e810d0062) (w 0x66a062c031025e 0x2dc0bf81e711a6 0x4f438c8101018a 0x1a41598021029a)) (q (w 0x51c04c87bf025e 0xcc01880010052 0x162c1df85888043 0x13542df84091016) (w 0x944450866b12f6 0x27432b86650316 0xb8c24883790a8a 0x1dec00d801d0996)))) (q (q (q (w 0x614032827104c6 0x843ae87710332 0x15aa014c0010062 0x11c0f0807f012a) (w 0x1dcc019c19703ea 0x6640c287670052 0xc4010875d0ee2 0xdfc27240298002)) (q (w 0x784117856b056a 0x65c0fa8261038e 0x1de41ed858880d3 0x1db41dd858b1292) (w 0x1dec3b883ad12b6 0xbac3b640998026 0x94404c856d019a 0x9cc2a28665013a))) (q (q (w 0x18d400980690922 0x6c3b4802900ea 0x6640c2827104c6 0xc4010875d0ee2) (w 0xfd410d40298002 0x2741bf895b083a 0x124416b85450ada 0x1d431a890100d2)) (q (w 0x3343b640698ee2 0xc404a8a1102c6 0xbec20d40998042 0xed205bc43f0766) (w 0xb5c2b680b7118a 0x153404c807f001e 0x1a424882730a8a 0x1dc40cc81850052))))) (q (q (q (q (w 0xc4010875d04e2 0xa403480330002 0x1dc40cc818504e2 0x401880210eba) (w 0xce24e876c8053 0x7841b785850045 0x6541cb81f504c2 0x6640c28029000a)) (q (w 0xc4010875d0ee2 0x238401940238002 0x170403f86d71256 0x15a42b584e7012a) (w 0x94c0fa804703c2 0x6640c28023003e 0x6c000801d04c6 0x1dec3ae87710062))) (q (q (w 0x11141b740238042 0x1242014c1e703ba 0x2172019c197031e 0x7e431a807f0026) (w 0x7c12f4069808e 0x7e404a80690133 0xce3b8856b0066 0xcc0fa85210139)) (q (w 0x4010875d0046 0x1dac1e6857480d3 0xde441085dd099a 0x2bac1d6876706ee) (w 0x16ec27384ef0ada 0x1b9448486bf1142 0x1de44a485e70dbe 0x1dec3b78759003a)))) (q (q (q (w 0x1bcc0cb8773051a 0x1df44f2876d02c6 0x14ac3b88adb0e96 0x63c09487370066) (w 0x1d74159802900d2 0xc4011801b0002 0x154204ec0650042 0x142a05bc3650bb2)) (q (w 0x65c2b68191039e 0x1df44f2876d02c6 0x14ac3b88adb0e96 0x63c09487370066) (w 0x1d74159802900d2 0x8c010801b0002 0x27414340c58062 0x3141b28551016e))) (q (q (w 0x1a40c78adb0e96 0x8c15980290066 0x1d743b880310002 0x11419d40238042) (w 0x10143b5819500fe 0x47c126815b0116 0x17442e7850509f6 0x5840b183ad094a)) (q (w 0x9d415980210eba 0xa601880010046 0x112c40585b30a51 0x35427389f709a2) (w 0x5942b48773096e 0x62c0cb80950e6e 0x61414e81e703ba 0x1dc4150825d02fe)))))) (q (q (q (q (q (w 0x19f444d82b30eba 0x84014876d093a 0x8c13a801b003a 0x1da2019c0310002) (w 0x724171863501ba 0x13440fb87671016 0x1dcc04a83af09a6 0x139c27d818b02ca)) (q (w 0x173412c802501fe 0x91414c82ff13ee 0xcc0c08183049a 0x1db424e867d1136) (w 0x1dc400d801d0052 0x9d415980210eba 0xa601880010046 0x1db40b181910105))) (q (q (w 0x4a43be8737010a 0x13ec08f852b03ce 0x1d742b6856b0a0a 0x8c13a82b30042) (w 0xaaa019c0310002 0x173c518811f0892 0x9d40ae84a50ba2 0xb8c1778634808b)) (q (w 0x134c12d8769045e 0x62c0ca80ff088e 0x27dc04a81f502ca 0x1dcc053818503ba) (w 0x141427d802b15c2 0x127433e889b09ce 0xcc01480450eda 0x74010875d0566)))) (q (q (q (w 0x401182750036 0x179c3be40698062 0x1734295858b0b3e 0x176c17b407f8ad2) (w 0x62c26884a90b12 0x91451882ff04b2 0x1a43b98183049a 0x1fc273850509f6)) (q (w 0x19f433f889b11ea 0xa4022876d093a 0x9d4159828d0066 0x843ae87710046) (w 0x400e801b0062 0x26405686348037 0x7e4023825f04b2 0x1dd4068876a8043))) (q (q (w 0x1cdc3be85d90bb6 0x63c15d802b0b3e 0x9d41598021032e 0x400d875d0ec2) (w 0x236c40b87988047 0x7044b2807700e2 0xaac15387a702aa 0x6c000801d024e)) (q (w 0x167c2c5828d0046 0x1c43224029849a 0x704155896500ee 0xc63d38155028e) (w 0x14b429b83ed0c71 0x13ac40485e70bd2 0x25ec20484d309aa 0x195432b88f50cd6))))) (q (q (q (q (w 0x1ffc3fa82e306f2 0x62c0cb839301b6 0x7d43f986fb0f4a 0x19403e806d15d2) (w 0x1fec152896503ba 0xc43f788030f66 0x162c2cf824d0052 0x15bc00d8001003a)) (q (w 0x42014c28d0046 0x2ba40ee826f04f2 0x7e40fa8047158a 0xc63fe81971252) (w 0x1a2c2f583510ca5 0x19fc48488f51122 0xe3c23784970cfa 0x176c3fb403385c6))) (q (q (w 0x1e1c2b7801d0066 0xc22019c7fb0fde 0x2ba40c7824512ca 0x38c3d2825f04b6) (w 0x1ecc3fe800101b6 0xa9413782ba808b 0x1fcc03e81f912ca 0x1fd40a487f90066)) (q (w 0x174c1538809008a 0x200c3d980310ffe 0xa3401180010036 0x65c15d40318052) (w 0xcc02b81f88067 0x1142e981c0808b 0xa4018827502aa 0xa601180010036)))) (q (q (q (w 0x1e242d181c515c5 0x7dc0c781950066 0xc63d28ae903f2 0x2143a081130281) (w 0x1743a040578a5a 0x15c3fc814902a6 0x20043c488090f66 0x200c0fb81c7038a)) (q (w 0x9e41378ae301b6 0x65c2e385c50b3e 0x1ecc0188253032a 0x6c0118029144a) (w 0x5243a040578002 0x19f435687f900ba 0xb8c1c983791212 0x1f403687f30df6))) (q (q (w 0x94c3ff805700ca 0x200c00e8197032a 0x9bc57180db0fea 0x171c2e2859f04f2) (w 0xa451287b30062 0x15e000801b0046 0x2ba406c822f04c1 0x12a42c4405d83f2)) (q (w 0x102426a8069877e 0xde432b866b12f6 0x1fcc37d82e30726 0x74032807d00da) (w 0x6ec3c4407f8f66 0x7dc0e381c50cca 0x944129805700fe 0x9bc13c87f515c6))))))) (q (q (q (q (q (q (w 0x6c401803101b6 0x65c3ff81950316 0x28943d9802300ba 0x5ea011c0010052) (w 0x8b41178ae3038a 0x22ec26a40298256 0x195c335897b0812 0x1ffc3fa82e306f2)) (q (w 0x96c0c5819701b6 0x364032801d04c2 0x1bec1c9800115d2 0x1d8403e87f300da) (w 0x14b428c40318f66 0x19542eb86a51012 0x12ac0a583790fee 0xe4c032801d05c6))) (q (q (w 0x1f43f9806d0df6 0x13c402bc7b30ec2 0x71c0df8801056a 0x9443fa8ae303ea) (w 0x1f402280db04f2 0x406c822b00ee 0x200c01188050062 0x1d843d98ae90036)) (q (w 0x1fdc1db880080bb 0xd8c2eb85d50fea 0x65c12887ff0a8e 0xe4c06c80710ffa) (w 0x1f43f9806d0df6 0xc405a80010456 0x1ecc5748803100a 0x15c3ff407f8ec2)))) (q (q (q (w 0x71c40082b509c2 0x9e42e287f515c6 0x7d412e81bf01b6 0x201401880010456) (w 0x2ba400d88030046 0xc602e87610f66 0xc202bc2e307ed 0x6c02e858b00fe)) (q (w 0x92418640318046 0xda02ec14104b6 0x1fd403fc01d018e 0x9bc0e38ae28107) (w 0xf1c0b5825b1002 0x8fc3c487f70162 0x1d840a081090096 0x654095818f0316))) (q (q (w 0x40cb87ff05c6 0x2634400408b8f66 0x36420680c10cda 0x74171808b018e) (w 0x7dc01188050ec2 0x7e40cb87ff0316 0x22e3d980010062 0x38c315804b05a1)) (q (w 0x1d841b8808b0fea 0x7e40ca819703ee 0x22e3d980010062 0x2561ca8103122d) (w 0x36c1378ae3038e 0x8fc3c480b104b6 0x65c3b081410096 0x40ca812b031e))))) (q (q (q (q (w 0x13c4a940998f66 0x26406c80e30f12 0x7dc3b0808b0fe6 0xc40fc8195032e) (w 0xb12018c7b30002 0x84019893512ca 0x2ac4512801b0eba 0x16d4000803104ea)) (q (w 0x259416280448117 0x16d45588a25126a 0x6cc2e6409984ea 0x291c14d85ef04ba) (w 0x22c0aa80990382 0x9d451280230036 0xaea045c0310002 0x97c52385ef0326))) (q (q (w 0x1d744ef813d0382 0x292204cc00104ea 0x114054824d0bde 0x5440aa813b027a) (w 0x2b82022c275144a 0x63c1268547053e 0x1140108033032e 0x2894558808b0132)) (q (w 0x6c011803104ea 0xea010c0010b6a 0x1eec3de802388e2 0xc639e87bf0f96) (w 0xfa01dc03304bd 0x65406f8ac50082 0x46c08c87890012 0x1063d987610002)))) (q (q (q (w 0x6544d2804b11fd 0x240412d825f0162 0x4ac0ba404581b6 0x7e40fb81950096) (w 0xd32045c0b115d2 0x7dc1ae804d0a4e 0x1fcc03e8a770752 0x226c26982db05c6)) (q (w 0x1ffc27485c10d9a 0x96c0c5829504c6 0x201c00e804104c2 0x200c02287f50116) (w 0x1d843d980210036 0xc7c334408b8002 0xb8c4898a1e8133 0x1e2402589a4813b))) (q (q (w 0x22c06f80d90256 0x22e3d987610002 0x245416d82e30861 0x65c02787ff09d2) (w 0x1e240fc81f70316 0x38c06c87f515d2 0x400e80c701be 0x200c40387b30ec2)) (q (w 0x504053c0210036 0x17a054c7610116 0x1c4000825f019e 0x843b080a70152) (w 0x22fc04740b78f66 0x11f4065823d01de 0x1d0438e85bb0b82 0x5240a7860f1142)))))) (q (q (q (q (q (w 0x24743fc865d0cae 0x1fd417183f706f2 0x743ff82d109d2 0x1fec3f787870002) (w 0x1ecc48187f30726 0x65c05b408f8ec2 0x1c404d86fb011e 0x194574806d00ee)) (q (w 0x201c04580a70152 0x43b088030f66 0x1432045c0210036 0x662047c4e11436) (w 0x9c404784c304fe 0x8400d825f04c2 0x29e0fa80010116 0x103427382db123d))) (q (q (w 0x1a9c450866b0b82 0x174c3be852d0a32 0x71c25482b50eea 0x1dec5708769011e) (w 0x98c138826b0eee 0x5cc12c80d901ba 0x29c063801f1526 0x7e40fa8047037e)) (q (w 0x6c000801d1252 0x962053c08b0042 0x71c0cc825f145a 0x7e416184c30cca) (w 0x18d2054c04703ea 0x96400f80ad027a 0x11c0fc80ad84be 0x2b8403b8650816f)))) (q (q (q (w 0x30613582710332 0x24241bb83290185 0x13a41c985c10d9a 0x1dec3b987750ece) (w 0x1dc03d86f30eee 0x8400d801d00d6 0xa5c366406b80ca 0x203c2e0839305c6)) (q (w 0x36c00a84e90f1e 0x18d4320863b057a 0x71c03581730c8e 0x6c000801d0182) (w 0x98c032808b0042 0x1a8c2008136802b 0x162c3ba877d0b62 0x71c0ee81df0ba6))) (q (q (w 0x1dec57087730b12 0x2ac05780a30eee 0x54117826101b2 0x2dc131827104d6) (w 0x7d40fc80210036 0x22c05380a9008e 0xf0c30e40158002 0x5a43b486230816)) (q (w 0x18d40d0830701ba 0x74063801f01ee 0x643b787630002 0x10742b1876a8033) (w 0x89405a857b0bae 0x1df400c8261144e 0x147428c83510a5a 0x226c4a086bf09a2))))) (q (w 0x1b64366861311da 0x13a44e785c105b6 0x1dcc3bc880b0eea 0x743bb877b0e2a) (w 0x98c010801b0002 0x19819e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,182),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,133602475368614),(12,40213893525849297030653068638130618410),(13,1974448),(14,89),(16,2039984),(17,517967289569173533),(20,601696894284350887331099902086),(21,869298643206914205),(24,8929233057853084123292),(25,75264635363083714307678375),(27,3579064714900986707990),(29,75264635363083714307678358),(31,74960485199097860952604807),(32,136354140258459),(33,23623114832),(34,64986515105347048192565398),(35,96768768655499),(42,25942869589365911835397812233286172942804801708044),(43,3225284443646134414323884120203281),(46,74055635504290659795386510),(47,5030609568039029571890343912325258),(48,828762948898119827),(52,1099011911687364691),(57,113810124980367),(60,1103514963975757970),(63,680096875886018630),(64,36574175471427282584936465),(65,7896071237695781339206),(66,68726725287965),(69,1573040),(70,37388452277731099324008110658832539729),(71,9150666051479267508390),(74,38884584370724171464149310769110007942),(76,61356343049228447222644762),(78,284757644907386598719950020646),(80,1139516820946280621),(82,1410064282317896814776888244430227721372075256288901759048),(83,127005405601958),(86,828762947891355786),(97,16308748378),(103,1515673),(109,14429921439),(112,576949579437753854169768378502),(116,79328026359724462025801966705613249421111220983054354),(117,579425459885309025342553112655),(120,310374741417593117706245391363258468130972),(125,2609497563135674282560103529651492589317382294),(126,69823804974949734867583110),(129,8634058125027780444298),(130,788225053686874250),(139,512567024549294909423969067034),(142,41376785453249355304201380304264609946),(144,8412728724089973891266),(146,1121514518809747640),(149,13087801478),(153,542276074630089514597558976598),(154,579423646275164641215158288410),(161,31133418919791602235465750),(165,31905021714226775826050789370902544471),(180,161630893957126),(181,2332742054721546701969483549163546),(182,15705333939),(183,29922832695026112912244742),(184,873790146729820294),(187,124804368777350),(188,14905419600110310195234),(190,873797843311214726),(196,107214464712872),(198,67706929844508139585060886),(204,68915892994512863035252908),(205,1035923583082487942),(206,616567892451844588970341572791),(213,1052280467530134745602920226833),(216,133052988022930),(220,2028466291749516060052333485178886),(224,1135039062526664878),(225,13724936101522781667380),(229,94904698711882854738313242),(236,1022603762376493120289075970074),(248,153824246902122092289668271055942659096593),(249,596756620066319953411897024646),(276,8412710711340798976150),(280,981902380739747986),(282,3936251688831021646868734085245998621891297314),(287,8080547694432385982598),(288,284758551601751309140934049814),(302,1089972277175812262),(310,1860043827621675046),(315,2776776291823557941356247600200231720301248654),(317,3579064710502268674062),(318,297137346941367964621597106216),(320,41377130286399058367120478409686564960),(337,5132053815193506356032459261747372),(340,711637468185469018),(346,16242262243),(347,2028466290842674116885172300431366),(348,68917073721254765286482070),(349,9187577558973266985127),(350,113812541137055),(355,66195846712790105633964166),(356,26254788500237029417818775965546029081),(360,569517405434962017293123534982),(377,869296445190422700),(378,5030636812392518036413970671386770),(379,119861331779735),(380,963883583378350214),(381,1035941177416278150),(382,133055739748507),(385,824246153117778006),(386,470967413136145207820282816565111322550278),(388,1026919683100868776),(394,9298194954321929101383),(406,470967413136145208122661845421358292639750),(408,2535581007851665260734022372622370),(410,2535600816102142132265419658395682),(419,1053962173398221003),(421,614091709994199940024247746712),(426,2535600817311215543840439949131810),(427,3837359656632313913361),(429,129661279064764051601571852),(431,68916852369334729495330955),(432,12987435648587183956056),(445,186346302548755768541633669043863483951232680937439261),(453,13245271208861257801798),(458,70730204160225930347012234),(461,36574286196931021798768688),(468,932356186829086879),(472,20771479616323561899027244192165543965),(476,1080987069898670224),(486,2332724719933924086383570313297926),(487,614090803521236669991086063672),(488,911193691685830513700486651984),(490,13208855131962831855654),(497,96218677100583),(499,1089990970819895442),(500,1089990970954113170),(505,126034796753829742013726740),(507,3225284441832413639001165600964625),(508,12322816898391328563207),(510,614085965087371680664928272401),(533,1135030266030686301),(540,281379624555351622623696464759050913061606885838831660),(543,8412728726839155589314),(551,1117024664621293736),(553,279807093823638639888784769041),(574,13872496541112807530521),(580,995401079087431770),(582,64685206127272410331078795),(585,1135028616763613340),(598,194620672491619),(600,194621209395299),(603,16242229475),(612,128654740119690),(632,318541850469825070187335589193043858735206),(636,13282196222757367775272),(638,1085497268072218825),(640,1121523315976364201),(643,1117024664621465768),(644,1080992019110232232),(655,1085496718383513803),(670,1058442130840871051),(676,26599578134329822517215302),(681,1135039063399211180),(703,963876433800462422),(705,16443400371),(718,74959267578856266007511130),(762,14351864145614343323654),(763,69521130766660912129622150),(764,14499438098204019736582),(765,14315123789751604543522),(766,14942159955973048975366),(767,8296332496021207130562548075782162),(768,15089887040847405711394),(770,37783396497491139636985912),(771,3481969),(773,3547451),(775,3547409),(777,3547417),(778,3547421),(779,14499591230488700059682),(781,129359342613637189834522644),(782,14499591248083033849922),(783,1860035030454681622),(786,129661131472797063147208712),(787,12765664863547799822365),(789,968374535870169230),(790,3187043),(793,4169432588351825379376),(794,86871217619078),(795,14942313105852063088706),(797,1035908187906162790),(798,3579078226249758515226),(799,1089951383434608754),(800,1080944184179867760),(801,15052993570294320398402),(802,702641815480746012),(803,1116972981198831736),(804,1053922586415644778),(806,1657454962584191024),(812,3481935),(813,3514703),(817,118761685434439),(818,15705358563),(820,27506309415048039130251290),(821,3449175),(823,3514711),(824,3383643),(829,1080977166776803345),(834,4464634540575601393744),(837,100949254004974105169363023),(843,3481959),(848,13318999609771288756258),(849,309521584107542001946609549368),(852,3481963),(854,1585329197751664657),(856,5111781311226121239412233716990152),(860,202866405605456),(861,16711622830),(863,3383667),(865,3039567),(869,14429831319),(872,2028448957264014187361744988487686),(881,8634058125577939419334),(890,9298244509318241714380),(911,3122240455364105195389349438561857214248787978),(925,563009333156724765),(930,1040449725315334227),(964,105562915291270),(967,927821796849270862),(969,963869287847886934),(970,981864992377716826),(972,1008886590141939808),(973,37783212016548399215509552),(975,98967724851368),(978,1094475876803010707),(983,1135013221050491004),(1029,1089999763288154211),(1031,963850593868234838),(1032,563013731203301405),(1035,4612208489316382900253),(1037,1715933587683737680),(1040,12322888955985366491143),(1043,27808651554922487624187926),(1044,1134987379708313724),(1083,14315123807345938333762),(1091,1135013220848730224),(1095,13429788191944845393964),(1097,196819561537603),(1098,196819561537571),(1099,1139547610493149365),(1100,113813011112078),(1101,3383655),(1102,9150621011627119288416),(1103,105560230518867),(1104,3449209),(1105,36574175475925936020848688),(1107,9150593986187708997784),(1110,36574175471427284195803161),(1111,4464634536726706651192),(1112,13872496542763753201752),(1113,36573843430029008950460454),(1114,8855473062466563088465),(1115,711647913545834577),(1116,2028448957264014187371642338213922),(1118,977398780709625990),(1119,16616688715103144019930474951534026758),(1125,1697919189174255664),(1127,68915892985502365178314899),(1131,616562149611430015519090466991),(1133,9297875165764312416380),(1136,3514721),(1137,3579082731499056349210),(1138,3948040130970779885585),(1140,1008893737302753358),(1142,3383639),(1144,9187505493132019597506),(1146,3416445),(1148,70428415436174596618125454),(1151,7932924192900087103622),(1152,14430003350),(1153,932341340804694166),(1156,3383631),(1157,4169401058206027431950),(1159,34760011924706101771681818),(1162,31435871735624143372337174),(1163,1035945575462789254),(1167,1044962120432017583),(1168,1040432130981970062),(1169,69521130771167260603170950),(1170,8929260079443331440723),(1171,129205501878355),(1172,15503745190),(1174,13208413754460270542886),(1175,614090803520939380733129392166),(1176,8634085096041432768608),(1177,129206845071506),(1179,16711983288),(1181,72543814295617704243101838),(1183,1080987070167130256),(1184,3383659),(1186,1040445877024571527),(1188,1135043456143368307),(1190,542282418907747000173245890589),(1191,936862532081139847),(1192,8265127720761850642528),(1193,8486466158039661658246),(1194,69521315265629591570571398),(1195,69521130771167260804972683),(1196,5111736730875752244242743737704604),(1197,8892357580805304344770),(1199,87421510336535),(1201,869292046606909552),(1203,96218677321870),(1207,14020088508102268911676),(1208,824254399991963786),(1209,76171329700796180517765298),(1212,13577366650333239574576),(1213,3449191),(1216,114363102093451),(1220,106115489988665),(1221,936862535503962271),(1223,1044953873692164216),(1224,8560262133282249810035),(1226,968389382498336903),(1230,12885917802),(1235,1058442130840731787),(1237,981902376980627483),(1238,14020088505352415838237),(1240,3023201),(1243,594281042735798494028914639023),(1246,127007620407462),(1249,594278926562126282770917613712),(1250,3579082731499056414746),(1252,534854176828931903333271257224),(1253,106114550325264),(1256,1540314091594899526),(1259,927837187662864455),(1260,1121520017039089872),(1263,1843374),(1268,4169450606599229603919),(1269,4361238062473204929685562686955654),(1270,1661896989761962076),(1273,1612380482799722594),(1275,1121530462130938039),(1279,1121523865061171383),(1282,8929206035155875692742),(1283,11677958250),(1285,16979968106),(1287,1053938531213361290),(1289,15772008562),(1292,16979968090),(1293,127008761258150),(1294,828762947153215635),(1295,103367400792108542938767439),(1301,9187505488733838868674),(1304,1121529912375042229),(1309,282282369181081190045405478946),(1310,1044962122311327951),(1312,4169450602750334599185),(1314,14020088512500852293692),(1315,1139516821281816744),(1320,1085495067505434827),(1321,1085473625149415598),(1322,8634058129426230091926),(1323,106114550325276),(1324,1135040712935071945),(1325,1540340479873966102),(1329,12618090910408166268950),(1330,12618090910408166268998),(1331,1558296054712647709),(1333,16979968114),(1334,75264044999737504878420162),(1338,1896081971361939544),(1339,936862535235526815),(1343,36574175471422335722389542),(1352,986384536802803850),(1353,873796744135131270),(1357,75263897245622236261613712),(1360,8486470663288824971398),(1363,8633900481444676976775),(1364,1040432681274695830),(1365,7158124910807975280774),(1367,8929052894624253919378),(1368,15369437304),(1369,1062978720112394410),(1372,32342566145363964701524006),(1378,7158165463547197513866),(1381,1121523865665282232),(1382,12322888959833724805134),(1386,3579078221851175133210),(1387,8412584591307564245127),(1392,98967590600862),(1393,105565197271208),(1396,864787346394071183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s390224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c1bc82e31081 0x5541b0870511d2 0x36c0458065003a 0x1b3436b890911c2) (w 0x98c00e84e90b82 0x175c450843880d7 0x3ac34083230b1e 0x51c24e890b115e)) (q (w 0x20cc1c9815510c6 0x2064384887910fa 0x22c00d801d00d6 0x21aa035c26300ca) (w 0x24240aa867d0d5a 0x1c3c1c982e306f2 0x1ac41d887f109e 0x1940458021003a))) (q (q (w 0x9ec433406b81b6 0x212c43d82e302aa 0x36c035870b106e 0x71c00c806d00fa) (w 0x22c00d801d03a2 0x7e40328047014e 0x5600a81f5037e 0x1c1c040815510c1)) (q (w 0x21c4437887500da 0x540cc8ae10e52 0x98c067827104d6 0x22c010801b0002) (w 0x405681f9014e 0x133a00ac04703f2 0x25ec45884090ae2 0xde432b88a10cd6)))) (q (q (q (w 0x21a4420839305c6 0x227438288e910d6 0x212a00cc065003a 0x7409c80e300ae) (w 0x1bca023c3910002 0xe3c1c9876d02c6 0x8d411e8a3a80af 0x1ae34088a11162)) (q (w 0x222a040c0610021 0x212a053c88109d2 0x214a054c837159a 0x11408c884114ca) (w 0x36433788691206 0x5c413186990f4a 0xb6c02788b309a6 0xaf453b898b03ee))) (q (q (w 0x1c141c9882f11d2 0x74435889d10c6 0x65c0ca818b0042 0x5440aa8001002a) (w 0x1c0a055c3890116 0x240c24c811908e2 0x5c434c80d911c2 0x7dc16d804f09a6)) (q (w 0x1f415e8a771316 0x1c3c37f86f109d2 0x2ac45a838f0742 0x62c010801b003a) (w 0x400a8197032a 0xe240458151028e 0x220c0cc87a48157 0x21640818023038e))))) (q (q (q (q (w 0x11408c89171096 0x13c32080d91206 0x1f453b898b03ee 0x1d4c433870b0cf6) (w 0x6c1c480ab10e2 0x400a8197032a 0x22c0a8814702aa 0x45c18f85f68157)) (q (w 0x46442c847115aa 0x1f44818109008a 0xb8c07440ad81b2 0xefc18f89eb1096) (w 0x44431e847115aa 0x6540c5801d11ca 0x65c43d881f0f46 0x19405440b78002))) (q (q (w 0x216408c814105a2 0x2b41dc8837016e 0x654005809b01b2 0x400a819710f6) (w 0x54438581470ea6 0x219c24e867d1212 0x7400d808b02aa 0x11c0a040a98156)) (q (w 0x27ac42540ad847e 0x2dc1df831f0792 0x2164088863d15aa 0x741dc8837015a) (w 0x40cb887b032a 0x245a056c70b10ce 0x12c1c388990c56 0x2b40fb80b7809e)))) (q (q (q (w 0x2a4320800f00e2 0x65c0ca801b0ea6 0x51c0aa8001002a 0x2a6055808b02a2) (w 0x46448b85270205 0x3640a0804512a6 0xaf40fb80b702e2 0x540ca819700fa)) (q (w 0x149c1ca40c18002 0x11408c89530182 0x2dc0b880d90282 0x65403e82bd03ee) (w 0x3060008015032e 0x31606c800b05a1 0x17fc20483c30c85 0x196c337862510d2))) (q (q (w 0x1a641c580ef0f4a 0x22cc269891504c6 0x1c9c417884105c6 0x1e5c409885f10c6) (w 0x400e886b113a 0xfdc41940cd8136 0x24b438489250232 0x19f444d88ed0812)) (q (w 0x163440b40d1893a 0x220206ac01d0526 0x8c42b80d50bae 0x177441640e990fa) (w 0x20e42558023106a 0x3a427482e309a2 0x127433e889b01a2 0x16741fb40d1803a)))))) (q (q (q (q (q (w 0x1c3c44482e3143e 0x2c068887f1076 0x127433e88ed02a2 0x3040ca80c5019a) (w 0x22c0aa814d0152 0x540c58001032e 0x346055801d0042 0x13ac18285db10b5)) (q (w 0xb8c410840909a6 0x21cc43f883b0e1e 0x215a080c01d0f52 0x1c241fc85db065a) (w 0x13a427a879d1066 0x98c08085c1097a 0x24240a880d10f4a 0x19f444d867111da))) (q (q (w 0x33424e86811142 0x2a40608195018a 0x65c0458155029a 0x8400a818b0002) (w 0x223a068c0ab003a 0x1abc2558377064a 0x5bc300884d00ce 0x9940ea83550f4a)) (q (w 0x13442af855904c6 0x24b445682df1042 0x1c0423e88b109d2 0x1c8c423882b109e) (w 0x3443c8880d1086 0x242444d86071142 0x127433e86830d02 0x7404d80c5019a)))) (q (q (q (w 0x65c0ca818b0042 0x5340aa8001002a 0x2a4055808b02a2 0xd6402a40678182) (w 0xe42c785fd0c86 0x336260880f109a 0x1c41f3823f0c55 0x2a8420d82d107ea)) (q (w 0x65c0ca80e31202 0xb7c41080cc81a3 0x80c13480d11056 0x180430b86290c62) (w 0x7540d2823d02f2 0x157c2ac85c105b6 0x22844968893112a 0x1854484889b0c0e))) (q (q (w 0x19f434186810982 0x7424e86850d12 0x13a400081950316 0x8fc16783e6819b) (w 0x2a84068862b05f6 0x2104007807101c6 0x40e0cb81950f32 0x11607180450c55)) (q (w 0x65431d884700e2 0x42e0008015032e 0x4361df83fd10b5 0x38c550862b0266) (w 0x191c427870f00e2 0x84081810b019a 0x400a8197032a 0x22c0a8814702aa))))) (q (q (q (q (w 0x19c06080a90156 0x31c163885a819b 0x3c03881430046 0x191c41d886b1112) (w 0x65c0ca801d10fe 0x32420541038002 0x5e42b880390bfa 0x8f439088390f1e)) (q (w 0xba426081d5034a 0x1704449889505c6 0x22c4268855f0ab2 0x226c47684e9125a) (w 0x228434186070cfa 0x7424e80e90d02 0x40cb81950316 0x31c4a8814081d3))) (q (q (w 0xb8c04e891510a6 0x218c41788690032 0x101c08180e9113a 0x65c0c5801d019a) (w 0x540a681950042 0x30405480ab0002 0x19c045815502a2 0x16ec1f788768033)) (q (w 0x1b342fa86250812 0x32406580ef0cde 0x22cc34c889b0716 0xb8c01c892d122a) (w 0x218c393882f0f32 0x22743cb881310be 0xd542e9883c813b 0x170417082e3034a)))) (q (q (q (w 0x224c44a855f0ab2 0x336274892d1162 0x154064808901e5 0x7540bc85fd0176) (w 0x157c2ac85c1047a 0x1a2430a86130d0a 0x228423e86830c0e 0x22600e849d0d02)) (q (w 0xa4c40b83550109 0x206400e85d31102 0xb741ab40ef8f3a 0x1c2423e80ef09ea) (w 0x2284066872b1066 0x1a0c340889b0c0e 0x7404e849d0cfa 0x19c05480ab0316))) (q (q (w 0x54401081550032 0x3040cb808b029a 0x2760008015032a 0x23b4338889b0201) (w 0x21ac24e867d1212 0x62c010801d013a 0x5540008015032e 0x2a4055808b02a2)) (q (w 0x43204ec0190182 0x1c3c0718aa107ba 0x32066c001109e 0x11400040ef8142) (w 0x14441bb404580e2 0x1a3c02a84b1010e 0xb7c0ea860102de 0x208449684d10abe))))))) (q (q (q (q (q (q (w 0x1854484889b0c0e 0x19f4341826704ca 0x12744f488ad0d12 0x210c391882b0e02) (w 0x1144208791101a 0x5340c5801d0072 0x334274856f0156 0x51c0a880c10032)) (q (w 0x6540cb808b02aa 0x42c0108001002a 0x660548067013a 0x64407830305a1) (w 0x65c0ca8067013a 0x660608001002a 0x1d5c47f822d01dd 0x38c12d80c501a2))) (q (q (w 0xb8c16f874906aa 0x19f444d892d05b6 0x1a144f4826304ce 0x1d3427488ad093a) (w 0x1ce438987510e8e 0x643a787550e86 0x53405580a90182 0x8400e8155028e)) (q (w 0x6540c7818b0116 0x660008015032e 0x1db438a89891159 0x63c015815d02ae) (w 0x65c3b980210ef6 0x1ddc02b8001002a 0xae04580190036 0xacc022c29b15c1)))) (q (q (q (w 0xd543be80558142 0x170416f81a504c6 0x181c450892d0abe 0x19f434186811136) (w 0x7424e868513d2 0x1d643b1818f0316 0x1dcc010877b09d2 0x15c0008015032e)) (q (w 0x22c00c801b0eee 0x9142c381b080cf 0x21e005825b0566 0x2b840e2805b03d1) (w 0x198a02dc26b055a 0x98c02d88b3087e 0x62c00e852b010e 0x1dec2748771031e))) (q (q (w 0x540cb87730042 0x22c00d80190eee 0x1daa02dc00f0002 0x2841ee877d135a) (w 0xa341228ae10362 0x1704131825b0566 0x1ad435b88f51142 0x74550805b0ab2)) (q (w 0x1dec2748195031e 0x540cb87730042 0x1cdc00d877700ae 0x1db4000808b0056) (w 0x2c00c876700ce 0x764194877480b7 0xf5c3b589330222 0x17544a4408787ba))))) (q (q (q (q (w 0x2a63bc880b013b 0x176c2c482f7010d 0x22c4254858b0152 0x1adc44d88a109a2) (w 0x13a40c5801d0d66 0x65c3b980210ef6 0x22c00d877700ae 0x95400c802b0e6e)) (q (w 0x112043c0150002 0x1240fb40458142 0x14b43ba81c91566 0x156429580450efa) (w 0x16c12982b3010e 0x1dec274818f0016 0x540cb87730042 0x6c3bb80570002))) (q (q (w 0x12604580190ece 0x11745338473056d 0x1b3416f82e70ce2 0x98c08885c11166) (w 0x2d41ef825b0ed6 0x26c06e8aa1077e 0x62c00e80490c6a 0x13a43b78759032a)) (q (w 0x65c3b980210ef6 0x6c3bb8001002a 0x643b3802b0e6e 0xde401e85fc8057) (w 0x99432d817906ea 0x80434c80c90196 0x24b448a88b303fe 0xac3b482e3125e)))) (q (q (q (w 0x5840b187150de6 0x1d9c02b80670eda 0x1d8c0c5808b003a 0x1dec274876f0eb2) (w 0x540cb87730042 0x6c00c87770002 0x11dc06187788057 0x22fc45881311292)) (q (w 0x32c07686150d9a 0x245434d889b0192 0x1d643b1801d125a 0x99413384e90ede) (w 0x7c201ec77d0ef6 0xd542ac855b0732 0x1acc36688b10b2e 0x6e4533404989d2))) (q (q (w 0x11dc39d8327065e 0xf542ec876b0eea 0x1d8c4a483550ef2 0x1dec274876f0eb2) (w 0xec42f440578efa 0x22c436788f50bce 0x124338889b00ae 0x1df401e82e905c2)) (q (w 0x994159828d008a 0x62c00e826304ce 0x1dbc3ac8763031e 0x843bd801b0eee) (w 0x400a81970ee6 0x58c37981610e2a 0x64045815d0e6e 0x11dc2ee876a807b)))))) (q (q (q (q (q (w 0xa4c35186050eea 0xb84174877d00ae 0x1b3444d86711166 0x1dec274801d0b82) (w 0x17542e9880a808b 0x6aa024c1970ee6 0x134402480450402 0x170436686d51136)) (q (w 0x1c543798737007a 0x740b0816302ba 0x1dec274818b0116 0x540cb87730042) (w 0x6c00c87770002 0x1bcc0378384807b 0x127435680458712 0x22cc36b82db11c2))) (q (q (w 0x15e274801d0b82 0x127435682db0089 0x1b5c44d88e1125a 0x9b2022c01d0d9a) (w 0x14b429c867d00d6 0xa4c24080850932 0x157a02dc4e9003a 0x1c54303815f116e)) (q (w 0x126423e81a50d06 0x74022848100b6 0x13a43b787590ec6 0xb841aa404580ae) (w 0x226c303892d0ab2 0x99c342867d0d06 0x1bcc38a83a10d5a 0x11439b815902ae)))) (q (q (q (w 0x15c13180550efa 0x22c00e803d0eda 0x1d643b1818f0316 0x1dcc010877b09d2) (w 0x1ddc0008015032e 0xf6015801b0032 0x7fc29685e300d5 0x181c268855f0ab2)) (q (w 0x1a1433e86831136 0x1c541d086ad04ce 0x1cdc0ac81570de6 0x1d643b1801d008a) (w 0x206a022c4e90ede 0x11dc16485eb073e 0x176c3ba876b0a5a 0x25242cb80a90bb2))) (q (q (w 0x58438a803d09d2 0x57439b81630de6 0x1143b682b3051a 0xac0c780550efa) (w 0x1dec00081970ee6 0x62c00d87770042 0x98c0458019002a 0x179c23b82a8807b)) (q (w 0x22c436788f50bd2 0x11dc4b7405b803a 0x1dd43b588f500cf 0x13442ec85db0d26) (w 0x16c4a4803d0ef2 0x5741598737051a 0x1543be80450eda 0x63c0c5808b04c6))))) (q (q (q (q (w 0x1dcc010877b09d2 0x6c3bb8015032e 0xf601580190002 0x176c3ba80670ed5) (w 0xa4c02d80a90bb2 0x134439b80490efa 0x1db444d88f502ba 0x170402b86cd0d9e)) (q (w 0x1dcc274802b007a 0x65c00c87770ef6 0x400e80150316 0x5604580210036) (w 0x295a00cc01d0931 0xa4c52b402b8902 0x13dc27a83550bd6 0x23d445085c10b7e))) (q (q (w 0x7400c867f0d02 0x1f343da877f0f92 0x1efc00d802b0042 0x55404580150eba) (w 0x6600a875d0116 0x51c2eb85d30061 0x5404589df0eba 0xb406380f6807b)) (q (w 0x291c0c981bd04be 0x36c01e402d8566 0x170427383cf005a 0x1a2434086131142) (w 0x1efc38c86f70d5a 0x1f3c4ef814d02a2 0x22c000801d0032 0x1f3400d87c90eba)))) (q (q (q (w 0x22200cc021002a 0xdc01c82e905c2 0x1dfc00e80c712e2 0x51c39e87b50f82) (w 0x1bdc1d0814d0e32 0x277c3df875d02a2 0x1f3427480010116 0x6c00a87c90042)) (q (w 0x224087828a805b 0x134417482e10a26 0x96c0c58225125a 0x1f043bf802d04be) (w 0xa340a3873d0f6a 0x182c00c82630566 0x156433e889b0d12 0xe8401087cd09d2))) (q (q (w 0x1bdc35686830c0e 0x53438c801d02a2 0x1efc00d87c90eba 0x54000808b13be) (w 0x10741a587ca805b 0x24b426882db0956 0x1eec071825f0316 0x51c00c8263005a)) (q (w 0x1bdc356867d1136 0x1d740a6801d02a2 0x404589df0f7e 0x1f2401087cd09d2) (w 0x1f1c3e2801b002a 0x174c12e85d50326 0xacc523829b0002 0x54045801904c6)))))))) (q (q (q (q (q (q (q (w 0x860aa81c08033 0x82016c3a11395 0x22c00a875d0032 0x15dc50940158036) (w 0x8e42fd862d095a 0x14e42f487c7050a 0x132c3e0877f12f2 0x6600a81fd0aba)) (q (w 0x175c3de83c514d5 0x14bc32180bf07e6 0x53439e8719140e 0x75c11c8601028e) (w 0x1f043bf875d003a 0x6e3d987cf0f6a 0x4b413280bf1171 0x51c0a6873d0e32))) (q (q (w 0x863da87c10efe 0x51c39e81111431 0x14c401087b30eba 0x18543d9875d0a5e) (w 0x6400d87cf0d12 0x13d42dc86bf11ea 0x1a0c303855d09ee 0x19fc33e801503fa)) (q (w 0x1f3c505801d092e 0x19f435f85b90032 0x1a0c303867f11ea 0x6627b801d092e) (w 0xa3c11b81cb0f8d 0x863e581c30bb2 0x180414881d30515 0x1b2401085910ae6)))) (q (q (q (w 0xfbc1a886430c6e 0x1f043bf8a6708b6 0x1cf450c81110f6a 0x19f433886890c16) (w 0x22842df83550f9e 0x1a0c303855d0d02 0x540fe801d092e 0x640a387b50efe)) (q (w 0x1ecc3ae84f709ea 0xa3c05e861a8033 0x1a8427c4021844e 0x14c00b86d0807b) (w 0x24405f80bb06b2 0x6a407c80f70126 0x3ca010c021007a 0x17e40178091002e))) (q (q (w 0x15e4096809f021e 0xf434e82270476 0x840d3801b09f2 0x1f043bf81fd003a) (w 0x17842c584cb0f6a 0x7440a3873d0f96 0x543cf82170dee 0x9740c9814d0e32)) (q (w 0x139c44b85cd0b3e 0x1aec2aa81c10002 0x5e3d9875d0f9a 0x244071806500b9) (w 0x5c180830b08a2 0x1e7c10b814d0dee 0x225c2cf825d0326 0x27fc2e681c107fe))))) (q (q (q (q (w 0x157400c87cd0d76 0x184c30a86bf0c0e 0x1a0c33f88e10c1e 0x7424b86890cfa) (w 0x1ecc3ae801503fa 0x12542aa84e70002 0xdc16d84e2802f 0x97c06386cb0f76)) (q (w 0x741798221035a 0x1d743d9802d0aaa 0x295a00cc001002a 0x6e2eb87bd08e2) (w 0x60c00d802b0f5d 0xb400b81510032 0x139c3d9875d002a 0x5c0aa87be802f))) (q (q (w 0x1f2a00bc7b30eba 0x23d43e6822d148a 0x162c33f85cd049e 0xa4c24088170932) (w 0x417984e7003a 0x1f2410c821d0f3e 0xabc4ef87bf002e 0x1d740a3873d002a)) (q (w 0x28f409a40198f66 0xad43de80310222 0x139c2ea85d70ba6 0x1f244ef8015043e) (w 0x1d740a3873d002e 0x16e407a401b8f66 0x96c30987cd018e 0x2e412386890b9a)))) (q (q (q (w 0x205c00c84990b16 0x6c44382930902 0x51c0a6873d0e32 0xbcc273875d003a) (w 0x86410e879f0002 0x543d980170f92 0x221a00bc9df0f7e 0x6624084711432)) (q (w 0x1ecc2aa801d0932 0xb42af401b802a 0x1ecc3ae801503fa 0x6c3e44017802e) (w 0x6e359867d002e 0x1cf400d89df0f7d 0xb435c80168037 0x1ecc3ae801d0f92))) (q (q (w 0x277c3df8a53002f 0x62010c7b3002a 0x1d1409a40198aaa 0xc408889c501c6) (w 0x17542eb85d30f7a 0x5c00c821f003a 0x1ecc000873d0f7e 0xe1a015c0150eba)) (q (w 0x4d412c84dd00e6 0x1842ec822d0b12 0x744e283bf0042 0x44422d831f043e) (w 0x643de801b0ce2 0x439e87bf002e 0x6e00a875d0f66 0x1f3412f84db0b99)))))) (q (q (q (q (q (w 0xc406a80e3083a 0x27141df801b0f96 0x400c87bd0222 0xa4c40b858b0eba) (w 0x1ecc39e87bf002e 0x173200cc01d002a 0x1f2c06a87cd09f6 0x205c2c580190bb6)) (q (w 0x1efc00b801d0526 0xac44340198e7a 0x1efc00b85550032 0x1d740aa87b3002a) (w 0x1ecc00a82b10f66 0x5e3d9875d028e 0x97a00cc22b04ad 0xc407189950336))) (q (q (w 0x271409a83bf0ba6 0x175c3de84710222 0x1efc00b801d0baa 0x8740a3873d13be) (w 0x87c000821905e6 0x6e3d9875d002a 0x38c2b889f304bd 0x1ef40188111138a)) (q (w 0x5c3e2875d0002 0x126433e889b0e7a 0x863e587bf003a 0x1b2c1af89d70f75) (w 0x62c16d825f158a 0x15ec26884cf077e 0x842ee87c70956 0x1f342e689f709ce)))) (q (q (q (w 0x226c35f87cb01aa 0x162c33e8225045a 0x120440b849912b2 0x7400d87cf0526) (w 0x1edc00b87c50f86 0x51c39e89df0f7e 0x864179821d0f3e 0x543d9875d0002)) (q (w 0x33c13a83ce8037 0x5c3d9800104c6 0x1406f8aae8043 0x167c12e81ad0336) (w 0x13a43e688970b9a 0x1a0c303855f09ce 0x1bdc1d080210d5a 0x743df81c102a2))) (q (q (w 0x1d7400a81fd0002 0x1f2400b87c50f66 0x1ecc3ae81550036 0x2b140ca8170802f) (w 0x44423888e28037 0x6c1a087f70043 0x7403081450e82 0x1d843f982bd0002)) (q (w 0x5c106820715c6 0x7ea015c31f002a 0x13c481802d84a6 0xfa017c98b1302) (w 0xc63b0800101be 0x17c0c58a7f0ffd 0xc43c480d904c2 0x1d8400b8001003a))))) (q (q (q (q (w 0xbc40380cf04c6 0x1b4000826f0486 0x54106820715c6 0x1d8400b8a7705b6) (w 0x36406f8aaa807b 0x262c01e802a807f 0x5c3b086fb0fe6 0x1bc401087028057)) (q (w 0x20400d81470682 0x82c1028001003a 0x1bcc37f82bd0e0e 0xc7c00b80150422) (w 0x1bcc37f898b0562 0xe841c7802b0422 0xae1c48017002a 0xf638281550df5))) (q (q (w 0xaf415880810035 0x82c0aa8861105e 0xcfc5074045840a 0x1263c48123032a) (w 0xa0c1e085b50149 0x245c0c186690622 0x36c0cb82230fea 0x96c13087f7035e)) (q (w 0x12400280b10232 0x240c0a781490212 0x262c01f82db063e 0x1fe403e82bd14ee) (w 0xe4c1cf80450fe6 0x54000801d007a 0xac1c48555002e 0x8440a987f8807b)))) (q (q (q (w 0xac00b8015007a 0x2454274898e807b 0x1ffc070818b0622 0x7ec06387f5091a) (w 0x13c481862b1242 0x262c017898105b6 0x1bec1c987f314ee 0x400e87f902a6)) (q (w 0x1c4001802b0712 0xf40aa802f802e 0x24544ff889c808b 0x384431818b0622) (w 0x7ec0638841091a 0x13c481862b1242 0x29dc4c5898105b6 0x1143828393105e))) (q (q (w 0xc038802f0422 0x54000801d007a 0xbe0158389002e 0x19a201ec26b04ad) (w 0x2a9c31a4045878e 0x1261c18341067e 0x14e03d80750c69 0x252427488cb1161)) (q (w 0x540fe801d0ef6 0x2344f6855a80ab 0x175c3be852d03fa 0xac3b685dd0eea) (w 0x15e01780150ec2 0x96401281ef1245 0x27fc124844d04b6 0x672012c26b0b9a))))))) (q (q (q (q (q (q (w 0x15c16582cd0b16 0x15401284e70a12 0xe242aa80010996 0x82c1028ae10ee2) (w 0x1df429685db0ef2 0x1db42ee87750bae 0x1bcc1c987670056 0x5c00a87610422)) (q (w 0x9c5494025805e 0x1394494825f091a 0x1dcc0cb89b71436 0x17742ed82b5004a) (w 0x9ac3b883890aaa 0x4105820515c2 0x84437983930ece 0xbc00b80150ec2))) (q (q (w 0x39c0298944804b 0x96412f822b02c2 0x814570826b032e 0x1ec4a740558416) (w 0x28c2f6824e80af 0xabc0ae84930456 0xc440b084a701ce 0x814570826b122e)) (q (w 0x400a80170416 0x2a4c12c405b8ec2 0xe040f78075057e 0x9ac02b805b070a) (w 0x154105820515c2 0x400a80170ec2 0x202c1448ab880b7 0xb6c18f80450eea)))) (q (q (q (w 0xe141c187790686 0x7bc0ca822d0c6a 0x97c12d88cf0316 0x1dac02a877300b6) (w 0xe2400e8407004a 0x814570826b0ee2 0xe4c3b380010416 0x543b082110de6)) (q (w 0xac017876d002e 0xe0c19c82b8804b 0x233c0f781950c6a 0x2b84135877104be) (w 0x25ca02ec20b040a 0x129c245840104aa 0x104c33282d903f6 0x13c20a82ed05e2))) (q (q (w 0x12400783430672 0x14c31a83850706 0x1da402e80dd00ae 0x1bcc1c98767004a) (w 0x1d843b8876d0422 0x41c4802b005e 0x24ba012c017002a 0x14244ff804f07c6)) (q (w 0xbb417884130c6a 0x15540fe800101ba 0x543b0820b004a 0x129a015c2db002e) (w 0x16c48b84630622 0x15c00a800100aa 0xe0c0158761002e 0xbe00b8057070a))))) (q (q (q (q (w 0x7bc029822b04b1 0x2b84135802f0093 0x5400b820b040a 0x122017c7610002) (w 0x82c1028ae104d6 0x1d840008015002e 0xac01b87688093 0x1241c2838305b6)) (q (w 0x31c02b802f0eda 0xae00b8025003a 0xbe2e6824904b5 0x62c12482bb125d) (w 0x15540fe825f04b6 0x2b841358aa9004a 0x1d8400a820b040a 0xb6c02ac001002e))) (q (q (w 0x14a02bc02b070a 0xac02b81ef0032 0x82c1028ae104d6 0x1d840008015002e) (w 0xb8c48f87728057 0xb8c02a405385b6 0x2b841358aa90ee6 0x5400b820b040a)) (q (w 0x18ca02bc7610002 0x15c03f805309ce 0x5c01281fd003a 0x14a202bc001002a) (w 0x9643ba81eb067a 0x924515852d096e 0x17344ff877d0b46 0x1dcc274877b112e)))) (q (q (q (w 0x14ac2af84e7123e 0x1ab43418a410c0e 0x39406e8635001e 0x1dc401281fd003a) (w 0x2b8413582110de6 0x5400b820b040a 0x1dea02dc0010ec2 0x17627384e90b9a)) (q (w 0x96c3b982490c66 0x940fe801d1552 0x82c1028ae104d6 0x43b08015002e) (w 0x19e11682b480bf 0x65c2708259134e 0x27fc3bd84e90ee6 0x181c032855f09ce))) (q (q (w 0x104c356868304f6 0x37402d863505b6 0x15c3b4805f01ca 0x1bcc01281fd003a) (w 0x814570826b0422 0x400a80170416 0xa4c52240578ec2 0x11b432a877d11ea)) (q (w 0x19425383790baa 0x1cdc4d3877b0826 0x1de415a85cd01ce 0x8ac0b0815d0c6a) (w 0xb6c013822d0492 0x1384554891f04b2 0x814570826b032e 0x400a80170416)))))) (q (q (q (q (q (w 0x20443b5405f8ec2 0xcc43ba83c30bba 0x8cc3ac87630a5a 0x1d84105820515c2) (w 0xa4c3cd8015002e 0x11040ae87690e6e 0x225c4ff87790efa 0x1743bd858b0b46)) (q (w 0x1dcc27484ed09d6 0x9ac01281fd00be 0x5c105820515c2 0x15c3b68001002a) (w 0x139c3b0802b0ece 0x1564e8805480bb 0x5c000801d00a6 0x1acc476802b0ece))) (q (q (w 0x540fe805d0abe 0x8b412c4053804a 0x133c0c580a900bf 0x814570826b09a6) (w 0x400a80170416 0xa2422e406b8ec2 0xd541df832908a6 0x1df42c4876b0eea)) (q (w 0x11f425485db0bb2 0x62c38a84d10ba6 0x8b412d825901ae 0x84437987590ec6) (w 0x41028ae104d6 0x1ac16f858b0ce2 0x155428380530ed2 0x132c00b87610416)))) (q (q (q (w 0x1adc450877b1162 0x157c359889b003a 0x174012801503fa 0xd6a029c02b0ece) (w 0xf3402c84750a76 0x1cdc2bd86170c3a 0x5a40ae82250c46 0x62c0cf876b04b2)) (q (w 0x163c4a484d10bae 0xb7c02987790152 0x1dec45885c100d6 0x1dbc3ac8763003a) (w 0x814570826b0466 0x15c3b680010416 0x228435f889b0d7a 0x1acc48488210d6e))) (q (q (w 0x1bcc0fe805d0abe 0x5c00a87610422 0x14e012802b0ece 0xc4c50282fd0239) (w 0x28c428485ab024a 0x276422089ff13ee 0xb8c02a405984d6 0x132c02980590ed2)) (q (w 0x2b842aa8001003a 0x5c3b0820b040a 0xac3b380570eda 0x1742af86b311da) (w 0x14e012801503fa 0xc00f8a910ed5 0x11043b480e714c6 0xad200fc0c713ee))))) (q (q (q (q (w 0x1dec04785bb013a 0x8ac0b08779003e 0x2aa412c822d0492 0x22840298773032e) (w 0x157c35986b711da 0x1d9c02b876d00ba 0x15540fe801d0056 0x814570826b004a)) (q (w 0x400a80170416 0x1b0c1bc401f8ec2 0x25243b380650aee 0xad42ea82f1134e) (w 0x5840738a930ef2 0x9c112822d0456 0x247c12c84a905b6 0x65c4948aa9011e))) (q (q (w 0x814570826b004a 0x7c2aa844f0002 0x1d8400a80170416 0x128c2ea82a28057) (w 0x762029c29b094a 0x1d9c19484530512 0x58407383d70242 0x940fe82f7015e)) (q (w 0x7c10886f30ee2 0x9ac1168259032a 0x54105820515c2 0xb0400b80010ec2) (w 0x1dd4296825b0ed6 0x12a42c485db0bb2 0x8b412c818b09a2 0x14c3be89490ef2)))) (q (q (q (w 0x226c45085bb0b16 0x13a42af86b30d6e 0x7f400e802b0ee6 0x814570826b004a) (w 0x400a80170416 0xae3bd801f0ec2 0x226c205806909a1 0x157c3b486b311da)) (q (w 0x1dcc16d84e900b6 0x31c0c58197125e 0x74116825b04b2 0x9ac012855503fa) (w 0x5c105820515c2 0x1dec3b08001002a 0x16ea029c02b0eda 0x228420584d10ae2))) (q (q (w 0x1acc35b88ed1136 0x13a402d855f0ed2 0x65c497877305b6 0x7f4000801d0316) (w 0x942aa8017002a 0x10a02ac0c70ef6 0x18d202bc76d004a 0x247c15a8027134e)) (q (w 0x157c2748773011e 0x8ac02b86830c0e 0x7f4024805504b2 0x814570826b004a) (w 0x82c227877b0002 0x84401583b90eda 0x7c2aa80150ec2 0x10a013c779002e))))))))) (q (q (q (q (q (q (q (w 0x13a42af86bd11c2 0x7f40138aa90ee6 0x814570826b004a 0x1db43bd80010416) (w 0x5c00a87610056 0x65c1cd8772804f 0x8b402982590b16 0x7f400e877b004e)) (q (w 0x814570826b004a 0x400a80170416 0xcc12c40278ec2 0x16a015c22d0b46) (w 0x3fc3b684510826 0x16ac4ff84a5062e 0x65c0f5803311f2 0x7c12d825903de))) (q (q (w 0x2b841358555004e 0x5400b820b040a 0x15a021c7610002 0x139c252855f1362) (w 0x10c12485cd13ee 0x9ac01281fd004e 0x5c105820515c2 0x7c3b08001002a)) (q (w 0x9e53a86b6803f 0x10e43e84e91111 0x12623686270911 0x2b5c00680111555) (w 0x14e102820b0312 0x540fe801d0735 0x9c2af4055804a 0x9400a81fd003a)))) (q (q (q (w 0x34008863a804f 0x15e105820515ae 0x540fe801d1145 0x9ac02b4059804a) (w 0x4202bc86f0ffe 0x44323405b84d6 0x9d443a8007001a 0x1e0da820504d6)) (q (w 0x43c481950209 0x17600f801715d2 0x11dc533896f113d 0x46c3a087f70526) (w 0x23d43598671022a 0xb40a040698d6a 0x1ae00f80170002 0x17cc06385c706f5))) (q (q (w 0x174c402804914c6 0x1a43a087f71012 0x1fe403581150236 0x23b433888e10d5a) (w 0x78c00e86b30d7a 0xc10386fb03ca 0x76c574892100ba 0x41378ae3002e)) (q (w 0x36c3fa8015036a 0xb8c0b54049803e 0x254c40083c70fe6 0x46c02685d50fee) (w 0x174001806b0212 0x36c3fa892100ae 0x2ba40ed81fb0316 0x174c4028017003e))))) (q (q (q (q (w 0x6d4000826f15c6 0x1340a04069802a 0x20244bc88011566 0x79401281fd00d2) (w 0x76c574892100ba 0x41378ae3002e 0x12400f8015036a 0x7c00b8ae9005a)) (q (w 0x41378ae303b6 0x2022016c015036a 0x175c359804992f2 0x52c1bc87f71212) (w 0x540fe801d05c6 0x1f43f98065004a 0x13c4400801f002e 0x5c03e87f5056a))) (q (q (w 0x139202ec805003e 0x249c2bd406981fa 0x941e886b30d7e 0x17440282250fea) (w 0x12a406c8261045e 0x2c082807d00d2 0x5c0da826f15c6 0xb40028001002a)) (q (w 0xa02035c01f01b6 0xb6c26b88bd04f6 0x36c00e806900d6 0x19400282070df6) (w 0x1fcc06c8261045e 0x2b8c005810500fa 0x5c00a81b504de 0x19600f8001005a)))) (q (q (q (w 0xb8c18f89270a91 0x17403280571566 0x36c3fa8025003a 0x8bc00281e503b6) (w 0x1f43f980d904c2 0x9bc571800b020a 0x400a802d036a 0x12202ec01f002e)) (q (w 0x242440286b30ba6 0x74194868b008a 0xb8c012801503fa 0x2acc49380988093) (w 0x7417180491002 0x204447889908093 0x249c19b8809100a 0x38404a85d50bb2))) (q (q (w 0x2a6c02487f312a6 0x46408987f70e82 0x65c02b81410212 0x2c06c805d03de) (w 0x79401680050026 0x9bc57181db040e 0x1c3fe88070fea 0x5400080db036a)) (q (w 0x2872003c01f002e 0xd0c4a9401381b2 0x4c481402d8006 0xaf403e801b007e) (w 0x23e444b83088093 0x38c12d81e50aa6 0xd0c0168ab31316 0x1f400180b712ce)))))) (q (q (q (q (q (w 0xd422389c8805b 0x3ec04b8167127e 0x18ac52a8981022a 0x2dc4b380e304b6) (w 0x124016807d0006 0x155449d85d080bb 0x25c00f801700fa 0x1961be8acb002a)) (q (w 0x1b8c4ab83110ba1 0x254c070833900ca 0xc05b802d00ba 0x43f9807d0092) (w 0x7c2aa8017002a 0x167c01d402d8ffa 0x10344bc80c71012 0xf1c33586b3100a))) (q (q (w 0x1a2c2a486571212 0x7f4000801d05c6 0x942aa8017002a 0x160c019405d8652) (w 0x96c12f81951542 0x155400b800101c6 0x37c0954065803e 0x7ac0e4825f158a)) (q (w 0x14a4303864c80d7 0x1524204831f0cda 0x1ac2ec8927096e 0x1fd4171805d1002) (w 0x132c016837100ca 0x540fe8001003a 0x1fdc00f8025002e 0x19ac52d891e805b)))) (q (q (q (w 0x147401486a7036e 0xca403484a9056a 0x65c00a801d06e2 0x20043fa80170002) (w 0x129446b405d837e 0xe1c16d80830ff2 0x13c02e87f31316 0x38c038853d1242)) (q (w 0x96456280c701be 0x1ffc0cb89291552 0x5c00087f7005a 0x88a016c01f004a) (w 0x25c15a81c50a02 0x262c2ed85dd1242 0x46c1a0862b12a6 0x1fcc03e80490006))) (q (q (w 0x88c0c0825c80bb 0x50c3fc81530bb6 0x1fd40b680690ffe 0x964001862b018e) (w 0x76c264804b04be 0x9400e81ed03d6 0x7c016805d06e2 0x400a80170aaa)) (q (w 0xdd428884d480cb 0x181c32c86970aba 0x62c063840d0cda 0x1c408d81fb0282) (w 0x5c00a81fd003a 0x1ae171801f004a 0x7bc11f80d90281 0x1b60958ac502e2))))) (q (q (q (q (w 0x1600280090035 0x1ac3ff406d80da 0x155402e80651242 0x1c408d862b0fea) (w 0x400a802d00da 0x1774400801f002e 0xb60038807005a 0x144235836b00c5)) (q (w 0x1ac0a1886480bb 0x5040638025003a 0x7c00b80710236 0x1ae2968a4080cb) (w 0x1c24431888110f2 0x1b600a81fd003a 0x20f441a806b0dfd 0x540fe801d105e))) (q (q (w 0x1d244a6884080d7 0x1ac1a0805c80df 0x1b4019806500f2 0x2c108892103f6) (w 0x814558800d0056 0x175c2aa80070416 0x5540a3806f0bba 0x408d862b005a)) (q (w 0x9400f801700e2 0x1a202ec01503fa 0xc6c28484511386 0x96413b89f70b9a) (w 0xad402e81eb009e 0x2c00182110bba 0x5540a080d30c56 0x2ac4006802b028e)))) (q (q (q (w 0x46c003820b040a 0x54016801f00e2 0x17600080170aaa 0x21fc0a189551075) (w 0x181c2af84e7123e 0xdc24e82db0d06 0x55402e884f10d6 0x46c3158141018e)) (q (w 0x400e800300e2 0x9400b801503fa 0x191a02ec01f005a 0x21d4040801b0012) (w 0x11ac09c803a80cb 0x25bc3cd846d0b16 0x25e435a88f50526 0x177441486490a5a))) (q (q (w 0x942aa81fd0bae 0x51c32282bf0582 0x24dc040801b0012 0x82c003805d00ca) (w 0x5c0168205003e 0x240201dc001002a 0x176004880f0606 0xbe5548509005d)) (q (w 0x209c23881550f31 0x1741e3802f018e 0x51c31f86450222 0xb2c0c487950056) (w 0x24dc040801b0012 0x1554000801d00ca 0x82c1028007003e 0xec00a8017005a))))))) (q (q (q (q (q (q (w 0xffc0aa8450805f 0x38c06989ff0b9a 0x214c531884080cb 0x55424e806b90d2) (w 0x1acc35e88ed11c2 0x7403284e70abe 0x31c01d802503fa 0x34015801f01c6)) (q (w 0x82c0178205126e 0x15540168007002a 0x20b2032c001002e 0xba429b878d0372) (w 0x1034492831505c6 0x2b5441f406f8816 0xc7c03787491356 0x9640f580511276))) (q (q (w 0x225c1888249123e 0x12f427389ff0b9a 0x23b4303855f0aba 0x7424e867d0d06) (w 0xe401d802503fa 0xac07180c700e2 0x18c18080010aaa 0x51c1088065059a)) (q (w 0x82c0178937001a 0x5400b8205000e 0x7c09c802d02aa 0x10ac273889680cb) (w 0xf1c30388270abe 0x1d34420866d0222 0x194434806b10a6 0x940fe801d02aa)))) (q (q (q (w 0xac07180c70076 0x340a380010aaa 0x82c0178205126e 0xb40038015002e) (w 0x69c13e402b803e 0x45c38f855f1076 0xb6c1a886130c0e 0x11c456a86890d06)) (q (w 0x1ab401b8a410222 0xff443587550782 0x1ccc4278155028e 0x2094439870f10b6) (w 0x34c071802b0f52 0x7f4000801d018e 0xb4108801f004a 0xe401d8017002a))) (q (q (w 0x24fc453402b805e 0x213c18f89eb0832 0xefc1e3811115aa 0x51c0a683fd0eaa) (w 0x97c00180250aaa 0xec42d82110e1e 0x222400f815510d6 0x81443a800d045a)) (q (w 0x5c016820b005e 0x4015825b002a 0x9240064039800e 0x96c01c89370066) (w 0x82c017802b04be 0x4003802d040a 0x1e2aa8017002a 0x21b426885d51261))))) (q (q (q (q (w 0x9c359858d1136 0x21a444e88630abe 0x16d4012801503fa 0x8a44f5402b800e) (w 0x177c42383bf0be6 0x215c55980230c7a 0x13a4021852b0ea2 0x1a0c303855f0aba)) (q (w 0x46c026802b093a 0x8b412281410212 0x96c0c581eb0492 0x9ac0a38aa904be) (w 0x7f4000801d030e 0x1c2da8025002a 0x5c03881550006 0x174c3d74023803e))) (q (q (w 0x1af4470849708de 0x13a42ed855f10aa 0x2aa412d886f0362 0x940fe8001003a) (w 0x34430800b000e 0x5410582050046 0xac400f801702aa 0x130c1844023802a)) (q (w 0x15c0cb826109c2 0x98c02c84e709d2 0x82c10280070002 0x502015c015002e) (w 0x97c00d81ef0026 0x7c00081890056 0x5400b820b040a 0x1e640a680e88057)))) (q (q (q (w 0xaf402e81550c8a 0x96c00d8195045a 0x9ac030814704be 0x9400080230056) (w 0x8e00b8007003e 0x20041df832908b9 0x7943fa8ab3083a 0x54c3f9822305c6)) (q (w 0x127402687f90752 0x10400987f70036 0x24b416d81410212 0x1af4338889b11c2) (w 0x13a4095855f0d66 0x7bc0c7819503d6 0x2aa412f87ff0316 0x540fe8001003a))) (q (q (w 0x7c0128555002e 0x4e00385b50046 0x13a413081970ffd 0x6d414180590486) (w 0x8c0098263019e 0x16d400b80150002 0xb6c01b4013800e 0x1ffc0a9891f0ff2)) (q (w 0x60c27384e90446 0x98c0da828300b2 0x942aa8015003a 0x34c00385b5018e) (w 0x4c07187f5002e 0x23a011c01f0002 0x1382014c029056a 0x6040db81b10b0a)))))) (q (q (w 0x9642aa80150052 0x1c2da81fb0046 0x37c3c4853d15d2 0x400f801301b2) (w 0x187c3594023802e 0x13a43f9855f05c6 0x7ec01187ff016e 0x9400a81fd003a)) (w 0x5c5748007018e 0x1fd406c80df0f12 0x7c000801301c6 0x47)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(2,6789226074074862665863),(3,983153),(6,1026919682631073931),(8,1026919682631073939),(9,1228913),(10,176),(11,174),(12,6789226077373867409555),(13,58639691477383589835980938),(14,89),(15,1294449),(16,436899197540188189),(17,12886261873),(18,925777),(19,66528239034472),(24,1116998273120665735),(25,75264635363083714307678375),(30,7121267470701444776086),(31,58639654547857848767987850),(34,34759975017706604842237978),(35,594259279229733383511183319057),(36,7637780809464249835658),(41,8412584591307564245134),(42,66528239034471),(44,66528037634104),(45,68915892994512862766760083),(47,1094475876803190950),(51,1053967119656853683),(52,8523413693231168536710),(53,846824135148410040490903928854),(54,76170960747899203338772582),(65,7896071237695781339206),(71,9150666051479267508390),(74,38884584370724171464149310769110007942),(83,9298276032309361516649),(86,2676394351055992050101733797266558655562121245),(91,569514986734718517448069439622),(98,69521167655635011876577414),(104,4908875500567582401174983199154322),(109,14429921439),(117,579425459885309025342553112655),(120,310374741417593117706245391363258468130972),(149,13087801478),(161,31133418919791602235465750),(180,161630893957126),(187,124804368777350),(190,873797843311214726),(196,107214464712872),(198,67706929844508139585060886),(249,596756620066319953411897024646),(280,981902380739747986),(288,284758551601751309140934049814),(346,16242262243),(350,113812541137055),(360,569517405434962017293123534982),(378,5030636812392518036413970671386770),(380,963883583378350214),(381,1035941177416278150),(388,1026919683100868776),(394,9298194954321929101383),(410,2535600816102142132265419658395682),(419,1053962173398221003),(468,932356186829086879),(499,1089990970819895442),(500,1089990970954113170),(508,12322816898391328563207),(582,64685206127272410331078795),(638,1085497268072218825),(655,1085496718383513803),(670,1058442130840871051),(703,963876433800462422),(779,14499591230488700059682),(789,968374535870169230),(797,1035908187906162790),(799,1089951383434608754),(800,1080944184179867760),(812,3481935),(818,15705358563),(820,27506309415048039130251290),(837,100949254004974105169363023),(843,3481959),(852,3481963),(854,1585329197751664657),(856,5111781311226121239412233716990152),(890,9298244509318241714380),(964,105562915291270),(969,963869287847886934),(978,1094475876803010707),(1044,1134987379708313724),(1100,113813011112078),(1101,3383655),(1102,9150621011627119288416),(1133,9297875165764312416380),(1136,3514721),(1142,3383639),(1159,34760011924706101771681818),(1162,31435871735624143372337174),(1167,1044962120432017583),(1170,8929260079443331440723),(1171,129205501878355),(1172,15503745190),(1183,1080987070167130256),(1184,3383659),(1193,8486466158039661658246),(1197,8892357580805304344770),(1199,87421510336535),(1201,869292046606909552),(1212,13577366650333239574576),(1216,114363102093451),(1221,936862535503962271),(1230,12885917802),(1246,127007620407462),(1275,1121530462130938039),(1293,127008761258150),(1320,1085495067505434827),(1324,1135040712935071945),(1329,12618090910408166268950),(1334,75264044999737504878420162),(1339,936862535235526815),(1360,8486470663288824971398),(1364,1040432681274695830),(1365,7158124910807975280774),(1369,1062978720112394410),(1378,7158165463547197513866),(1386,3579078221851175133210),(1387,8412584591307564245127),(1393,105565197271208),(1396,864787346394071183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s390224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15c425485891009 0x226c20584d1077e 0x162c2af86b311da 0x9543ff805509d2) (w 0x1fd4011818b032e 0x5c00a81fd003a 0x38c0638007004a 0x8e00f80010026)) (q (w 0x1c34356815510d1 0x134425485710b12 0x62c0118211003e 0x412a8017002a) (w 0xefc35e88e11136 0x31c35988ed0816 0x9c2c5801d0026 0x5544314029800e))) (q (q (w 0x7c01487090d5a 0x540cb80230422 0x1af44708001002e 0x55444e4029803a) (w 0x13a4384802b8d5a 0x7435e88e10052 0x84400f80070b6a 0x5c00a81970046)) (q (w 0x174c49240298002 0xd1442b402d8bae 0xcd443c83c11566 0x1e7440c852b12f2) (w 0xb4053402f89d2 0x8cc27485b5005e 0x23b433e802a805b 0x21bc029802d0816)))) (q (q (q (w 0x157427487090c76 0x7f400e80290abe 0x31c00385b5004a 0x84400f80df01b2) (w 0x7ac0cb81ef0046 0x4c0008017002a 0x2384356857e8053 0x211c274855f0d7a)) (q (w 0x740cb80290e02 0x38c003802503fa 0x84400f80010026 0xa600a80170046) (w 0xae426858d10a1 0xb8c0fd80b71071 0xb631f887d00e2 0x236c18a80b703f5))) (q (q (w 0x1034016858d1052 0x31c00b801d0056 0x4c07180df01b2 0x9c014801f0002) (w 0x157c35988ed000e 0x9e012801503fa 0x55424e85d700d5 0x31c00e822d004e)) (q (w 0x8c00f801301c6 0x1af447086b311da 0x9400a81fd0abe 0x1c02c826304b2) (w 0x20c2013c0290002 0x1c417181fb016e 0x1e4c00d886f081a 0x7401381890612))))) (q (q (q (q (w 0x38c06f80d9018e 0x82c102801f0026 0x1acc47680170046 0x9400a81fd0abe) (w 0x1c02c826304b2 0x32012c0290002 0x6c261853d00ce 0x15540128929011e)) (q (w 0x7c00980d90b6a 0x5c011820b040a 0x1641318259002a 0x960148001000e) (w 0x55403685d701d5 0x8c29e8211028e 0x7ec05b8833002a 0x37c31d80710052))) (q (q (w 0x7c00b801301b2 0x1c01284e90002 0x9ac02f82b4804b 0x130c0bb800d0a7a) (w 0x82c0148025011e 0x36406f8023040a 0x7c00385b50026 0x5c00a80010aaa)) (q (w 0x29b449f8450800f 0x23c03489f71316 0x92411682b51436 0x2aa412c862b01a6) (w 0x7ec135804f0096 0xc038853d001a 0x2b5a006c1971252 0x21c4320801b04d6)))) (q (q (q (w 0x16c56240138426 0x82c438800d0026 0x24a41088213040a 0x3640be400d832e) (w 0x90c13782610062 0x8245718001158a 0x5c0038803041e 0x15944c54013802a)) (q (w 0x1fe200dc4e100d2 0xe241d682db0106 0x13c401898b070e 0x1c40fd804b0c56) (w 0x54003800d0026 0x5c00081971252 0x26f417c891e803f 0x13f2011c1970aca))) (q (q (w 0x19b435485190a56 0x7416d82f9081a 0x18ac3fa80071006 0xca428e40258002) (w 0x176c36687f71282 0x9448f84e70b82 0x6fc29e8801003a 0x98c027801b0952)) (q (w 0x1fcc063826f100e 0x90c130801f0046 0x18ac107820915c6 0xc03881fb0096) (w 0x200c0cb89290026 0x5400b8007001a 0xad411682590002 0x13c025862b0036)))))) (q (q (q (q (q (w 0xc038853d03f6 0x8241078ae30026 0x65c494800d1006 0x1c00b80150002) (w 0x159c1b686f4801b 0x1fe41c881428037 0x6c1c4868a803f 0x176c3fb85d91002)) (q (w 0x139c33686590ba6 0x31c48a8051081a 0x96412d818b03d6 0x743d2822d0f12) (w 0x54107820915c6 0x5c0f987f305c6 0x343ff80071006 0x6e000862b0fea))) (q (q (w 0x150c0318149003d 0x343ff801d1566 0x200c10a86fb0412 0x1fd400a8017000e) (w 0x6200fc0010c56 0x7ac0e48aab007e 0xfc00f80508033 0x2b8c00c8141018e)) (q (w 0x4ac00a820f0412 0x431581f30fe6 0x340038803002e 0x14d42eb88088033) (w 0xfe40b486230c2e 0xca42b387f70712 0x6fc28c851d0a56 0x62c0d184e703f6)))) (q (q (q (w 0x1a5c35484d5099e 0x74206866d0cb2 0x85437d87fb0f0e 0x83c1048ae30466) (w 0x5400b80071006 0x431587f505c6 0x7e00687ff0956 0x201400c880112be)) (q (w 0x5c0f987f30036 0x18ac00680071006 0xe2435840198002 0x1fdc16782d30d16) (w 0x16242e985db0462 0x7c33688050cb2 0x50406380d9081a 0x1ff400e88010cca))) (q (q (w 0x1ffc0f987f305c6 0x90c31587f5001a 0x400c826f0496 0x200c107820915c6) (w 0x6e00a8017000e 0x50401f82530a79 0x4ac00b80190036 0xe2428f40198002)) (q (w 0x19b4273865906ea 0x1fcc171840d122a 0x7429e83430316 0x1fd400b80071006) (w 0x50406380010c56 0x6e00687ff063e 0x176c1a3835d14a1 0x7c48a880509ce))))) (q (q (q (q (w 0x200c00e837105c6 0x31c31587f5000e 0x7ec0c5801b1002 0x5c095803f009e) (w 0x343ff80190282 0xeb40c6401f8002 0x1c401801d0712 0x8c52c848c8047)) (q (w 0x412088050ba6 0x1fd400b80071006 0x16942c440238fee 0x102c53183bf100a) (w 0x1fe424e867d11da 0x29dc1c483ad12b6 0xd043fb802305b6 0x62c12a801f0fe6))) (q (q (w 0x13c400866503f6 0x504063803f0036 0x7431587f50032 0x343ff87fd0002) (w 0x200c107820915c6 0x4ac00a8017000e 0x1fdc56a87408033 0x2aac3fc81190226)) (q (w 0xc7c0268389075a 0x200c00b83a914ee 0x64084812b000e 0x59c07881068037) (w 0x96c0248247022a 0x7cc01a80db01c6 0xeb41be830f074a 0x8543fe800d0002)))) (q (q (q (w 0x200c107820915c6 0x4ac00a8017000e 0x96a00fc01b0032 0x249c334402381b6) (w 0x1fdc01187f5012a 0xfc18f822b0232 0x7c4c0898b1556 0x743f9801b05b6)) (q (w 0x824571800d0002 0x5c0038803041e 0x64084812b002a 0x176433285888037) (w 0x7e11587a50496 0x243c19484771339 0x7a012c01d008a 0xb8c01288050166))) (q (q (w 0x44c3fa87f70e82 0x455582d10232 0x824571800d0ffe 0x5c0038803041e) (w 0x64084812b002a 0x19a200fc01b06e2 0x19941948589077e 0x1fd417185d91002)) (q (w 0x8b412d80230496 0x343ff8001003a 0x200c107820915c6 0x9e00a8017000e) (w 0xf9c06882cf05f5 0xa600b800107d2 0x1fd2012c2e30049 0x201401480251542))))))) (q (q (q (q (w 0x7ec3fb8741004e 0x2c025811b022a 0x343ff8017003e 0x6c1b880190212) (w 0x98200cc0190272 0x2ba40f780d90456 0x82457180010032 0x5c0038803041e)) (q (w 0x6540094019802a 0x400c80030012 0x46c0244009802e 0x21c403e805304d6) (w 0x9ac02440138426 0x84c438807d00a6 0x400a8017000e 0xcc17a40198012))) (q (q (w 0x92411683bd029a 0x254c071802302aa 0x1344c0889903f6 0x64001800b0096) (w 0x9ac108800d0026 0x84c438807d00a6 0x400a8017000e 0x8442c40038012)) (q (w 0x219c3a9831f0682 0xfc0aa814712a6 0xc315814101be 0x400e807d057a) (w 0x24109800d000e 0x219a001c015002e 0x1c2c0a0804702aa 0x20dc006887b0422)))) (q (q (q (w 0x5c00482130006 0x1c4005c007002a 0x8ac01e4013802e 0x190406c80118022) (w 0x4c005807703de 0x21c410582050002 0x5400b80090426 0x44320400b800e)) (q (w 0x81403b81ef027e 0x4610988710416 0x219c1718471121d 0x212c42c87531106) (w 0x46408987a502aa 0x21ec00e8641018a 0x4240018837001a 0x2c008805304d6))) (q (q (w 0x5c003821310e2 0x140048001002a 0x4008805304d6 0x5c004821310e2) (w 0x60058007002a 0x55443383910159 0xc41b82110e16 0x1c402581fb001e)) (q (w 0x2c00081150ea6 0x5400b80090426 0x258c3b04001800e 0x5400b80070002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h55 h59 h80 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4074 u32 32),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1201,(R u98 Z2160 98),Z3328⟩,⟨⟨Z349,Z4157,Z349,Z349⟩,Z1444,Z2345,Z3760⟩,⟨(R u80 Z603 80),Z1799,Z2682,Z3907⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),(R u125 Z2945 125),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1231,Z2227,Z3498⟩,⟨(R u1 Z426 1),Z1542,(R u80 Z2474 80),Z3800⟩,⟨(R Z668 u93 93),Z1854,(R u125 Z2735 125),Z3928⟩,⟨(R u18 Z973 18),Z2031,Z2994,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4115,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1311,Z2255,Z3639⟩,⟨(R Z507 u66 66),(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R (R Z776 u95 95) u111 111),Z1893,Z2781,(R Z3946 u32 32)⟩,⟨(R u29 Z1032 29),Z2065,(R (R Z3096 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4134,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1393 u95 95) u123 123),Z2309,Z3703⟩,⟨Z556,Z1754,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u80 Z822 80),(R u98 Z1938 98),Z2897,(R (R Z3966 u15 15) u32 32)⟩,⟨(R u82 Z1109 82),Z2106,Z3177,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4078 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1212,(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨⟨Z365,Z4165,Z365,Z365⟩,(R u31 (R u29 Z1461 29) 31),Z2358,Z3764⟩,⟨Z618,(R u34 Z1810 34),Z2696,Z3912⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,(R Z2962 u123 123),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1259 u27 27),Z2233,Z3546⟩,⟨(R u65 Z441 65),(R Z1550 u93 93),Z2488,Z3806⟩,⟨(R Z692 u16 16),Z1866,(R Z2749 u119 119),Z3933⟩,⟨(R u18 Z986 18),Z2042,Z3004,Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),Z2261,Z3658⟩,⟨Z516,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨(R u80 Z807 80),Z1900,Z2789,Z3950⟩,⟨Z1065,Z2077,Z3117,(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z307,Z4138,Z307,Z307⟩,(R (R Z1415 u27 27) u32 32),(R u125 Z2322 125),Z3718⟩,⟨Z562,Z1766,Z2652,Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R Z3970 u15 15)⟩,⟨Z1126,Z2116,(R (R Z3200 u61 61) u64 64),(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,Z2200,Z3427⟩,⟨(R Z378 u16 16),(R u29 Z1508 29),Z2375,Z3784⟩,⟨(R u29 Z628 29),(R u98 Z1827 98),Z2706,Z3917⟩,⟨Z950,Z2020,Z2969,Z3995⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,(R Z1286 u93 93),Z2240,Z3582⟩,⟨(R u65 Z449 65),(R u80 Z1649 80),Z2513,Z3823⟩,⟨(R Z697 u16 16),Z1875,Z2757,Z3937⟩,⟨(R u82 Z999 82),Z2051,Z3016,(R (R Z4017 u23 23) u27 27)⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,Z1369,Z2271,Z3677⟩,⟨Z541,(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨(R u80 Z811 80),(R u34 Z1911 34),Z2804,Z3955⟩,⟨Z1076,Z2088,(R (R Z3122 u123 123) u128 128),(R (R Z4035 u27 27) u32 32)⟩⟩,⟨⟨⟨Z340,Z4146,Z340,Z340⟩,Z1425,Z2333,Z3733⟩,⟨Z581,Z1789,Z2656,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z2920,(R Z3974 u15 15)⟩,⟨Z1167,(R u34 Z2126 34),(R u125 Z3212 125),(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z402,Z1538,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3791⟩,⟨Z657,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),(R Z3922 u23 23)⟩,⟨Z962,Z2027,Z2978,Z4000⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,(R u18 Z1299 18),Z2250,Z3632⟩,⟨Z459,(R u34 (R u1 Z1668 1) 34),Z2539,Z3829⟩,⟨(R u80 Z751 80),Z1882,Z2768,Z3941⟩,⟨(R u82 Z1010 82),Z2061,Z3086,(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z263,Z4129,Z263,Z263⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨Z550,(R u98 (R Z1745 u66 66) 98),Z2624,Z3864⟩,⟨(R u80 Z817 80),(R u34 Z1924 34),(R (R Z2880 u55 55) u64 64),(R Z3961 u15 15)⟩,⟨(R u18 Z1095 18),Z2094,(R u127 (R u125 Z3161 125) 127),(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z344,Z4153,Z344,Z344⟩,Z1429,Z2341,Z3739⟩,⟨(R Z591 u16 16),Z1794,Z2671,(R Z3901 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),(R Z3978 u15 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3319,(R Z4070 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4075 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1203 u23 23) u32 32),(R u98 Z2163 98),Z3331⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,Z1446,Z2348,Z3761⟩,⟨(R u80 Z608 80),(R u34 Z1801 34),Z2690,Z3908⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z2948,(R Z3983 u27 27)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1234,Z2229,Z3500⟩,⟨(R u65 Z434 65),Z1546,(R u80 Z2476 80),Z3801⟩,⟨(R Z669 u93 93),Z1855,Z2736,Z3929⟩,⟨(R u18 Z974 18),Z2039,Z2995,Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1316 82),Z2257,Z3641⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u80 Z804 80),Z1894,Z2782,Z3947⟩,⟨(R Z1046 u23 23),Z2067,Z3111,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4135,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1394,(R u125 Z2310 125),Z3706⟩,⟨Z557,Z1763,(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u80 Z823 80),(R u98 Z1942 98),Z2901,(R Z3967 u15 15)⟩,⟨(R u82 Z1113 82),Z2112,Z3195,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1213,(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨⟨Z369,Z4167,Z369,Z369⟩,(R (R u29 Z1472 29) u61 61),Z2367,Z3765⟩,⟨(R u29 Z624 29),(R u34 Z1815 34),Z2697,Z3914⟩,⟨Z917,Z2014,Z2965,Z3992⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,Z1264,Z2235,Z3553⟩,⟨(R u65 Z443 65),(R Z1551 u93 93),Z2499,Z3810⟩,⟨(R Z693 u16 16),Z1867,Z2753,Z3934⟩,⟨Z995,Z2043,Z3007,Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1329 82),Z2265,Z3661⟩,⟨Z521,(R u98 Z1730 98),Z2594,Z3854⟩,⟨(R u80 Z808 80),Z1901,Z2794,Z3951⟩,⟨(R Z1070 u93 93),Z2080,(R (R Z3118 u123 123) u128 128),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z332,Z4139,Z332,Z332⟩,Z1421,(R Z2324 u111 111),Z3719⟩,⟨Z567,Z1770,Z2653,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),(R Z3971 u15 15)⟩,⟨Z1156,Z2117,(R (R Z3201 u61 61) u64 64),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,Z2205,Z3439⟩,⟨(R Z379 u16 16),(R u29 Z1510 29),Z2380,Z3786⟩,⟨Z645,(R u98 Z1828 98),Z2707,Z3918⟩,⟨Z952,Z2021,Z2971,Z3996⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1288,Z2241,Z3596⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),Z2525,Z3826⟩,⟨(R u80 Z700 80),Z1877,Z2761,Z3938⟩,⟨(R u82 Z1000 82),Z2054,Z3017,(R (R Z4019 u23 23) u32 32)⟩⟩,⟨⟨⟨Z249,Z4124,Z249,Z249⟩,Z1375,Z2275,Z3680⟩,⟨Z544,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨(R u80 Z812 80),(R u34 Z1912 34),Z2805,Z3957⟩,⟨(R u18 Z1083 18),Z2089,(R u127 (R u125 Z3151 125) 127),(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z341,Z4149,Z341,Z341⟩,Z1426,Z2336,Z3735⟩,⟨(R Z587 u16 16),Z1790,Z2657,(R Z3897 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,Z2922,(R Z3975 u15 15)⟩,⟨(R Z1176 u95 95),Z2140,(R Z3229 u128 128),(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z406,Z1539,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3792⟩,⟨Z659,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),(R Z3923 u27 27)⟩,⟨Z966,Z2028,Z2989,Z4004⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4112,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1302 18),Z2252,Z3633⟩,⟨Z460,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u80 Z752 80),Z1887,Z2769,Z3942⟩,⟨(R u82 Z1011 82),Z2062,(R (R Z3092 u59 59) u64 64),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z283,Z4131,Z283,Z283⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨Z551,Z1746,Z2630,Z3866⟩,⟨(R u80 Z818 80),Z1929,(R (R Z2881 u55 55) u64 64),(R Z3962 u15 15)⟩,⟨(R u82 Z1103 82),Z2100,(R u127 (R u125 Z3162 125) 127),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z345,Z4154,Z345,Z345⟩,Z1430,Z2342,Z3756⟩,⟨(R u80 Z596 80),Z1795,Z2678,(R Z3903 u32 32)⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),(R Z3979 u15 15)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3323,(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1210,Z2166,Z3333⟩,⟨⟨Z354,Z4163,Z354,Z354⟩,(R u31 (R u29 Z1448 29) 31),Z2356,Z3762⟩,⟨(R u80 Z610 80),(R u34 Z1802 34),Z2691,Z3909⟩,⟨(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),(R u125 Z2956 125),(R Z3984 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2230,Z3512⟩,⟨(R u65 Z437 65),(R Z1548 u93 93),(R u80 Z2479 80),Z3803⟩,⟨(R Z670 u93 93),Z1856,(R u125 Z2744 125),Z3930⟩,⟨(R u18 Z981 18),Z2040,Z3001,Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4117,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),Z2258,Z3642⟩,⟨(R Z511 u66 66),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨(R u80 Z805 80),Z1898,Z2783,Z3948⟩,⟨Z1052,Z2070,Z3112,(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1410,(R u125 Z2312 125),Z3708⟩,⟨Z558,Z1764,(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u80 Z825 80),(R u98 Z1943 98),Z2904,(R Z3968 u15 15)⟩,⟨(R u82 Z1115 82),Z2114,(R (R Z3198 u61 61) u64 64),(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1214,(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨Z372,Z1500,Z2368,Z3773⟩,⟨Z625,Z1824,Z2699,Z3915⟩,⟨(R (R Z938 u23 23) u27 27),Z2018,Z2966,Z3993⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1265,Z2236,Z3569⟩,⟨(R u65 Z446 65),(R u80 Z1644 80),Z2511,Z3813⟩,⟨(R Z694 u16 16),Z1868,Z2755,Z3935⟩,⟨(R u82 Z997 82),Z2045,Z3010,Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1332 82),Z2266,Z3665⟩,⟨(R (R Z538 u15 15) u27 27),(R u98 Z1735 98),Z2597,Z3858⟩,⟨(R u80 Z809 80),Z1903,Z2795,Z3952⟩,⟨(R Z1074 u93 93),Z2083,(R (R Z3119 u123 123) u128 128),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,Z1423,Z2329,Z3721⟩,⟨Z568,Z1777,Z2654,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),(R Z3972 u15 15)⟩,⟨Z1158,(R u34 Z2122 34),(R u125 Z3209 125),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4086,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1218,Z2211,Z3458⟩,⟨(R u80 Z388 80),Z1519,Z2435,Z3787⟩,⟨Z646,(R u98 Z1829 98),Z2710,(R Z3919 u15 15)⟩,⟨Z960,Z2025,Z2972,Z3998⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4109,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1290 18),Z2242,Z3613⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z2537,Z3827⟩,⟨(R u80 Z701 80),Z1880,Z2762,Z3939⟩,⟨(R u82 Z1007 82),Z2059,Z3071,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z261,Z4126,Z261,Z261⟩,Z1381,Z2276,Z3682⟩,⟨Z545,(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3862⟩,⟨(R u80 Z813 80),(R u34 Z1916 34),Z2859,Z3959⟩,⟨(R u18 Z1089 18),Z2091,(R u127 (R u125 Z3152 125) 127),(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z342,Z4150,Z342,Z342⟩,Z1427,Z2338,Z3737⟩,⟨(R Z588 u16 16),Z1791,Z2664,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),(R Z3976 u15 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3317,(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨(R u1 Z421 1),Z1540,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3794⟩,⟨(R Z665 u93 93),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),(R Z3925 u32 32)⟩,⟨Z967,Z2029,Z2990,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1303 18),Z2253,Z3635⟩,⟨Z471,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u80 Z755 80),Z1888,Z2776,(R Z3943 u23 23)⟩,⟨Z1021,Z2063,(R (R Z3093 u59 59) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R Z1391 u123 123),(R (R Z2302 u47 47) u61 61),Z3688⟩,⟨Z554,Z1751,Z2636,Z3868⟩,⟨(R u80 Z819 80),(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),(R (R Z3963 u15 15) u23 23)⟩,⟨(R u82 Z1107 82),Z2102,(R u127 (R u125 Z3164 125) 127),(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z346,Z4155,Z346,Z346⟩,Z1433,Z2343,Z3758⟩,⟨(R u80 Z597 80),Z1796,Z2679,Z3905⟩,⟨(R u82 Z903 82),Z1985,(R u125 Z2943 125),(R Z3980 u15 15)⟩,⟨Z1182,(R u98 Z2154 98),Z3325,(R Z4072 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4077 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1211,Z2170,Z3335⟩,⟨⟨Z356,Z4164,Z356,Z356⟩,(R u31 (R u29 Z1458 29) 31),Z2357,Z3763⟩,⟨Z615,(R u34 Z1803 34),Z2695,Z3911⟩,⟨(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),(R u125 Z2957 125),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1242 29),Z2232,Z3517⟩,⟨(R u65 Z440 65),(R Z1549 u93 93),(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨Z671,Z1860,(R u125 Z2746 125),Z3931⟩,⟨(R u18 Z985 18),Z2041,Z3003,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),Z2259,Z3654⟩,⟨Z512,(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨(R u80 Z806 80),Z1899,Z2788,Z3949⟩,⟨Z1053,Z2076,Z3113,(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z304,Z4137,Z304,Z304⟩,Z1414,(R u125 Z2321 125),Z3716⟩,⟨Z560,Z1765,Z2647,Z3877⟩,⟨(R u80 Z829 80),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),(R Z3969 u15 15)⟩,⟨(R u82 Z1120 82),Z2115,(R (R Z3199 u61 61) u64 64),(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1215,(R (R Z2196 u47 47) u59 59),Z3399⟩,⟨(R Z375 u16 16),(R u29 Z1506 29),Z2369,Z3774⟩,⟨(R u29 Z626 29),(R u98 Z1826 98),Z2700,Z3916⟩,⟨Z948,Z2019,Z2968,Z3994⟩⟩,⟨⟨⟨Z146,Z4105,Z146,Z146⟩,Z1277,Z2239,Z3570⟩,⟨(R u65 Z447 65),(R u80 Z1646 80),Z2512,Z3817⟩,⟨(R Z695 u16 16),Z1872,Z2756,Z3936⟩,⟨(R u82 Z998 82),Z2047,Z3015,Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1337,Z2269,Z3670⟩,⟨Z539,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨(R u80 Z810 80),(R u34 Z1910 34),Z2802,Z3954⟩,⟨(R Z1075 u93 93),Z2086,(R (R Z3120 u123 123) u128 128),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z336,Z4142,Z336,Z336⟩,Z1424,Z2332,Z3722⟩,⟨Z573,Z1780,Z2655,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,Z2912,(R Z3973 u15 15)⟩,⟨Z1161,(R u34 Z2125 34),(R u125 Z3210 125),(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4090,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1222,(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨(R u80 Z399 80),Z1520,(R (R Z2456 u47 47) u64 64),Z3789⟩,⟨Z653,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z961,Z2026,Z2977,Z3999⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4110,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1297 18),Z2243,Z3620⟩,⟨Z455,(R u34 (R u1 Z1666 1) 34),Z2538,Z3828⟩,⟨Z722,Z1881,Z2767,(R Z3940 u15 15)⟩,⟨(R u82 Z1009 82),Z2060,Z3085,(R Z4021 u23 23)⟩⟩,⟨⟨⟨Z262,Z4127,Z262,Z262⟩,(R Z1388 u95 95),(R (R Z2297 u47 47) u61 61),Z3683⟩,⟨Z548,(R u98 Z1742 98),Z2623,Z3863⟩,⟨(R u80 Z815 80),(R u34 Z1922 34),Z2872,Z3960⟩,⟨(R u18 Z1094 18),Z2093,(R u127 (R u125 Z3153 125) 127),(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z343,Z4152,Z343,Z343⟩,Z1428,Z2339,Z3738⟩,⟨(R Z590 u16 16),Z1792,Z2665,(R Z3900 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),(R Z3977 u15 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3318,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,Z2223,Z3496⟩,⟨(R u1 Z424 1),Z1541,(R (R Z2461 u16 16) u64 64),Z3799⟩,⟨(R Z667 u93 93),Z1852,(R u125 Z2734 125),Z3927⟩,⟨(R u18 Z972 18),Z2030,Z2992,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1308 18),Z2254,Z3637⟩,⟨Z472,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z761,Z1892,Z2778,(R Z3944 u27 27)⟩,⟨Z1023,Z2064,(R (R Z3094 u59 59) u64 64),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4133,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2308 125),Z3697⟩,⟨Z555,Z1752,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u80 Z820 80),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),(R (R Z3964 u15 15) u27 27)⟩,⟨(R u82 Z1108 82),Z2103,(R u125 (R Z3175 u93 93) 125),(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z348,Z4156,Z348,Z348⟩,Z1438,Z2344,Z3759⟩,⟨(R u80 Z598 80),Z1798,Z2681,Z3906⟩,⟨(R u82 Z906 82),Z1991,(R u125 Z2944 125),(R Z3981 u23 23)⟩,⟨Z1198,(R u98 Z2157 98),Z3327,(R Z4073 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
