import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s224951 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133605361361107) (lf 3490139) (lf 141838208024582)) (node (lf 8117288054694580748428) (lf 139103322218701) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7852236853) (lf 62129722712141) (lf 7852236853) (lf 7852236853)) (node (lf 58829979639883) (lf 8120901689) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10403045515) (lf 16443482325) (lf 3457387) (lf 10403045515)) (node (lf 6509830161) (lf 15101296848) (lf 6509830161) (lf 6509830161)) (node (lf 1515577) (lf 1135039063399170220) (lf 1515577) (lf 1515577)) (node (lf 14832738507) (lf 139104060407996) (lf 14832738507) (lf 14832738507))) (node (node (lf 7674566190327676371080) (lf 53332287348761) (lf 3449251) (lf 7674566190327676371080)) (node (lf 12416589993) (lf 127558852821158) (lf 12416589993) (lf 12416589993)) (node (lf 139100905906333) (lf 7718199347) (lf 139100905906333) (lf 139100905906333)) (node (lf 1712209) (lf 3195173) (lf 1712209) (lf 1712209))) (node (node (lf 118207768879239) (lf 53332555817045) (lf 1835104) (lf 118207768879239)) (node (lf 15906218125) (lf 136905372803241) (lf 15906218125) (lf 15906218125)) (node (lf 127007083520135) (lf 139104664576181) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506252353741) (lf 3260741) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 4764852231) (lf 133605092909203) (lf 3408225) (lf 4764852231)) (node (lf 157232310435854) (lf 9298154428528259072156) (lf 157232310435854) (lf 157232310435854)) (node (lf 12685090997) (lf 139104396091627) (lf 12685090997) (lf 12685090997)) (node (lf 129207314784459) (lf 136905574121656) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 13624369291) (lf 5973401671) (lf 3285391) (lf 13624369291)) (node (lf 123705863905425) (lf 123709823778976) (lf 123705863905425) (lf 123705863905425)) (node (lf 16711622809) (lf 1657386792527724592) (lf 16711622809) (lf 16711622809)) (node (lf 15906513101) (lf 3326211) (lf 15906513101) (lf 15906513101))) (node (node (lf 5570453523) (lf 1794139) (lf 3391869) (lf 5570453523)) (node (lf 1400875) (lf 1908841) (lf 1400875) (lf 1400875)) (node (lf 696393) (lf 134156727894194) (lf 696393) (lf 696393)) (node (lf 53331750412305) (lf 3391803) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 101715631349911) (lf 68725718605853) (lf 1982578) (lf 101715631349911)) (node (lf 7583703057) (lf 59930565173323) (lf 7583703057) (lf 7583703057)) (node (lf 127008023044231) (lf 1135043461982617780) (lf 127008023044231) (lf 127008023044231)) (node (lf 123709085524113) (lf 3359055) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 11208417415) (lf 1089990970819895442) (lf 3514795) (lf 11208417415)) (node (lf 270353) (lf 53332555800609) (lf 270353) (lf 270353)) (node (lf 12416606359) (lf 139104127639725) (lf 12416606359) (lf 12416606359)) (node (lf 120410416439435) (lf 1711436585663037532) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 5301739535) (lf 14430126278) (lf 3482023) (lf 5301739535)) (node (lf 1417385) (lf 15705358563) (lf 1417385) (lf 1417385)) (node (lf 1548349) (lf 132506990739632) (lf 1548349) (lf 1548349)) (node (lf 1504246261309063238) (lf 3547567) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 14161240211) (lf 1558295504352788506) (lf 3539325) (lf 14161240211)) (node (lf 7315234859) (lf 13282196222757367775272) (lf 7315234859) (lf 7315234859)) (node (lf 1745101) (lf 2007157) (lf 1745101) (lf 1745101)) (node (lf 123709085573325) (lf 3375425) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 237595) (lf 139103322218715) (lf 237595) (lf 237595)) (node (lf 1466419) (lf 1630361895557480490) (lf 1466419) (lf 1466419)) (node (lf 1646665) (lf 942183) (lf 1646665) (lf 1646665)) (node (lf 8855378520966094717072) (lf 3539279) (lf 8855378520966094717072) (lf 8855378520966094717072)))) (node (node (node (lf 900812294652502150) (lf 7852466261) (lf 3211625) (lf 900812294652502150)) (node (lf 2214830097) (lf 1585320401323098144) (lf 2214830097) (lf 2214830097)) (node (lf 1466535) (lf 132507057627309) (lf 1466535) (lf 1466535)) (node (lf 1053955576194228362) (lf 139104664527069) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 113809185431687) (lf 118211594469526) (lf 3309941) (lf 113809185431687)) (node (lf 15503515783) (lf 7047274567) (lf 15503515783) (lf 15503515783)) (node (lf 4094074909) (lf 1990771) (lf 4094074909) (lf 4094074909)) (node (lf 114363102478534) (lf 3473695) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 1677910035) (lf 120960977617050) (lf 1277980) (lf 1677910035)) (node (lf 12685025453) (lf 136904835915977) (lf 12685025453) (lf 12685025453)) (node (lf 118211393167559) (lf 139104933028083) (lf 118211393167559) (lf 118211393167559)) (node (lf 132505178595529) (lf 3522881) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 120407060603027) (lf 139103053766861) (lf 120407060603027) (lf 120407060603027)) (node (lf 16308936883) (lf 129758144315562) (lf 16308936883) (lf 16308936883)) (node (lf 15638012103) (lf 8121131113) (lf 15638012103) (lf 15638012103)) (node (lf 12470512451469814947858) (lf 3342675) (lf 12470512451469814947858) (lf 12470512451469814947858))))) (node (node (node (node (lf 1138823) (lf 133604958691475) (lf 3539291) (lf 1138823)) (node (lf 8117414155484147122316) (lf 123709890863261) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416622771) (lf 62129722712109) (lf 12416622771) (lf 12416622771)) (node (lf 120410416455883) (lf 13872496542763149099064) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 11476787339) (lf 1098999269653364884) (lf 3506539) (lf 11476787339)) (node (lf 88521223381137) (lf 123709823778976) (lf 88521223381137) (lf 88521223381137)) (node (lf 8120639513) (lf 1974385) (lf 8120639513) (lf 8120639513)) (node (lf 15906480331) (lf 3162371) (lf 15906480331) (lf 15906480331))) (node (node (lf 7674638256168252850316) (lf 66526963769429) (lf 3187075) (lf 7674638256168252850316)) (node (lf 15637815465) (lf 1044962122311188646) (lf 15637815465) (lf 15637815465)) (node (lf 175925887434784) (lf 13651113095330339110962) (lf 175925887434784) (lf 175925887434784)) (node (lf 53331750412365) (lf 3326245) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 14429659287) (lf 53332555817037) (lf 1884262) (lf 14429659287)) (node (lf 1450033) (lf 1080992019110232232) (lf 1450033) (lf 1450033)) (node (lf 127008023109831) (lf 139104933028053) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709085556881) (lf 3293509) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 10134610055) (lf 133605361344659) (lf 3440993) (lf 10134610055)) (node (lf 1318945) (lf 9298167940976408625308) (lf 1318945) (lf 1318945)) (node (lf 16443187381) (lf 132507057873101) (lf 16443187381) (lf 16443187381)) (node (lf 120410282221707) (lf 16712106168) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 13624500363) (lf 5973401623) (lf 3375473) (lf 13624500363)) (node (lf 88521156264080) (lf 1859683) (lf 88521156264080) (lf 88521156264080)) (node (lf 136901614280857) (lf 1657386792259289136) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906611405) (lf 3350935) (lf 15906611405) (lf 15906611405))) (node (node (lf 10403111059) (lf 1558296054712647754) (lf 3416479) (lf 10403111059)) (node (lf 7181000715) (lf 66528037642343) (lf 7181000715) (lf 7181000715)) (node (lf 178126521466952) (lf 134156727763122) (lf 178126521466952) (lf 178126521466952)) (node (lf 62127843434513) (lf 3506491) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 828750302635278484) (lf 68725987057693) (lf 2031736) (lf 828750302635278484)) (node (lf 132503030833297) (lf 59930564976683) (lf 132503030833297) (lf 132503030833297)) (node (lf 963883583378350214) (lf 991347) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132505178546321) (lf 3408207) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 13355901063) (lf 1744981) (lf 3539297) (lf 13355901063)) (node (lf 6509830161) (lf 53332555735073) (lf 6509830161) (lf 6509830161)) (node (lf 1515687) (lf 130307900154029) (lf 1515687) (lf 1515687)) (node (lf 129206509461643) (lf 1711436585663037500) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 5301723147) (lf 14430126230) (lf 3506545) (lf 5301723147)) (node (lf 1482921) (lf 16242229475) (lf 1482921) (lf 1482921)) (node (lf 499741) (lf 132506990543024) (lf 499741) (lf 499741)) (node (lf 1504246261309063182) (lf 3383707) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 14161436819) (lf 121510733439179) (lf 3383707) (lf 14161436819)) (node (lf 4094042157) (lf 136905372803303) (lf 4094042157) (lf 4094042157)) (node (lf 14228750536) (lf 68727329415221) (lf 14228750536) (lf 14228750536)) (node (lf 132505178595533) (lf 3408193) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 6107144219) (lf 123709890977949) (lf 6107144219) (lf 6107144219)) (node (lf 7717953587) (lf 130307900334283) (lf 7717953587) (lf 7717953587)) (node (lf 5973286983) (lf 942167) (lf 5973286983) (lf 5973286983)) (node (lf 8855446076609772716176) (lf 3162451) (lf 8855446076609772716176) (lf 8855446076609772716176)))) (node (node (node (lf 1138699) (lf 14832804051) (lf 3342697) (lf 1138699)) (node (lf 6509830173) (lf 1585320401323032608) (lf 6509830173) (lf 6509830173)) (node (lf 1466519) (lf 139104127393965) (lf 1466519) (lf 1466519)) (node (lf 1053962173263995018) (lf 139104597410012) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 79174434898054) (lf 53332287348821) (lf 3342709) (lf 79174434898054)) (node (lf 7046832169) (lf 128108608643271) (lf 7046832169) (lf 7046832169)) (node (lf 8389107765) (lf 7852679251) (lf 8389107765) (lf 8389107765)) (node (lf 114363102478478) (lf 3490079) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 1677910023) (lf 120960977551514) (lf 1687630) (lf 1677910023)) (node (lf 15906250925) (lf 136904835915945) (lf 15906250925) (lf 15906250925)) (node (lf 127007486189767) (lf 136905641320661) (lf 127007486189767) (lf 127007486189767)) (node (lf 114912858284177) (lf 3178821) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 120407060603019) (lf 121510733389981) (lf 120407060603019) (lf 120407060603019)) (node (lf 133602810945683) (lf 129207784521898) (lf 133602810945683) (lf 133602810945683)) (node (lf 15638077641) (lf 8121131097) (lf 15638077641) (lf 15638077641)) (node (lf 120410953392339) (lf 3359067) (lf 120410953392339) (lf 120410953392339))))) (node (node (node (node (lf 1204363) (lf 133605361377491) (lf 3318163) (lf 1204363)) (node (lf 157232310468630) (lf 139103322218653) (lf 157232310468630) (lf 157232310468630)) (node (lf 12685058227) (lf 68726792478797) (lf 12685058227) (lf 12685058227)) (node (lf 129206509478091) (lf 136905641238713) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 13624270987) (lf 1761367) (lf 3539307) (lf 13624270987)) (node (lf 123705863938201) (lf 15101296800) (lf 123705863938201) (lf 123705863938201)) (node (lf 16711622837) (lf 62129722499121) (lf 16711622837) (lf 16711622837)) (node (lf 13758980237) (lf 3195139) (lf 13758980237) (lf 13758980237))) (node (node (lf 5570224147) (lf 66526963769417) (lf 3219847) (lf 5570224147)) (node (lf 15637881001) (lf 127558852591782) (lf 15637881001) (lf 15637881001)) (node (lf 175925887369248) (lf 134706483716307) (lf 175925887369248) (lf 175925887369248)) (node (lf 53331750412361) (lf 3162419) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 14429642899) (lf 68725987057755) (lf 1917034) (lf 14429642899)) (node (lf 7583703085) (lf 1117020816129196200) (lf 7583703085) (lf 7583703085)) (node (lf 118211393151111) (lf 139104933028021) (lf 118211393151111) (lf 118211393151111)) (node (lf 132505178579089) (lf 3211591) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 11208351879) (lf 981902380739747986) (lf 3473761) (lf 11208351879)) (node (lf 6509830173) (lf 1843297) (lf 6509830173) (lf 6509830173)) (node (lf 16443154581) (lf 132507057873069) (lf 16443154581) (lf 16443154581)) (node (lf 129206375243915) (lf 16712007864) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 95118293049483) (lf 5839151175) (lf 3408241) (lf 95118293049483)) (node (lf 123156108116120) (lf 194621209362531) (lf 123156108116120) (lf 123156108116120)) (node (lf 172627352502298) (lf 132507057856721) (lf 172627352502298) (lf 172627352502298)) (node (lf 15906480269) (lf 3482023) (lf 15906480269) (lf 15906480269))) (node (node (lf 14161207443) (lf 1558296054712647706) (lf 3473789) (lf 14161207443)) (node (lf 11544125578) (lf 62129454243881) (lf 11544125578) (lf 11544125578)) (node (lf 1679561) (lf 1099011914909499570) (lf 1679561) (lf 1679561)) (node (lf 62128917192781) (lf 3522875) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 828750302635278472) (lf 123709890978005) (lf 2064508) (lf 828750302635278472)) (node (lf 132503030800529) (lf 1630362445917470794) (lf 132503030800529) (lf 132503030800529)) (node (lf 1035941177416278150) (lf 991335) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506252353681) (lf 3457359) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 13356032135) (lf 5973385299) (lf 3309923) (lf 13356032135)) (node (lf 794657) (lf 53332287299617) (lf 794657) (lf 794657)) (node (lf 1515671) (lf 139104396091597) (lf 1515671) (lf 1515671)) (node (lf 129207314768011) (lf 1711436585662906428) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 5301723143) (lf 118211594469526) (lf 3539313) (lf 5301723143)) (node (lf 12081004712) (lf 16242262243) (lf 12081004712) (lf 12081004712)) (node (lf 1024061) (lf 132506722107568) (lf 1024061) (lf 1024061)) (node (lf 1504246261309030414) (lf 3359007) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 117108525703317) (lf 120410684874907) (lf 1179664) (lf 117108525703317)) (node (lf 12684992683) (lf 132506789404873) (lf 12684992683) (lf 12684992683)) (node (lf 1630279) (lf 68727597867093) (lf 1630279) (lf 1630279)) (node (lf 114912858316945) (lf 3473729) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 6107144219) (lf 139103053766869) (lf 6107144219) (lf 6107144219)) (node (lf 7717937171) (lf 129758144512202) (lf 7717937171) (lf 7717937171)) (node (lf 5973352521) (lf 843863) (lf 5973352521) (lf 5973352521)) (node (lf 1728595) (lf 3277139) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1812062219) (lf 16443416787) (lf 3359083) (lf 1812062219)) (node (lf 2214797329) (lf 1585320401054597152) (lf 2214797329) (lf 2214797329)) (node (lf 1368215) (lf 1080994218401956012) (lf 1368215) (lf 1368215)) (node (lf 1679437) (lf 139104597409980) (lf 1679437) (lf 1679437))) (node (node (lf 26940249612303) (lf 53332287348809) (lf 3252619) (lf 26940249612303)) (node (lf 11879653543) (lf 128108608413863) (lf 11879653543) (lf 11879653543)) (node (lf 8389107741) (lf 7852679219) (lf 8389107741) (lf 8389107741)) (node (lf 114363102445710) (lf 3522847) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 5838675991) (lf 120410617757850) (lf 1753174) (lf 5838675991)) (node (lf 12684992653) (lf 128108608430249) (lf 12684992653) (lf 12684992653)) (node (lf 113812943986823) (lf 136905641320629) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506252353743) (lf 3195205) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 85772310036618) (lf 139103322218709) (lf 85772310036618) (lf 85772310036618)) (node (lf 16308920467) (lf 1941613) (lf 16308920467) (lf 16308920467)) (node (lf 15638012041) (lf 8121131065) (lf 15638012041) (lf 15638012041)) (node (lf 133605092925651) (lf 3391835) (lf 133605092925651) (lf 133605092925651))))) (node (node (node (node (lf 9799024774) (lf 120410953375891) (lf 3375457) (lf 9799024774)) (node (lf 157232310468622) (lf 139103053652125) (lf 157232310468622) (lf 157232310468622)) (node (lf 16443154611) (lf 13429788193594314162220) (lf 16443154611) (lf 16443154611)) (node (lf 113813212455051) (lf 16712106216) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 11476885643) (lf 5973401683) (lf 3244397) (lf 11476885643)) (node (lf 123705863938193) (lf 15101198496) (lf 123705863938193) (lf 123705863938193)) (node (lf 16711622825) (lf 1657386792527921232) (lf 16711622825) (lf 16711622825)) (node (lf 14832771277) (lf 3260675) (lf 14832771277) (lf 14832771277))) (node (node (lf 5570256915) (lf 66526963769369) (lf 3375485) (lf 5570256915)) (node (lf 15637749897) (lf 127008761233574) (lf 15637749897) (lf 15637749897)) (node (lf 175925618933792) (lf 134156727894226) (lf 175925618933792) (lf 175925618933792)) (node (lf 62128917192783) (lf 3359035) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 14429642887) (lf 53332555816989) (lf 1966192) (lf 14429642887)) (node (lf 7583703081) (lf 1117024664621220008) (lf 7583703081) (lf 7583703081)) (node (lf 127007486173319) (lf 1135041812513849524) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506252353737) (lf 3342663) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 13355835527) (lf 1089988771796639890) (lf 3490145) (lf 13355835527)) (node (lf 6509830169) (lf 53332555800657) (lf 6509830169) (lf 6509830169)) (node (lf 1515699) (lf 139104127639757) (lf 1515699) (lf 1515699)) (node (lf 129207314800843) (lf 2072701) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1171471) (lf 5839151127) (lf 3457393) (lf 1171471)) (node (lf 160532187676712) (lf 133606435250403) (lf 160532187676712) (lf 160532187676712)) (node (lf 172626681348122) (lf 132506990739664) (lf 172626681348122) (lf 172626681348122)) (node (lf 1695823) (lf 3514795) (lf 1695823) (lf 1695823))) (node (node (lf 12013756563) (lf 1558296054712582170) (lf 3506557) (lf 12013756563)) (node (lf 1417261) (lf 66528037642313) (lf 1417261) (lf 1417261)) (node (lf 1745097) (lf 133605831098546) (lf 1745097) (lf 1745097)) (node (lf 62128917192721) (lf 3350935) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1269787) (lf 123709890977997) (lf 1269787) (lf 1269787)) (node (lf 97318323159184) (lf 1630362445917274154) (lf 97318323159184) (lf 97318323159184)) (node (lf 1035945575462789254) (lf 991319) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8265082710607389065360) (lf 3490127) (lf 8265082710607389065360) (lf 8265082710607389065360)))) (node (node (node (lf 110511187435657) (lf 7852433491) (lf 3342691) (lf 110511187435657)) (node (lf 2214830105) (lf 1585320401323098192) (lf 2214830105) (lf 2214830105)) (node (lf 12416508055) (lf 139104396091565) (lf 12416508055) (lf 12416508055)) (node (lf 981897982156300426) (lf 1711436585126035516) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 113809185431691) (lf 14430027926) (lf 3539315) (lf 113809185431691)) (node (lf 15503532199) (lf 1892455) (lf 15503532199) (lf 15503532199)) (node (lf 8389107741) (lf 1085497268139327664) (lf 8389107741) (lf 8389107741)) (node (lf 114912858300615) (lf 3408159) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 1237015) (lf 120960977617098) (lf 1245208) (lf 1237015)) (node (lf 15906218155) (lf 132506789404841) (lf 15906218155) (lf 15906218155)) (node (lf 12027736550504451858438) (lf 13724918087124272185396) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123709085573321) (lf 3506497) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 745499) (lf 121510733455517) (lf 745499) (lf 745499)) (node (lf 1378164161628233746) (lf 129758144512170) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 14027399367) (lf 2039929) (lf 14027399367) (lf 14027399367)) (node (lf 63228026183699) (lf 3293523) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 2885902347) (lf 14295916693) (lf 3391851) (lf 2885902347)) (node (lf 6509830169) (lf 123709890896033) (lf 6509830169) (lf 6509830169)) (node (lf 101167016493206) (lf 1135037413930401964) (lf 101167016493206) (lf 101167016493206)) (node (lf 14027432139) (lf 139104597278908) (lf 14027432139) (lf 14027432139))) (node (node (lf 6493974569610265067656) (lf 66526963769431) (lf 3424633) (lf 6493974569610265067656)) (node (lf 15637749927) (lf 127558852821190) (lf 15637749927) (lf 15637749927)) (node (lf 139100905971869) (lf 7718330451) (lf 139100905971869) (lf 139100905971869)) (node (lf 113813011087502) (lf 3178789) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 118207768879251) (lf 1810525) (lf 1785946) (lf 118207768879251)) (node (lf 15906349229) (lf 136905372803273) (lf 15906349229) (lf 15906349229)) (node (lf 127008023060679) (lf 139104664576213) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709085573265) (lf 3227973) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 103914654638235) (lf 123709890928797) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639475) (lf 68727060930667) (lf 3825639475) (lf 3825639475)) (node (lf 1663051) (lf 8121032793) (lf 1663051) (lf 1663051)) (node (lf 118211795902611) (lf 3473755) (lf 118211795902611) (lf 118211795902611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1152237c2050461 0x71c0d8447181d2 0x11d6238832a88e7 0xf4223bc4530769) (w 0x1dc042447988a6 0xf661d883d888f7 0xeec0a383af07ad 0xeee220843e875f)) (q (w 0xa7221fc2af057d 0x11dc2034441812a 0xf1a23fc08908fb 0x120620383c788a6) (w 0x95a241c0a10539 0x2fc1734485831e 0x122600581bc890f 0xef2245c4530855))) (q (q (w 0x1dc04343bd8762 0x123e1b7845c891b 0xb2c23a449188d6 0xefc22183c48927) (w 0x8da07bc0af01ee 0xc2419743c582ee 0x11242258408892b 0x12661d98446892f)) (q (w 0xf5c24dc411081d 0xfb621883ec893b 0xfba24fc1e7054d 0x112c1e943ef8822) (w 0x1ec00343d38892 0xfea251c0790943 0x129e20384a588a6 0xedc1e4c44b0791)))) (q (q (q (w 0x12ae0b181b88953 0x12b6140827d02a5 0x12be13c818304b5 0x54a258c1d102a5) (w 0x112c22444b384f2 0x2bc1d583c2896b 0xf0e24e81448757 0xbda24cc49907d1)) (q (w 0x114c1f444b7855e 0xff225dc4070973 0xfb41dc44bd8896 0xb12260c1b5097f) (w 0x130404444c385ae 0x9401d44c588b6 0x95a01dc1bd0372 0x4f423644c78322))) (q (q (w 0xebc04444c988b2 0x2f405f8334875f 0x2fe1d6842e817b 0x132e01482f90569) (w 0x133622e823f08d5 0x133e06a80df05f1 0x7ce0a7815103e5 0x50a20ec4530839)) (q (w 0x7040de44d187a6 0xefc22183a289a7 0x10b21d1c0af0002 0x7640a943bf896a) (w 0x12e025800689ab 0xec41e644d78016 0xf1e1e384468763 0xfa21e6c2fd0725))))) (q (q (q (q (w 0xeb41ea43e98916 0x10be0a383ad885e 0xc241cd448b8652 0x9d613a84b289b3) (w 0x107a210c4310841 0x110c1f9441f8896 0x77415043db87b6 0x10c6238846687e7)) (q (w 0x6ea221c20504b9 0x5640a944b38042 0x1376137825689b7 0xa8226fc1a104b1) (w 0x30c17244e182f6 0x8e2061c32f0666 0x5dc0a942e582ca 0x138e1508237033e))) (q (q (w 0xe1c1c6810b06cd 0xb241a883868217 0xe2c06282e289cb 0x75c25844e7870e) (w 0x7760ee81b883af 0xece1d98447072d 0xa92258c1e702a5 0xa62274c2a7034e)) (q (w 0x104421943c38786 0x13b6102823289d7 0x9e613c818904b5 0x964277c221068d) (w 0x3141c544f18402 0x19c00340c5870e 0xbcc18e44f380ca 0xe6c1a381a301be)))) (q (q (q (w 0x11f414c42f3873e 0x1bc12f808509eb 0x13de102844304ae 0x21226fc4df04b9) (w 0x112c1db44f980ba 0x4b4254808689f7 0xb12048c1350122 0xd1a254c17b02ee)) (q (w 0xa40cc44fd855e 0x50a27fc25904ae 0x29c0f84501827a 0x5440a782a1054a) (w 0x140e0d5831e83e3 0xa5a1d9c3b307f5 0x14160e381b30976 0xff2283c2ff05d9))) (q (q (w 0x78425843fd89f6 0x604039824e8963 0xcbc06d850289f7 0x11f414e4503866a) (w 0x142e03880848a13 0xd361c382bb0699 0xe161c281130581 0x93a11cc1630471)) (q (w 0x3401d450d84ca 0xa4259450f837a 0x93425382988967 0x144e23881468a23) (w 0x103a28ac30f05e9 0x81422f44eb89d6 0xa7425d81b08a2f 0x6cc25f80888977)))))) (q (q (q (q (q (w 0x146e0f684548a33 0x115a28ec08f08ad 0x46c119406b80d6 0x147e1ad834b0237) (w 0x118c290c36d08d5 0x14961b684628a47 0x148a293c06308ad 0xf4c1cb451f8a3e)) (q (w 0x6ec017808887a7 0xcb619683868a53 0x147c295c37508b9 0xdd4231451f88c6) (w 0x4b41e383968a5b 0x116403780f1026e 0xd6c29044a38946 0x14c609b84588a5f))) (q (q (w 0x4e11880130465 0x3e0dd800f0371 0xb940b2800b037d 0x14ce09b812c85cb) (w 0xa5a29ac52d08b9 0xc9a275c32709d6 0x71c239853787d2 0xabc08d834e8a73)) (q (w 0xd6c248851f0a77 0x147e28f82af068e 0x5b6009816d0461 0x22c071804308a9) (w 0x5ba01ec02f007a 0x21a021c1b9001e 0x73c049829b08fa 0x1c01b845500ee)))) (q (q (q (w 0x11f60dd800f005e 0x11f429ec16d0a55 0x994231846701fa 0x8cc032847c8a7f) (w 0x49c1c645418086 0x11ac1ae80b50a87 0x71c19382c90596 0x112c216854108b6)) (q (w 0xd2c1a883910892 0x6a40d182fd0a7e 0xc2c23184670626 0x54c187846d04ca) (w 0x6ac15042cb8a3e 0x15060a9853f8352 0xb2e16584610a3e 0x68c165825708bd))) (q (q (w 0xb2e28f81530356 0x151616d80b70581 0xd3c08380b506d2 0xc4c16582af068e) (w 0xb2e28f8153061e 0x11f6021820908f9 0x9342a3c4a70535 0x115a2a4c077012a)) (q (w 0x71c2a4454b8252 0x99423e854d88b6 0x7d418781a908da 0x139a23ec4670596) (w 0xb2c23e8153043a 0x11f623084630a42 0x54c2a7c1fd0a55 0xb2c23e830b0aa3))))) (q (q (q (q (w 0x24c22a447d88c6 0x11f40d185508aa7 0x14aa23ec4630596 0x11f422f8551840a) (w 0xa8223ec4630596 0x7f42a045558352 0xb2c23e852b0a83 0x2a422b447d88c6)) (q (w 0x23404084588153 0x25428840818116 0x7d4132851180ee 0x156601380cc8aaf) (w 0x6ac18982fb04b6 0xabc10081530346 0x1576087838a8ab7 0x155c23683590692))) (q (q (w 0xabc165855b08be 0x12ac2a6455788fa 0x54c0d181a90a9b 0xb2c0fa845d03fa) (w 0x2d22afc26508fa 0x8741ae81530626 0x158615785450716 0x157c12084570252)) (q (w 0xb2a2afc47d0596 0x2d22adc47d0ab6 0x15142b083490206 0x157c236831106b2) (w 0x11f415782cb0aae 0x15162ad845f08ce 0xc4c00280cd05f5 0x155e0a9820d0346)))) (q (q (q (w 0x15842afc10f0691 0x11842a08557043a 0xabc165855b0a8a 0x9042a5454588fa) (w 0xf7e1ef814a8a97 0xa64126806f0101 0x112c229840907f6 0x4341c88449088e)) (q (w 0x11b4132835106d2 0x113c1bc83908103 0x13ac14b840f0822 0x834255845b038e) (w 0x7d4040834900a6 0x994157824908d6 0xefc1c8408188da 0xdfc1bd8379864e))) (q (q (w 0x2042a684cc877f 0x6a40d6846d04ca 0x54c0d1830f0356 0x11f416581f505fa) (w 0x5aa040c54508ce 0x5615f82c1002a 0xb2c04081fd0921 0x121c16340818a8a)) (q (w 0xb24193416b857e 0x6b610284908347 0x1514165808108be 0x12442a082ca8103) (w 0x2062a2808108c2 0x6f2207c2d3070d 0x103c2484449801a 0xc2c0a981fd043a))))))) (q (q (q (q (q (q (w 0x20623e82cb0102 0xe6a165c077025d 0x194119444b86b2 0x994203829a80cb) (w 0x112c1da846d08a6 0x23c0e081a708f6 0x18c01184570376 0x15c0c282f909e6)) (q (w 0x1c02f851c876b 0x2041da823280bf 0x8ca1dac15302da 0x5b40dd84b309ae) (w 0x137c0c48257034e 0xed60a983b508be 0x6ec17c802309e5 0x8cc0b681d7030a))) (q (q (w 0x54c04083b508c2 0x113e0c484dc876b 0xed623183b50a55 0xe4223ec0a708a9) (w 0x11f4154448786a2 0x52a154c1c10396 0xed429143e387c6 0xd3c0838368876b)) (q (w 0x25c0a14107868e 0xeb40a240978246 0xf6e1ed814a86d3 0x32607880c90595) (w 0x14aa165c4110801 0xd6c1a584630236 0x11e41fd43b5876a 0xed429044798286)))) (q (q (q (w 0x15411143b588c6 0xa64240812c89af 0x65a240c09500ee 0x137617b82f50056) (w 0xe6a26fc1230a4d 0xe6c236427d84fa 0xe6a2a0c25f04ca 0xb9c00a4545895a)) (q (w 0x1c06680130162 0xac0cb8259009e 0x59c07e80068163 0x8841ad816b0162) (w 0xac1a7834702a2 0x35606a80cc8163 0x7b422a80310121 0x65c12c82a100de))) (q (q (w 0xfcc078802b08b6 0xd7c11080b108da 0x2461a3834f02a2 0x684058c19f0541) (w 0xbd4048815305cf 0x2041da84b7055e 0x1c00984908123 0xd6c1a784f1009e)) (q (w 0x5440158197068e 0x100403b850c8a9b 0x32606483cb0822 0x117a1e5c1630461) (w 0x11b42a6818f0192 0xd1c1a784b706be 0x20415782f502fe 0x10060488461076a))))) (q (q (q (q (w 0x117c1d080c908d9 0x10040a981890342 0x3540bf809108c2 0xabc1a782f50056) (w 0x24604083b5096e 0x114c22384c90729 0x1164039824d07f6 0xc404340c988da)) (q (w 0xc4260808681ab 0xfee0188454876b 0x20f8c27f03e1 0xe94000427f8752) (w 0x61d38000874b 0x52a057c3c1015d 0xf840a543a787ba 0xe9622283a48297))) (q (q (w 0xe9a057c445015d 0x10f41ef43a7888a 0x621480008753 0xfda0a5c4290295) (w 0x10141f143c1880a 0x9fe1e7827e87bb 0x118a1e7c0270995 0x2441efc1530a9e)) (q (w 0xe2c090850087c3 0x100c1ec836d08d6 0xa9c039808b049a 0x97c14181a708b2) (w 0x784273852087c7 0x11b423183e30542 0xf840fa80810a8a 0xb9c17a43f78122)))) (q (q (q (w 0x2441f08081068a 0x6ec011800687c3 0x117c1f083f68047 0xf84102853487c3) (w 0x2e416343e18122 0x1006003816707ef 0x54c1008203032e 0x24425b82e70056)) (q (w 0xf8404082af05ea 0x65e03a85328057 0xf8601582b1068d 0xf7c0a984630a5e) (w 0x93403a845887bf 0xa8203ac25f0506 0x11b40fa81e107c6 0x139c0f082a1095a))) (q (q (w 0xd221f1c3df08c6 0xf82029c20d00a6 0x83622f852307c6 0x65a1f0c123028d) (w 0x117c22883e38762 0xd3c078835908da 0xac10685230562 0x101409e8394880b)) (q (w 0xd4412f828308b2 0x834291835908da 0x74429e440587be 0xf7c23184050542) (w 0xa0c2988394880b 0xf640a2441184be 0x111c25280748853 0x11b40fa845f0822)))))) (q (q (q (q (q (w 0x5141d6832880eb 0x119c17f8471026a 0xa840e081e303c2 0x148c1ac846d00ea) (w 0x11941ef84e90116 0x83420283510056 0x8361fe808680eb 0x154413780b104ad)) (q (w 0x1d6231807507be 0x21a058c21b09dd 0x157424843ad897e 0x940cd43df844a) (w 0x1172202c1bd0372 0x46e1a583df0236 0x119a1efc21b0442 0x131428380310a36))) (q (q (w 0x15c0d883eb083e 0x1174118823302aa 0x11ac0e0808b06de 0xd6c15082a508da) (w 0x117c0c0811b06be 0xf7c23281af09fe 0x1046155802b02a6 0xcbc19a80db063d)) (q (w 0xc7e1e5849081b7 0x104422d811b06b6 0x11ea08dc07502a6 0x6c41f88411877a) (w 0x8c4119815500ae 0x117c0c0836f08ba 0xd6c235845b09fe 0xa9404582a10382)))) (q (q (q (w 0x54c08d834707be 0xd6c18f802b08ca 0x1d40a9811b068e 0x142c1fe82508237) (w 0x116422b807300ba 0x103c1c581f10252 0x7d422d81810922 0x117c0fe845d043a)) (q (w 0xa9404584650402 0x1d40a983df0236 0x37c18e405d8056 0x9f421ec39f063f) (w 0x11c4217832684fb 0xe1c1c582c90242 0x9f423682ff0922 0x1741f981df08ce))) (q (q (w 0x7040fe821d08ca 0x46c152808b0542 0x176015815307be 0x7040ef84710651) (w 0x9f626481448237 0x4d41b443df88e2 0x46e0ef84710236 0x6ca0efc1fd0795)) (q (w 0xda60e081ed07f6 0xe5a1fdc0bf0651 0x13ec2528447027a 0xa0c22c825f05fe) (w 0x13242148402885f 0xccc0718073049e 0x69c22c842f08ce 0xe3c12f81ab0506))))) (q (q (q (q (w 0x10a6274808b0302 0x12e421580e90651 0x119c17f80310366 0x7040f181e108aa) (w 0x3a60c084290542 0x132413483b309f5 0x122a1d9c38f08b2 0x115423881230396)) (q (w 0x22c05280a708ae 0x1194074805c8853 0x43c1a640e98056 0xe4424883510716) (w 0xd36232846705fe 0xcbc16982bb020d 0x12d412681f5069a 0x1cc04383b7097a))) (q (q (w 0x6ec0dc8459005e 0x6ac0d082830956 0x13a4150808b04be 0x6ae0e8838f02a2) (w 0x5121a6c50f0589 0x6ac22d43d387a6 0xac02e807501d2 0x3a6154845880eb)) (q (w 0x6ae156827f082d 0x112a154c27f07f1 0xeb40d944178aaa 0x13a404580770062) (w 0x74422d818108aa 0xac23281c103c6 0x11b414082a100ba 0x140a03ac05d00ea)))) (q (q (q (w 0x38c1e941d185a6 0xb4c197833505fa 0xeb620f82ec8503 0x9bc0cf81ad04ad) (w 0x6b602e807508be 0xe8416b80d901dd 0x3be18a832f0666 0xa821e9c169000d)) (q (w 0x17403a845f04de 0x27427c41ad835a 0x29413e444580de 0x111422b84e90116) (w 0xca421a83d9077a 0x96c233843105fe 0x78c0cf81e108aa 0x11b413784650382))) (q (q (w 0x95a13ec26f0542 0x9bc1508205033e 0x117420b827c8863 0x117c13781ad0862) (w 0xae02e802b00ea 0x50a02ec1550361 0x12640d8407587b2 0x6b617f81810722)) (q (w 0x11a413ec36b08d5 0xfaa218c02b082f 0x45411943ad875a 0xe2c1b9845d088b) (w 0x11a40a982210436 0x932229c4310056 0x5bc0de43fd87fa 0x6c2001c0250006)))))))) (q (q (q (q (q (q (q (w 0x8c20b7c32707d2 0x35c19043e980ba 0xacc245c2f505f6 0x6de11883cb036e) (w 0x48426f812300d5 0x1266053847080d7 0x1a25bc4530549 0x4c0254025804a)) (q (w 0x964014804b8466 0x13060fd802984ae 0x954259800f000d 0xda425f80d484ab) (w 0xc9a0f6c1ed08aa 0xf1c1ca436985fe 0x9a41a0833b032e 0xcf41f18402832f))) (q (q (w 0x1cc0cb80c9049a 0x7c422c813d04d2 0xe3c0a9802b08d2 0x874222838c8193) (w 0x1174231840f05a6 0x11a4064837306e2 0x117c0a984310056 0xc4408480b48193)) (q (w 0x3141c5839b073e 0x324236410986c6 0x54c21884530212 0x7c417f83b28193) (w 0x4f60a9845b08ce 0x22c09e807703d9 0xa8422d8181096e 0xcb418f413d88a6)))) (q (q (q (w 0x11b41b1839b073e 0x10c422982a1027a 0x117c064846502a6 0x8dc08a838a8193) (w 0x118c0db8163043a 0x4241b9837108ba 0x4f615083f308d2 0x119c04582ff0235)) (q (w 0x12dc09e84650542 0x114c06483f30056 0xe6a08dc1530862 0x11b40cbc363087a) (w 0xfcc015813d0236 0x54c21884530192 0x46e1b9845c8193 0x32401584690982))) (q (q (w 0x122a064c15308a6 0x7d4119413d831e 0x4841a8838a836f 0x7c608b823283db) (w 0x93219dc35106f1 0x115a19ec07304d2 0x22c052847107c2 0x20418f40a5814e)) (q (w 0xd7c12f8541073e 0x24154431f82a6 0x6cc065804703f2 0xbc40d8824b049e) (w 0xd1c23282ab0302 0x12441b781fd0122 0x101c25c84a5083a 0x84c1af831f052e))))) (q (q (q (q (w 0x71c234846b02a6 0x147425d40cb88ce 0x8c4119815500c6 0x129c12842a9838e) (w 0x7d41a0c0770882 0x60423381c70552 0x5240fc42a988be 0x9fc1f383f902ae)) (q (w 0x93c004801d008e 0xf4a1c7c4730496 0x82417a816b031a 0x11940408091055e) (w 0x11ac29284910552 0x116c22f80cb08d2 0x5540fa82308197 0xaa6239816b8496))) (q (q (w 0xf1e25c83b3894a 0x38c0f285530289 0x4c41e9c331065e 0x50406682f687c3) (w 0x15041d08459068a 0xc1a066c25f04ce 0x34617882ed01a2 0x97c18a83e10741)) (q (w 0x115424d848285e3 0xcbc1e981e507ae 0x2d416b832f0382 0xe841b081310282) (w 0x116412f83150a82 0x48c03a41e584ce 0xbb422b8425013e 0xbf409882ab00aa)))) (q (q (q (w 0x15041cf83470446 0x7940a9835f03fa 0x15612f826708b2 0x1164071809b0785) (w 0x69c14381310666 0x88e18a839b073a 0x12e4252816b0361 0x2d20b5c297080e)) (q (w 0xcbc19982d701b2 0xf0a0b5c16b0382 0x1164071809b0266 0xe840d382870666) (w 0xc54111836102d6 0x5ac1ce42878302 0xc1e1ed81f885ef 0xa5c02381c50386))) (q (q (w 0xb2c24d824b049e 0xbdc17e82ed0846 0xd1c1a582ab01f2 0x54c109835f03fa) (w 0xdb42318055050e 0xa1e11284690302 0x3341a2818d05e9 0x69c26c40cd8a82)) (q (w 0xbde15783450186 0x13641d0836102d5 0x5fc0cf81a10186 0x54c06682f705ea) (w 0x1194040809103fa 0x1244234846b050e 0x11b422f845b0196 0x32e00481568187)))))) (q (q (q (q (q (w 0x55e0e381b308e6 0x30e230827d0185 0x74004827f07cd 0x11cc0d9815703ee) (w 0x5ae0e3824b049e 0x4c4035810d0739 0x3ac05a8145028e 0xccc22a80e301da)) (q (w 0x1ae14d81c10392 0x92a076c077049d 0x129411a810d83ea 0x5bc031842b02aa) (w 0x11940c0837f064e 0x91c22b82fd0102 0x5fc12541f7838e 0x24415781f505ea))) (q (q (w 0x11940c080ec846b 0x25414d4287846a 0xa1c25e840905ef 0x71c0fb836d08c6) (w 0xb2c07643d388be 0xd1c15582ed0846 0x54c0c0835f03fa 0xbf4040831508ca)) (q (w 0x102404a806a81db 0xa1c20184bd07b2 0x119c076836d08c6 0x133422f845b07a6) (w 0x11b413e846908d6 0xdfc29b815680d7 0x204232818106da 0x3b611f824505fa)))) (q (q (q (w 0xc7c066c0cd0121 0xf641f842cb88d2 0xdb41c081570286 0x4c416584650302) (w 0x8fc23380ed0742 0xa3c148825f08d2 0x90c13183a707ca 0x7f426b40ed848a)) (q (w 0xc5406642cb86be 0x137c063806c819b 0x4c40a1812105e2 0x5042a08361016a) (w 0x116412f83150742 0xdb406540c784ce 0xf4425c81b30362 0x3342328181018e))) (q (q (w 0xf9407682cb02a6 0xa3c13383a708b2 0x1ac12f82630522 0x91c22b827d08d2) (w 0x1334122823f0486 0x116c23584610186 0x9fa035c46d08be 0x7c00483e7008e)) (q (w 0x11cc125824f003f 0x604177850502ae 0x2042758465059e 0xeb2061c1c705fa) (w 0xf9420a8157055a 0x1442063c3a707ba 0x3ac05a40cd83ea 0x6c41f280ca82af))))) (q (q (q (q (w 0x91414783a70366 0xa460fa854884ff 0x11941b584690122 0x119c0e3826508d6) (w 0x8c402682108597 0xbc60af8211846e 0xc7e0af82d5057d 0xafa178c14f05e1)) (q (w 0x18c11b437f82be 0xdb4231815f075b 0x7de123845703ee 0x1ac143808b0a8d) (w 0x11a4124828d035e 0x57c11b43d384fa 0x118c03183d307af 0x11a426681f706da))) (q (q (w 0x11ac123845704fa 0x13720fbc467038e 0xabc16583db829a 0x118c17e82ff08ca) (w 0x6bc0fb836d077e 0x9f4234824908d6 0xc7a0fbc467038e 0x11c0fc42cb855e)) (q (w 0x5e40bb832e877f 0xccc0bd833087c3 0xf9e165808087c7 0xc540a981fd0465) (w 0xf0420a43f380c6 0xbb402382ad03f2 0x129420e850d0496 0xfca1e0c391088e)))) (q (q (q (w 0x6041e0846d07ae 0x11a417e83e708ca 0xfda1f9c06308c6 0x634104800702d2) (w 0xb2c17a84dd0122 0x38c0a3418d855e 0x100c19983d907ef 0xf4c14381c1052a)) (q (w 0xfcc231838108d2 0x115c0fb836d06f6 0x11ac11f8243048e 0x92a143c27d099a) (w 0x6c21dfc50d077e 0xcca065c1b30196 0x32c0e0829507ee 0x100c1ff83d907da))) (q (q (w 0x52c1f283f5077e 0x6041e08305074e 0xa1c1f082368297 0xfcc0c684650296) (w 0xe041bd846300c6 0x91412481af06da 0x11a42668243047e 0x11ac123845704fa)) (q (w 0x7c065414b83ee 0x1414125824f08e6 0x10fc232818105de 0x13ac0b8815f0592) (w 0x118c0e382fd0186 0xabc1ed8234803f 0xe3c28240c38492 0x7c06184650302))))))) (q (q (q (q (q (q (w 0x118c25c84a5083a 0xdb4248836f080e 0x11ac0d781c7052e 0x7e0a5827d08d2) (w 0x54c1c8831508d9 0x30e17e8213042e 0x6320fbc2af020d 0x11c0d5418d87ce)) (q (w 0x92c176801d0012 0x6c40d5c1b3049e 0x101c25c84a5083a 0x41a121c181052e) (w 0xc5420e82ed0556 0x84c0618153088e 0x92c02381f5060e 0x30e17e8469049e))) (q (q (w 0x1ac1ee83550721 0xa64156808b082a 0x1084204844705da 0x30c1ff84bd094a) (w 0x634232828d08d6 0xbf4124846908c6 0x41e04a82988187 0xaac17684230936)) (q (w 0x7140e180c3063e 0xdbc0a582fd0486 0x118c0c684650302 0x119c248846b06da) (w 0x92413e8469003e 0x52406540c3835e 0xe941fa83e503f2 0x7400480470002)))) (q (q (q (w 0x6c40d9824f0496 0xa5c20384b9094a 0x47c15e82308003 0x2d409084df01f2) (w 0xb2416b80eb0706 0x26235832f0666 0x85c083840b0776 0x92c02381f5060e)) (q (w 0x6342328181049e 0x12940d7824908d2 0x115404a8299080e 0x7040e281c30392) (w 0x11940c080c30002 0x12441b78463031a 0x52c00f846706da 0x11a4124846b035e))) (q (q (w 0xabc17a400184fa 0x994076846c803b 0x34200fc46307ae 0x60413f83eb083e) (w 0x7c191818d08ca 0xdb423182ad00c6 0xf7422b8427082a 0x91411f82470752)) (q (w 0x92423581af099a 0x994131827d08d2 0xd1a00fc00104c2 0xc7c02a404783fa) (w 0x11940c082ed0556 0x99423682fd07ce 0x57c05b82c48187 0x11e1af804681a3))))) (q (q (q (q (w 0x115c051801700d9 0x51c09084df0246 0x15416a833501c6 0x7040e4829308aa) (w 0x994236826708b2 0x9240c684650302 0x30c21283d9035e 0x7c248836d08c6)) (q (w 0x11ac13e84690002 0x5541d68456802f 0x5c14e81b1011e 0x30c21183ef0936) (w 0x11940c08001003e 0x12441b68463031a 0x92413e846908d6 0xb5c0684017835e))) (q (q (w 0x4fc1af80b502a6 0x5c1d085410282 0x99c22c825f03ca 0x11a4000826508da) (w 0x118c248801f04fa 0x68a00bc46b06da 0x119425c843f0856 0x118c23480c70196)) (q (w 0x1561d383e5038e 0x2d407c83610691 0xabc21f831105ba 0x57c02a818108ca) (w 0xbf4231846902e2 0xa74045806a80ab 0xb3c19384330936 0x2042328181018e)))) (q (q (q (w 0xa340d782fd00aa 0x98c13e84690492 0x4132846d04c2 0xdbc248836d003e) (w 0x5c23381c708d6 0x2dc16e82c480ab 0x57c0a0813f016a 0x115a036c3a108c6)) (q (w 0x50c23881230146 0xa7420983d9028a 0x1ac1d0808b0262 0x97c124828d08d6) (w 0x99c22c826508da 0x119c0e3805500da 0x7c1b68491002e 0x994133846d08b2))) (q (q (w 0x11ac0d7800104be 0x54c10080908003 0x7e09f80b4802f 0x24202ac079000d) (w 0x1282035c2050596 0x1b612b825b040e 0x17e02f80610a39 0x11a4014c2050051)) (q (w 0x124412f846b06d6 0x1a030c00108be 0x62400b40a3840e 0x110c03d828a816f) (w 0x31e0af82308187 0x2541ca84970531 0x127414c40d1826a 0xdf409a80950286)))))) (q (q (q (q (q (w 0x147c0fb40d181a2 0x11ac03080d081db 0x2618a800881a3 0xb54119811d0589) (w 0xd4400440f982be 0x95c111819f01de 0xeec07c827509fe 0x1ac04a82990816)) (q (w 0x5fc1f44009840a 0x31c13a406b84ae 0xa5c20384b900d6 0x11b40048467038e) (w 0x118c234820501a2 0x6bc248836d06d6 0x184000845f08d6 0x5340a780c28013))) (q (q (w 0x1861028091032a 0xc9c0a982c906fd 0x1ae17a82fd061e 0xdac234806309d9) (w 0x24266824708ae 0x6235800108be 0x20406b814d0641 0x26157801d05f6)) (q (w 0x1c05c8161058d 0x31e15780fd0187 0x34616381790581 0xabc00e81a109b9) (w 0x3be0b4823681af 0x83a07cc34509b9 0x113c07ec25b00a2 0x4760a8826f0312)))) (q (q (q (w 0x24076817f0219 0x1164264809681db 0x116404c83de812f 0x25c054409988aa) (w 0xbfc23240978132 0x11c42318329087e 0x7a40bd81770926 0x25a04cc02b0382)) (q (w 0x7840644097814a 0x149a052c2a103ce 0x137c1ec8147013a 0xf1421a845508e2) (w 0x266015809903d2 0x22422c803108f9 0x8dc0fa8057067a 0xdb4231815f0462))) (q (q (w 0x25c1e88477094a 0x119c04c82a30116 0x11ac01480a508be 0x124420b802b08da) (w 0xa9a044c00108c2 0x11ac24f84670132 0x124420b802b08da 0x149204cc00108c2)) (q (w 0x11ac102823102be 0x2a61658524813b 0x4360a682d501b5 0x1492091c057036d) (w 0xac23580a9021a 0x26414f8491082e 0x2a600084610112 0xdb423280ed08c5))))) (q (q (q (q (w 0x117c144842905fe 0x25c1e884a5013a 0x97c04c80a908ce 0xac0a6814f0112) (w 0x1244236846b082e 0x6ca044c00108c2 0x92c1ff83ed0062 0x118c21f84650302)) (q (w 0x7d4102845f06da 0x7a40bb84550462 0xa9c12f81c102f6 0x105c015846b054a) (w 0x25e00084610922 0x14028819904b5 0x1242002c4ff041e 0x146204cc4170052))) (q (q (w 0x115423280310302 0x5ec0f48057087e 0x57c15082370382 0x11ac1b6849108c6) (w 0x423084170056 0x26422f80970116 0x2761b7846a8133 0x212054c1230499)) (q (w 0x7d402b807307fa 0x118c0af8231046e 0x11ac04e845d06da 0x97c04584170056) (w 0x117c1428459012e 0x4230809904e2 0xeac21d40018112 0x16c01983a28113)))) (q (q (q (w 0x34c09c80e700b2 0x50c0a38085010e 0x54a019c3d9077a 0x42a02cc27b04ee) (w 0x9dc02c805b85b2 0xdcc234409788b2 0x4841a883888133 0xf6425a8143072a)) (q (w 0x70414d84130812 0xdc4231409d8502 0x276169809c81db 0x4dc14d8497072d) (w 0x744233410d84d6 0x1162091c1c1038e 0xb440b8810d00b2 0x34c1a983ab0836))) (q (q (w 0xca41c883970176 0x103405f82ff064e 0x97c14d8409096a 0xb04089838c80b3) (w 0x3040ab81ee821b 0x156209bc331065e 0x4e617a82fb0626 0xd441e784b50799)) (q (w 0x2141c58007076e 0x8dc02b811500ce 0x81c03781390576 0x54c0c4825704b6) (w 0x4d4260810b05b2 0x118c04a814b88da 0x41b9837108ba 0x55e22f846108d2))))))))) (q (q (q (q (q (q (q (q (w 0x3ba0b0c2d906fd 0x9c003406780ce 0x95c12d82fb040e 0x9e0b081530312) (w 0x1c0af82070461 0x6360c4819502a6 0xb4c20782210215 0x53c16f810a832b)) (q (w 0xdc40ca84628333 0x25a0cac4690002 0x7b40a1408d811a 0xfa204bc135072a) (w 0x25a0d1c17f04a6 0x104c20483d9096a 0x11b404680978536 0x65423381c704be))) (q (q (w 0x11a407684610002 0x2d20abc45f02ae 0xe3406c80c18182 0xb4c1d0833106ca) (w 0x95a0cac30909b2 0x4416240fd81fa 0x54c077816905b2 0xe820b4c189031a)) (q (w 0x45411b418d899e 0xb640af838d036f 0x1f41e7830f02a6 0x96c013806d040e) (w 0x11740b4806704ae 0x4234810906e6 0x55c22f846901da 0x4841fb83e2804f)))) (q (q (q (w 0x11740af81b680fb 0x9d416c838d06e6 0x55c01380ed0002 0x7c2013c45f08d2) (w 0x541c682c103f6 0x5616981990216 0x5540c580a30461 0xb2416c853902a6)) (q (w 0x1304036810b02fe 0x19c14d826b08b2 0x11b40e3837308ba 0x42a051c4690002) (w 0x2fc19382c90982 0x117404a80a3081a 0x5423381c706e6 0x28e2348001035e))) (q (q (w 0x81c084c07904b1 0x55e036818b000e 0x5423382ff0145 0x28e000846d035e) (w 0x28a0a2c1350289 0x11a40768465056a 0x28e013846108be 0xb0a0b4c2d30219)) (q (w 0x12a0ccc237022e 0x12e12b82590316 0xd407ac0f50745 0x50c043812d01fe) (w 0x70e1ec83bd0762 0xd41a180f301e9 0x71c23981b505d2 0x6401f40358606))))) (q (q (q (q (w 0x55411b8063015a 0x70c1f88437006a 0x37423880e700e2 0xd441b28131016a) (w 0xc0c071839b0742 0x4193832b05fa 0x6622c8461038e 0x4b409080f1023d)) (q (w 0x8dc15e81330286 0xef41d8850b00ae 0x64037843507b2 0x6c0c5825b0042) (w 0x12c0fa8207000e 0xb6c0a9815708b2 0x19c26082c905b2 0x4340008461012a))) (q (q (w 0x1174231816908ce 0x1194234837306e2 0x28c0008027056a 0x164233401988be) (w 0xadc0918015011a 0x11a40008377035e 0x3b42368465056a 0x584231401588d2)) (q (w 0x9d41b9837108ba 0x9c15a8019002a 0x118422f84690002 0x660c48514802b) (w 0x6e0a7817b0215 0x6c064814b0239 0x117c15282a10116 0x11a40768001002a)))) (q (q (q (w 0x10d41de80d4804f 0x96c164806f064e 0x78c0cf810b08aa 0x22c00d80c902a2) (w 0x415081c1054a 0x11b4013846505fe 0x5422f80a508ce 0x118c1b884688037)) (q (w 0x9b413780c900b6 0x400a845f0036 0x19c1e780068037 0xdc405f846300d6) (w 0x115403780d50772 0xc3c0f1827900a2 0x54408e8189089e 0x704152808b08d2))) (q (q (w 0x9c405284670542 0x9e00a845f0036 0x12a201ac11b08d1 0xe341b88463022e) (w 0x3240bd8035078a 0x41508469004e 0x5422f801b04e2 0x8dc03180aa804f)) (q (w 0x1bc03f83b502aa 0x11541d0825b01fa 0x5440f181a9033e 0xa840e082a50116) (w 0x5422f801b04e2 0xe340cc80ec806b 0x53c0bd8177000a 0x9c15a80350192)))))) (q (q (q (q (q (w 0x6bc00d82710542 0x117c00a800108d2 0x11c401883ae800b 0x119c0e38096802b) (w 0x118c04a8135013a 0x994234800106e2 0x6e230800508da 0xc9a013c0a90109)) (q (w 0x103405f839109ca 0xe2a01ac409096a 0x1294013403f824a 0xa6c2098407077a) (w 0xc440a083a0804f 0xa6c24e807c8097 0x4dc0f584550142 0xe341b281c1034e))) (q (q (w 0xb4c207832f04be 0x11840d78309032a 0x31400f40598002 0xb6c2a1401f873e) (w 0x7c1b280b500d7 0x97c13384590096 0x25403b8026803f 0x16423381c7003e)) (q (w 0x1184002809908ba 0x11a4076801b0002 0x53c0a880c8803f 0x68415982f4804f) (w 0x32405282d30616 0xaec17a405982f2 0x32429f82e700e3 0x14124821102f2)))) (q (q (q (w 0x26422e80270216 0xd9a03ec01f0002 0x1f427382e30166 0x42c108817900b2) (w 0x14124809908ba 0x16600f80270002 0xb9c1b8807108c5 0x11a40bc80c9061e)) (q (w 0x14124821100b2 0x26422e801f004e 0x1f6258849480e3 0x2d4271830f0319) (w 0x1ac08a80c9095a 0xd941b8846305e2 0x11740388387071a 0x7c01380590132))) (q (q (w 0x1412484690002 0x4fc0a080b4803f 0x20c016831c80b3 0x87c0ff8151000e) (w 0x1bc118821100ce 0x1074176833f04a2 0xc9c0aa842b094a 0x60412482fd0a72)) (q (w 0x118c1b9845d08ca 0x119c0e3846906e2 0x99c22c80590742 0xb6c16982c904be) (w 0xb6234837108c6 0x5cc25c84a502d5 0x14e419384eb0856 0xbda038c1c70302))))) (q (q (q (q (w 0x84203fc3ed081a 0x32c1f283a70426 0x12f4204829702e6 0x1fc23981550552) (w 0x71c01680710602 0x117423182d308ce 0x924164837306e2 0x7c232818108d2)) (q (w 0x400d8461000a 0xafc0e0805c805b 0xc6c1d0405d865e 0x16405a82f102a6) (w 0x118c1b1836500d6 0xdcc1b8838708ba 0x11a412f826708b2 0x6c23080050492))) (q (q (w 0x1fa038c02d0002 0xc6c197805d0382 0x54c1b2806b016a 0x101a02ec38706c6) (w 0x71c14d807f0766 0x115c04f805d08ce 0xdcc22e82f10252 0xad42348249071a)) (q (w 0x1400f84650302 0xb4000801b08c2 0x6e23480ed00e2 0xb612f826901d1) (w 0xa840aa81c102dd 0xdcc22e842f0422 0xb24169846705fe 0x11a402d810b0192)))) (q (q (q (w 0x7c23281810492 0x6c0138001000a 0x16e23480ed08da 0x6c425c842b08e9) (w 0x8440e081e302aa 0x12b41b9845d0542 0xb4c16c84670192 0x60412484690592)) (q (w 0x9c002801f08ca 0x434000805b0036 0x3b4000801f056a 0x15c042400588d2) (w 0x116402c839e8037 0x116200fc25f04ce 0x12e12f82670096 0x6cc195803d0535))) (q (q (w 0x67c1f680bf0812 0x13741ff84bd034a 0x20411a81c702fe 0xb4c16c84670012) (w 0x99412481af055e 0x8c201ec2c908da 0x176048805b82f2 0x71c038c54903ea)) (q (w 0xfe1ae803e80ff 0x72419980eb08a9 0x2d403880838382 0xfc03f846705c2) (w 0xb7c03f8466811b 0x11b4132808d0102 0x118c2958001000a 0xf60028001007a))))))) (q (q (q (q (q (q (w 0x4d403fc4d10729 0x4840948457013e 0x25e1c3838d06a2 0x11b40008265007a) (w 0x266102805c807b 0xb4c16c80b70011 0x26422e837508c6 0x1842798232813b)) (q (w 0x432050c029040a 0x28e1ba8463055e 0x27405080a988ba 0x1184000803d08be) (w 0x12c046403d800a 0xe1c01f80b50622 0x12e1ac8461018a 0xb6404080d70895))) (q (q (w 0xdd4025845c811b 0x9241c3808d08c6 0x112a025c359035e 0x14d2046c08104ea) (w 0x2341c3809905b2 0xf41ac804b08be 0x11e201ec001000a 0x12e125809f026a)) (q (w 0x27618c80eb066d 0x1294239822d0495 0x71c14b84070972 0xb6c233801f0157) (w 0x2b61ba846305a6 0x115a059c0df073d 0x48409481f50096 0x4002838b068e)))) (q (q (q (w 0xf1c215404b84ca 0x6040e382ff064e 0x6bc0b640b784ca 0xc6413280830522) (w 0x2d4025835b02a6 0xb8416f82b1007e 0x1405b846705a6 0xb2423281810002)) (q (w 0x36c04e84548097 0x2041c1c10392 0x12c04ec265012e 0x8a40b7404b88da) (w 0x119c0e382ff0156 0x9940c082c905a6 0x117404e837508c6 0x1194000846d0096))) (q (q (w 0x4c417e839c8097 0xf6405f8143064e 0x27c14d8413081a 0x276090812908ae) (w 0x16404dc09b08b1 0xe2c0e3809c80b3 0x141ac83870592 0x4c403a409d8002)) (q (w 0x115c1ce8403011e 0x7d409483150496 0xac4023834702a6 0x27423382d305be) (w 0x4841c384650302 0x1402583590716 0x152c05640758002 0x31400f807508ba))))) (q (q (q (q (w 0x12c1ac83870716 0x118400080050302 0xb42025c03d08ca 0xa7203ac3570292) (w 0xbfc19d409d813e 0xb4c15d8467068e 0xb240bc816d0246 0x97c2368465035e)) (q (w 0x1ec04d40ab8462 0x111c25c81a30886 0xd4414d839100be 0xa412f8387006a) (w 0xbfc0e382050466 0x69c0a9403588da 0xd3a02fc15f03a2 0xd6c02f82b10222))) (q (q (w 0xd42338387071a 0x81411982310156 0x27201ac4650052 0x17e09484570482) (w 0xe2c1a881350725 0x126c02f842d096a 0xb2417f83270866 0x41698467038e)) (q (w 0x4d40a1409b88c6 0x115c209809f07b2 0x4090812900be 0x26c0e3838d00bf) (w 0x1401a845d06ea 0x276232846d0002 0xfc02f80830169 0x274233838d00d6)))) (q (q (q (w 0x11741ba84630136 0x4002846d006a 0x16c13a403588ca 0x112a02dc029040a) (w 0xb6405a82750166 0x11741ba8463007e 0xd641c380c500b6 0xf4025845f006a)) (q (w 0xd62308001000a 0xf605a812b0a39 0xcbc19a830d0181 0x54c18a844a807f) (w 0x1152025c20104ea 0x15c04580a7002a 0xa8411b82a70512 0x484013837508ba))) (q (q (w 0xa9c24c8288802b 0x14c1a3405b8542 0x534124801480a7 0xb64231817b02f2) (w 0x1401a802b0716 0x11bc29540158002 0x5e400a805f88be 0xd401582d908c6)) (q (w 0xa2200ac001000a 0x20e15082a7014e 0x5340d780f90461 0xac124801502f2) (w 0x11942958005006a 0x11b41bc82fd05fe 0xac16c84630592 0xd440008005006a)))))) (q (q (q (q (q (w 0x20c22a4015802a 0x9c12480150396 0xd4015817b029a 0x118c0bc805f000a) (w 0x1401a802b05b2 0xabc0b040158002 0xc41f881b480bf 0x1154045814707b2)) (q (w 0x5dc02d8083054e 0x53401381b702aa 0x48401a80050056 0x4002838d0152) (w 0x129420e81aa8063 0xe4415c84470972 0xbfc0c081ad06f2 0x11b419c803108ca))) (q (q (w 0x1400a838706a2 0x1fa02dc45f0002 0xa9c04580838992 0xa4237827302ee) (w 0x4841c3835108da 0xe1204dc02b071a 0x11741ba8463055e 0x26e1c683870136)) (q (w 0x97415884a3069d 0x11bc0d1801302be 0x1fa009c2050052 0x2bc153813b0116) (w 0x2d423880cf03d2 0x118c168841900d6 0x2ec009845d06ea 0x113425c80bf0652)))) (q (q (q (w 0xbfc1bc8391088e 0x5c41bb809b08ca 0xe1c1ae835108da 0xac00a838d0242) (w 0xd402d8001000a 0x22c05380828027 0x7040e58455054e 0xe1c1a8846d0026)) (q (w 0xd400a838d0242 0x22c28940138002 0xd7401f80da802b 0x12c416f8387071a) (w 0x534013801308ce 0x401a80050056 0x14270802a8027 0x7a400a405b806a))) (q (q (w 0xc200ac2a1054a 0x11b422f805b005a 0xc601a801304be 0x7a41ea847107f5) (w 0x119417f82a1002a 0xe340908031002b 0x97c000802d00b6 0x117c00280350056)) (q (w 0x28a016c01308da 0xa422e82a102f6 0x97c0528467005a 0xd4002802b0026) (w 0xe3409080150002 0x119c15081c102f6 0x11b4009825f014a 0x401a80050056))))) (q (q (q (q (w 0x93401984028027 0xb7c233812100e6 0x117c14284590116 0x1a422b82a104e2) (w 0x5ec1538179046e 0x4c1ac838b070e 0x400280350056 0xd641c3805d03ea)) (q (w 0x14ac0098001000a 0xd641c382d908c6 0xd400080050056 0xac42af40158026) (w 0xb641c58015005b 0xac0098359070e 0x97c0008005006a 0xd641c3817b0542))) (q (q (w 0x1401a802b0026 0x12ac07640018002 0x4e0b182be800b 0x7ca00ac02f010d) (w 0x64c0dc81bf006e 0x103c08b82c7056a 0x8dc10e84f30716 0x118c1e581630422)) (q (w 0x11a41b9837108ba 0x59424482368063 0xe401b80068067 0xb4c1b48466806b) (w 0xc441ce40398592 0xc202dc03d00b2 0x176000845b0492 0x704017847f0535)))) (q (q (q (w 0x115c0dc81bf011e 0x1c02b80630322 0x58c0338207046e 0xdc422e84630796) (w 0x19e000845b06e6 0x117a034c19702a5 0x11a4230805d00ce 0xcc01281bc80bb)) (q (w 0x8da012c1630956 0xf2c0b18025009a 0x53c0ac8210804b 0x11a402e827c80cf) (w 0x146028825480bb 0x1ae0c7848504b6 0x1fe02f80810469 0x39c02280ff01ed))) (q (q (w 0x39423d84810286 0xce428881350786 0x117c20983bd07b2 0x17423684610142) (w 0x14ec03f8516808b 0x18c066823280ff 0x11422f808f08ae 0x17423384610142)) (q (w 0x244063834e808b 0x64c22f824b03ea 0xabc004817f031e 0x1174041c37508c6) (w 0x174000845b008a 0x242022c407094a 0x80c0a9408782b2 0x59c0ad80070122)))))))) (q (q (q (q (q (q (w 0x118402281068137 0x106c21d8074808b 0xca405d80d30756 0x9203ac101064e) (w 0xadc03a809d8382 0xe5c20680bf0672 0xbfc20484b50722 0x12d409a8396813f)) (q (w 0x28e23682ff0812 0x1192052c0770499 0x10e41ab40a38146 0x28c08340a987ba) (w 0x1162338461008a 0x2040a981850039 0x76157805f008e 0x1444068808d08bd))) (q (q (w 0x7d415783490232 0x8ca02fc35909fa 0x144403b81f50036 0x2641c3401b812a) (w 0x6c22f408d86b2 0x17c231852b011a 0x16a00dc413077a 0x6c14c838b018a)) (q (w 0x1294052401b86b2 0xf2c0fa8517080e 0x76c0ef815280b7 0x24c012845503aa) (w 0x814288845e80bf 0x16c158834703ea 0x6c1ac800108b6 0x118402e846b008a)))) (q (q (q (w 0xd40708040811b 0x1640be8209073a 0x3142738347007a 0x1154158838b070e) (w 0x22c0e081cf004a 0x116c0468299052e 0x6c1ac84670002 0x118402e846b008a)) (q (w 0x1444117847a8037 0x9d41798256807b 0xd2c087838905b2 0x44c1c4404186b2) (w 0x16616c815b058a 0x12bc046c1a900a1 0x16413a81530896 0xf422f80410402))) (q (q (w 0x116c20983bd06b2 0x41c29680950002 0x11ac022801b08ba 0x13da00dc05d08c2) (w 0x13cc22b8191011e 0x15c000845b00c6 0xf622f82050472 0xa2a022c18f0011)) (q (w 0x5340a7806100aa 0x24424282e504ba 0xf2a02ac205031e 0x422d8461019a) (w 0x116c02e8461007a 0x5ec0dc403d8002 0x6400b815b087e 0x124200bc2af031e))))) (q (q (q (q (w 0x149400d8377007a 0x1fc23240198036 0x101c252846b013e 0x4040e680a88037) (w 0xbfc1cb839100ea 0x422d808308ca 0x129423684670672 0x12d420680bf080e)) (q (w 0x117411e823b0812 0x11b415b84670036 0xa6a00dc00108b6 0xf601281c100be) (w 0x54c10180b9000d 0x10fc16382d90122 0x240c281930136 0x10442284009855e))) (q (q (w 0x152414a8135072e 0x60c294405785fe 0xb642288153077a 0xe2c1c6839706b6) (w 0x704000845b026a 0x15c22f80950536 0x115c11582270252 0x116c01e845d0482)) (q (w 0x119423682ff0002 0x11ac00d84670012 0x25a004c00108b6 0x2241ab401b80e2) (w 0x117400d846c80af 0x6e235846306ea 0x86416680d300ad 0xe4419383290202)))) (q (q (q (w 0x6c23282ff072e 0x2fc231846d0672 0x6e20484b5081a 0x4d41cb83250289) (w 0x102425a841307b2 0x6e23680950036 0x15e08082190151 0xac41a382ff090d)) (q (w 0x117c050820508ca 0x119c1ba845d0036 0x64004846308da 0x102425a846100ba) (w 0x1c0c981ba8037 0x824032405f806a 0xcc02f845480c3 0x25414d81c1039e))) (q (q (w 0x7f41ad834680bf 0x6f40c384da80c7 0x115400380350376 0xa6c0e081cf0066) (w 0x15c1c84035812a 0x18c01a4057872e 0x1174030805f0562 0x118c235846706ea)) (q (w 0x17e0438230806b 0x116c004801b0069 0x6402e84610002 0x5e40db845c8013) (w 0xe2c23184e706ea 0x86c225401b870e 0x5c27e808100a6 0xd6416c82af003a)))))) (q (q (q (w 0x422d801b8036 0x1740048359070e 0x16c01e401d88d6 0x174230800108b6) (w 0xd240888236806b 0xd427382b102f2 0xe2c230854b08ba 0x1740048359070e)) (q (w 0x2600e846b0032 0xdb423181630759 0x7612384cd08ae 0x116c00c800906ee) (w 0x1352004c4610002 0xd14009401983a6 0xd6169840f0796 0x15402f80cd08bd))) (q (q (w 0xb7c06d403d88c2 0x123202ac15303b2 0xdc22a809309ea 0x110c0dd845f005e) (w 0xcc00384b3030e 0xac4031805503a6 0xd42308061007a 0x422d805d0012)) (w 0x74c0198022807b 0x7f4040815305f2 0x11c05f0412 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,79),(1,69521130771167260804972683),(2,968388282987135091),(4,16107962460),(7,114363102478471),(9,1044962122311327951),(10,157239759601690),(11,9335147005214604353743),(12,132505379938511),(13,626472924513779044401962361039),(14,1117006515162325081),(15,9335151471971598573659),(17,73451135930696374192521416),(18,127008023118031),(19,1843413),(20,133605428519127),(21,16309297352),(22,1099011915446534329),(24,1121529363156385999),(25,118211460325511),(26,9187573055923462791375),(28,111230362932560306589491280),(29,936862535235272838),(30,9298280532616560738392),(31,8892389116997744926900),(32,76473745663680669007175890),(33,8486466158589753508040),(34,76171292834334579537699023),(35,1139544311555875029),(37,76473745663681217957617864),(40,986404330831208603),(41,9003105606939157643476),(42,76171514199766512648708300),(43,7707625170669437038695704552898632),(44,1121530463137685705),(46,16242180188),(47,1094503916497420495),(48,16309215379),(49,1121529913046393045),(51,1089990971021189321),(52,76473745650166570851860680),(53,1058466873409667279),(54,8117553798961654112390),(62,9335137998015416770772),(70,8744743095269091549339),(72,133606435078344),(75,1121523858953478236),(78,127008023109713),(88,133605831188693),(94,132505111175335),(95,3481969),(97,1040455772226601098),(98,16712106153),(100,15101165768),(118,1884275),(119,127008022642823),(132,990912328638898323),(141,1753203),(156,1058470171004977307),(158,76171182131347190535807180),(171,8117553798961855438982),(235,123709286916303),(238,1085491219147604166),(262,190767415115790),(273,76473561187213482209804376),(387,34457559077345613054541842),(406,1121530463809020113),(416,3579078226249758933066),(422,8560329696078256980112),(478,3547423),(484,3416379),(485,127008023134415),(496,132506990485703),(512,1040455772629254282),(514,8634058125577939419334),(519,136905574195431),(545,1094495120404332698),(548,936862535235461255),(549,1139547611231781084),(571,3383583),(578,1058466873409683663),(582,157236269940750),(583,1753209),(584,2031830),(589,3514721),(598,139103322218696),(599,1139531116141191322),(601,114363102093451),(602,3416445),(606,3416411),(608,120960977658069),(609,1085494517078237350),(611,990912328639307915),(614,136353803935833),(617,113812742193233),(620,1139544862318485724),(632,1094498968963555482),(643,13356005721448725102666),(644,1292586425275514912),(658,1884281),(661,1753191),(662,1884247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s224951,get4 s224951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s224951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xdd423182d3012d 0xd7401f405b88da 0x117201fc387071a 0x118401e805b80b6) (w 0x64c011403d8012 0xcc01f800705be 0x7f400c805f0412 0xbac097402380be)) (q (w 0x5d418380570092 0x934127829b042a 0xf2425e84b5080e 0x1dc24683b708ee) (w 0xbc01b84550126 0x67422181bb08be 0x1c02a84b3030e 0x89419c806100c6))) (q (q (w 0x8c23280350562 0x116c019846d08d6 0x18c02a40378002 0x8c158803703a6) (w 0x11ac000845b006a 0x174230803d00b6 0xb201ac00908d6 0xe2c000845b0046)) (q (w 0x242016c359081e 0xd1a01bc4d90436 0xdc158819b0096 0x88c02181530006) (w 0xac4058400386b2 0xcb40a9844b006e 0xe1c16f840f03a6 0xb4001403786b2)))) (q (q (q (w 0xd641c382df081e 0xe000845b006e 0xb619980d90739 0x54c0818315016a) (w 0x8c15880470692 0xb7c20780c50716 0x8e01b8359070e 0x4ac05a83170059)) (q (w 0x8c22e824108ae 0xe2c06280370006 0x1184235803506b2 0x422d800900ba) (w 0x940fe80188007 0x422d85250796 0xc004805d091e 0xd8407d834a8007))) (q (q (w 0x2f400680b5000e 0xb5419782c5062e 0x118c16980128013 0x361b5837108d6) (w 0x3bc15981390279 0x1b40b281bf0016 0x54a011c18f04b6 0xb1c0bd801102ae)) (q (w 0x4c2608025046e 0xad41b8846302c6 0x9ac22c825f0046 0xc236826508be) (w 0x11a4000845b08c2 0x46a011c4690236 0x74c0ec815303f6 0x117c12f806b090a))))) (q (q (q (q (w 0x11a4230800304ca 0x1172016c00108b6 0xdcc000845b001a 0x11a4011802d056a) (w 0x97c014400d88da 0x99422f800d0047 0xa6230800308da 0x422d80450a59)) (q (w 0x11b4132845f001a 0xa422e84610006 0x82c0618152805b 0x96427881910306) (w 0x1e4200403584b6 0xb1201ac03500f6 0x1c16c815d0172 0x60c100820b02a6))) (q (q (w 0xde12d82590322 0x126c00a84d30539 0x116c2128423077a 0x142400a403d8002) (w 0x5fc00781bf0382 0x1c0b3803d0a0e 0xdc037807b00f2 0xdd423180350556)) (q (w 0x9ac22c825f0922 0xc236826508be 0x34000845b08c2 0x1194233802908ba) (w 0x82c084400f805a 0x2e40b382c4805b 0xb4c01b807b000e 0xb40148491001e)))) (q (q (q (w 0x99422f826b08b2 0xc12f846108da 0x3e006800108b6 0x76416a84490589) (w 0x804003815302ce 0x96c12c81910306 0x1174007852c807b 0x2fc01c400f8052)) (q (w 0x2e404282c50772 0x1ec232800702ce 0xd401b82af00de 0xb41ba822b08c6) (w 0xa3c266800108b6 0x34014845d001e 0x994135845f08b2 0xc12f846108da))) (q (q (w 0xdac018846a801b 0x1341e5400f88d2 0x116a014c163046e 0x3ba007c001001e) (w 0x6fc01080070016 0x12140c7820704b6 0x116c0b1800304be 0x840df400b8002)) (q (w 0x440c184af000e 0x1304014823702a6 0x4c163802502f6 0x97c0b1800b056a) (w 0x116c006800f0006 0x3b4234811b0002 0x7d41e5400b88d2 0x52007c00108b6)))))) (q (q (q (q (q (w 0x117c0de801180ee 0x5fc1a0401382c6 0x6fa00ac1c108be 0x117c00980150022) (w 0x27414e401182c6 0x3c0088477080e 0x3e230800108b6 0x7c16d81270711)) (q (w 0x1184007849106b2 0x117c006800b0006 0xd64062801e801f 0x118c1b6846b0023) (w 0xc006800b001e 0x11aa007c45f08c2 0x422d8011003a 0xc22f800b001a))) (q (q (w 0xa007c00f08c2 0x46007800b0046 0x164020808d00d1 0x12441ac844b006e) (w 0x14412b4013802e 0x4a00ac183095e 0x34008800304be 0x422d800f0016)) (q (w 0x59c05c84c28027 0x13c0828007016a 0x1e26382590696 0x54c01e81d900a1) (w 0xc5400382010416 0x1e1cd839f062e 0xafc0c883450011 0x56c16a81b9037a)))) (q (q (q (w 0x641af801502a6 0x97c009800706be 0x116c007800d0006 0x14aa001c00b0002) (w 0x25400184630022 0x75c153400388c2 0x29c000845b004e 0x75c15040078006)) (q (w 0x422d8003004e 0xdcc033845c8013 0xcc01d400b8672 0xb641a6400d82b2) (w 0xdd4248846302b6 0xa0c064800d08ba 0xc01381d70012 0x1e003800108b6))) (q (q (w 0x1c14481a10009 0x116c01381d70542 0x1608d80030002 0x5640dc82530461) (w 0x422d802703ae 0x26001826f0192 0x9c0eb82a10236 0xc002800108b6)) (q (w 0x75c14482a0800b 0x1c000845b004e 0x14234802b029a 0x75c15080090006) (w 0xc000845b004e 0xe3408982c4800f 0x124423182d902b6 0x1c004c45d06ea))))) (q (q (q (w 0x116c00284690056 0x12b2002c0030002 0x75c23482a10016 0x14000845b004e) (w 0x6c1c340078006 0x422d800706b2 0x94231400b800a 0x2c235849106da)) (q (w 0x116c001802703ae 0x564004400b8002 0xac0a6800b080a 0x116c01381d7000e) (w 0x93a004c0030002 0xbc0458073041a 0x5e40ee81bd02fe 0x97c153845f00fa))) (q (q (w 0x24150828508b2 0x9c0eb80070056 0x14001800108b6 0xac41cc80528017) (w 0x10140ac815b07c2 0x53400482a10016 0x9c0eb80070056 0xc002800108b6)) (q (w 0x1c13882a0800f 0x422d802703ae 0x3000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  intro h23 h59 h91 h95 h97 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u29 := (R (R (R Z4018 u23 23) u87 87) u93 93)
  have u32 := (R (R (R Z4019 u23 23) u87 87) u96 96)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have good : Claims4 f s224951 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2096,Z3739,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z719,Z2369,Z719,Z719⟩,⟨(R u18 Z1306 18),Z2756,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1866,(R u59 Z3081 59),Z1866,Z1866⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2160 98),Z3806,(R u65 Z231 65)⟩,⟨(R u32 Z797 32),(R (R (R Z2482 u108 108) u111 111) u128 128),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1394,(R Z2805 u114 114),Z1394,Z1394⟩,⟨(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z401,Z2230,Z3861,Z401⟩,⟨(R u82 Z1007 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1546,(R u59 Z2928 59),Z1546,Z1546⟩,⟨Z2011,Z3489,Z2011,Z2011⟩⟩,⟨⟨Z547,Z2330,(R (R Z4025 u23 23) u87 87),Z547⟩,⟨(R u82 Z1121 82),Z2691,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1782,Z2998,Z1782,Z1782⟩,⟨Z2051,Z3637,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2106,Z3759,(R u1 Z101 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2380,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1325 82),Z2781,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1886,(R (R Z3119 u123 123) u128 128),Z1886,Z1886⟩⟩,⟨⟨(R u65 Z238 65),(R u59 Z2178 59),Z3823,(R u65 Z238 65)⟩,⟨Z821,(R (R Z2487 u108 108) u128 128),Z821,Z821⟩,⟨(R u91 Z1430 91),(R (R Z2883 u55 55) u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z1943 98),Z3327,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2276,Z3874,(R u1 Z426 1)⟩,⟨Z1023,Z2647,Z1023,Z1023⟩,⟨(R u34 Z1720 34),(R (R Z2960 u123 123) u125 125),(R u34 Z1720 34),(R u34 Z1720 34)⟩,⟨Z2020,Z3591,Z2020,Z2020⟩⟩,⟨⟨Z597,Z2339,(R (R Z4031 u23 23) u87 87),Z597⟩,⟨(R u32 Z1202 32),Z2706,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1792,(R Z3017 u114 114),Z1792,Z1792⟩,⟨Z2055,Z3680,Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2115 u97 97),Z3763,(R u65 Z128 65)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2448,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u91 Z1370 91),Z2788,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z1893,(R (R Z3198 u61 61) u64 64),Z1893,Z1893⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3830,(R u15 Z309 15)⟩,⟨(R u82 Z906 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1500,(R (R Z2907 u119 119) u128 128),Z1500,Z1500⟩,⟨(R (R Z1979 u47 47) u55 55),Z3339,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2302 u47 47) u61 61),Z3879,(R u65 Z450 65)⟩,⟨(R u18 Z1083 18),(R Z2671 u50 50),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u98 Z1739 98),Z2965,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2039,Z3614,Z2039,Z2039⟩⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z2358,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),Z1235,Z1235⟩,⟨Z1799,(R u63 (R u59 Z3029 59) 63),Z1799,Z1799⟩,⟨Z2060,Z3688,Z2060,Z2060⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u34 Z2131 34),Z3794,(R Z191 u66 66)⟩,⟨(R u32 Z791 32),(R (R Z2458 u47 47) u64 64),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z2795,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R Z1901 u97 97),Z3220,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z333,(R (R Z2222 u111 111) u123 123),Z3848,Z333⟩,⟨(R u91 Z963 91),(R u59 Z2602 59),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨(R u32 Z1512 32),Z2912,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3464,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z2325 u111 111) u125 125),(R (R Z3943 u23 23) u87 87),(R u15 Z513 15)⟩,⟨(R u82 Z1113 82),Z2681,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1777,Z2992,Z1777,Z1777⟩,⟨Z2043,Z3619,Z2043,Z2043⟩⟩,⟨⟨Z651,Z2363,Z651,Z651⟩,⟨(R u91 Z1265 91),(R (R Z2750 u119 119) u125 125),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u98 Z1828 98),(R u59 Z3073 59),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R Z2088 u33 33),Z3706,(R Z2088 u33 33),(R Z2088 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2100,Z3741,(R u65 Z24 65)⟩,⟨Z722,Z2370,Z722,Z722⟩,⟨(R u82 Z1316 82),Z2757,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1880,(R Z3097 u64 64),Z1880,Z1880⟩⟩,⟨⟨(R u65 Z232 65),(R Z2166 u108 108),Z3808,(R u65 Z232 65)⟩,⟨Z814,(R (R Z2483 u108 108) u111 111),Z814,Z814⟩,⟨(R u32 Z1413 32),Z2859,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u98 Z1937 98),Z3317,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z403,Z2235,Z3866,Z403⟩,⟨(R u82 Z1009 82),(R Z2644 u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2937 u61 61),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2013,Z3496,Z2013,Z2013⟩⟩,⟨⟨(R u91 Z548 91),Z2331,(R (R Z4028 u23 23) u87 87),(R u91 Z548 91)⟩,⟨Z1182,(R Z2696 u114 114),Z1182,Z1182⟩,⟨Z1789,Z3003,Z1789,Z1789⟩,⟨Z2052,Z3639,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2109,Z3760,(R u65 Z125 65)⟩,⟨Z777,Z2381,Z777,Z777⟩,⟨(R u82 Z1329 82),Z2782,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1887,(R (R (R Z3120 u108 108) u123 123) u128 128),Z1887,Z1887⟩⟩,⟨⟨(R u65 Z239 65),(R u59 Z2180 59),Z3826,(R u65 Z239 65)⟩,⟨(R (R Z824 u79 79) u96 96),Z2488,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1436,(R (R Z2884 u55 55) u64 64),Z1436,Z1436⟩,⟨(R u98 Z1948 98),Z3328,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2297 u47 47) u61 61),Z3875,(R u65 Z443 65)⟩,⟨(R u29 Z1043 29),Z2652,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2961 u123 123) u125 125),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2021,Z3595,Z2021,Z2021⟩⟩,⟨⟨(R Z614 u108 108),Z2345,(R (R Z4032 u23 23) u87 87),(R Z614 u108 108)⟩,⟨Z1224,Z2710,Z1224,Z1224⟩,⟨(R Z1794 u97 97),(R u63 (R u59 Z3019 59) 63),(R Z1794 u97 97),(R Z1794 u97 97)⟩,⟨Z2056,Z3682,Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2117,Z3764,(R u65 Z129 65)⟩,⟨(R u15 Z786 15),Z2450,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z2789,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z1894,(R (R Z3199 u61 61) u64 64),Z1894,Z1894⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3831,(R u15 Z315 15)⟩,⟨(R u82 Z907 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z2909 u119 119) u128 128),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3341,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z452 65),Z2307,Z3881,(R u65 Z452 65)⟩,⟨(R u18 Z1087 18),Z2678,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2972,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2040,Z3615,Z2040,Z2040⟩⟩,⟨⟨(R u15 Z622 15),Z2359,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u29 Z1242 29),Z2732,(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R u34 Z1801 34),(R u63 (R u59 Z3030 59) 63),(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2063,Z3697,Z2063,Z2063⟩⟩⟩,⟨⟨⟨Z194,(R u98 Z2148 98),Z3800,Z194⟩,⟨(R u32 Z793 32),(R (R Z2459 u47 47) u64 64),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z2799,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R Z1903 u97 97),(R (R Z3224 u125 125) u128 128),(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2224,Z3849,(R (R Z347 u79 79) u87 87)⟩,⟨(R u18 Z983 18),Z2623,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u32 Z1513 32),(R u59 Z2915 59),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3465,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z2326 u111 111) u125 125),(R (R Z4022 u23 23) u87 87),(R u15 Z517 15)⟩,⟨(R u82 Z1115 82),Z2682,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1778,Z2994,Z1778,Z1778⟩,⟨Z2044,Z3632,Z2044,Z2044⟩⟩,⟨⟨Z653,Z2364,Z653,Z653⟩,⟨Z1271,(R (R Z2752 u119 119) u125 125),Z1271,Z1271⟩,⟨(R u98 Z1837 98),(R u59 Z3074 59),(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2091,Z3733,Z2091,Z2091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2102,Z3756,(R u65 Z28 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2371,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1319 82),Z2761,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1881,Z3112,Z1881,Z1881⟩⟩,⟨⟨(R u65 Z233 65),Z2170,Z3809,(R u65 Z233 65)⟩,⟨Z816,(R (R (R Z2484 u108 108) u111 111) u128 128),Z816,Z816⟩,⟨(R u91 Z1424 91),Z2875,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u98 Z1938 98),Z3319,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2240,Z3868,(R u1 Z421 1)⟩,⟨(R u82 Z1011 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2946,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2016,Z3553,Z2016,Z2016⟩⟩,⟨⟨(R u91 Z554 91),Z2332,(R (R Z4029 u23 23) u87 87),(R u91 Z554 91)⟩,⟨(R u32 Z1197 32),(R Z2697 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1790,Z3004,Z1790,Z1790⟩,⟨Z2053,Z3644,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2112 u97 97),Z3761,(R u65 Z126 65)⟩,⟨(R u15 Z781 15),Z2435,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1334 82),Z2783,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z1888,(R (R (R Z3122 u108 108) u123 123) u128 128),Z1888,Z1888⟩⟩,⟨⟨Z281,(R u59 Z2184 59),Z3827,Z281⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2897,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨(R u98 Z1950 98),Z3335,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2299 u47 47) u61 61),Z3877,(R u65 Z447 65)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2654,(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u98 Z1735 98),(R Z2962 u123 123),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2025,Z3596,Z2025,Z2025⟩⟩,⟨⟨(R Z616 u108 108),Z2356,(R (R Z4033 u23 23) u87 87),(R Z616 u108 108)⟩,⟨Z1227,(R (R Z2721 u55 55) u61 61),Z1227,Z1227⟩,⟨(R Z1795 u97 97),(R u63 (R u59 Z3023 59) 63),(R Z1795 u97 97),(R Z1795 u97 97)⟩,⟨Z2057,Z3684,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z2119 34),Z3773,(R u65 Z130 65)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2453,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u95 (R u91 Z1373 91) 95),Z2793,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z1898,(R (R Z3200 u61 61) u64 64),Z1898,Z1898⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z2220 u108 108) u123 123),Z3832,(R u15 Z318 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z2910 u119 119) u128 128),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3460,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z498,Z2320,(R (R Z3900 u23 23) u87 87),Z498⟩,⟨(R u82 Z1107 82),Z2679,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1746,Z2977,Z1746,Z1746⟩,⟨Z2041,Z3617,Z2041,Z2041⟩⟩,⟨⟨(R u29 Z628 29),Z2361,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u29 Z1254 29),(R (R Z2747 u119 119) u125 125),(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u34 Z1810 34),(R u63 (R u59 Z3035 59) 63),(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2064,Z3703,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z2151 98),Z3801,(R u1 Z205 1)⟩,⟨(R u32 Z794 32),(R (R Z2460 u47 47) u64 64),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z2802 u114 114),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z1905,(R (R Z3225 u125 125) u128 128),Z1905,Z1905⟩⟩,⟨⟨Z361,Z2228,Z3854,Z361⟩,⟨(R u82 Z997 82),Z2630,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u32 Z1516 32),(R u59 Z2916 59),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3467,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z2328 u111 111) u125 125),(R (R Z4023 u23 23) u87 87),(R u15 Z519 15)⟩,⟨(R u82 Z1119 82),Z2683,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1779,Z2995,Z1779,Z1779⟩,⟨Z2045,Z3633,Z2045,Z2045⟩⟩,⟨⟨(R (R Z665 u79 79) u93 93),Z2367,(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨(R u91 Z1277 91),Z2753,(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R u98 Z1841 98),(R u59 Z3075 59),(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨Z2093,Z3735,Z2093,Z2093⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2103,Z3758,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2375,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1323 82),(R Z2779 u50 50),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1882,(R (R (R Z3118 u108 108) u123 123) u128 128),Z1882,Z1882⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z2173 59),Z3813,(R u65 Z237 65)⟩,⟨Z818,(R (R (R Z2486 u108 108) u111 111) u128 128),Z818,Z818⟩,⟨(R u91 Z1429 91),(R (R Z2880 u55 55) u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z1942 98),Z3323,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2242,Z3873,(R u1 Z424 1)⟩,⟨(R u82 Z1012 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2019,Z3589,Z2019,Z2019⟩⟩,⟨⟨(R u91 Z558 91),Z2333,(R (R Z4030 u23 23) u87 87),(R u91 Z558 91)⟩,⟨(R u32 Z1200 32),(R Z2699 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1791,(R Z3016 u114 114),Z1791,Z1791⟩,⟨Z2054,Z3651,Z2054,Z2054⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2114 u97 97),Z3762,(R u65 Z127 65)⟩,⟨(R u15 Z784 15),Z2446,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z2787,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z1892,Z3177,Z1892,Z1892⟩⟩,⟨⟨Z300,(R u59 Z2186 59),Z3829,Z300⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2525,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z1958,Z3337,Z1958,Z1958⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2300 u47 47) u61 61),Z3878,(R u65 Z449 65)⟩,⟨Z1076,Z2664,Z1076,Z1076⟩,⟨(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2031,Z3613,Z2031,Z2031⟩⟩,⟨⟨Z618,Z2357,Z618,Z618⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2724 u55 55) u61 61),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z1796 u97 97),(R u63 (R u59 Z3024 59) 63),(R Z1796 u97 97),(R Z1796 u97 97)⟩,⟨Z2059,Z3686,Z2059,Z2059⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z2125 34),Z3774,Z185⟩,⟨(R u32 Z789 32),(R (R Z2456 u47 47) u64 64),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u91 Z1375 91),Z2794,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z1900 u97 97),(R (R Z3201 u61 61) u64 64),(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨Z330,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3841,Z330⟩,⟨(R u91 Z952 91),Z2594,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u29 Z1510 29),(R Z2911 u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z1985,Z3462,Z1985,Z1985⟩⟩,⟨⟨Z512,(R (R Z2323 u111 111) u125 125),(R (R Z3922 u23 23) u87 87),Z512⟩,⟨(R u82 Z1109 82),Z2680,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1770 u33 33),(R Z2989 u50 50),(R Z1770 u33 33),(R Z1770 u33 33)⟩,⟨Z2042,Z3618,Z2042,Z2042⟩⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z2362,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R (R Z1259 u17 17) u27 27),(R (R Z2748 u119 119) u125 125),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R u98 Z1826 98),Z3071,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2083,Z3704,Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z2152 98),Z3803,(R u1 Z211 1)⟩,⟨(R u32 Z796 32),Z2476,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z2804 u114 114),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z400,Z2229,Z3860,Z400⟩,⟨(R u82 Z1000 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1545,(R u59 Z2926 59),Z1545,Z1545⟩,⟨(R (R Z2010 u111 111) u119 119),Z3488,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z542,Z2329,(R (R Z4024 u23 23) u87 87),Z542⟩,⟨(R u82 Z1120 82),Z2690,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1780,Z2997,Z1780,Z1780⟩,⟨Z2046,Z3635,Z2046,Z2046⟩⟩,⟨⟨Z700,Z2368,Z700,Z700⟩,⟨(R u18 Z1290 18),Z2755,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1852,(R u59 Z3079 59),Z1852,Z1852⟩,⟨Z2094,Z3738,Z2094,Z2094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
