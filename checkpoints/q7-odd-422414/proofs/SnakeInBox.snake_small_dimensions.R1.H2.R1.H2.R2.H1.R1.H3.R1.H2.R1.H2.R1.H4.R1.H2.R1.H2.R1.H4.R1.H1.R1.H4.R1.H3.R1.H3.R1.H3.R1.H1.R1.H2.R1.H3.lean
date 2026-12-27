import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2518939 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667980976156) (lf 90119) (lf 90119)) (lf 106113677861009) (lf 1630279) (lf 108807456308923179341512744)) (node (node (lf 918820095555379338) (lf 100067235512366) (lf 918820095555379338) (lf 918820095555379338)) (lf 15637881001) (lf 13758980237) (lf 1693419987324829752)) (node (node (lf 117110136348821) (lf 2064451) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 14832836821) (lf 3244331)) (node (lf 51131384569883) (lf 136901614297269) (lf 123709890977997) (lf 3244397))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 10773348927599370633250) (lf 127008023044231) (lf 129758144315562)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 113813011087502) (lf 2040049)) (node (node (lf 100615985504407) (lf 15705227350) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 118761685926038) (lf 3350935)) (node (lf 8117414157133615890572) (lf 103366643826858) (lf 9298167940976811278492) (lf 3473785))) (node (node (node (lf 110512261111943) (lf 136350046027806) (lf 110512261111943) (lf 110512261111943)) (lf 56628003266567) (lf 15638077641) (lf 62129722695729)) (node (node (lf 7600842271574581174410) (lf 14362820694) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15906349229) (lf 123709085573321) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154581) (lf 123709622509781) (lf 3162443)) (node (lf 18144022470681) (lf 139100906021037) (lf 13060754226330580041762) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 1785891) (lf 11476787339) (lf 11476787339)) (lf 8486285992611741450374) (lf 981897982156300426) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 15369502784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 120410953392339) (lf 3359007)) (node (node (lf 120407194837147) (lf 16913317990) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 9150593986187843240088) (lf 3318163)) (node (lf 35736342700049) (lf 12953526449) (lf 1612345298024710182) (lf 12483493912)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 8265006124671624773776) (lf 47834057990151) (lf 132506789404841)) (node (node (lf 25840603766799) (lf 113261375242286) (lf 25840603766799) (lf 25840603766799)) (lf 1342096881098178570) (lf 15906611405) (lf 136904835801273)) (node (node (lf 17044108140563) (lf 13825253454) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 101717107875993) (lf 121510733455517) (lf 3375473))) (node (node (node (lf 11208417415) (lf 12483543070) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 1646665) (lf 1639370194458083372)) (node (node (lf 113810124972175) (lf 14631223350) (lf 113810124972175) (lf 113810124972175)) (lf 7315234859) (lf 53331750412361) (lf 1974465)) (node (node (lf 118209782161559) (lf 15034171488) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 1777753) (lf 3473729)) (node (lf 1288047087694594062) (lf 102816283967642) (lf 53332555800657) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 12214255651) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 8560262142083443769480) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072140) (lf 1876154) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 123709085573265) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 15436914790) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828646) (lf 136904298930391) (lf 3359055)) (node (lf 18144022437905) (lf 139100905906333) (lf 827491) (lf 9664503824))) (node (node (node (lf 13624500363) (lf 1876003) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 1679437) (lf 8121131093)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 14631485651) (lf 3522847)) (node (node (lf 102815008776331) (lf 136355548954736) (lf 102815008776331) (lf 102815008776331)) (lf 66524279136309) (lf 121510733439131) (lf 3473761)) (node (lf 88521357631641) (lf 581699) (lf 127558852821190) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 127007486189767) (lf 136904835670185)) (node (node (lf 43432789794827) (lf 11677769774) (lf 43432789794827) (lf 43432789794827)) (lf 129205167038635) (lf 1504246261309063182) (lf 16980484285)) (node (node (lf 47830836387863) (lf 131955220676686) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 1540279456911376406) (lf 3522863)) (node (lf 121508719763613) (lf 106115288604825) (lf 139103322218709) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 117658348077086) (lf 40133852274697) (lf 40133852274697)) (lf 1876141) (lf 7047094345) (lf 139104127639757)) (node (node (lf 113811198697611) (lf 126456051843126) (lf 113811198697611) (lf 113811198697611)) (lf 7315234829) (lf 62127843434513) (lf 3187075)) (node (node (lf 118209782145159) (lf 1917146) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 53332287348761) (lf 3178821)) (node (lf 88521357615247) (lf 1423171020843745308) (lf 1585320401054597152) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 12885426211) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 120410416455883) (lf 16175145169)) (node (node (lf 97316511015049) (lf 16644522104) (lf 97316511015049) (lf 97316511015049)) (lf 97318524477583) (lf 123709085524113) (lf 3490065)) (node (node (lf 7969822190145161576584) (lf 16108003440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957927) (lf 136903762043033) (lf 3539279)) (node (lf 53328528793617) (lf 35738222010417) (lf 1908965) (lf 131951059927056))) (node (node (node (lf 42333143932939) (lf 1916963) (lf 42333143932939) (lf 42333143932939)) (lf 11879653543) (lf 6241787981) (lf 1117027413064843444)) (node (node (lf 5570256915) (lf 1785923) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 6241853525) (lf 3260709)) (node (lf 837756402579759242) (lf 66524279136297) (lf 120960977617050) (lf 3309923)) (node (lf 88521357598865) (lf 11953940565911115726914) (lf 127558852591782) (lf 126454038577176)))) (node (node (node (node (lf 4765048839) (lf 15704752156) (lf 4765048839) (lf 4765048839)) (lf 1400995) (lf 127007083520135) (lf 130307900137643)) (node (node (lf 43433863667727) (lf 131953073193006) (lf 43433863667727) (lf 43433863667727)) (lf 129205167022219) (lf 114363102478534) (lf 2072825)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827363070096) (lf 119311441649815) (lf 3473719)) (node (lf 8117288054694580748428) (lf 103916399648923) (lf 139103322218653) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 15369224222) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 14027399367) (lf 9298240007368016167084)) (node (node (lf 113811198828687) (lf 16912924726) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 62128917192721) (lf 3326211)) (node (node (lf 963870386419851398) (lf 15033213024) (lf 963870386419851398) (lf 963870386419851398)) (lf 12685090997) (lf 53332287332377) (lf 3342661)) (node (lf 87971601793166) (lf 139101174472891) (lf 15101304993) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 127005338427527) (lf 129207314800843) (lf 958547)) (node (node (lf 114908697043081) (lf 117660629778496) (lf 114908697043081) (lf 114908697043081)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 3424537)) (node (node (lf 17044376608779) (lf 2064613) (lf 17044376608779) (lf 17044376608779)) (lf 828762948696850582) (lf 136904298930377) (lf 3473751)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 57731273252903) (lf 86871619387416))) (node (node (node (lf 86321394720907) (lf 16643981347) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 100344827939109294114947084) (lf 66527500640313)) (node (node (lf 46731190542357) (lf 15435874371) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 14564368595) (lf 3211559)) (node (lf 33537051025429) (lf 66524816023593) (lf 53332555767837) (lf 3457383)) (node (lf 123705863954577) (lf 1745101) (lf 66527500755017) (lf 16912678936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 47834058006599) (lf 108807751456828358694338600)) (node (node (lf 918828891648401546) (lf 12483674158) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749897) (lf 14832771277) (lf 16712016089)) (node (node (lf 116560313385109) (lf 117661569302606) (lf 116560313385109) (lf 116560313385109)) (lf 132503030849705) (lf 16443449557) (lf 3309867)) (node (lf 51129237020685) (lf 106115288719529) (lf 139103322218715) (lf 3309933))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 963883583378350214) (lf 1062978719843958954)) (node (node (lf 96216999387271) (lf 12214362166) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 1712209) (lf 2040033)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (lf 102816619602099) (lf 972895731106496662) (lf 3375425)) (node (lf 1302559) (lf 103366643826842) (lf 9298154428528259072156) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 16912728094) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 15638143177) (lf 62129454063665)) (node (node (lf 7600842271574581174406) (lf 1786042) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218125) (lf 132505178595529) (lf 3547567)) (node (node (lf 88520954929289) (lf 136354475212896) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 136903762043093) (lf 3244363)) (node (lf 18144022470673) (lf 139100906021021) (lf 126459139874978) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 1786019) (lf 13624270987) (lf 13624270987)) (lf 1384489) (lf 1053955576194228362) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 119861130461395) (lf 3440927)) (node (node (lf 102814874558603) (lf 16108044400) (lf 102814874558603) (lf 102814874558603)) (lf 100617260679318) (lf 9150593986187843141784) (lf 3375457)) (node (lf 53328528744465) (lf 12953526433) (lf 128108608643271) (lf 105563317338136)))) (node (node (node (node (lf 10872766598) (lf 113260167282716) (lf 10872766598) (lf 10872766598)) (lf 8265006124671490523280) (lf 98530627489893313900199942) (lf 136904835915977)) (node (node (lf 43432789811215) (lf 117659421818926) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 14832738445) (lf 1121530463204868280)) (node (node (lf 47830433718291) (lf 15369617486) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 1761367) (lf 3440943)) (node (lf 103914654638235) (lf 136901614297257) (lf 139103053766861) (lf 3441009))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 5436416071) (lf 139104396091627)) (node (node (lf 113811198713999) (lf 123157516910646) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 62127843434569) (lf 1843393)) (node (node (lf 100615985488007) (lf 1785957) (lf 100615985488007) (lf 100615985488007)) (lf 4094107701) (lf 53332287348821) (lf 3506497)) (node (lf 1288047087694561294) (lf 1548349) (lf 1585320401323098192) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218610196615) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 82209907429036952849072136) (lf 15436562534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 132505178595473) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 1917029) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501828630) (lf 123709622509721) (lf 3440975)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 860261) (lf 15369109520))) (node (node (node (lf 7453250302387237781643) (lf 1335397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046832169) (lf 5436448843) (lf 8121131061)) (node (node (lf 7674638256168252833928) (lf 16913006656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 1744981) (lf 3178789)) (node (node (lf 120407194820747) (lf 16913399920) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558569) (lf 121510733373595) (lf 3490145)) (node (lf 88521357631633) (lf 614467) (lf 127558852821158) (lf 14630977560)))) (node (node (node (node (lf 4764852231) (lf 10469810204) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 113812943986823) (lf 9150666052579048063144)) (node (node (lf 43433863536651) (lf 15369355310) (lf 43433863536651) (lf 43433863536651)) (lf 102816082649227) (lf 1504246261309030414) (lf 16980353213)) (node (node (lf 47832447000599) (lf 136353267253326) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320616) (lf 1540278906820018198) (lf 3424565)) (node (lf 121506572181645) (lf 9150449853405433594024) (lf 123709890928797) (lf 3539313))) (node (node (node (lf 9740205152083120300038) (lf 14631026718) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876149) (lf 5436416009) (lf 139104127639725)) (node (node (lf 96217938911367) (lf 15704965174) (lf 96217938911367) (lf 96217938911367)) (lf 11879686315) (lf 62128917192781) (lf 3195139)) (node (node (lf 819742003801809030) (lf 16107913328) (lf 819742003801809030) (lf 819742003801809030)) (lf 12685058227) (lf 66526426882121) (lf 3195205)) (node (lf 87421577519247) (lf 106115557187765) (lf 15101305049) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 12886237248) (lf 5033287691) (lf 5033287691)) (lf 127004935774343) (lf 129206509478091) (lf 16175145137)) (node (node (lf 97317584773263) (lf 2064570) (lf 97317584773263) (lf 97317584773263)) (lf 96218744414351) (lf 132505178546321) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 16643981413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957911) (lf 136904298930389) (lf 3391829)) (node (lf 53330676293663) (lf 1441187618913452080) (lf 1941733) (lf 136349106503696))) (node (node (node (lf 24740957921293) (lf 1917091) (lf 24740957921293) (lf 24740957921293)) (lf 12416524455) (lf 7315529805) (lf 1135041811574325428)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 7852499029) (lf 3309861)) (node (lf 981871590655615114) (lf 66524279136281) (lf 120960977551514) (lf 3342691)) (node (lf 106113677910169) (lf 1679561) (lf 127008761233574) (lf 15704719384)))) (node (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 127008023109831) (lf 129207851638955)) (node (node (lf 87420906365067) (lf 136351119769646) (lf 87420906365067) (lf 87420906365067)) (lf 6862972516324592599178) (lf 936862535504150670) (lf 2072817)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 118211661586583) (lf 3506487)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 139103053717661) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 126454441230366) (lf 110510650499207) (lf 110510650499207)) (lf 56628003282983) (lf 14564270279) (lf 8855504637150434525356)) (node (node (lf 6420178585566483398790) (lf 12886425664) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879686285) (lf 123709085573325) (lf 3350935)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 66526963769417) (lf 3162439)) (node (lf 87971601760398) (lf 103916399665309) (lf 15101206689) (lf 12483428368))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 127005875298439) (lf 120410416439435) (lf 958515)) (node (node (lf 97317584773261) (lf 14631305280) (lf 97317584773261) (lf 97317584773261)) (lf 96768768688270) (lf 1728595) (lf 3522841)) (node (node (lf 1270030489893355530) (lf 15705358438) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 101167352135846) (lf 123709622395033) (lf 3490135)) (node (lf 35736342732817) (lf 12953559225) (lf 1612345848116297798) (lf 10939990040))) (node (node (node (lf 95117487743115) (lf 16644333688) (lf 95117487743115) (lf 95117487743115)) (lf 11879653513) (lf 14027432139) (lf 1693419988130267224)) (node (node (lf 10182981059645284720658) (lf 1916995) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524526737) (lf 14832804051) (lf 3309863)) (node (lf 51129237069845) (lf 66524816023577) (lf 53332555702301) (lf 3539303)) (node (lf 88521223381137) (lf 1876173) (lf 66527500754985) (lf 86871887822876))))) (node (node (node (node (node (lf 1138823) (lf 12483526684) (lf 1138823) (lf 1138823)) (lf 8264866511433774596240) (lf 56630151028807) (lf 136905372803303)) (node (node (lf 918828892453707914) (lf 105564793733166) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 15906513101) (lf 16712016057)) (node (node (lf 116560313417877) (lf 14631419982) (lf 116560313417877) (lf 116560313417877)) (lf 106114751783057) (lf 16443482325) (lf 3326251)) (node (lf 85835946946058649289785356) (lf 106115288719513) (lf 123709890977949) (lf 3342701))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 1035941177416278150) (lf 129207784521898)) (node (node (lf 113809185431687) (lf 113261912113206) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 53331750412365) (lf 2040001)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 100067639189666) (lf 118761685827734) (lf 3408193)) (node (lf 10551681742394114621454) (lf 103366643761306) (lf 9298167940976408625308) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 11677319203) (lf 110511187435657) (lf 110511187435657)) (lf 88859811084653856798556166) (lf 14564270217) (lf 1657386792527921232)) (node (node (lf 7600842271574514024582) (lf 15033909344) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8707709976289488486540) (lf 114912858284177) (lf 3383707)) (node (node (lf 119309428007061) (lf 16913268832) (lf 119309428007061) (lf 119309428007061)) (lf 31339772698647) (lf 119311441764505) (lf 3342667)) (node (lf 35736342749213) (lf 139101174472861) (lf 128658163130530) (lf 14630912016))) (node (node (node (lf 11476885643) (lf 15033172003) (lf 11476885643) (lf 11476885643)) (lf 3825541159) (lf 1053962173263995018) (lf 1666395640378834994)) (node (node (lf 7674638247921714299016) (lf 15705047104) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688749) (lf 14363033811) (lf 3473695)) (node (node (lf 120407060603019) (lf 16644915320) (lf 120407060603019) (lf 120407060603019)) (lf 1515577) (lf 9150593986187708924056) (lf 3408225)) (node (lf 53330676293657) (lf 12953460897) (lf 128108608643239) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 1335331) (lf 98531217821732469624815622) (lf 136904835915945)) (node (node (lf 43433863553039) (lf 14631157806) (lf 43433863553039) (lf 43433863553039)) (lf 129204361732267) (lf 8707854109071898132620) (lf 16980549869)) (node (node (lf 17044108140551) (lf 126457662455886) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 1540279456911474758) (lf 3457327)) (node (lf 103914386186389) (lf 136901614297241) (lf 121510733389981) (lf 3457393))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 4899528713) (lf 132507057873101)) (node (node (lf 96217938911371) (lf 12214640694) (lf 96217938911371) (lf 96217938911371)) (lf 7315267629) (lf 62128917192783) (lf 1135043461647171776)) (node (node (lf 118208171532423) (lf 1876186) (lf 118208171532423) (lf 118208171532423)) (lf 7852236853) (lf 53332287348809) (lf 3522881)) (node (lf 1288046537603203086) (lf 35738221977629) (lf 1585320401323098144) (lf 3383707))) (node (node (node (lf 1138699) (lf 1523747) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 43435877294091) (lf 16175177937)) (node (node (lf 82209907429036952849055752) (lf 1917114) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899384334) (lf 123709085556881) (lf 3293453)) (node (node (lf 7969822190145161576596) (lf 1917157) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674501730326) (lf 136903762043081) (lf 3457359)) (node (lf 53328528793625) (lf 9298023808193998979228) (lf 893029) (lf 126453501706256))) (node (node (node (lf 15944059559947) (lf 1876131) (lf 15944059559947) (lf 15944059559947)) (lf 7046897705) (lf 6241755211) (lf 139104664330421)) (node (node (lf 1812111379) (lf 13825065027) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 6241820755) (lf 3195173)) (node (node (lf 120409073901723) (lf 16913465464) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 120410684874907) (lf 3514795)) (node (lf 106113677910173) (lf 680003) (lf 1044962122311188646) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 15369207836) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 127008023060679) (lf 9150666052578913616040)) (node (node (lf 25840603750407) (lf 126455514972206) (lf 25840603750407) (lf 25840603750407)) (lf 129205167055019) (lf 1504245711217672206) (lf 139104127525053)) (node (node (lf 30238650327059) (lf 16913121358) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320592) (lf 119311441748167) (lf 3359031)) (node (lf 121508719730837) (lf 9150449853405299277976) (lf 139103322218701) (lf 3359091))) (node (node (node (lf 9740205152083657170950) (lf 123155906297886) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1026919682631073954) (lf 7047159881) (lf 130307900154029)) (node (node (lf 113810124955783) (lf 131953610063926) (lf 113810124955783) (lf 113810124955783)) (lf 12684992683) (lf 53331750395921) (lf 3227907)) (node (node (lf 963857191877664902) (lf 16644784248) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148170901) (lf 66526426882073) (lf 3227973)) (node (lf 720663361889681550) (lf 106115557187757) (lf 123709890961569) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 548899) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 129207314784459) (lf 1085497268139327664)) (node (node (lf 114909770817679) (lf 12885450816) (lf 114909770817679) (lf 114909770817679)) (lf 792729753094504590) (lf 8855446076609906966728) (lf 3391763)) (node (node (lf 1269787) (lf 16644874360) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 123709622493337) (lf 3359063)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 2007269) (lf 16912613392))) (node (node (node (lf 42333143965709) (lf 16107044899) (lf 42333143965709) (lf 42333143965709)) (lf 11342766217) (lf 7315628109) (lf 2039929)) (node (node (lf 15944596496403) (lf 827459) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446953) (lf 6241820693) (lf 3326245)) (node (lf 981886983952621706) (lf 35737953542169) (lf 120410617757850) (lf 3359079)) (node (lf 123705863954585) (lf 1745097) (lf 1908841) (lf 131951596797976)))) (node (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 118211393151111) (lf 129758144512202)) (node (node (lf 96216999387275) (lf 16912859182) (lf 96216999387275) (lf 96216999387275)) (lf 8633913991695816810658) (lf 114363102478478) (lf 2072801)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 118761685926086) (lf 3522871)) (node (lf 8117414157133615939724) (lf 102816351084699) (lf 139103053652125) (lf 3424633))) (node (node (node (lf 92919001325703) (lf 15704768542) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 15638012103) (lf 9298240007367613317292)) (node (node (lf 7600770206283894702214) (lf 1523779) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906250925) (lf 132505178595533) (lf 3449251)) (node (node (lf 31337759301641) (lf 126458870415456) (lf 31337759301641) (lf 31337759301641)) (lf 16443187381) (lf 53332287234073) (lf 3211591)) (node (lf 87421510402190) (lf 139100906021045) (lf 1013430876934635680) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 129206509461643) (lf 7852417075)) (node (node (lf 114910844559501) (lf 123158187999296) (lf 114910844559501) (lf 114910844559501)) (lf 96768768655502) (lf 5839167571) (lf 3244315)) (node (node (lf 87421711769739) (lf 131956831289446) (lf 87421711769739) (lf 87421711769739)) (lf 101167352135830) (lf 136903761928345) (lf 3539287)) (node (lf 53328528777233) (lf 12953559217) (lf 1612345848116297766) (lf 95667712540696))) (node (node (node (lf 95118293082253) (lf 2064419) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 14832738507) (lf 1693419988130267192)) (node (node (lf 99516339658901) (lf 16107044931) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 16443416787) (lf 3326247)) (node (lf 33537051025421) (lf 106115288719541) (lf 1567303803253391388) (lf 3211625)) (node (lf 123705863938201) (lf 1876181) (lf 66528037642313) (lf 10469269532))))) (node (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 8265006124671624773784) (lf 56630687948871) (lf 132506789404873)) (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 14027432077) (lf 16711884985)) (node (node (lf 1237015) (lf 123159127523406) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 14832803989) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 136902151184567) (lf 139103053766869) (lf 3285391))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 1035945575462789254) (lf 1941613)) (node (node (lf 96217938927759) (lf 117659958689846) (lf 96217938927759) (lf 96217938927759)) (lf 3020251149) (lf 62127843434573) (lf 1974497)) (node (node (lf 118207768879239) (lf 16913186902) (lf 118207768879239) (lf 118207768879239)) (lf 102266662445218) (lf 118211594469526) (lf 3440961)) (node (lf 1288047087694594070) (lf 846779546229620890) (lf 1843297) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 11678277678) (lf 110512261177481) (lf 110512261177481)) (lf 88859811120682653817520134) (lf 15638012041) (lf 1657386792527921200)) (node (node (lf 1187857) (lf 1523813) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 132506252353743) (lf 3211529)) (node (node (lf 119309428072601) (lf 15435874405) (lf 119309428072601) (lf 119309428072601)) (lf 30239992635415) (lf 123709622509769) (lf 3391821)) (node (lf 53328528793629) (lf 139100905971869) (lf 1876069) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (lf 2751782921) (lf 1053962173398212746) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 14631469267) (lf 3490079)) (node (node (lf 120409073885339) (lf 2064618) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 121510733439179) (lf 3440993)) (node (lf 53330676293649) (lf 869298094524989600) (lf 127008828350631) (lf 113259898847256)))) (node (node (node (node (lf 2617319431) (lf 14631010332) (lf 2617319431) (lf 2617319431)) (lf 319523) (lf 118211393167559) (lf 132506789159081)) (node (node (lf 25840603750411) (lf 123156980039726) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 1504246261309063238) (lf 16980484317)) (node (node (lf 30238650343447) (lf 15705161806) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 1540279456911474710) (lf 3506479)) (node (lf 103914386186381) (lf 106115288703129) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 113260301500446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 5973352521) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 15369420854) (lf 113810124955787) (lf 113810124955787)) (lf 7315365933) (lf 53331750412305) (lf 3162371)) (node (node (lf 118209782210711) (lf 15436824678) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3547567)) (node (lf 88521357615255) (lf 35738221912093) (lf 1585320401323032608) (lf 83572547584016))) (node (node (node (lf 2885787659) (lf 1523875) (lf 2885787659) (lf 2885787659)) (lf 100616656707719) (lf 1486229663507824650) (lf 16175177905)) (node (node (lf 88520417992845) (lf 16107651184) (lf 88520417992845) (lf 88520417992845)) (lf 1360112928808026126) (lf 132505178579089) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 16107044965) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146124410372118) (lf 119311441666201) (lf 3490127)) (node (lf 35736342749201) (lf 1581121) (lf 1876195) (lf 15704653840))) (node (node (node (lf 24740957888523) (lf 15436374118) (lf 24740957888523) (lf 24740957888523)) (lf 7046766601) (lf 5167996941) (lf 1135043461982748852)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 7852433491) (lf 3227941)) (node (lf 120409073868939) (lf 66524816023607) (lf 120960977617098) (lf 3539297)) (node (lf 123705863954589) (lf 811075) (lf 1044962122311188646) (lf 15369175064)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 118210990497927) (lf 130307900334251)) (node (node (lf 43432789794823) (lf 15704899630) (lf 43432789794823) (lf 43432789794823)) (lf 129204361715851) (lf 114912858300615) (lf 1139544861982818492)) (node (node (lf 47830836371475) (lf 14631485526) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497287824) (lf 119311441748119) (lf 3424567)) (node (lf 6936696433977169445004) (lf 103916399648939) (lf 123709890863261) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 10604027934) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 5973286921) (lf 9298240007368016167116)) (node (node (lf 113811198697607) (lf 136351656640566) (lf 113811198697607) (lf 113811198697607)) (lf 15906218155) (lf 62128917192777) (lf 3293443)) (node (node (lf 963870386017198214) (lf 2064602) (lf 963870386017198214) (lf 963870386017198214)) (lf 16443154611) (lf 66526963769429) (lf 3293509)) (node (lf 87971601793174) (lf 106115557187741) (lf 15101305041) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 1335363) (lf 5033385995) (lf 5033385995)) (lf 127005875364007) (lf 120410282221707) (lf 958563)) (node (node (lf 97316510998665) (lf 113262583201856) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688294) (lf 8265082710607389065360) (lf 3326229)) (node (node (lf 17044376608787) (lf 2064485) (lf 17044376608787) (lf 17044376608787)) (lf 100617327796375) (lf 136903762026649) (lf 3424599)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 1892455) (lf 85772107743256))) (node (node (node (lf 9887797121271134789642) (lf 16107462768) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15637749927) (lf 7315496973) (lf 66528306077753)) (node (node (lf 29139004497941) (lf 1876035) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 102762974726248130400632852) (lf 3162407)) (node (lf 1286173) (lf 66524816023605) (lf 1810525) (lf 3424615)) (node (lf 106113677910161) (lf 1876169) (lf 66528037642343) (lf 136349643374616)))) (node (node (node (node (lf 11208302727) (lf 16912711708) (lf 11208302727) (lf 11208302727)) (lf 368681) (lf 127007486173319) (lf 129758144512170)) (node (node (lf 113809185431691) (lf 12483739702) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 114363102445710) (lf 2072769)) (node (node (lf 87421443301511) (lf 126458199326806) (lf 87421443301511) (lf 87421443301511)) (lf 3557187603) (lf 972895731106496662) (lf 3277117)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 9298167940976811344028) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 131951999451166) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 14564335817) (lf 1974385)) (node (node (lf 7600842263877932630150) (lf 13825949774) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992653) (lf 114912858316945) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 15705309280) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058197) (lf 66526963769369) (lf 3342663)) (node (lf 1318945) (lf 103916399599773) (lf 1859683) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 14362632278) (lf 10403045515) (lf 10403045515)) (lf 8486322024707362447522) (lf 129207314768011) (lf 811091)) (node (node (lf 114910844690577) (lf 12885729344) (lf 114910844690577) (lf 114910844690577)) (lf 96218677297294) (lf 5839151123) (lf 3391773)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3244381)) (node (lf 53330676293661) (lf 12953559201) (lf 1612345848116068390) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 2064547) (lf 112710479126669) (lf 112710479126669)) (lf 12416524425) (lf 15906480331) (lf 1693419988130136120)) (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 14295916693) (lf 3162411)) (node (lf 51129237069837) (lf 101717107974297) (lf 123709890978005) (lf 3342697)) (node (lf 123705863938193) (lf 125358554317000) (lf 66528037642281) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be3e382ef111d 0x22124b8c5cd0c51 0x1ef24b9c2ef05ee 0x25ce4b987b705da) (w 0xffa4bac4ad091d 0x10e424e4977887e 0x25cc32549798942 0x25f604482ca92f7)) (q (w 0x1b824bfc7ad0ee9 0x260639186e18f5a 0x1e7c3854983834e 0x261e3d68722930b) (w 0x1fd24c4c98107ad 0x262e4b489410a7e 0x12724c6c0610175 0x1b0c396498f897e))) (q (q (w 0x1caa4c8c3d90e5b 0x264e37383d90d82 0x1e724cac1550745 0x266639389978f3e) (w 0x192c3ce879f0f15 0x267621f85649337 0x1c1a4cfc54f07fd 0x1b843cd49a18f5a)) (q (w 0x26963cf87669347 0x26a62d889a78f3a 0x74c2d849ab8cfe 0x26be2fb867a935b) (w 0x6ac4d8c6e10ec5 0x1af43ce867e9367 0x26d63d687628f3b 0x26de4ae84b90f99)))) (q (q (q (w 0x26e641f84b90f65 0x1c1a4ddc6bf0ef1 0x11642b74987930e 0x26fe13b8614937b) (w 0x127c4e0c47b12ed 0x27163d687889387 0x271e25f84c507fd 0x1e02374c6c30dd1)) (q (w 0x18a437789c98f32 0x18a44e487349397 0x1db4368462987e2 0x272614a82de8da3) (w 0x26ba4e6c23f0591 0x26843c4499b9336 0x274617683d8939f 0x274e386878f0dc9))) (q (q (w 0x20a24eac4010941 0x16c24ebc825052a 0x14924ecc4b903c6 0x270c25049db824e) (w 0x17c4140835a9387 0x17dc4bd49dd84a2 0x74c0e787c692f7 0x19e633c864a93bf)) (q (w 0x1d8c3c483d90b62 0x9642f849e18e46 0x245c20d892e93c7 0x279e09781bc93cb) (w 0x12a4f4c36f0691 0x10fc29249eb803e 0x27143ba49ed8872 0xb6c03186208eeb))))) (q (q (q (q (w 0x27c64e981a893df 0xf540d483ab1329 0x1b1435f87230dca 0x6aa362c7070e1a) (w 0x23aa383c1cd021e 0x265646d88dd0b06 0x203c40584591031 0x27d627c89c093e7)) (q (w 0x18724fbc2570bd5 0x1a743fc49f98c56 0xf5c4c081aa93f7 0x23ac1db88d293fb) (w 0xf141e188ba93ff 0x48c0db49ff93fe 0x280e09181ba9403 0x28164128a011115))) (q (q (w 0x6dc0908123114d 0x282642f800a940f 0x220442580ad0015 0x28361c481489417) (w 0x1cac507c76d0ed5 0x1d363c7874c9423 0x1c3c3a7c76d0e9d 0x285635e87169427)) (q (w 0x2a50bc9b10b5d 0x213c4618a1982ca 0x218e431800a9437 0x286e50d816702c6) (w 0x2a50ec87f0015 0x219c005485390a6 0x213e427800a90cf 0x1aec39c4a1f82ba)))) (q (q (q (w 0xffa510c6f507e2 0x106c24c4a238982 0x289e34e8842944b 0xffa511c5811445) (w 0x15ca2c8c5950b22 0x267a2cac58b08a2 0x2bc482499f8a8a 0x1afc3864a2990c6)) (q (w 0x28ae39482cd0e1b 0x2a516c4bb07fd 0x1eb438a486d90da 0x28c60918a08945f) (w 0x1c8a519c9990cfd 0x28de1a68a35945e 0xd3451cc6c10e35 0x1e7c3ab4a3b8dce))) (q (q (w 0x144451fc6e3147b 0x1d563d687549483 0x28543714a438f36 0x1b9c51c834e948b) (w 0x212e425800a948f 0x1d2a361c6c30e21 0xdbc4924711947a 0xd8a524c8d9114e)) (q (w 0x162c1ff4a4b84ae 0x229c29788b6949b 0x1d543b14a4f9156 0x1b0636086e694a3) (w 0x22ac46e836f1285 0x5a405781b88dcf 0x295634e88b894a7 0x21fc44e82f90469)))))) (q (q (q (q (q (w 0xbfc44e4a5792b2 0x217c11a4a5794ae 0x1cc41f8485f923a 0x256443f823494b3) (w 0x88435d86f490ff 0x2c02f82de8d77 0xa2c1d283a106a2 0x296e05681b88deb)) (q (w 0xe8252ec16f0749 0xe9252fc3a300ca 0x26843b14a618772 0x299650883d694c7) (w 0x214a533c16d0379 0x86c1b14a69815e 0x5a44314a6b842e 0xa5416b4a6d82da))) (q (q (w 0x29c634d88ce94df 0x29ce0b480ad0379 0x1882534ca6911ad 0x2e40de4a75852a) (w 0x272e4e5822094ef 0xf5a53cc69d0415 0x1eb43a44a7b9456 0x124c53fc76314fb)) (q (w 0x69652281a49503 0x18164b0860512d5 0x1b92541c7770bbd 0x2a1e2498a858e9a) (w 0x1c5a35ec6bd1505 0x6540824717930a 0x2ea0cac33f0a0e 0x2ee24f849900c6)))) (q (q (q (w 0x1d2a283ca410355 0x95c2f849858f3e 0x2a0e12b82de9483 0x6aa544c5f70bbd) (w 0x211c0054a8b9326 0x29ae535800a951b 0x41242dc85b0015 0xa4c16d4a8f866a)) (q (w 0xb344e981aa9523 0x98610b82609527 0x2a561d983230741 0x171254bc6bf0f19) (w 0x226a54cc0670c42 0x188254dc88b0a5e 0x2a7e15a8a9d8582 0x2a862e984850c79))) (q (q (w 0xf62551c41f093d 0x1eb43ca4aa585d6 0x1eb60f481b68f2b 0x11f42314aa78246) (w 0xba554c5710aea 0x6441e64aab883a 0x2abe27083fe955b 0x1122558c41d0941)) (q (w 0x4b40054ab38502 0xcc419c83a2956b 0x2ae638b82ce956f 0x1bac55dc7a70d5d) (w 0x19f255ec2210006 0x19a433f4abf8bea 0x29b405087c49583 0x14fc33f4ac382da))))) (q (q (q (q (w 0x1e5e3d58796958b 0x2b1e165898707ad 0x1abe35886af0005 0x127a213c439084d) (w 0x109c24e46b18056 0xacc15044278942 0x2b2627d85a48543 0x2b2e1b6836f0fed)) (q (w 0x221212fc21704bd 0x15c2566c88106de 0x100428f4acf82da 0x286405b829a95a3) (w 0xffa50cc06102ce 0xdcc33f4ad38986 0x2b5e22c861c95ab 0x1782562c3731589))) (q (q (w 0x173c2e14ad9847e 0x2d40dd45c3843a 0x2b7635f871895b7 0x19456fc0670c49) (w 0x2b8e313861e95c3 0x11642504ae5850e 0x184031862495cf 0xf6451a89e895d3)) (q (w 0x2bb61b783d895d7 0x1d22577c62b0c3d 0x27163258749938a 0x2aaa35fc6bf0e51) (w 0x1e32555c27104f6 0x1e361ec86bf8d7e 0x2932578c36f1055 0x2bce2b78a4d8b0e)))) (q (q (q (w 0xd2a57ac5030ce1 0x2be61ea8af7946a 0xdcc08781a50695 0xad415c82da834b) (w 0x2bf613882da95f7 0x1de219bc3370ce1 0x13f4272477995ba 0x2bfe4e782ca95bb)) (q (w 0x288a3a0c7a70e81 0x2e45464a238afe 0x11642ba4b01816a 0x2c162fa86809607) (w 0x1f422f6c41f0bd9 0xbb4583c89905d6 0x25cc5834b09858e 0x2c2e3aa8788960f))) (q (q (w 0x1092586c37311d1 0x149c2908b0f8876 0x2c4e3cf87769623 0x2c56130827306b9) (w 0x15ca58bc41b0941 0x17c24e4b198b02 0x2c762c083fe9637 0x149a58fc5810add)) (q (w 0xffa590c029005a 0x2e424e4b238a02 0x235c05a8a68964b 0x2c9e21d852094d3) (w 0x1492594c22f0631 0x27d42924b2b8a82 0x15042a383fe93eb 0xdcc1b088a0965b))))))) (q (q (q (q (q (q (w 0x10742934b2f86ca 0x2cce2b685209663 0xe522acc55907fd 0x15fc58e4b358452) (w 0x2cde29a867e963b 0xc5618b82290629 0x18c18bc5b90371 0xc5c033849c8b73)) (q (w 0x177c3bc834c862f 0x1de627d84e68bbf 0x15d259cc29705bd 0x13045164b3b88be) (w 0x28b657f86488983 0xd8a57fc0b90941 0x1f6c0054b15962a 0xc55d87308fb7))) (q (q (w 0x88c005473187e2 0x2aee04d81b88447 0x88259ec3b50749 0x7e40dc4a219442) (w 0x11c1ff4b3f8136 0x10ec2114047845a 0x299653285ac9683 0x167e2cf83f90b41)) (q (w 0x1e422d0c4b90b61 0x11542b94b438eda 0x267c4ed4b458b16 0x225c59d888c968f) (w 0x2d2622c84989677 0x149a5a5c5310b59 0x2243dc4b27964e 0x2d3e51f850e969b)))) (q (q (q (w 0x4440d34b51834e 0x2d562f385c296a7 0x2d5e22084390be1 0x15c42b7806708c5) (w 0xd2c52281aa96b3 0x2d7651983d496b7 0x12b42488a7f0b55 0x144452885b096bf)) (q (w 0x156c2aa83fe96c3 0x15662a985588ab7 0x6a45b1c9b10b61 0x2d9e04584af16cb) (w 0x17dc29f89a90d01 0x251434c89429353 0xffc270846096d3 0x39c00d804a96d7))) (q (q (w 0x106c293404b81d6 0x2bf657e82de96db 0x2dbe355869d0799 0x187258dc0671635) (w 0x2dce2298b718c62 0x1daa5bac1f10375 0x5840dc476b9686 0x16c453f848e9687)) (q (w 0x28e651c875a96ef 0xd2a5bcc3ab0749 0x26942d64a45948a 0x2d8c0d347578eae) (w 0x2dee2568644934b 0x2df612886090bd5 0x20025bfc4a90b61 0xe241b04b81838e))))) (q (q (q (q (w 0x19125c2c24f1707 0x7ec0424b878ed6 0xfc25c4c0e501d2 0x2e040d347398e72) (w 0x1f725c0c15502ce 0x26d438a4b8b8252 0x44c0f28b608e2b 0x2e360df81b6936b)) (q (w 0x12b432287750bb5 0x1db43ad47758bee 0x1c76397871c8eb7 0x14823b6c0630371) (w 0x12625c7c51d0056 0x9c24c4b918946 0x1dac2d54b93893a 0x1d243224b958c8a))) (q (q (w 0x14725cbc4ad12ea 0x20925cccb8f084a 0x19225cdc7b70152 0xa41304b9d895a) (w 0x20925cfc35b06ba 0x4740d34ba183a6 0x2e962fb85da9747 0x143a5d3c27906c1)) (q (w 0x17aa5d4c767147a 0x1cd41f84bab84a2 0x17ac01684228e6b 0x26fc2f94bad8bd2) (w 0xe1c1b049bf8bd2 0x2c7e22a8b1e870f 0x221239bc73707e1 0xab43144baf8d3e)))) (q (q (q (w 0x2ece4d3867a9763 0x2e6e0e981e71735 0x2ad40dd80a10015 0x209440087b702ba) (w 0x74c0ef81e7140a 0x211e2858847037e 0x15d2540ca810b61 0x4741a54ab582de)) (q (w 0x2ede07f8508976b 0x2ee644a8ba51131 0x2214566837b1715 0x1dde4c287769717) (w 0xe8a4c2c57f1379 0x101c4ba4bbb876e 0x2efe20d851c977b 0x6a25e0ca430a19))) (q (q (w 0x10042494bc38116 0x2f1e1b683d8978b 0x2a1e0458a870351 0xc9a4f5c27513d5) (w 0x85c12e43278436 0x19c62ea867084bb 0x1712339c5d50ce5 0x86c19245c5843a)) (q (w 0xa6e10c829a864b 0xa7a14ec2190539 0x1754337429f8432 0x18ee2e9863a8cdf) (w 0x1852309c5d10c25 0x174c31e46158ba2 0x18de2e986368c7b 0x2c1a31cc5d30c71)))))) (q (q (q (q (q (w 0x2bc5804b07879e 0x2bd62ea8af49603 0xcda150c2190541 0x172c30043378baa) (w 0x10361f4840c8bab 0xa22227c3eb089d 0x172c30142898422 0x90e10782428c03)) (q (w 0x912123c20f048d 0xfa42054245841e 0x85610a85c08817 0x2e122e0c0ad1671) (w 0x86450c4603824a 0x2cbe1bd8b2e9433 0x2a6218bc0af062d 0x89437a4a99843a))) (q (q (w 0x26d629889b48deb 0xa35bc6b70005 0x1acc00146b98d72 0xe35a80028d67) (w 0x882079c6d501e5 0x1bb411046b58dd6 0x1bae37782208dab 0x882376c6f10441)) (q (w 0x1c4c19742218de6 0xfc639983f0865f 0x13da23cc74708f1 0x1eac36f44f78ea6) (w 0x3ce3d580f28dbf 0x13da23cc7ab08f1 0x1e7c36c44f78f56 0xcbe3cf832e8db3)))) (q (q (q (w 0x1b4a367c78f0d9d 0x1cbc36d46d38e5e 0x1bbe3d3873a8db7 0x1bfa378c7a70ded) (w 0x1ea435946f38f4e 0x1b563d486d48d67 0xa1f8c7a907e1 0x1e6437540038f32)) (q (w 0x1bde3cc87348dd7 0x1b22376c7870dd9 0x1d8436646c98ec2 0x1ade3b086b68d9b) (w 0x1b2a37fc7610e6d 0x1c8436b46cb8e42 0x1bf639086fc8daf 0x1ae2382c7210e09))) (q (q (w 0x85c00546b98e42 0x89e113800a842f 0x2a10ec21d0015 0x864005420d841a) (w 0x86e10d800a8433 0x2a112c2250015 0x21ac005471390ae 0x1cbe411800a8e43)) (q (w 0x2a399c86f0015 0x1ffc005473590ee 0x1cee43d800a8e6f 0x2a3a3c8730015) (w 0x1c11a400b8f6a 0x260048234800f 0x8562e483ef0429 0xcda11ac5cf0b89))))) (q (q (q (q (w 0x19454c45c589fa 0x1d4e0e88b668b93 0x85a3b0cbc1135d 0x5745464787805a) (w 0x24003821a8f1f 0x17e42fd8a208f33 0x17ee032829e8bf3 0xea41d182b5053d)) (q (w 0x1e9e39683d68f3f 0xd823d4c6bf0c91 0x290c28747ab846e 0x2a140d447b58cfe) (w 0x2092411c4950fff 0x45c35c48578352 0x872435c1ab0236 0x2a5c324486f8256))) (q (q (w 0xcfc08148738962 0x185243bc199033a 0x1ea41eb487b8502 0xf644cc86809443) (w 0x2a6611b85f09487 0x12c43ffc7ff0921 0x96c5464b398116 0x55426d857096cf)) (q (w 0x4445a84b858a1e 0x2f2621085269783 0x20923dac1130f69 0x189c30e4bcb825e) (w 0x2f3e0d38824979b 0x18945e8c2b70c79 0x41c2924bd38c3a 0x2f5e089850e97ab)))) (q (q (q (w 0x85a5ecc6270c89 0xdcc3da4bdb804a 0x1b543be85d48f6b 0x2f7622c85728dab) (w 0x15ca5efc0a10375 0x2f8e4128be182da 0x2a325f2cb8f1519 0x2e3c2b7857100ce)) (q (w 0x2e4c5464be789c2 0x2fae2b68b1b17d3 0x6ea5f6c1271519 0x5542b94bef8256) (w 0x136c225856e97e3 0x2fd622c8bd297e7 0x2fde1ec86bf0c95 0x149a5fcc1030341))) (q (q (w 0x4c2064bfb804e 0x12b424889750027 0x17d411b85ea97fb 0x175613685d497ff) (w 0xffa600c1230a41 0x1d422cdc59b0b3a 0x7941ea459d8e5a 0x211e42387dc9807)) (q (w 0x2272602c4e70a39 0x7944234c078d36 0x30260918524908f 0x123a605c25b0be5) (w 0x276a009c4910026 0x211c44249db8842 0x10542f84c0d8d3e 0x304623f8462981f)))))))) (q (q (q (q (q (q (q (w 0x19fa609c4191519 0x2a322eac67b0baa 0x6e42b980630142 0x305e0ef8bae982b) (w 0x15f637b875f0af9 0x117c22a899f17c9 0x18723afc8930ade 0x113a5f2c62d08aa)) (q (w 0x14e249848f00a6 0x2f2260cc48101c5 0x1a6c44c4bc98262 0x41c0918bce9837) (w 0x192c23a8bb0983b 0x306c5d8c5f70c8a 0x227444d88871122 0x307e20085249837))) (q (q (w 0x16b23bfc6bb0efd 0x308e1ea8c219422 0x29325f6cbed0a3d 0x224c28e875f082a) (w 0x6a404886b88ebf 0x45c20186e90e72 0x16c44d28b770ede 0x15e42bd81c7001a)) (q (w 0x5b44008825151a 0x112c22f815502ce 0x22442bb856f0ae2 0xba612c845110e) (w 0x41c440803704b6 0x22c5c08ba30f6e 0x2d7c4128a8d010e 0x112c22f815502da)))) (q (q (q (w 0x2cea5afc56f0ae2 0x17c259dc88302de 0x2e0633d85f516ce 0xe9430d8c0b1519) (w 0x96c1b1456b8ad6 0x15d4310839d151a 0x15ae34786930ad6 0x2d7c0b381df1001)) (q (w 0x41c2874b5f8ae2 0x22745c0856b0cb2 0x15ae59d88971106 0x196c2fa8a9913d1) (w 0x2204566867f0d02 0x22145af856b1533 0x1c74374889d0d3e 0x265c3b187550ede))) (q (q (w 0x220c61285ab0ece 0x225c6038899095a 0x15bc6098a4c8ad7 0x15ac20089750896) (w 0x16ac3b18a7d1676 0x220c44e8893184a 0x225c6038899095a 0x2d7e0b681b68ad7)) (q (w 0x26b408381bf104a 0x2e06507850f0b62 0x302e3cd87a30eaa 0x96c30186150be1) (w 0x304e2728a8d07ea 0x15ca3adc75b1701 0x309e0b78b8188be 0x188254cca991109))))) (q (q (q (q (w 0x117c614cc270d1e 0x304c616c2991857 0x225c34f889b1532 0x2f8a609c89d1106) (w 0x16ac4d6844b0aee 0x28f43a6876712ea 0x304c200850d0eb2 0x136c605875b0e36)) (q (w 0x301c44c84ad0ad6 0x221444d888b1536 0x15ae44e88830d3e 0x15ec226807108f1) (w 0x102408583b10d5e 0x1434287871f0dfe 0x17f435a86ed0442 0xaac17a86410cb2))) (q (q (w 0x19fc3408ac1065a 0x1d544cb83d507b2 0x1d8c3b287670e5a 0x7941bd85b10ede) (w 0x1a7c442856b0fba 0x22446038899095a 0x222c44d8845110e 0x26ba038c89d1536)) (q (w 0x265c085c50d0cb2 0x10263b187670eaa 0x1d6432b89bb1771 0x309426d850d0ec2) (w 0x226425684090b56 0x1c444a8407180e 0x220c54d888b1136 0x10c1424071912e)))) (q (q (q (w 0x1026547814e850b 0x106612d84190be5 0x11e62f9843d0bd5 0x15ae1d483c1053d) (w 0x19061b28b050be1 0xe8a38dcba90b59 0x1c4446475b82ce 0x1d86083852680e3)) (q (w 0x4c412d864106c1 0x1d9c38e89971532 0x221442385b10ede 0x190644e84210d3e) (w 0x1ad42ee86f10485 0xab432b866b06de 0x19144d7868105ea 0x25fc54b89970c96))) (q (q (w 0x16c43b187690ece 0x17dc34f8c0d110a 0x2a340068641112a 0x12b444d88451122) (w 0x220c613869b1132 0x90e038889d112e 0x1da43c48c1b0b5d 0x1004247874d14fa)) (q (w 0x2a340e381270a3e 0x112c44a8801104a 0x15bc3af816702da 0x1a6c44c84ad0ae2) (w 0x149228fc89d184e 0xccc192475f8842 0xea4423c3a5108b 0x2ea620b85249123)))))) (q (q (q (q (q (w 0x2274449863107fe 0x220c6138a8d0a52 0x105c1ff4be3912e 0x2f8c30e8455168e) (w 0x2a34093875f0b86 0x14fc3ee851f09c2 0x90c294853b0a6e 0x224c4418897184e)) (q (w 0x69a121c0711136 0x196c1a5451f942e 0x26945e58a9897c7 0x4fc4d48179112a) (w 0x41c5c587dd07aa 0x147429388850a9e 0x12b444e869f181a 0x195c4d741799132))) (q (q (w 0x10545dc88951533 0x25fc4cb81790802 0x1d9c39686db0e3a 0x12b42d5876f0ec6) (w 0x105c54641799132 0x14a429f87dd17da 0x2a320bccb3b02f2 0x18842e182990c82)) (q (w 0x225c44e868f0c3a 0xd2a320c899095a 0x1dbc1d3871d0636 0x77c31085af0d2a) (w 0x2e2c44282991102 0x1a7c54681070252 0x15dc4498b470a4a 0x6fc0e38a04874f)))) (q (q (q (w 0x17dc5ec8622940b 0x2a3444a85c30532 0x2a5c1d38417082a 0x1f7450285af0ed2) (w 0x15a432085290a7e 0x226425681790ace 0x162c2c78801180e 0x224c44e8897149a)) (q (w 0x90c44185770a16 0xe92038c89b00e2 0x90e14c817982c6 0x2c7a038c0711119) (w 0x14321d3c3f909ca 0xa4431e464189b6 0x19063aa86409107 0x220e31288830c39))) (q (q (w 0x28161da82910749 0x2c7e1fa84151809 0x2272231c4630ae5 0x1c44478b3b8d3a) (w 0x2e2e082815280e3 0x2ee62c6858907fd 0x1874312848917a1 0x2f46096875e9797)) (q (w 0x14e029874114b1 0x30525ecc7490c91 0x9725f6c16103d6 0x30162f585e9005a) (w 0xd8c1b08331064d 0x304e095825b1817 0xf6260ac5290b61 0x21c5e24c2586ca))))) (q (q (q (q (w 0xe92617c1bd0a4a 0x1a6444e46958d2a 0x15342a183fe9863 0x30ce30585e88a87) (w 0xffa61ac1310ebd 0x25da2abc55d0aae 0x15ba2aec5010906 0x18c41ff497789ca)) (q (w 0x2dc622a8b70986f 0x2d8261cc3250741 0x1c261dc1cd0222 0x112c5e640719862) (w 0x30f60218150979b 0x2f3a61fc5c30c39 0x16ba5e7c107025e 0x43c0d34c418ed6))) (q (q (w 0x311624183fe9887 0xe925f8c57717e1 0x1f40704c47953e 0x2f2c1fc89769893) (w 0x106c2f44c4b97ea 0x313e27c89bc989b 0x215e0438b0110ad 0xffa628c45112ed)) (q (w 0xadc14d4c5388a6 0x29404f8a8c98ab 0x8c580898c98af 0x141427e89bc98b3) (w 0x2f5e2988bd698b7 0x6e262ec3f918a1 0x2004412841f0f1e 0x2e6c0ef81d30942)))) (q (q (q (w 0x564435478f837e 0x116462548258352 0x2e6e0aa885690d7 0x15ca625c76b0c91) (w 0x18424e4c5f9772 0x313a630c45d0c4a 0x171434b4c4f8a02 0x11645cd857298c7)) (q (w 0x131462c862098cb 0x3194526868f13da 0x30342d7876f0dd2 0x28942518b171126) (w 0x2274038888908b2 0x2fa262cc88d111e 0x31025f4c45918c2 0x17dc5508645181a))) (q (q (w 0x128c31388951132 0x189415b8be90c9a 0x116462c85c30c3a 0x30c444d888f111a) (w 0x15ca5f4c0711112 0x2fae22c89bd17d6 0x10445f58a4d1139 0x224c44684590932)) (q (w 0x2752606c0711112 0x136c0aa850d10ae 0x215e22c89bd0ae6 0x1841ec8b671599) (w 0x13145ab862112e6 0x215c526868f12f2 0x227434f88850f1e 0x1dbc374872d1126))))))) (q (q (q (q (q (q (w 0x1d8c3aa888d08b2 0x1c444484a30b56 0x16ac60388988b57 0x21aa2d5c88b181a) (w 0x18745f5868f180e 0x17dc5ca478f88b2 0x1e3c251864d1132 0x223422c861d0c4e)) (q (w 0x2a6c2d588950b86 0x223c038888917d2 0x2a322d5cc311136 0x289424f845b004a) (w 0x269c2d6464d8836 0x269e1f8873c8f1f 0x1aea2d5c5ab112d 0xd2a4eac2f105ea))) (q (q (w 0x4740d5465d8cba 0x2d9e5d08884959b 0x12725cac5f50be1 0x114c4c74ba188ba) (w 0x2fa62298498931f 0x1dba25ec4bd15a5 0xfe42af4ad39322 0x1dac2d84c0787e6)) (q (w 0x16c2618c645181b 0x107c2504c418a5e 0x1ba43aa885698b3 0x223c2d8876f0ec6) (w 0x16ac2bb8beb0946 0x17c242bc0711112 0x139a633c25b083e 0x110c4df4c6989f2)))) (q (q (q (w 0x2ecc2d84c6b8bd2 0x1d8c60a875e9767 0x319454686e10046 0x128c2b984a100be) (w 0x15dc4478beb08b2 0x1c4444841b0b56 0x5545e7825c982b 0x2f3e2b88b6d1642)) (q (w 0x11442ca8b9b0941 0x224c5e784e107fe 0x17c2504b9b8836 0xa42288595151a) (w 0x14a45f3852507fe 0x2e6c37087630b62 0x193413b84a30882 0x305411a8c4d0be6))) (q (q (w 0x15dc44788930836 0x222444e888d0b56 0x1a6454d464d80e2 0x2274446888f10ae) (w 0x30ca326c64d1116 0x193444b48578822 0x16c43138b868c9b 0x2fac22c84a30c3a)) (q (w 0x226c44c85f7112e 0x1c444486990d36 0x22342d58577111e 0x193444a85c3113a) (w 0x2a3624283fe9133 0x5544f686e91839 0x306c2b983ff0f26 0x224c5f5845916e2))))) (q (q (q (q (w 0x225c03888890aee 0x14ec29f8be70fba 0x15dc34c889b1536 0x170c44a889d111a) (w 0x223c2d485290c9a 0x1c62d5889909e2 0x16842d4c76b0c95 0x267c604464d8972)) (q (w 0x1edc0f38bae8fbb 0x22262fb864a8f6f 0x200434f8bed16cd 0x1c444e888d182e) (w 0x1edc44785ab0aee 0x1c644e8071111e 0x15642a4858112ed 0x1c659d80708ab3))) (q (q (w 0x16822d5c10f16b5 0x6ea3dbc4b91896 0x17dc4cd488d8242 0x110c13e86149127) (w 0x225e0148216912b 0x316244cc12d0379 0x1074292489b88b2 0x1ad437982889337)) (q (w 0xbb416e88809537 0x17c44584b3b85c2 0x192c2fa8b678bee 0x293c2d88769152e) (w 0x212a5c3c8ab116e 0x22e25cdc1b902ba 0x2f3e45a8baf8d36 0xe925f3c169113d)))) (q (q (q (w 0xa641d24beb8d26 0x22e444f869317db 0x2f9c459845f0ae6 0x16c25f3c8a91096) (w 0xe92604c37b15a6 0x47c5cd4c158526 0x2844254b9b8376 0x209c3ef8b9b0136)) (q (w 0x74c0f287b91006 0x2e6e0df81e703be 0x149260bc6991171 0x1aa44504c1b8a96) (w 0x307617782eb116a 0x22d44508b9b170d 0x22e434c869b0d3e 0x295445584af183a))) (q (q (w 0x9c45288810f72 0x2d405980a1004a 0x29544554c338a16 0x30ce6198be69897) (w 0x316634c869d149d 0x2284632c69f1171 0x31be1bd88b698db 0x1594325844316cd)) (q (w 0x1aa40f988b7116a 0x25ec2064b678d4a 0x1ad445b88b50dde 0xcac13286990d36) (w 0xb2c16688b9054a 0x2d9c45083d707b2 0x2a5c0658493085a 0x1cb436186d314fa)))))) (q (q (q (q (q (w 0x16c43b787630ed2 0x22b442481b7037e 0x9400682c7010e 0x149c29284f90a52) (w 0x9c61988a70046 0x22ac05a88a5095e 0x2843dc8c1d14aa 0x196c079497b97ce)) (q (w 0x15e407c813d09ee 0x1b3437f803500ee 0x1ad411086af0d92 0x994027846f085a) (w 0x124c24882a50656 0xb2c16680c90196 0x1b4c53e83d707b2 0x1d8c3b2872d0d86))) (q (q (w 0x228c5cd85b10ede 0x307425788ad1092 0x1494294815518da 0x229c011852709b6) (w 0x229405087b9004e 0x22ac5f3800d016a 0x25ec0438c3314aa 0x3ce14a83a880ef)) (q (w 0x1dc44080b31415 0xfc4363803280ef 0x10c4277826f08e2 0x19fc0a085b10b5a) (w 0x1b64507850f0d02 0x1c9c3958755132e 0x22dc1bd83d90e46 0x14c40f288ad1146)))) (q (q (q (w 0x5b44544033914e 0x305c01940f9913e 0x1dc59d8bce8067 0x149427c89c2827b) (w 0x2282137cb31083a 0x22da09ec1f7027a 0x305c5c3446f8d32 0xbdc2d3802b0052)) (q (w 0x6fc25c8c651142 0x3e40de812d0372 0xca277cbcf00ee 0x41c27787b9027a) (w 0x3463288a10372 0x47c3ef812d0052 0x312c03b80f9037a 0x1de14c83a88067))) (q (q (w 0x1272019c03317cd 0xdec61140f98162 0x261c165413d8a7e 0x17cc30d82de89df) (w 0x164c1ff44f784b2 0xb9c11046c78b2e 0xccc1d446c985c6 0x2442546cd874a)) (q (w 0x1a9c45a4765915e 0x282e0b383a492f7 0xe923b2c0070ec9 0x28c16e4b3b8786) (w 0x2e1e18482da96cf 0x18925cdc2950749 0x1a6c45a4bcf8b86 0x307605884a097cf))))) (q (q (q (q (w 0xb7a619c033104d 0x141a150c2dd0542 0xc2416e45078222 0x31c612685ea98db) (w 0x212a639c5770b59 0x11fc2304c7582d2 0x124263bc6250c3e 0xfd42b14c7994fe)) (q (w 0x22bc3b245618ac2 0x1d9605582dc8ac7 0x290e17685f71485 0x1fea63dc24d05ad) (w 0x29424d4c7d83ba 0x29424f4c7f883a 0x29342b84c81883a 0x130e26184989907))) (q (q (w 0x86a642c8970a49 0xccc1e64c878046 0xea2644c2b90667 0x28dc1ec4c8b86ae) (w 0x32366348524946f 0x15d42b984fb1889 0xd7221cc439188b 0x27d424f4c8f871a)) (q (w 0x32464cb867c93eb 0x2242649c2a51579 0x95c1b04c958526 0x86410b82de992f) (w 0x326e0a3820a9933 0x218a51bc36d146d 0x9dc12e4c9d825a 0x1faa64fc5e90be6)))) (q (q (q (w 0x13e42924ca183ca 0x1f1a651c41d1662 0xbb417589410996 0x2fbe05a8bee994b) (w 0xc92653c0b51545 0x32a61d283a90766 0x1872655c4890c79 0x17c262ac62518aa)) (q (w 0x106c2f94cad8886 0x128421c849c995f 0x32c60b581b88873 0xd72659c4590c49) (w 0x9841158273064e 0x32342934cb59816 0x90411d8abc996f 0x2cc465184e68477))) (q (q (w 0x32e631386208483 0x1bcc35a4cbb8896 0xfa44d3840a997b 0x174462689488817) (w 0xbb45e349a78b9e 0x2c5c4fa8b6c978f 0x261c16449f58836 0x330620d85f0997f)) (q (w 0x10f6221843d0a49 0x330e3918a2f0691 0x3316310856d0a4d 0x3152663c69b1229) (w 0xb0c0354cc98b86 0x9c5874ccb856e 0x15ca587c5270a42 0x12243114ccd9796))))))))) (q (q (q (q (q (q (q (q (w 0x18f2311c4550ae6 0x2fac2b94ccf8582 0x17ca5f5c06300c2 0x1482668c025004e) (w 0x163c2b94cd38aca 0xac2f94cd582c2 0x336627d84e499af 0x337655a8cdb8ae6)) (q (w 0x15ac1d14cdf88b6 0x32e61438cb88ad7 0x15d209bc005026d 0x4ac10d4cdb99b6) (w 0x6f2670c36106b6 0x47c4314ce3810e 0x339e0ae81b899cb 0xb7c674c39d06c5))) (q (q (w 0x1b40398abc99d7 0x187c23f862480db 0x20a42588a8680e7 0x1eca543c8bf0f76) (w 0x1f0255ec08d0132 0x2af655e882f0112 0x30c2676c4b10c95 0x31e42d84c31895a)) (q (w 0x143a677c4ad18f3 0x7443de4cf1823a 0x2c62679c8dd1056 0x18bc30f4b1988aa) (w 0x33de08e8b5a99eb 0x235a67cc4ad0921 0x333c1d24cfb85da 0x1d2a667c0730c3e)))) (q (q (q (w 0x1af62038bbd0d7a 0x2ef646b80991055 0x112c3138bd912e9 0x2f6625686250c3e) (w 0x25fc286865f0bb5 0x1a32fc4070eaa 0x1e6267ec2ff05f2 0x213a67fc2ff05f2)) (q (w 0x34064648009000e 0x6ea681c16d0751 0xb5a682c11f0166 0x240038219042e) (w 0xb5c02f8bda9a0f 0xc941d14bdb85b6 0x342e192839e9a13 0xe92686c2930431))) (q (q (w 0x2f6c1d24d0f82d2 0x20e4683828b1a23 0x345615c86f49a27 0x1cba3bcc5690ef1) (w 0x345e41c80070012 0x214a68cc5c30c3d 0x346e47080070012 0x347612a812506c5)) (q (w 0x347e05680b310a5 0x214a3c7c78f0cfd 0xd441c94d2182d2 0xba691c2730662) (w 0x11e42114d25883e 0x238c20388d88847 0x34a619c83a09a4f 0x34ae13c827305ad))))) (q (q (q (q (w 0x2f7a696c6710d2d 0xf0461c4d2f83e2 0xfe01f814a9a63 0xa34699c6330c3d) (w 0x34de05981bc9a6b 0x34e61458afb0749 0x2442694c3311a51 0xb7a69dc4af0972)) (q (w 0x5a44334d3d84aa 0x7d40dd4d3f918a 0x350e5e48b0e9a83 0xe526a2c2551815) (w 0x1f5a2a4c20b0a92 0x1faa6a3c81d0a7e 0x352e49a8d498a7e 0x2a6a6c69d11a5))) (q (q (w 0x353e05980a7015a 0x3546590802d1919 0x8646a9c12d1a6d 0x29aa6aac29302da) (w 0x9541b14d57825e 0x26c0508a6a9ab3 0x32346a14d5b825e 0x350e53580b5004e)) (q (w 0x350a6aec1b10749 0xe926a1c16902da 0x9c0de4d5f82da 0x9c65b4d61825a) (w 0xfe42738cd29ac7 0x2adc6844cd387e6 0x359e03083a49acb 0xea26b4c1690372)))) (q (q (q (w 0x321c1d14d6b864a 0x101c4524c878372 0x3a424380849adb 0x35a46434d6f81c2) (w 0x35a610d83a8990f 0x237263bc29518ed 0x35ce4758d718d3a 0x2eb26bac2950c49)) (q (w 0x173c5d6c3f70ba2 0xfcc1fa85a29aef 0x35e63138a748b47 0x35ee29f81e30f6d) (w 0x4ce2908b8f0265 0x2d9a6bec25905b9 0xa4c10c8d170496 0x27410b4d7f8516))) (q (q (w 0x35fc16d82d70146 0x92c05182d49aff 0x13441ff42d58602 0xa416e44cd899a) (w 0x5942b94d818046 0x1a430e4d8388be 0x3c01a4d858c3e 0x1941d1400f886e)) (q (w 0x361e25685ae886f 0xbb46c4c5f70c8d 0x1434388848e9b17 0x36361e18a0a8e23) (w 0x15c2269c4d307fd 0x110c30a4d8f82ce 0x1a2634482811b23 0xb326c9c60d0bd5)))))) (q (q (q (q (q (w 0x14d43da4d959426 0x365e34283608f6b 0x12726ccc4590939 0x18526cdc4c90156) (w 0x14d43f64d9d8882 0x14c44a14d9f8a5e 0x1fa26d0cd9f0fee 0x24946d1c9190a7e)) (q (w 0x18416b4da59b42 0x36a6193835a9b4f 0xb724f7c29713dd 0x9dc16e4da79b4e) (w 0x5a45354dab84fa 0x310a6d6c12f13ce 0x101c5b04c438382 0xa2438287449b5f))) (q (q (w 0x26c5184db1889e 0x28c60dc81b70046 0x277c3d981e71069 0x22d425688a493bf) (w 0x17602e80849b67 0x315a6dac0991149 0x277c6794c578156 0x33ce6cf8da293bf)) (q (w 0xc5a007c267001d 0x47c69742678b6e 0x34be0988d58862f 0x30ea2e4c5cf0b91) (w 0x83c11d4c3b8a62 0x17e62e585f88477 0x15620a3c1470a91 0x1406145498aa6)))) (q (q (q (w 0x79409e40c18182 0x4f615b863a8187 0x101c257808d0925 0x25140e3881e8aa7) (w 0x2fee0118bfa8ab3 0x17c26acc00502e1 0x15dc2b84d9f8056 0x36de22c84389b47)) (q (w 0x36e648a84af0fa9 0x36ee3d884af1015 0x36f61c1837d1a0d 0x25826dfc47b08c1) (w 0x201a6e0c915080e 0x1945ed4dc383b2 0x17ac23c86149b8b 0x37262568dae9b8f))) (q (q (w 0x25b26e5c6ab1069 0x339a6e6c9610bee 0x2ac24f4ce7815a 0x374609081b69b9f) (w 0x18026d4c2511b51 0x95410b46018efe 0x241a6e9cce10eff 0x86a6eac7c70962)) (q (w 0x1cc31e4dd78056 0x2439d4dd98c3e 0x17ca6edc955000e 0x117421344238846) (w 0x12bc6d74ddd800a 0x377e34d88ea9b5f 0x14826f0c2951a21 0x17c05e4de389fa))))) (q (q (q (q (w 0xed41d98d069bcb 0x2a542fd83a29bcf 0xd726f4c3b3045e 0x165c5964deb8252) (w 0x36f62e78dbc9bdb 0x173c00380090439 0x37c619187989bdf 0x1c7a6f9c4fd0ce5)) (q (w 0x19c0b946ed8dda 0x17dc33e471f874a 0x37de12c85c29beb 0x1b26fcc3e51a21) (w 0x6240c380f501ee 0x5640ab86b880db 0x3de0b3857281eb 0x37c20c3c45f1569))) (q (q (w 0x6261d483a5077e 0x37c26fdc0a305bd 0x96c1ad4dfd8602 0xd826ffcdf1173e) (w 0x37c41ae4e018056 0x1ce2701c029049e 0x14a42924e0593aa 0x149c21d8b229c0f)) (q (w 0xeac1d04b238a42 0x17c5414e098636 0x38366948c389c17 0x383e012802306c1) (w 0x3762339c3230ce5 0x2ba44e44e11876a 0x376415e861e9c27 0x385e17787b29c2b)))) (q (q (q (w 0x20d270cc27d1b8d 0x95c1ad4e1b8d3a 0x368e26d8da29c3b 0xd741b082511be1) (w 0x388609883609c3f 0x20ba17fc2ff18f5 0xee44214e23880e 0x389e14a82fe9c4b)) (q (w 0x38a66948d2b1bdd 0xa0470f8dd706b5 0x375e12885eb0be6 0x1f6a715c3bd0745) (w 0x1c3a34e2d825a 0x862717c94d0012 0x8fc4524e31800e 0xee41d04e33921a))) (q (q (w 0x177e11f85de9c6b 0x38de004800710cd 0x1f8441481111181 0x7240e687c69c73) (w 0x38f6004800a9c77 0x1cca71bc93b1c6d 0x38fe4a48009000e 0x284e1658a130921)) (q (w 0x3c427684710e61 0x16b42d880190856 0x230429785110a1e 0x6645e88c7109a) (w 0x3c66c380991365 0x101c215c0990929 0x390608e834c89db 0xb3416480511925))))))) (q (q (q (q (q (q (w 0x3916092821a9c87 0xdec1b081250fd9 0x188434785729c8f 0x392622f806100be) (w 0x24fc725c299179d 0x362a726c8c50bae 0x24fa727c2ed0f1a 0x251434885c31b0a)) (q (w 0x39340338069074a 0xf4a726c8c50bae 0x223c176823f197e 0x24fc30f8287052a) (w 0x175c1d586910b86 0x1a6c4a088dd118a 0x1a6434f86e71156 0x394632b85dc997f))) (q (q (w 0x265c5898e538cfa 0xb2457286469cab 0x24fc72a870b0f16 0x2da42fb85d70b86) (w 0x250434f88dd05da 0x22ac11f8ae58d36 0x395e34c869f0dce 0x39661d08295127d)) (q (w 0x1e6c33e89bb1ca1 0xc6c1a48719145e 0x25042fb88c51cb2 0x1b9c4558b690d36) (w 0x223c65f86990d3e 0x1e3467647199cae 0x241c3e389df0f1b 0xb8405b80a30166)))) (q (q (q (w 0xa544e48d1110ce 0x8dc49f89bb91ba 0x32fc72b888f0e32 0x1a7c72688c50dce) (w 0x1a6c4a085f70d32 0x34ac71b471996d2 0x27241de83c11c1e 0x250434f82951376)) (q (w 0x219c49f82550d36 0x26ec1b28e469377 0x23745b4886704aa 0x72c52149bb8d3e) (w 0x1fb46d2837b197f 0x33840988125106a 0x1a7c46e869906c2 0x17dc38c89bb111e))) (q (q (w 0x39345b4869b1282 0x369465f4e47918a 0x4ac09288350fda 0x105c5b54cbf8262) (w 0x18745c7852508b2 0x290c313852919e6 0x2d7c41a4cf39c9e 0x1fb467981bf0396)) (q (w 0x170c4948b711276 0x391c1b28cbf127e 0x39342fb89bb111e 0x237434d89410bae) (w 0x1c6434c8b690d3e 0xa446994b5f918a 0x2d7c3018e3719e7 0xd8c19185c3127e))))) (q (q (q (q (w 0x1a647238365197e 0x26ec447869f11ba 0x1a6c4a085f70e32 0x175c4628e4d16d2) (w 0x26ec572888e96bf 0x23147268b690bee 0x2d7c11b869b1282 0x33cc49f488f8e32)) (q (w 0x223c1b28e030b86 0x23142eb893b16be 0x1c6672688670e32 0x6e4447c023036d) (w 0x2b9617683d69377 0xf5238cc7191289 0x38525afc36d0396 0x383a5b4c61f0c9e))) (q (q (w 0x4ac4dd81bd07c6 0x34ce7018360997f 0x2a4a71bc099120d 0x2245454e478132) (w 0x25cc4734e4d85d6 0x9e41894e579612 0x38c13d83129cb3 0xd4416b427b81ce)) (q (w 0x2bdc5e34e5b8742 0x101c2494af786da 0x2cd61178b349cbb 0xb0e16182bd01cd) (w 0x30225fecbfd1205 0x1fa448c89251b4a 0x248c6c588d89813 0x240a72fc69b0d3e)))) (q (q (q (w 0x26c5354e6188b2 0x398e09083170376 0x3996491869b124d 0xf4a601c37b1805) (w 0x19f24ccc6811332 0xf4c39389970cae 0x187c14a88c09ccf 0x2a5c3238e698c4e)) (q (w 0x39ae49085bf0e52 0x3414736c15d1411 0x77c418880d140e 0x39be1eb81bf03a6) (w 0x3694733836f1cd6 0x17dc493869d1232 0x2a62738ce65124a 0x24947328727132e))) (q (q (w 0xdec3f48e6f1533 0x17dc738899906de 0x1a7448c89251cca 0x39b40dc4999924e) (w 0x1f0c4068d05014e 0x74c0f381df1062 0xa546c64e6f837e 0x37c43018a089ce3)) (q (w 0xe841d2863300ce 0x230414a86250c3e 0x39ac73783d91492 0x24842df891d1b4a) (w 0x249c34e8919079e 0x24942fb89990756 0x39bc3f44e6b9cca 0x18cc6fe4e6f83ca)))))) (q (q (q (q (q (w 0xa5430f8d110742 0xf643e18a491182 0x39ac54c8e6f0c9a 0x1a7448c89990756) (w 0x24842df891d124e 0xf3c4928e650bee 0x20c473187c29333 0x6da54cc1d303ce)) (q (w 0x37f60af8c87990e 0x240c30e8459122d 0x192c6c584ad0c4e 0x398e2fb89210b7e) (w 0x398a54cc1bf1531 0x39944928729152e 0x398e493869d1232 0x1e2e11f8e550f15))) (q (q (w 0x39563138d851411 0xc5c453878b1b16 0x1fa441887c31532 0xf640f281d303ce) (w 0x249c34e89191cc6 0x39942fb89210b7e 0x1e2e4cc888b124a 0x2a6650486031bfd)) (q (w 0x247430f8d850522 0x28240928d329bff 0x1a3c3198917184e 0x249c3f488c11bfe) (w 0x1e2c1b28a4906f6 0x24942df891d1332 0x34423c5c3cf1242 0x266614a861f0d22)))) (q (q (q (w 0xbb444589271182 0x24842df878b05c2 0x1a7c493478b9cca 0x1e2c735c8d91cc7) (w 0x2da41608d108f17 0x2da614a861f1bb2 0x77c4188dfd1019 0xf641d581bf03a6)) (q (w 0x191c35f8e7387a6 0x20340af8a308d7f 0x74c0ef88311463 0x300c1ea87e9037e) (w 0x14602882889ceb 0x1e2c73bc699124d 0x39e622f86248f17 0x14616480510599))) (q (q (w 0x36125bfc53b16fd 0x39b45034e7b8c4e 0x20c451887c2940f 0x74c0f381df0fd2) (w 0xd82518c1bf03ca 0x281a736c25b024a 0x1f0c418880d062e 0x369c1148dd6940f)) (q (w 0x38626ebc2571b8e 0x375e6eb89f704ae 0xb241658011048d 0x18945ec8e609c33) (w 0x8dc20082c9050e 0x247c2df85eb0bd2 0x248c34e89190f16 0xaa44b84bd98d36))))) (q (q (q (q (w 0x281e50387e89cc3 0x282411b8cd11391 0x28bc18d806713d2 0x1a4439183a1074a) (w 0x2924312861f07b2 0x24746eb8295114e 0xf3c3c5891f0b7e 0x28c434c89250d36)) (q (w 0x375e493869d1232 0x399c2fa8bd9122d 0x222c4d08699124a 0x249c46089211bae) (w 0x8dc1318dc697b3 0x1a6434d80510d76 0x2afc2f54e678e0a 0x1447338237065a))) (q (q (w 0x2ffc16447058e0a 0x1c1415782a50d7e 0xf64393899717b2 0x247c2df885d1236) (w 0x24645188699124a 0x1e2c10a87730d3a 0x23044908dd71116 0x2684493869b1246)) (q (w 0xe8422f8e448e0b 0x245c3488e1f0c4a 0x38646ff82a3050e 0xdbc1bc87e91cce) (w 0xd94524837b06ee 0x247448d89a10e0a 0xf3c48f85bf10ba 0x1dcc37e8699124a)))) (q (q (q (w 0x375c445878b042a 0x1c1649388c11242 0x31841ff84191411 0x1bfc48184eb16e6) (w 0x12cc25b84ad1492 0x1c8c4f08e730946 0x247448d88ef0e0a 0x248c1e7891f0b7e)) (q (w 0x28c434c89250d36 0x249c34e89191182 0x1e2c10a87711242 0xbb44cc888a842b) (w 0x16fc490821505c2 0x2304493869b1246 0x77c0f28a06842b 0x10660df81e703a6))) (q (q (w 0x1c162f58dab1b8d 0xda61b883690d75 0x17d410d8e7b0c8d 0x17ac1b0835b0056) (w 0x85473543718be6 0x371c1408370842b 0x9c10d43718bd6 0xa046d58da706b6)) (q (w 0x95c2f98dc704fa 0x384c00c477193ee 0x20c450481a7009a 0x1fa40838121024a) (w 0xd941bd823706c2 0x25fc50783d90bba 0x1e4439686e90eaa 0x39a432387930f12)))))))) (q (q (q (q (q (q (q (w 0x39bc49285f7042a 0x247c493869d1232 0x248431f8e770ee2 0x39a4490401991b2) (w 0x2ac6cc89168ee7 0x12b425c89030f86 0x24843b986490946 0x39bc1ec8729152e)) (q (w 0x2924493869d1232 0x6646c80191cee 0xd941bd8dff0fd1 0x57c0f78c868ee7) (w 0x21760b38bdc8f17 0xdc432585d9123d 0x240c11b84ad12ea 0xa1c22584590592))) (q (q (w 0x268431f861f0c3a 0x246434c891714fa 0x1f0a2ecc88b0d3a 0x128c25c8b731712) (w 0x1a0432589031b4a 0xa0c20085f512ea 0x371c2f985eb04fa 0x8dc11f8087123e)) (q (w 0xa4422582c90596 0x187c6c2861d050e 0x249434e89190c7e 0x266653e89a10d32) (w 0x39ca503cc611411 0x17643c9872d0ee6 0x1a64492869d1232 0xdc412d8a088bb3)))) (q (q (q (w 0x249431f8e5f123e 0x2a643f443718d32 0x1cb4739836506f6 0x245c61383710f26) (w 0x1764313868f0c66 0x2464445891d1182 0xdc634c89250d3a 0x17ac481802d140d)) (q (w 0x247c25184ad0bd2 0x1afc72786490bea 0x265c54b89990c4e 0x28c473987270e52) (w 0xdc44538a491182 0x246400c888b11b2 0x249c34c89250d3a 0x37fc3198a9886e3))) (q (q (w 0x240c3f48c611182 0x128c256836506f6 0xd0c20c89e107b2 0x249434e8919123a) (w 0x3a22ecc7230d32 0x240c13882750152 0x128c25685eb180a 0x191c324891f0bea)) (q (w 0x1a7448c888b1cbe 0xc5c72a8699124a 0x7943e188310fd2 0x27440df81e703a6) (w 0x1c8c3c485d91492 0x6444588d906e2 0x249c34e89190d32 0x1bc470c40199242))))) (q (q (q (q (w 0x2c410e43718d6a 0xe822ecc9c9016e 0x1a44319827d1be2 0x112c2008a751482) (w 0x240c2568cf90926 0x2a0c2ec82d7010e 0x1a7448c891d04ae 0x249c46085c3052a)) (q (w 0x1766445892114fa 0x240c3e180ab1b31 0x1afe25184ad0972 0x1bbc225845917f9) (w 0x17f43138a5914ea 0x19242d7857b0af2 0x39c435f880d0c96 0x23bc2e185d7122e))) (q (q (w 0x1a6449288c11236 0x102a35fc69d1232 0x283c35f440b895a 0xf64394872b152e) (w 0x1a6448c8a491cde 0x222c2ec89270d3a 0x248453e801911b2 0x29404f821c8bb3)) (q (w 0x12e448187c31b32 0x386235fc4a3095a 0x1bfc37e87831cc2 0x17f429b84750e72) (w 0x19242d885af0bfe 0x1cac54b8a0f0c96 0xa6452e46fd8e52 0xd94736821d0ee7)))) (q (q (q (w 0x1bf41eb83d90756 0x230448b86bf1812 0x246c47785c30bae 0x106434c89251242) (w 0x268434e89190686 0x240c20f821c8833 0x8dc20685f100a6 0xaa456382c90022)) (q (w 0x1e0c3778971055e 0x11d461386ff14b2 0x17d42fe85370aee 0x192c32485b10b5e) (w 0x29f44d0891b11de 0x28c448b85d71242 0x1cac54b8a0f0d7e 0x230448b8e730e52))) (q (q (w 0x1a7448c89210b86 0x10645248699124a 0x23642ec89270d32 0x29455144198032) (w 0x1afe04f8ba08bb3 0x240c3e18e6d043a 0x12b425c85c30fd2 0xd94524837b0946)) (q (w 0x23045188e7313c2 0x1a7434c8919124a 0x1c8c00c88d9124e 0x6e200cc9210832) (w 0x1d944814419814e 0x2e942ee8405046e 0x18a210ac5f7042a 0xa5c16d440588ea)))))) (q (q (q (q (q (w 0x16bc29b840488eb 0x283c10a86810c8a 0x1cac4bf8997152e 0x23bc39187270e52) (w 0x292473a85f71236 0x93412484ad123e 0xef4055885f1206 0xb5c16d83ab0782)) (q (w 0x39bc46082951a22 0x2494493869d1232 0x222c17882e11cee 0x6417b87c305da) (w 0x2a4200cc92111b2 0x2c416d4215813a 0x1bf666884228c53 0x6239fc73f0819))) (q (q (w 0x117c72540199cc6 0x1e0e2518b928ecb 0x2dc406c25505b9 0x2036707880c9117) (w 0x225a453c15d1575 0x11645c9491988b6 0x6600c8e649237 0x321a48ec3df1bf1)) (q (w 0x7b61db815f03da 0x18824ccc24d1b25 0x18b63168a0788aa 0xb72518c2f719d9) (w 0x16046284a49810e 0x4643574a5d87f2 0x2a662598e049523 0x2a4255fc4ad1351)))) (q (q (q (w 0x1c341674a91822a 0x2f664e982ca9713 0x189457480650871 0x2ff6146862097bb) (w 0x2ffe15982bd0c41 0x86a267c4cf09a5 0x325c1ad8da71b02 0xa045d544d384ae)) (q (w 0x8dc08383609757 0x31460318bfe9813 0x2bb26c2c36f1005 0xeac3d34aed85d6) (w 0x1e9e2d883a50ede 0x5e24d9c9b30b61 0x58c0c441798526 0x375e20085f09b27))) (q (q (w 0xe8c1d482b50799 0xc36e815a856b 0x6ac4e982ce82b7 0x274e25180e48dbb) (w 0x3326fcc0b705b9 0xfb42894035806a 0xb7403840cd87d2 0x35f605b8d7c9bff)) (q (w 0xdac179c2f307b1 0xec637683b09c0b 0x1882376c0b115f9 0x10c0a746358c6a) (w 0x37ee14a8dfa9c33 0x2d82722c2371391 0x3956201852d0952 0xb7a72fc2910c69))))) (q (q (q (q (w 0x36e46204e61816e 0x12b43e84e6392da 0x17c269dcd3b0f82 0x1c541a54e658c1a) (w 0xe9416083328e2b 0x141628286729ccf 0x39a61b6811315f1 0x209a735c2fb05b5)) (q (w 0x31bc3ef4db59b6a 0x2c343f14c6f9596 0x8dc6eb4b0d9596 0x39be430815a9baf) (w 0x444739c0990355 0x38c60048e309ceb 0x1872308c61107fd 0x88261bcc3718a6))) (q (q (w 0xf5c1bc8377075e 0x1f3a110c2ed13a2 0x243a629c7d10c56 0x2345634e77895a) (w 0x18646084e7d85d6 0xbb45ce4c1180d2 0x39fe147821a973b 0xd6a740c45f0c41)) (q (w 0x1dac5bd4e83842e 0xbb45de476b9b0e 0x12b42d48d869d0b 0x3a1e11783248b53) (w 0x2742744c05f02e5 0xec2745cd871422 0x3a3619582a504ca 0x3a3e2bd85790e71)))) (q (q (q (w 0x1c5e167871713d1 0x3972748c45f1241 0x19fa6cac23f1b2a 0x29f42a94e938cb6) (w 0x3a5e25189ac9d2b 0x8dc74cc36506c1 0x3a7616683d91d37 0x3a7e48b811d1151)) (q (w 0xf6451aca351c81 0xa3c0c44ea183a6 0x29412d8d249d47 0x25aa692c037024a) (w 0x37c47154ea593a2 0x5bc42d4e2b8012 0x38f60038e3c9d4f 0x662754c00502e9))) (q (q (w 0x3fc0cc4eab80fe 0x3f40a44ead8b12 0x3a0e10d8e829d5f 0x30f2758c27506c1) (w 0x10842f84c3d8712 0x31ce5078c729d67 0xd3a284c5290a11 0x18f43104ab99572)) (q (w 0x18bc1624eb5953e 0x1ec275bc07d0522 0x1a0275cc1df03ce 0x345a75dc36f0a5e) (w 0x207275ec3bf0776 0xdbc49a4d859b0a 0x22941b789129d7f 0x158c1b78dda9d83))))))) (q (q (q (q (q (q (w 0x2400387369d87 0xf241e38d009d8b 0x2400387349d8f 0xf2c15f81989d93) (w 0x3ac675881509d97 0x201a766c4dd0e61 0x58c4294ecf838e 0x3b4e1598e309da3)) (q (w 0x259276ac69b12c5 0x3b5e4ad89631bea 0x3b660e381d10f61 0x20fa76dc0290295) (w 0xb340d48e179c2e 0x210a76ec6c30dd2 0x10246f54edf8ab2 0x31f43d944098252))) (q (q (w 0x2644144c7d9db2 0xbbc3e04ed9917e 0x8fc5c44ee19222 0x112c59c4b898dca) (w 0xa1c3138a2c9dc7 0x3b960e18810945b 0x3b9e3fa81e511cd 0x3ba60e981cd0fc5)) (q (w 0x3bae0e981e50fb1 0x3bb6004800710c5 0x3bbe0e681c70fad 0x3bbc3ec81d90ff5) (w 0x3b264a88ec89ddf 0x3bc673a84ad16c5 0x244a779c40712b9 0x3bb277ac7e70a7e)))) (q (q (q (w 0x14fc4684eed925a 0x1f2e3e58e3c9def 0x25b271ec5f711c5 0x1f8277cc7f90a7e) (w 0x14c44934ef79dee 0x12b44c54efb8ff2 0x169c2d685af1dea 0x7440f187d89317)) (q (w 0x1ecc0e687ae9dfb 0x2343e24efd9dfa 0x57c1d24eff920a 0xd7412d81349e03) (w 0xf9a781cb9f06b6 0x2e145a94f058616 0x1d543b786e90222 0x25aa5c2c5b10ec6))) (q (q (w 0x73448a8ef10d52 0x2e4c02f8a1c9de3 0x259c22c8d990ae6 0x2e160e68b850946) (w 0x11640aa80870871 0x1ba44b38b530356 0x2e142bb85ad0ede 0x210c0e681111de2)) (q (w 0x1a7c29888c312b2 0x2e162988ef092b3 0x3bc62e78df11e05 0x269410284a30bb1) (w 0x59c0b783e7043a 0xed45028bff02aa 0x81622c85a71de2 0xe844d287830435))))) (q (q (q (q (w 0x2814148815502de 0x8141be83db1bde 0x259c22c886b0b86 0x4ec1638b850d52) (w 0x444298850b039a 0x81634f893712b2 0x170a3c1c4a31691 0x23324acc22b1b52)) (q (w 0x142c5c286a910d6 0x230c102838312b2 0x383c57349598d3e 0x170c70f8135083e) (w 0x259c116822910d6 0xe0c285813b0d52 0x25641028b85126e 0xb458842058d3e))) (q (q (w 0x3b824acc3610a4e 0x2af469d82cd0926 0xd842f38526970b 0x3b8663585248bcf) (w 0x9ba778c02504dd 0xfe42b24f03814a 0x3c26098821c9e0f 0x2452785c4a31449)) (q (w 0x33ba786c5b1095a 0x269c7704f0f8132 0x367424f4ee18836 0x2c7c48c8a249e23) (w 0x313463589bf1b3a 0x371c2eb841b134e 0x269e2eb8ee09233 0x1494605802d1969)))) (q (q (q (w 0x31ae1158da8963f 0x26ce04c84ad1365 0x37a265ac9231206 0x1a242f74da98646) (w 0xa3c53584210ebe 0x37a61d183a506a2 0x2a541d98437044d 0x5bc49b44378646)) (q (w 0x3c246f78a05152b 0x297c14c8e109dc3 0x3b846e38357042e 0x85a708c131086e) (w 0xd5c43f83b514be 0x384411a8da91b8e 0x333a6d4c131058e 0x179a708ca051bde))) (q (q (w 0x19c3128b55191a 0xc8c14c8e1102de 0xd741b0825b042e 0x387c2e885e88bcf) (w 0x2e141438b3d0802 0x3b7453e82cf02aa 0x16c43b787630d86 0xd8411b8abd1a76)) (q (w 0x5bc6698636970b 0xa3c03d8b3d058a 0x2e1443f83b50616 0x96c10b85e7046a) (w 0x169c1ae83610646 0x281411a8de880f7 0x1dbc37481a902aa 0x2644b584ad0b62)))))) (q (q (q (q (q (w 0xdf41ed887f122a 0x1a9400c8da900f6 0x73410288d30d52 0x17c708407b8276) (w 0x10dc22e8299162e 0x246409882351e12 0x2d24273430b8032 0x149411a84f9133a)) (q (w 0x6420d89a716da 0x169c352807b0616 0x1aa446982050276 0xa4456f822480f7) (w 0x39fc1d2430b940a 0x269473b896a8bcf 0xed418585e702aa 0x179e083832310fe))) (q (q (w 0x2e7c1ed8a5f1439 0x41c65a81310bce 0x170c4698205039a 0x179e16386a900f6) (w 0x2816502856d1105 0x159427383f312ce 0x21fc016852509f2 0xd844ac832304c2)) (q (w 0x170c09d85a7173e 0x397c4414adf858e 0x25ac787844b12ce 0x2b7c1be891510fe) (w 0x7342f380190d4a 0x1ec2e188d3040a 0xc8c43f45e78d52 0x4c4185896695bf)))) (q (q (q (w 0xd847788260967b 0x2e7c56f8231167a 0x11642734b6d8b86 0xa446518b310c4a) (w 0x21fc59e89670616 0x179c00c8b6d06fa 0x814163807b0b86 0x26448a407b91a6)) (q (w 0x1dbc37481ab0617 0x179e4b5837d9e1a 0xa645128aa10c41 0x179c657823508ba) (w 0x387c08381310446 0xe0c116822904a2 0x2db63b28966967b 0x41c6998a6b126e))) (q (q (w 0xe0c11682290bce 0x1aa41028019167a 0x179e0e688d300f6 0x259c6ec82990445) (w 0x2e162e182290262 0x24dc4b3845b1c95 0x179c5c28d3314d6 0xe0c3548019167a)) (q (w 0x73403d8229045a 0x3be203dc8d3040a 0x1ee03d813b0d4a 0x1892102c41b0a49) (w 0x1c58a43838532 0x1c10b45e78f32 0x10ec2b24b3d8012 0x19c25c2c5210a4e))))) (q (q (q (q (w 0x1ea57acaf51bc6 0x1d8a03dc8430d3e 0x197e25685b10cbe 0x2d0203dc69f00f5) (w 0x192a5a0c02b0a32 0x32362fb84b905de 0x149c1b0841d04c1 0x315265ac12912b2)) (q (w 0x1a7c4694cd388b2 0x378e177864c9b53 0x1fe26f4c6a512d9 0x9f42f5407b80f6) (w 0x2a547084e4b84a2 0x39b421b8e830532 0x36a403d86a9070a 0x33640c3443792ce))) (q (q (w 0x2a5649b8967184e 0x8b470f81291d06 0x36a473684370452 0x189221bc07b070a) (w 0x27c41654cd98432 0x384640a8ec493e3 0x398c48a8e950ec5 0x39de33a89610faa)) (q (w 0xfe422a8bcb12ed 0x3a5614c8e829cff 0x3b1611486031bb2 0x281473b8cb50031) (w 0x21fc148807317ea 0x1aa41c28b9f0646 0x10dc4b389370b86 0xb1c6d48de900f6)))) (q (q (q (w 0x32d61da8f04940b 0x2814191820110fe 0x170c4b38ec5173e 0x36a416384370d52) (w 0x1f52502c07b070a 0x2e7a6f4ca0503a2 0x36a40df8cb515be 0x3b144b34adf858e)) (q (w 0x10dc2e186a915be 0x1ec1c28a051bd2 0x1a7c421869f1b52 0xe1622d8e8280f7) (w 0x10de251849f1a75 0x3382502c09b1961 0xb0a56fce8304b6 0xb0e31c8637090a))) (q (q (w 0x6f231bc12b17bd 0xb1c72b4639815e 0x32d60918e2c9963 0x229a6f4c3c31d8d) (w 0xc3475b48a783d6 0x18062e586009c5b 0x39ba202c5cd0809 0x73c7264e5791e2)) (q (w 0x1b60ea806c9c9b 0x38b2501c1f31405 0x2a544694e2d877e 0x39be5f28e7e952b) (w 0x337273bc4af0921 0x350c0dd4e7f80c6 0x3a544b34d43836e 0x234c1ef8cbf074a)))))))))) (q (q (q (q (q (w 0x4ac10c43df80f6 0x13ec1fc8462997f 0x24da231caa909ca 0x1ec46983df02da) (w 0x32fc6b443df87c6 0x6e40db80231cfe 0x234c1ef893702da 0x35446d64aa980f6)) (q (w 0x3a5609781b102da 0x4bc46983df1a85 0x38c203dc07b1552 0x1a7c03d43df856e) (w 0xbbc2fb864c80f7 0xe161c285729553 0x20ea159c2b3053d 0x1d3472e4d439c46))) (q (q (w 0x3ade45388669c47 0x20cc3e281c90fd5 0x210c0e0881e9d8b 0x282e1db8a0a9d8f) (w 0x1fca066c0cd11dd 0x29ba76ec9210a6a 0x95c6e34a6f8492 0x230429788c49dc3)) (q (w 0xed414a8dd89de3 0x1f1c77288349e0b 0x14bc4934ee598fa 0x10045ea4f0d928a) (w 0x3c4e6a3881097ab 0x3c5629f84b90f5d 0x32bc4d382771231 0x1ec4a24277989a)))) (q (q (q (w 0x14bc4a0407b913a 0x234244ec9691246 0x12b45b049199de2 0x31366e488be934f) (w 0x1ea6e4c1d10b41 0x3a0a03dc69f0d56 0xf8c406891d0526 0x38541f343e387ca)) (q (w 0xf8c4b38f05052a 0x1a7c354807b0b86 0x20366c0813487c7 0x259a48ec28b1c61) (w 0xf8c1f083db1bc2 0x33fa1f1c07b0d3e 0x95c1ad84d30646 0x36f41458e5a9de3))) (q (q (w 0x173c77883e107b6 0x1ec35483e30ee2 0x189c4f7407b9b52 0xf8604e847487b7) (w 0x39721f1c2191bb1 0xdec5214475895a 0x214c39a87db13df 0x3bac4154dbd8e66)) (q (w 0x9d41304dd99dd2 0x78e0f187bc84eb 0x396e1648e85059d 0x265c4e88e3d0d01) (w 0x16c43b787670e5a 0x347c0f38d4e9d0b 0x3bc60f287da9a9f 0x353c0dc81691a42))))) (q (q (q (w 0x1f82782cdd9037e 0x1ab278bc8bb03ca 0x6ea78cc07b0b4e 0x3c6e0df81211a9e) (w 0x2dd278ec12914d5 0x27c6ee4b75814e 0xe941e08e2a9e3f 0xf0c0bc88529e43)) (q (w 0x3c9678d8f049e47 0x126a793c29911c9 0x15cc28d8a4d098a 0x126e04f845b0aea) (w 0x1882794c16f11b5 0x3c9c613845f0d2a 0x3ca442988db11ca 0x6540a7469590a6))) (q (q (w 0x116c2ca8573133e 0x38661c48e18832b 0x38ae790828f1c55 0x20ac0e38ed1100d) (w 0x1ec34a4ed19a42 0xdec3d746959e32 0x3c862fb8a431bc6 0x1fc44db837b1d09)) (q (w 0xdec72649b79e42 0x3c843f887cd1076 0x3c8637081aa9c9b 0xbb4256809913c2) (w 0x1e4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(3,1026919682631073927),(4,1026919682631073931),(5,79174099320848),(7,1188999232510689289),(9,827042477460455760500823244872),(12,1753174),(25,12215115830),(26,370271081356612996638333846223948859146246),(31,65289410570967669760229511),(35,954875282531164297),(37,515043509127709532471063355532),(40,11143175519600959127590),(41,6774572421017909044438524787998786),(46,918845935957803149),(54,3166841946425577600608726120151796729356886022),(56,1425454),(57,129207784546474),(59,1058448728715903115),(61,16644579511),(93,62871780463815627174445190),(96,927837191354318991),(97,4464548965583463874585),(102,188030850195478),(120,279803768724178316658479456278),(121,1058448728716075162),(122,123615100178952994481725446),(123,990912328102273181),(124,936862535503962251),(133,931034277164804046744938274886),(153,7969961829223346978968),(155,963870386017198219),(158,1080994218401956011),(163,4401815256244570643064535781703824),(173,19948530528354027813552134),(188,846779546028187787),(195,1058466323049701515),(196,68915671624569631903293594),(202,2821354641524733338524108887234545064495636616),(210,299598114081900267279946555406),(241,7084198295981418356761),(246,106115422740637),(258,1040450275608486038),(262,9262120995),(266,842269899086766219),(267,11208310918),(268,11476746374),(269,12013617286),(270,15234842758),(272,67132504457827065467285634022837059613),(273,11342528646),(274,11610964102),(275,12147835014),(282,1917155),(285,2089335797133173826439968242941962),(288,981902930159517831),(289,1058449279075721355),(290,10847144907794660253702),(291,10847144912192706764806),(302,819750800968704134),(303,1035927981531660455),(304,1035923583082487942),(307,1013431426086068363),(311,8412683685340961161351),(314,1035923583015133318),(315,9150666051479267893455),(317,4868293345967603203088656224075916),(322,70124486732194071539032209),(324,163830185680906),(333,837765199746654346),(334,1053944579064430763),(335,1053937981860438154),(336,8633913992245169733770),(345,1053939631262097546),(346,76169411027718040785748122),(353,76171182140358783877128334),(362,788223404620783751),(377,11806208971938969419793),(383,1040437628540108969),(389,1135020358949396495),(394,1080969475564880016),(395,87421443252359),(402,12215287987),(403,12483723443),(407,127243722429311588778786836),(409,9298023808193931870364),(411,136355885252787),(436,123617129618052973334986786),(440,411078048925814595148352666896638757109794),(446,5111677285572139992314147481313302),(449,1058470170803527819),(450,66499000685055179610079366),(451,1121502422369616022),(467,1058469622188785869),(472,30225396227354094496661532),(493,1058442681200500845),(495,1067478468093370536),(496,1058442681200550027),(497,76171182131347187381125254),(504,14499591248083033849922),(514,4021809089018348453932),(516,534855084556336815274632355976),(517,18777373921608664497711995048570707974),(518,12027736550504451858438),(524,788217906391629969),(529,8523413693231168536710),(531,8486466158039661658246),(533,12322780866295170981919),(539,8855328947281171587153),(540,8412701699742960402574),(542,128107534688406),(551,181424519471114),(561,8634062632476034154634),(567,139100435710006),(570,100949475365906288218857486),(572,127008761258150),(589,5132014196578408406846446394024075),(606,1085492868750647503),(608,1026944424327389391),(609,1085481323207401670),(614,1026944424327389329),(615,1085492868750647441),(617,1040432681274704047),(630,100949106358957323512569887),(631,1445681871819456526),(635,71032915212461105579409543),(642,9298262516566905512115),(643,26599578080260235488075790),(644,9003002017000365129817),(655,29319845686869884500394006),(673,1121521666105204940),(676,9187505493132153921738),(681,100949106403997718168330257),(683,1121521666105114777),(684,1135030261868929055),(685,1026944424662892697),(686,125359158403281),(688,1117015867454570648),(689,819754099772031030),(693,76473192009122789901680778),(702,30226576963107594317611036),(712,1139536065151606984),(714,1139531116141191322),(717,1139536064882999453),(718,2744641),(719,1135030266232520860),(720,12987016787981636993041),(721,1135028616763613340),(724,34155991763780352463994912),(725,16926990841650492131713038),(732,8302030240298048897163),(736,1058442130840871051),(737,1884387),(738,136355885244595),(740,129757607059595),(746,931039717331005828323848421448),(748,1040445877024596103),(751,31435871654542306642878486),(755,569521333595312034896233693334),(758,8560329705973861367943),(764,2454431560583041301546289728946210),(765,1053937981860438171),(768,297137347494716228791800496162),(769,100616656593031),(770,1135044010932306022),(776,9187528012779088347305),(777,1117024664621465768),(778,1117024664621220008),(785,8670987648569556943002),(788,932341891634380939),(790,1085496717511073962),(794,1058458625931321514),(795,824246703410520199),(796,932332544376094859),(797,1080994218401956012),(798,1135039063399170220),(800,1860102650487038022),(806,34155991763778151360233489),(814,11437508292489815449622),(815,279805884750272099218117746720),(823,138555110105268),(824,136355885252788),(825,9298262511619103187123),(828,111225640025567413313937456),(836,131957033476281),(842,74962256095536134042165312),(855,14351864145614343323654),(856,936862532081139847),(857,14499438098204019736582),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,279805884750272098667825020966),(863,1058460275534078091),(864,3514655),(865,3547439),(866,750248187656341085507639566350),(867,1026944424931295389),(868,122105197422654854925770786),(869,3350793),(870,102816485294234),(871,3481873),(872,3514641),(873,3547409),(874,2271889873848535090615370251567138),(875,3350805),(876,3449113),(877,3547417),(878,14206428078128464511811598),(879,3416349),(880,3383583),(883,9150593972441799458873),(884,3547423),(885,14647165183078376472610),(886,932341341543014539),(887,3187015),(888,3186983),(889,3186987),(890,56826413437437686706446470),(891,14647165200672710262850),(894,8523413693231168536719),(895,14942313105852063088706),(898,74962256293718159898493070),(899,10551974489564368805902),(902,3481903),(904,26599578134329822517215302),(905,9262121027),(906,1589801458478759958),(907,299601136580997818180438376462),(908,15033229408),(909,29319845722928921511723030),(910,3547447),(911,65893947393870761792094364),(912,9262121061),(918,3547457),(919,86870680715294),(920,2028448957264014187361744988487686),(921,126453099315302),(922,131950657454192),(923,85771169087516),(924,15052993570294320398402),(925,136348703965304),(927,15053002578592818323462),(928,3187019),(931,15704604806),(932,3023183),(934,3481935),(935,3514703),(937,3579064710499651502097),(938,3383639),(939,1544788004676763680),(941,986391685037965469),(943,1040450275608019079),(944,118211594469399),(946,1058472370967634059),(949,34156139369260889183739936),(950,914318695958003851),(952,9150666051479267631279),(953,1058466321573306507),(954,299615645646426784365235789894),(955,2941263),(956,14832787611),(959,100617059360906),(961,1058466322848464977),(963,13356032138),(965,1013413282802032797),(966,279805883864684250897179738129),(967,36574286124867380446691360),(970,3383667),(971,3416435),(972,1026919683100868776),(974,1896081971361808440),(975,8633918497494601515146),(979,3793231542043442518445876608106528),(980,1445717610041311280),(981,101167351906343),(982,716158662750707862),(986,4464634531228745654297),(987,34156139337730741036646417),(997,810742502202146832),(1005,83572145831960),(1006,8412683683694915084441),(1023,24181431311140196295327758),(1030,7895999193299977175191),(1041,23879015370781403396653070),(1042,8296213655892576140887563882962958),(1058,12685066419),(1059,842273197890289818),(1061,100064820248630),(1063,12483379334),(1065,105562378387520),(1067,1121523315976560841),(1069,113258959781966),(1070,8670960626971927077021),(1071,963869287847886934),(1073,14630862982),(1075,123154564431968),(1077,76171182131347190535864527),(1078,15369060486),(1079,1022417731398590602),(1081,15680241428789941633041),(1083,66498742218954119836795020),(1085,1117024664621220025),(1087,138550546104488),(1089,76171182131347189529133243),(1092,13577348635934461657136),(1093,932345739992227975),(1094,824246703410585742),(1095,720663361889624199),(1096,102816552403098),(1097,36574286196931021798768688),(1098,1117024664621359281),(1099,11208417418),(1100,968361341394993287),(1101,8671010166567827783815),(1102,9150666047630171045977),(1107,87421711687819),(1164,1117015867253014617),(1165,1058466322915647623),(1166,8412557569709665771688),(1196,69521167673662056447795350),(1207,8264925050529462878257),(1208,200118431744044),(1209,864786795631353905),(1210,12322934001327489499206),(1211,990912328907784394),(1212,113813011112078),(1213,123707272855606),(1214,11142049619144025038865),(1215,3383655),(1216,2629919),(1217,1445673074652561430),(1218,8670983144970466771151),(1219,2629935),(1220,1292568831210160160),(1221,871584749913088801011032358944),(1222,6420237140058287759494),(1223,1058459725644046478),(1224,1950094376537817120),(1225,1292568830941724704),(1226,121508920557632),(1227,3449209),(1228,1121523315976298665),(1229,972895730904776839),(1230,9150593986187708997784),(1231,1026940026482163865),(1232,3383599),(1233,3088671),(1234,29319698112917294823981078),(1235,279803768576640410460558196758),(1236,299615645461932312132019552281),(1237,36574286124865180886564896),(1238,12986944725439260139551),(1239,13872496542763753201752),(1240,2892063),(1241,279803768576604364068803043350),(1242,29319661219450040407744537),(1243,2676402515505797222031713990586369944966258720),(1244,8855148803293056737310),(1245,87971601793159),(1246,1058466873409683663),(1247,74962256293719262832951494),(1248,1026940026280878283),(1249,8412692695292820635790),(1250,1508768004556062768),(1251,1026937277300465809),(1252,1058448728514674830),(1253,32946918275615548856664098),(1254,11142297321521979711530),(1255,3023151),(1256,11806425149669892284448),(1257,6493907013966452818001),(1258,123616834470152191827386402),(1259,1058439931279818782),(1260,12987016787981636935697),(1261,1040450275608043655),(1262,1040440377856114857),(1263,1008911880251637793),(1264,1020099166546597742856454406176),(1265,1044962120431952007),(1266,981898531575742550),(1267,968374535870169230),(1268,11437526296992653131814),(1269,109962371203209),(1270,118211527385238),(1271,299615645461891771488432029721),(1272,14508844018487257410519054),(1273,111610899841052),(1274,8523422700980246069390),(1275,1044962122311065775),(1276,1139543212648317130),(1277,15100739608),(1278,19647258394216945615552526),(1279,12684861504),(1280,968361891486449817),(1281,968380033428299918),(1282,986376289995858059),(1283,1062978719374221482),(1284,117657006293078),(1285,986394433816969373),(1286,55314591967526261657600136),(1287,3514721),(1288,2892097),(1289,24181431311148993462222862),(1290,3449143),(1291,1292586425543950368),(1292,66196326350660617758793871),(1293,10537361542),(1294,16912564358),(1295,837756952402681990),(1296,34156139261156903793066016),(1297,8412728729038447321295),(1298,1040449725382910154),(1299,15100788766),(1300,981872139538841678),(1301,1445681871819423758),(1302,71635164107590728847581198),(1303,3383607),(1304,13577312602188029632529),(1305,1445722008624758840),(1306,11843201539279130247199),(1307,19647073926779507122053142),(1308,2810167),(1309,1292563883072208918),(1310,3449175),(1311,2810143),(1312,1044962120432017583),(1313,299615645461891771489036132384),(1314,1292563883072307222),(1315,1292563332980850710),(1316,96768768655375),(1317,1040432131183337622),(1318,1139536064883155144),(1319,9150593984536427307062),(1320,2892119),(1321,932347937941610635),(1322,15100985398),(1323,1135013221050490926),(1324,14315123807345938333762),(1325,788217906391629963),(1326,1013430327044595917),(1327,103366643826827),(1328,1139516821147566234),(1329,2892079),(1330,29319845722916825407553568),(1331,986391133402873998),(1332,864778549226750016),(1333,100615381401734),(1334,102815008776326),(1335,8670811988390934077609),(1336,16980066416),(1337,842269348257251467),(1338,1062978718233223343),(1339,932341340804694166),(1340,9334917280946644517008),(1341,19647258394225192422604814),(1342,3383631),(1343,2892111),(1344,29319698112943135964528654),(1345,1040432130981970062),(1346,2744607),(1347,510087517066008461280727531546),(1348,13208413754460270542886),(1349,19647110820264355939139598),(1350,1067478470241165512),(1351,116560246309013),(1352,117570471175457090184601610),(1353,14508844000472858901004302),(1354,16913186955),(1355,3481969),(1356,153824247165813226898073070772647151149090),(1357,30225064149931420949954570),(1358,1058456975791464618),(1359,129206173802669),(1360,1135039063399211180),(1361,1040445877024571527),(1362,11806208971939372072977),(1363,968361341596418201),(1364,299615645461932316529462083601),(1365,64987400553562886739443847),(1366,76170480961397262013268129),(1367,8412701704141611303112),(1368,968387732895285383),(1369,65289669010057027776749704),(1370,986403780672577675),(1371,102816753819802),(1372,16624574905800796888285198),(1373,720663361889640587),(1374,927828394320977935),(1375,299615645461932311582263738393),(1376,1693419986251063352),(1377,842260551895736336),(1378,13872496542762679066649),(1379,19647258394225192691040270),(1380,9298167940976341516444),(1381,1116976274834137143),(1382,10551929453568162258958),(1383,990912328639144095),(1384,972895731106103367),(1385,1589806406348177440),(1386,13872496542762075086873),(1387,1062978719844098255),(1388,13208332681418425950255),(1389,932333094467453063),(1390,16443424979),(1391,1040432681274564746),(1392,129207784136843),(1393,129207784259693),(1394,11806425149670160719904),(1395,1058466322848465038),(1396,129207784038539),(1397,299601136617913825975664427040),(1398,96718529974000387191210001),(1399,1139543212648317098),(1400,7084261359569871495198),(1401,9335079442422691348680),(1402,1117027412192166038),(1403,279794095952431733781381193750),(1404,19647258430258388293386262),(1405,103915594293390),(1406,96218677321870),(1407,932356186829086879),(1408,113810124955694),(1409,1058466323049865370),(1410,1693481561116835896),(1411,1080959577744744497),(1412,1080943079768596527),(1413,3023191),(1414,1116998270905163831),(1415,8486470663288824971407),(1416,8486470663288824971398),(1417,3449191),(1418,8486326530506415587462),(1419,1040449725315760270),(1420,1058469622188712090),(1421,114363102093451),(1422,1026944424931451080),(1423,69521204589657206820290710),(1424,118211594215559),(1425,8412710711340798935190),(1426,936862535503962271),(1427,118211594494102),(1428,8855301946026721869968),(1429,1013428127954157718),(1430,1026944424662982860),(1431,7084297404314104045593),(1432,968389382498336903),(1433,8080646800015419990166),(1434,1116998273120706712),(1435,13872496542762007986201),(1436,34155069322960886986653713),(1437,1139513521471725722),(1438,1026919682631073959),(1439,1013397337668722827),(1440,119310837670039),(1441,986376289995956366),(1442,1139539913039519898),(1443,8412683683694915035271),(1444,1058466322915647686),(1445,12986944727638752886809),(1446,6715263390866586460175),(1447,1292581477406097430),(1448,26599578134303431016529942),(1449,10551929440923711389721),(1450,15235342503),(1451,127007620407462),(1452,8634067138824709456076),(1453,16926990841650492131688462),(1454,36574286084320138514333728),(1455,11806208974138932191257),(1456,29319698144468883111936022),(1457,1292586425275514912),(1458,29319698112917294823981070),(1459,792729752825897095),(1460,9298240006267967332527),(1461,564565645462391544464620978314),(1462,1135033564632932491),(1463,1013413832088191132),(1464,1139539913509396685),(1465,1139539913509298381),(1466,788217356233130129),(1467,29319698112943136233275424),(1468,102815746965565),(1469,13577312604388730871887),(1470,1085494518957400233),(1471,12987052816778052313120),(1472,1058466873409224843),(1473,824251651682672790),(1474,74961665925842512922214550),(1475,1085463728873414798),(1476,10588894999310626013198),(1477,534854176828936409132123234440),(1478,87421510402081),(1479,118761685926023),(1480,113813011087441),(1481,114363102478471),(1482,127006881923177),(1483,34156139369260888311283782),(1484,8486475169637500305608),(1485,1058449279075868826),(1486,111225344855148633803726895),(1487,8486331036855090659496),(1488,1058460275534053515),(1489,10551929453568162258970),(1490,13208413754460270772294),(1491,824256049930616982),(1492,972895730502123655),(1493,1040455771153162409),(1494,1040457423172321486),(1495,16174727222),(1496,61146942257473754413815136910865662018),(1497,36574286156395326617550880),(1498,11437373169657520209951),(1499,73752592536779443454320793),(1500,1026942225773822109),(1501,869297544366366874),(1502,7600923336362504347663),(1503,1040450275608510671),(1504,26599578134303431016529945),(1505,10551893412126692425745),(1506,1504311682318065678),(1507,96718234826095207838384153),(1508,1040449725516931207),(1509,9298240006267967611082),(1510,129207783759947),(1511,129208052957354),(1512,1040450275608092807),(1513,9298240006267967471818),(1514,118761684787223),(1515,12618009843415447429145),(1516,1292559484488859662),(1517,96768768688283),(1518,71032804635591001771688075),(1519,720663361621205127),(1520,990912328102273183),(1521,1396180209673625622),(1522,1085496717980950733),(1523,139100435644470),(1524,1058460275534569670),(1525,9335038892430100390027),(1526,1058449279075696779),(1527,932345738918355079),(1528,120410079993883),(1529,120960976576587),(1530,76171182131347190535807180),(1531,34155991687204313848217632),(1532,544757697290793403921059741836),(1533,118211594018951),(1534,1062978718233125037),(1535,129206173704365),(1536,972895731106177177),(1537,11806461196059701379097),(1538,8560329705972183711912),(1539,1117015867454570701),(1540,101167350997015),(1541,102266863665302),(1542,1661881594719895584),(1543,1044962121573015718),(1544,130305953980587),(1545,1040433780786192519),(1546,846779546028163211),(1547,16711598134),(1548,62871706699349633019265160),(1549,1013428126947156118),(1550,932356186829086859),(1551,118761685434439),(1552,1445708812874612768),(1553,29319845722916825407619104),(1554,1441253589946597408),(1555,1058466873409495179),(1556,76473229046739320408719499),(1557,9335110967618539176075),(1558,1139539913039372427),(1559,827009236169709322316370542671),(1560,34156139369260888915304480),(1561,12214255646),(1562,1040450275608289415),(1563,76473229087284912872612040),(1564,846779546498138282),(1565,3579060207452397232153),(1566,65288746528717261354746001),(1567,129758144544970),(1568,12987052816778589241376),(1569,10551785325185745502233),(1570,8412701700842472407194),(1571,8670879544584166523034),(1572,53199119357155448965939336),(1573,12214599734),(1574,4178636926202813139085402797506582),(1575,1058466323519676623),(1576,1058443230822129803),(1577,1139541007517220880),(1578,8670987639222433071242),(1579,113809185431598),(1580,1139528365683449910),(1581,1103511116020621519),(1582,990912328907743437),(1583,8412701696994047139994),(1584,1058470171206344843),(1585,76473708738656327737770163),(1586,12953501750),(1587,1044962121035997319),(1588,14631510227),(1589,1040433780853498025),(1590,1085463728604979342),(1591,1116992773347090489),(1592,1044962122311000233),(1593,1932165742687092768),(1594,6899902026121131114550),(1595,71032730812578761746538634),(1596,29319698112943136232964110),(1597,1040428282691272873),(1598,711654512695975969),(1599,7933036814230610911367),(1600,968388282986668167),(1601,9335079442422691332250),(1602,972895730300936330),(1603,846779545021571226),(1604,9298023808193931911324),(1605,6899906535768877908119),(1606,111225640025575111036100625),(1607,1121496924475826326),(1608,1896081971361939512),(1609,16616688737389691836617105506075492358),(1610,842273197621723275),(1611,1040432681274695830),(1612,96216798019718),(1613,67707852650140067815456912),(1614,981902926938300554),(1615,8523413684433464967302),(1616,981868288160571425),(1617,968391031765778567),(1618,67707557569739948162424879),(1619,1040445877024710791),(1620,869297544634908826),(1621,1135039063399309484),(1622,1040450824424702118),(1623,1040455773166624934),(1624,1080969473349263407),(1625,1058470171944542378),(1626,968361341193633816),(1627,119861197455510),(1628,129206173147179),(1629,129204025663563),(1630,11031603344631304355874),(1631,824252750724522122),(1632,1044962121573064870),(1633,1445686270402904102),(1634,584378731015244136284129812630),(1635,16174923854),(1636,8671005653620942553226),(1637,8744666513181148037259),(1638,76171182131347190535766170),(1639,76171182131347188388020378),(1640,127008760782983),(1641,71032730817082911062605962),(1642,1139531115805270173),(1643,1040455769877831815),(1644,1058470170803126406),(1645,120410886193306),(1646,8080637785668265918603),(1647,8080637788417044988043),(1648,828762947891486858),(1649,87421510402063),(1650,981872140210069642),(1651,788217906391654539),(1652,6899906536318566621334),(1653,56524034363536096271450254),(1654,13577312602188029493265),(1655,34155733468823776722681870),(1656,12617969311018801094687),(1657,1139539913509134509),(1658,1085496717980573866),(1659,26296202859679909463449614),(1660,12322934001327489499150),(1661,7600923311624432263215),(1662,8412584591307564245127),(1663,8412584591307698479279),(1664,102266662387880),(1665,986391134678106271),(1666,788217906391621767),(1667,8412526042313250930856),(1668,846779546498138266),(1669,6936818044912748806298),(1670,102816082649222),(1671,846779545692659851),(1672,846779546095444138),(1673,465521978694990563564387024926),(1674,56524108186547236784939142),(1675,810742502202261534),(1676,129758144544938),(1677,864790096045736000),(1678,824256600088977543),(1679,864787346394046528),(1680,7084391984856363483200),(1681,1116998273120755879),(1682,8523328107792261324935),(1683,8486466149785069477952),(1684,102816753819818),(1685,101716571013289),(1686,76473708738656327804879028),(1687,968374537145409671),(1688,9334894774494990540970),(1689,68915671629080378624622727),(1690,1139539913509036205),(1691,788217356300238983),(1692,842269349196808334),(1693,1080977169931051089),(1694,824254950485901447),(1695,1008893738108371040),(1696,1013397337601654926),(1697,8486430102296889712670),(1698,837770147750133895),(1699,9150287705671201398812),(1700,981868289771446361),(1701,1117012564556652633),(1702,1843386),(1703,7084337941660029427745),(1704,981902927475163271),(1705,968370137823658119),(1706,8080642281020750913695),(1707,968374535870038150),(1708,837756402579759239),(1709,968374535870095503),(1710,6936818038314403881103),(1711,986391685037899935),(1712,968383331963191431),(1713,981902926334255239),(1714,846779546699481242),(1715,846779544618786955),(1716,842266599142539398),(1717,842273197957398682),(1718,7600878270131204579382),(1719,435806883542358030672054009992),(1720,139101106602048),(1721,12885688384),(1722,1058470170803527855),(1723,127008962691278),(1724,1058456975657263213),(1725,36574175493945280184918033),(1726,1040445325188653191),(1727,56523923687580201645121566),(1728,96768768532615),(1729,1058466873409249419),(1730,9150404801458388541468),(1731,12987016787981905813536),(1732,13577348635934797389872),(1733,111225640025577860217970735),(1734,1139531114798727325),(1735,990912328639144093),(1736,1117024664621359272),(1737,68915671624569631903293579),(1738,255041945181199821217651351566),(1739,1121524412602171542),(1740,1058466322915647630),(1741,1013423729169260689),(1742,1117024664621293736),(1743,1044962118284271751),(1744,1117015863091470423),(1745,120406858768467),(1746,1117015867252736089),(1747,96768768655499),(1748,1581242),(1749,128104850071694),(1750,7932942225441410891910),(1751,255044967790932804960025493521),(1752,342314806319341578),(1753,8855364996965891448886),(1754,7600878300365559554063),(1755,8670996655768945770638),(1756,1135020365459497041),(1757,7600761199081552486428),(1758,39881505303171235429948014366371995680),(1759,981899631557959818),(1760,1135033563759697991),(1761,7084252339176946802713),(1762,96768768565387),(1763,9150666051479267508390),(1764,12987016787981636984849),(1765,106113476067358),(1766,1135043460975173737),(1767,936862535235526801),(1768,824246703410593945),(1769,828762948495466634),(1770,8265069165717538734161),(1771,127558851551271),(1772,864778000075071521),(1773,1116991675178483832),(1774,8671005660219421343883),(1775,16174809152),(1776,1058449279075877039),(1777,34155991763778151293124625),(1778,7600770212331275804806),(1779,68915893012529460567990440),(1780,139100905865373),(1781,968375087236792473),(1782,8412728729038313152669),(1783,124806650757288),(1784,8412557571359201657000),(1785,138554908500148),(1786,13872496542763753201720),(1787,124806315171975),(1788,932341891634348167),(1789,8670811983992216232071),(1790,846779545021571229),(1791,96768164479022),(1792,896317493198766215),(1793,68915671629080378624761991),(1794,11806208971389213605905),(1795,118210788769881),(1796,102815746203699),(1797,8523220017004298854539),(1798,846779546699481258),(1799,101167351849095),(1800,810742502202245148),(1801,8670987630975357599883),(1802,9298240006267967250602),(1803,8855148803289835233310),(1804,65288746528713412862705809),(1805,139098824900638),(1806,1040432681274720431),(1807,69823878640316744065187990),(1808,968375087236694151),(1809,15680196381248863199246),(1810,869298644481982494),(1811,8671010152272834715817),(1812,8375664084311025746090),(1813,76472970648196653763477643),(1814,8892389092256384262289),(1815,128654941454504),(1816,1026919682631098536),(1817,8486430115490425069607),(1818,1139516821147631786),(1819,8265069139324829949967),(1820,963872585443115031),(1821,1008885483583037465),(1822,8486367031562886520896),(1823,1035926881885814886),(1824,11437373169657520111647),(1825,3367548648892260790728930442054176270729756678),(1826,1058448728514478119),(1827,23878056036510077672480790),(1828,1139539913039011979),(1829,1040455771018895529),(1830,2564800781545168580897489120350683604126531606),(1831,299615645646426766220542205984),(1832,1612352995009028134),(1833,113652235457524654890483750),(1834,3579060206902842753046),(1835,8042906531771545894918),(1836,8855301948225745174700),(1837,747778050492341194612722188326),(1838,12322888959833724805134),(1839,1058458625931436205),(1840,932341341542989959),(1841,871585959134056316421513338912),(1842,1121523314097201318),(1843,623993415739035821180246524058),(1844,26296534923593984359268377),(1845,788225053955334286),(1846,1040432681274515591),(1847,9298217483321558614221),(1848,9335110967618539217053),(1849,10551893420373096783894),(1850,86441406191725022686732313),(1851,12322861933837510909966),(1852,1058470171944239243),(1853,129207784005741),(1854,23878683284360327426474001),(1855,8080637777419714027659),(1856,1062978719373934731),(1857,101167351808134),(1858,38219199401075877707236701706165542944),(1859,12215279789),(1860,981871590655615119),(1861,279803768724178326555694850080),(1862,30225396249871542810591260),(1863,123314123386407213708361757),(1864,986405979762548822),(1865,1693419986250825779),(1866,64986662710820437348311195),(1867,12987449133545864831007),(1868,100616455241785),(1869,100615380738087),(1870,6491118844266153468700924303376398),(1871,981902378725007383),(1872,240186664156269352916145717279),(1873,564557181948487935350663233675),(1874,96723363809083132045811744),(1875,8080601748622762098766),(1876,981886983952621703),(1877,66498483964537087903039633),(1878,66196547657538609962229900),(1879,55617266144289887205113992),(1880,65288783485260751829147798),(1881,1044962121572728967),(1882,76171182131335094766903466),(1883,8264857503684025696352),(1884,702640713217089569),(1885,113643491624268673533354039),(1886,6973711525362110013470),(1887,1117012558717853751),(1888,9150512902143969075257),(1889,74960116241692341310070841),(1890,981871590387089441),(1891,1134993977985212441),(1892,1080962878159519856),(1893,41875144472763757057525538908229812372),(1894,16617114722467984875198678134427828230),(1895,7084252339176946802719),(1896,58035339121917383789772833),(1897,1026919682966642856),(1898,16980459632),(1899,113648177709828271225339960),(1900,927843788423290895),(1901,65288156192370657376403591),(1902,1053959970750406745),(1903,1135030262004154401),(1904,74962256293718160435437736),(1905,61357154665405053803905041),(1906,1008893188419747873),(1907,8855301930079440609313),(1908,864774697848676383),(1909,711652310518341665),(1910,119858848432296),(1911,711654513232846881),(1912,5608431768830069973025),(1913,8855473044873370263623),(1914,9150512885652569923662),(1915,1116994972370608217),(1916,1135043455740551257),(1917,1135024764042879065),(1918,711652313672720417),(1919,981897978128490511),(1920,846779545692659869),(1921,8412683685340961185927),(1922,58035339211999274425131041),(1923,9150593986187239162008),(1924,1022435325195247754),(1925,1040449725315760209),(1926,1135030265761964121),(1927,279803768576604378913216659487),(1928,74962256302714915336290446),(1929,9150593952648576835612),(1930,45944494352646820818788433),(1931,864793393237860385),(1932,1135043461646835809),(1933,58035191638050534314483745),(1934,968374535467384966),(1935,8671005660219421368459),(1936,1860004240370614286),(1937,76471642482618947890888768),(1938,475425499119949557807834734625),(1939,2454451365810096621217964653535254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518939,get4 s2518939 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518939 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca794c6270d2d 0x197c3f3809f1bba 0x290c1bd85f70fd2 0x15dc61387f28cbf) (w 0x1fca3f4c2ed14ca 0x1fa41d583a50532 0x1fa6521837b0fd6 0x12b44868c6112b5)) (q (w 0x1fc41bd8e850946 0x1c403d85c30fd2 0x1c403d8dbd0d2a 0xdec521892e8fd3) (w 0x36f4038816f0fd6 0x1a54038807b0fd2 0x27840448f208fd3 0x14fc1768f150f5e))) (q (q (w 0x1fbc24d8d488fe3 0x1f643f88f271dea 0x14fc2d38da5025e 0x5bc3f54d49820e) (w 0x352629f8d491b7b 0x26c0308b3b0415 0xffa59dc1bd036e 0x27822cac40f0b2a)) (q (w 0x12b404c849314fa 0x1fac27085951dea 0x1fbc1768b3b0fb2 0x149420085210a7e) (w 0x36f429485a71b4a 0x1fa429f87db1a92 0x1a540388f1900f6 0x2cee1e18dfc8fd3)))) (q (q (q (w 0x77c0f28dd90fae 0x3c6403d87e9037e 0x34ec3d347e98d2a 0x2b1a3d3c0af00c2) (w 0xe8c6a4c2870756 0x2aa40054dbd8752 0x6f40f887a70e66 0x1c417681211ba2)) (q (w 0xe9414c89308f4f 0x21c6ee89049553 0x2aa41d589fd1262 0x4a44198f2705da) (w 0x1a5408387e90f4e 0x101c5bb4ddd80e2 0x116c490890f095a 0x37f666e844b08be))) (q (q (w 0x3a163f481291bba 0x3c9c4868cdf1bb9 0x41c0948e851076 0x1a543f487a700e2) (w 0x2a5c73d8d8a8f4f 0xeac1eb89310e52 0x1c449782ed1552 0x31cc3874cdf8b86)) (q (w 0xa1c03482c90ae6 0x102422b899e98e7 0x25642bb84e10ae6 0x36341d5819514ca) (w 0x9d41168c73074a 0x37f41b0823704c2 0x1c41768a4306ca 0x1a543f487a719be))))) (q (q (q (q (w 0x1eac63949599e32 0x15dc613895a8f57 0x1eac1d283ab14ca 0x25644a48e2b0712) (w 0xbb478c87a719be 0x1e9e3f480710d2a 0x3a0a3d5c2190749 0x1ccc4acca4306ca)) (q (w 0x1e9e03886950f4e 0x24c2630cc611209 0x170c033816f0c4a 0x337e3d38c7380ca) (w 0x25660388959125d 0x8842d684f30dfd 0x265c3918763135e 0x1b8c37084b3096e))) (q (q (w 0x29aa6eec1a7134a 0x1cbc39b8ddd020e 0x1ccc390820d0e26 0x337c4ac816d02ce) (w 0x1c434a87a702aa 0x128c2568c60841b 0x1ca42fb8a970c96 0xeac1eb892f1262)) (q (w 0x1a5417685c31552 0x116c481472180e2 0x4844188cdd1e4e 0x6f23d3c1070252) (w 0x124204495997d6 0x25347158a4d0712 0x2ad42b984e10b1e 0x126034829919ba)))) (q (q (q (w 0x822554ce9119b9 0x2fae1c48eb11c32 0x38ac2e98e811299 0x14842708a8f17d6) (w 0x1241d48d8d1552 0x1ec39087a712b2 0x1a5478c80710b4e 0x83429785290fd2)) (q (w 0x29ac0948a088093 0x14bc3f480490e43 0x4a448b4049841a 0x98474c8e4e8f4f) (w 0x13fc34b8beb0c4e 0xe6427387790b8a 0x24bc48b8b150a42 0x5a40b1816f0f4e))) (q (q (w 0x1c8403885a700f6 0x834294852f0092 0x1263f486951e32 0xe943d582991079) (w 0x3c646e887fb0786 0x74c0ef81bf0fd2 0x1fea106c6950092 0x1cba130c16902c6)) (q (w 0x57c39b47218242 0x834130872f0ef3 0x1a5402481df03a6 0x337422f89628093) (w 0x258a130c933041b 0x309c4b146958532 0xe941d580c30aee 0x239c3fa89330d2a)))))) (q (q (q (q (q (w 0x9823d3c04900f6 0x2d144b142618252 0x2c442708409133e 0x1a541d28d8d032a) (w 0xe24106836104ea 0x98449989511c56 0x1cd40248f190f4e 0x5bc49941958092)) (q (w 0x12602481950e6a 0x22ec4db865f1195 0x169c03d812f1b4a 0x1faa0cac04900e2) (w 0x232c77b8a4306f6 0x126c79387e6841b 0x290c1bd87ef0fb2 0x3bd2130c1071c9a))) (q (q (w 0x1f643f88f270936 0x9d6083853f0fde 0x20ec24d8f271219 0x9d472682611292) (w 0x65409a88bb041a 0x1240388f1900f6 0x3c7c4664135820e 0x20cc79388bf0f76)) (q (w 0x14bc46585f71bc6 0x136c2bb871a832b 0x3132106c5750ae6 0x83422d88cb0a5e) (w 0x6429788bb032a 0x41c09a81210252 0x4d6024807100f6 0x22fa0cacc0d0c95)))) (q (q (q (w 0x65425184ad0d7e 0xbb46f187bb119a 0x1afc3dd42618bee 0x9d646684a30972) (w 0x14a42978b1f0031 0x22ec465807104c2 0x4d6024807b026a 0x20a46e88abb0f5d)) (q (w 0x22ec0f381d303ca 0x78c3f14261837e 0x6fc6e88abb03c7 0x1ec13081348813) (w 0x12442741358092 0x1c840db4135826a 0x794130c7db0e5e 0x14bc29080188937))) (q (q (w 0x7643f1465f8a52 0x5740dd88070242 0x20aa34ac05f037e 0x127445f471b9d9e) (w 0x17dc0ca84a3095a 0x22ec02f806705da 0x4d403d80710092 0x1f82390c0491196)) (q (w 0x14fc00c8b1f0252 0x12439085290a5e 0x1f5a390c049109e 0x6ec3d3c15d0242) (w 0x1cda3f4c82900be 0x1fa441488c302c2 0x6fc0ef81d303ca 0x1ec09a88bb0e42))))) (q (q (q (q (w 0x12446741358092 0x384c4724049826a 0x4d62e18d1b0492 0x187c12485d31c55) (w 0x369a390c2931c26 0xe941d583d705c2 0x18c16f47f18526 0x361c2bb89498ae6)) (q (w 0x243c3f8872b141e 0x24c471582490dda 0x170c09a8721129a 0xa4c1d283bd0782) (w 0x8dc605413580f6 0x9d445f47f19512 0xb841ed4275895a 0x2a5c1edc64b0c8a))) (q (q (w 0x17dc13a85b10ed2 0x1fc24acc8cd1196 0x10041ed878912fe 0x1fac2fb81290a4a) (w 0x9d646688cb04ea 0x23341edc2971cf1 0x14fc00c82750b86 0x4d44ac85290a5e)) (q (w 0x233209ac0491e32 0x31cc0328067179e 0x3c743ed4135826a 0x1fc610c83a884eb) (w 0x4ec1ca49598436 0x9d47418223044e 0x26de4ac884e84eb 0x101c6188bcd16ed)))) (q (q (q (w 0x4d44db4aa9895a 0x189422c8ea69623 0x14bc3a382951552 0x17dc10e8a0910c6) (w 0x2c443998275109e 0x4d6024807b026a 0x1c6c0ef81d30ff5 0x5e40e982608e37)) (q (w 0x4ec38d83c31e46 0x9860df8f051e36 0x20ea399c58f0ae1 0x1eaa504c8e303a6) (w 0x58c38d4aa98786 0x1f5a588cf051e36 0x1a540ae81df03ca 0x74c3974b1f9e36))) (q (q (w 0x214a5f5ced1179b 0x296c4274bcd979a 0x214c78d8ef0989b 0x3c946268b1f963e) (w 0x74c4144c4d837e 0x98466fc8bb18c3 0x1fa40e988ba84c3 0x2f340bb81bf1622)) (q (w 0x376438d813b04c2 0x3c6403d8135189a 0x1c844b142618092 0x3c6439a88cf0b86) (w 0x1cd2024c2610092 0x98402488cf18e6 0x98605689e68093 0x234449a876512c9))))))) (q (q (q (q (q (q (w 0x1cea024c0490e76 0x7a46e8472182d2 0x2c4634d89608fd3 0x35a25c3c09d170d) (w 0xde41794c4d852a 0x31ce04380e285e7 0x35a6181824905ad 0x1246eec69b126d)) (q (w 0x39360348cdc9bfb 0x1eaa727cd5f0f56 0x117c66e4c15982a 0x1eac72683a49cf3) (w 0x39ee10d856a9c9b 0x2562693cd2711ad 0x3a164b388d3184e 0x234c4b3818712b1))) (q (q (w 0x130c6e049599bfa 0x14bc3ab850d0802 0xa6462f8275124e 0x187431285a50ba6) (w 0x256426d856709f6 0x169c03d8e850aee 0x1244b38be511a6 0x12434d85c31bfa)) (q (w 0x183c023844884eb 0x130e25e8498808f 0x170c13a8ae11439 0x17c213427592ce) (w 0x1a6c13a442780ce 0x7943d742758092 0x48455d85a583ce 0x236a204c1bf0812)))) (q (q (q (w 0x214a307c83303a6 0x68c0db84090936 0x77c3bc4409837e 0x1e9a24dced102d2) (w 0x1a540dd81df03ca 0x2faa34ac1bf00be 0x1cda3abc71b02c6 0x1a54429816103be)) (q (w 0x27fc72646958812 0x267c22b8c5e8f4f 0x3a8c2f349598a9e 0x2c541918959187a) (w 0x23843d385e78252 0x39341e188428f4f 0x1e9c0e988390bce 0x37642d389df179a))) (q (q (w 0x179e34a871b037e 0x1ec13a8dfd1176 0x37f434a85e718c2 0x2f322f3c07b04ea) (w 0x1c6c2f387a782ca 0x9d403d8dfd0d2a 0xf8414988cc8bcf 0x1ec4ef8309170e)) (q (w 0x2aa44b349598b4e 0x337a554c71b189a 0x10244ac8aa900f6 0x1ec02482750bce) (w 0x201c0ee87bc8813 0x2c7c30749599d72 0x179c13a807b0812 0x20e40e988e09553))))) (q (q (q (q (w 0x1c6c3d38408962b 0x1ec13a8aa90d2a 0x102634d896c84eb 0x393c6af806113cd) (w 0x137e26f8ecc8d2b 0x2d223d3c5290a41 0xd62554c459188a 0x107c2e14b1f8672)) (q (w 0x1422c8ae718aa 0x2fae34e8bf4970f 0x315641f89ef0fb1 0xb7416f82791239) (w 0x31860b689e6923b 0x4c412a80b31816 0xd7c70f83269bfb 0x1854344822b0452))) (q (q (w 0x5ac31c435f8ba2 0x1a2614983a88c73 0x52a66ec16f19b9 0x4841ca4e4d89fe) (w 0x85c10d8e8306c6 0x15ca727c2270446 0x15ca22bc45702de 0x28aa742c45b1636)) (q (w 0x2e82748c9d105da 0x1db42b94ea3815e 0x321410e8cae8edb 0x117c2b74eb18836) (w 0x13025accb591d73 0x2eac6354ecd89c2 0x3b3e22d8cdc98d7 0x1eba768c16d190d)))) (q (q (q (w 0x4b45ef4ef183b6 0x3c1601285f097bf 0xea278ac12d036d 0x48c5ba4d559aaa) (w 0x75c0f087b09e33 0x3bc677887d69e37 0x371a1f1c22507c5 0x329c78ec2170446)) (q (w 0xf8a78fcca7043a 0x5ac5c043e3843a 0x3a415d80849703 0x2a5c5184f2181c6) (w 0x28c651887ce9e47 0x6f2792c1690e69 0x174c30e4f27816a 0xcec0824f2b8b9e))) (q (q (w 0x1872082c14b02a2 0x3c6c7784f2d890a 0x1f840eb88049de3 0x3cbe58688a09e37) (w 0x3cc601380230a49 0x3cce0e781c50f61 0x20d279ac08b0fa9 0x38ee77e87ed1c76)) (q (w 0x3bf649f81d311c9 0x241c46b81e70f81 0x3ce677e883c9e6f 0x3cee41981c5101d) (w 0x201c3f181c11055 0x3cfe0e587d69e7b 0x260a650cca111b5 0x1f1a7a0cb5f021e)))))) (q (q (q (q (q (w 0x16962d287ed03c2 0x24a27a1c1e510cd 0x285c5e14f458c1e 0x43c0784f47895e) (w 0x71479f4f49839a 0x3d2e20b8b469e7f 0x173c11685d11809 0x20440e28834980b)) (q (w 0x69a38dc71b11ba 0x12b441f4f4d9476 0x4c45d44f4f905e 0x16940f188dc9753) (w 0x16462a3859083c7 0x1fea7a8cc6f07b1 0x3cf479f87d903ae 0x207c0e288ea9e7b))) (q (q (w 0x2d9e12c8b669e7f 0x1f6a7a9c15f154d 0x10844f14f55914e 0x39961268e649eaf) (w 0x3d6621082590be5 0x1f9c0f28c21178d 0x241c46b8911114a 0x3d6e0b1821c9843)) (q (w 0xf5417083ab1a21 0x13ec2808b989ebb 0x2e660e78bc289f7 0x3d7e4ae823f1169) (w 0x3c22531ca631b0d 0x28ec7394f61852e 0x1b6636c87269477 0x3d8e3fd81db0f65)))) (q (q (q (w 0x25027aecf5d07b1 0x1fca7b2c81b03be 0x21027b3c95b1352 0x209a7b4c94303a6) (w 0x3d9a7b5c8ab03a6 0x2a2c4174f6d895a 0x26045724f6f91ae 0x3cce7998f629ee3)) (q (w 0xd5c10d802305bd 0x3dce0118d3c9ec7 0x38027bac2db00e1 0x136c2894e01805a) (w 0x3de651f85129eef 0x391a7bdc4070a25 0x22c0d54f7d847e 0xa5438f86249eff))) (q (q (w 0x3e0e0118d629f03 0x6627c2cbd50925 0x28442d84f8780f2 0x134e26980709f13) (w 0x2b941ea836505c2 0x29bc11a4f8b87ae 0x2cd46f882791756 0x3e3612b8c9706c6)) (q (w 0x127a7c7c9810351 0x4c44cd4f91813e 0x3e5604c84929f27 0x33e27cbc47b09a9) (w 0x166c0d04f99950a 0x3e6e0b381888b37 0x2245eccbd90355 0x3e7e3b185b09f3b))))) (q (q (q (q (w 0x1cc27d0c2650591 0x4fa27ac4f501da 0x324a36cc9d10db2 0x3bc02a801504ca) (w 0x6ac0d482cd0596 0x1cc619586e90d86 0x3bc00a80550d71 0x39cc0d482cd0596)) (q (w 0x324e04c86e11342 0x94430483890509 0x29fe53f85ae850b 0x18027d1cf891549) (w 0x3e841b8460184da 0xf6439883d686e3 0x3a6c16647318e5a 0x1cb43618e9c9d37))) (q (q (w 0x3e863b785b09d3b 0x1da06ec0dd0341 0x1214310407782d2 0x259c1d389369f4b) (w 0x3e9e0f58082874f 0xcde34b8699066d 0x18cc34b86990ce1 0x3e9c0cd4fa9845e)) (q (w 0x12b47c44fa7833e 0x3eb619b83a29f57 0xb341ec8e8d07ad 0x1b94370870d0e46) (w 0xbb404c81a913e2 0x3ea61e48fa89d1b 0x2fb27d7c6310c41 0x230c0b189370786)))) (q (q (q (w 0x12b45404bed9b06 0x2e741d58f289503 0x1da43968a9707ae 0x12b417685b10ede) (w 0x3ca60f981b69b07 0x3902229c4531f5d 0x2d227d7c6e3142a 0x25f27d8c43f0876)) (q (w 0x3d8c1b0497d85de 0x3ece14a824906b6 0x86a7dac2551391 0x118a7dbce610162) (w 0x314416f4fb9873a 0xa4c1ab8df105ae 0x1dfe3bf836098a3 0x24746cb80271481))) (q (q (w 0x2bf40044f8d9f1a 0x3ca7ddc2931a72 0x12427decb9b108a 0x95c2f94fbf8e92) (w 0x399e73386209f83 0x3a560968e9506c1 0x6b27e1c12d10a5 0x11f42304fc59ef2)) (q (w 0x240038c989f8f 0x3f2e1e083a49f93 0x3f3614f806919b9 0x1e2a797cc6f1e5d) (w 0x1a46b5478b8786 0xa767e6829c9ad7 0x15cc37481550351 0x38ae0b48e2a9f9b)))))))) (q (q (q (q (q (q (q (w 0x16ba7e7c0890351 0x72c51b4fd18aee 0x2a440d34a37821e 0x3d027e9c1c5011e) (w 0xbb45fb4f418396 0x3d7614a8f5c9fab 0x143a7ebcec111ad 0x39aa7ecc5350222)) (q (w 0x37dc6fd428d851a 0x3f6e2e18c769cd7 0xebc13280751395 0xb3406486490656) (w 0x1b4c3c489d107ae 0x1d4453e872d0d86 0xcac4e546d383b6 0x1c27eec2b107b2))) (q (q (w 0x165c7554fdf9eba 0xf40928a0c8b2f 0xf6432185b0941b 0x265c39187630d02) (w 0xc4a755c6e30dc2 0x34427f0c22b045e 0xbe614583b505f2 0x30362568c0d0c91)) (q (w 0xbb44e8809909dd 0x2f165e285f089df 0x31ec16f827d010e 0xbb451b4fe3849a) (w 0x3f9e25c85ae9fcb 0x29d27f4c4ad0b61 0x39827f5c63108aa 0x389c2e14fed84b2)))) (q (q (q (w 0x3fc66fd83189fdf 0x1b527f9c29515dd 0x2ee442e426b84d6 0x6ac08c80f48dab) (w 0x1b2c747485d8352 0xe8c2fd83a09feb 0xefc1dd8d068bf7 0x12ac25387389fef)) (q (w 0x3cc014821a8957 0x35c2cd4ff99392 0x1b3c3b440d7808a 0x1222cdc0c90b62) (w 0x3fee64b836104aa 0x1a6434e80491281 0x3ff64b5825704aa 0xd827ffc1630e69))) (q (q (w 0xae476450019ffa 0x400e19c82d71a56 0x401680082931ffa 0x1416f805f1829) (w 0x40167fe8293200a 0x1ea803c6a500f5 0xe9203dcffd070e 0x1c8c3708bc302aa)) (q (w 0xb5c80182e107b2 0x73c05b891106ca 0x28c3e880b3107e 0x40041918ffd123a) (w 0x239c802873512a2 0xa544b1407b80f6 0x3b2203dc07b070f 0xd8a5e1c37f0712))))) (q (q (q (q (w 0x1a2203dcffd00f6 0x1ec09587351e4a 0x9e453789628d13 0x27418c4ec99d92) (w 0x3c961498da705be 0x89c149805f073d 0xce403d83530046 0xe7c4e48962873f)) (q (w 0xe7e03d83551d92 0xe7c14590030741 0xd6c03d835506a6 0x7144c183d686ab) (w 0x3f2417083b311ce 0xeac4a88afb17b6 0x17c40d8155107e 0x92412a87351ffe))) (q (q (w 0x41c34483a906aa 0x73c4fe435580f6 0x2b43e888e7107e 0x21c04e82e119fe) (w 0xd5c16f82d71ec6 0x25441d583550646 0x3d8a1aac07b020e 0xe7e1ab82df00be)) (q (w 0x1ec1aa83a1074a 0x4c439a407b870e 0x116c04280e286ab 0xe1e23e85a3008a) (w 0x22ea23ec55b0b79 0x24da2d1c8d106de 0xe1c58e46898d3a 0x11442ad85bd0b0a)))) (q (q (q (w 0xbec344869d0992 0x259a1c3cd9b0156 0x260e34e868908b2 0x15fc5c582251cb1) (w 0x15fe3538fe10b66 0x15bc2a5855509c9 0x27c068857f0b7a 0xe1c2648b93093a)) (q (w 0x27c42743879306 0x2e4c24e858501ee 0x260c26486ab070e 0x3ba446e409f8d12) (w 0x1dc14c8846870f 0x15fe17682c88aab 0x230a344c30318f5 0x2f72423c8d30b06))) (q (q (w 0x3efc324498388b2 0x2f7623d8c189717 0x3e9a60cc5771e91 0x128267fc6970c66) (w 0xc040704a199432 0x3bdc1bd89aa9b37 0x3a340384ec98fc2 0x19b408085089dd3)) (q (w 0xc0445d8d01135a 0x283c3dd80710d3e 0x2e2c3c8808b0132 0x112c45f84ad0c92) (w 0x230c2c78af3137a 0x18cc31382e11192 0x406466862b119e 0x38e40fd80370295)))))) (q (q (q (q (q (w 0x1edc5a887bb020e 0x1a7c48c88bb03a6 0x138427f88c10d32 0x20a408084db09f2) (w 0x230c0aa8a1b02c2 0x233c31385a705c2 0x20a080c8cd0c56 0x13fc0cf819b01b6)) (q (w 0x233431981010e66 0x36e1fc88c30b1e 0x1c420089e31195 0x4065bb85f50bee) (w 0x24640e98bb31e1e 0x112c2568b8f1052 0x2bcc45f8a1b02c2 0x316c28188bb0ae2))) (q (q (w 0x233c34f866709fa 0x1a6434d869711a2 0x163c46685a701b6 0x231206dc8c91186) (w 0x36e06d85098d3a 0x8ac2e186151ead 0x1a64338829b16e2 0x1a5c50d89770c42)) (q (w 0x18c45a284550d36 0x23242c78fa907fe 0x2ecc74681008cdb 0x2e3c414891903a6) (w 0x286c0b0844b095a 0x15c457988bf02aa 0x13f462d85031176 0x233c34f88c50cce)))) (q (q (q (w 0x1a6c34e869711a2 0x163c46681770d32 0x213446388c91186 0x22fc5ed8ee88203) (w 0x213446384590c32 0x96c664450382aa 0x47444f8c0b04aa 0x230448c8b51020e)) (q (w 0x140c2b784db09c2 0x286c0b0882903a6 0x230c466817702aa 0x3c3c7ba4791918a) (w 0x20c0df80cf1052 0x67c0cd8cff117e 0x112c22c86191232 0x1ccc2b984e109fe))) (q (q (w 0x1a7c46288bb0f22 0x233c34686990d3a 0x36c08086330c56 0x163c466866d07f2) (w 0xf40a540cf9186 0x2f045a887e1020e 0x1a7448c88c503a6 0x136c27c84e11182)) (q (w 0x31cc677403d9186 0xe434d88cf09aa 0x22fc1fc87530f76 0x169c46688c3137a) (w 0x2e3c48c40db83a6 0x112c2d380db0a52 0x142446188c915e6 0x62c0c78829007a))))) (q (q (q (q (w 0x55450d8161031a 0x163c34c8de913fe 0xbb4325403d9186 0xb5c3d08071152e) (w 0x227c2fa827d1d76 0x26fc4ee85f10c36 0x100420388cb04a6 0x22fc46784ad0e22)) (q (w 0x1a6c4278327118a 0x112c22c88c11232 0x15cc26d84e10d3a 0x1a64468803d0e66) (w 0x2324461858f119a 0x33c6f489ff078e 0xa040938148807b 0x10842f887e10506))) (q (q (w 0x2dc444f85c31e82 0xc9c14d8d2f0496 0x62c4bb86211052 0x55450d8161031a) (w 0xffc3188b4508aa 0xf244ff8de9007a 0x233406783ab078e 0xf646488c30b1e)) (q (w 0x149c14d856d0c41 0x3d0444f81311a5e 0x230c7a584170fc2 0x5541f988c9119a) (w 0x1eec0438d9a819f 0x3a3459c8cef00e2 0x1a6c34c88cf1232 0x23140e9884d118e)))) (q (q (q (w 0x25dc2258459117e 0xfd446688c3019e 0x1a74414804102aa 0x5840c5818f064e) (w 0xfd47d481771436 0x230c2c788cd007a 0x37a44ff83c70756 0x300c50889ac8083)) (q (w 0x33e46887e11dee 0x23244278f4b09c9 0x300a06dc3f507e6 0x3bdc2568f171f12) (w 0x1a6446788c511a2 0x36c3f0869b0d3a 0x1ccc2b98459117e 0xeac1e289ff0082))) (q (q (w 0xf4461858f119a 0x4060b08fa68083 0x22fc0fd84ad1d91 0x67c0cd84590106) (w 0x74c46888cd0ae6 0x20e46181011052 0x28644d584ad117d 0x105c3f08ef706f6)) (q (w 0x15b427280db0c42 0x286c46883f5119a 0x3b24468418b9186 0x246408389a4831f) (w 0x63c0fd8f4b0292 0x12b459c87bb0076 0x26f42b788bf0896 0x20c0aa8a1b0316))))))) (q (q (q (q (q (q (w 0xd04080882903a6 0x199c45d8671067a 0x233c34f8699118a 0x10434d869d0d2e) (w 0xfd47d483f31192 0x230c2c788cd007a 0x20e22c89788083 0x1cca080c68d0081)) (q (w 0xb84606418b81b6 0x24644de8503117e 0x286c7a584e512ee 0x231445d81d30316) (w 0x5dc34c869d0d3e 0xf41fa83f31192 0x233c31388c30b1e 0x62e46680410c56))) (q (q (w 0x33c56084710af9 0x22f44638ef70186 0xdec1ea8727132e 0x33e3f081cb11a2) (w 0xec439682f107b1 0x16c42ff866b0ede 0x231c2568c31031e 0x1f84468837b109a)) (q (w 0x8c4f6418f9dee 0x15cc4bb8a1b1726 0x63c45f845912f2 0x231445d81d3019e) (w 0x62c34c869d0d3e 0xfd4461858f02ee 0x233c313803d0852 0x33e46680410c56)))) (q (q (q (w 0x21c03884f71195 0x33bc6c189a9082e 0x794256884f09ca 0x22ec3f0837b1dee) (w 0x1a7c06d88d1118a 0xfd42c786990d3a 0x10431588cf007a 0x112c0b087330202)) (q (w 0x20a466a8459117e 0xf646188cd019e 0x363c19b84fd0d2d 0x284a020c3c30b1e) (w 0x1cc43b740cf850e 0x36e04c82ed1b0e 0x4061b6810f1515 0x62e324844b1af1))) (q (q (w 0xa5416d82711391 0x67e1b78aea831f 0x203c125c3c31e01 0xa6e0e781db1066) (w 0xc9e18b8a6d0831 0x183c1a0c69d1251 0xa6c3e28327078b 0x24c414a8937079e)) (q (w 0x236a193c1bf1186 0x24dc19383c78d3e 0x27463d8fda864f 0x63c14a83010156) (w 0x12c40c584908793 0x17c7f888628317 0x37845cd8fe305a2 0x189431986910b86))))) (q (q (q (q (w 0x29f467c844b14ea 0x236c14a84ad13c2 0x230c49883270d3e 0x1a74494869b1266) (w 0x21c49b8699126a 0x2c405b886289ef 0x13de27b84fd920a 0x230c1de83c11dd9)) (q (w 0xe7c7fd4503926e 0xc6c691819f1152 0x8dc2818b9b0742 0xa5427b818f1392) (w 0x24c4193869f11b6 0x1a74494869b1186 0xc9e49b8699126a 0x37843e283c90a05))) (q (q (w 0x24cc19382e105ee 0x230c34f88db0d36 0x24ca193c931126e 0xf2434d87c505ee) (w 0x37841dc850311b6 0x230c498893705c2 0x20cc05c846089ef 0x28dc039862515d2)) (q (w 0x31ec11b88a90b86 0x1fac14a82d714de 0x24c40c784f7064e 0x29f40c5466d9186) (w 0x62e3948a970e46 0x230c49884fd031d 0x63c04384f70316 0x230c49883c90f8a)))) (q (q (q (w 0x62e33683031266 0x30e414a8d2b1f65 0xf5c1d58b9b00be 0xf243e281e10316) (w 0x24c414a822b031e 0x13dc19387eb1186 0xc8c7c68c968317 0x31dc08085c31152)) (q (w 0x8c05b88331d8a 0x17c43180b31bf6 0x1fac496808705a2 0x37841e784f7064e) (w 0x62c28183a11736 0xc0e4618931052a 0x37c412b85c31a69 0x203c0eb83d88793))) (q (q (w 0x20cc517824b0e46 0x22a41b68a370692 0xc0c4e482370792 0x62c28183a10636) (w 0x24c414a892d126e 0x13dc19387eb1186 0x24da0c5c937078e 0xd4412e424b8d3e)) (q (w 0x16aa181c02504e6 0xcc419243278396 0x11841fc83368793 0x89431080b51f8e) (w 0x3bb471582910c66 0x24b449889370a06 0xcde46183c90662 0x12c449785f717ed)))))) (q (q (q (q (q (w 0x1f1448285f103c2 0xbb405080b5004e 0x62c038824b11b6 0x189c3c9864889ef) (w 0x1f143108e9d0962 0xa6404d8063171a 0x13dc7278a2914da 0x62c038893105da)) (q (w 0x230c12588db010e 0x1a6c49944f7926a 0xe243f584f709fb 0x24dc19b838b0502) (w 0xd4c0c5830306ca 0xaa46c543378792 0x1bec38182470512 0x6a416580550d6e))) (q (q (w 0x43408486e11342 0x3a7454587230f26 0x24cc17689d11d22 0x98c1c589350d36) (w 0xd0c1b2886111e2 0x1a641ca41098396 0x1c449b87eb0212 0x92c46d80870316)) (q (w 0x20cc1e483530662 0x3e3c4e84109866e 0x1a740aa89290c1e 0xa4434d83a51266) (w 0x4241c485031dda 0xcc41e483371066 0x24c449b88c306ca 0x236c043818b00e2)))) (q (q (q (w 0x383c43141098496 0x302453d410d80be 0x18ac49982ed13fa 0x383c43180630c42) (w 0xe941d583c31e76 0x1c44988937021a 0x92c46d80870316 0x43641981091186)) (q (w 0xcde14c8e0f0431 0x230c4988109021a 0x24cc4398728821b 0xbac313862b07ae) (w 0x1f1431083ab0536 0x29b404d8063074a 0x24dc46188631452 0x236c0c580711262))) (q (q (w 0xcdc0868e0f0496 0x43608489311186 0x7f43e28dc91251 0x3a241d241fd83f6) (w 0x53c29481fd066f 0x1cc43f5876f0292 0x23c449588c30202 0x22a4084808710c2)) (q (w 0xc9419a88451066 0xbb400d8023021a 0x62c038824b11b6 0x72c0a487ea83fb) (w 0xdb419343c9837e 0x183c0fe8862864f 0x1a741d2892900be 0x230c422869b1266))))) (q (q (q (q (w 0x7f6086824b126e 0x245c3f5811315ed 0x6c6b1829b0292 0x6c456181b31266) (w 0xe9419a869b14da 0x230c0fe8845064a 0x236c0c58071126e 0x22a4084831b0496)) (q (w 0x11dc7ee41b1821a 0x1e240648e050c92 0x1c3c4d086d10e46 0x2e3456382cb0962) (w 0x24cc3e28cb1120a 0x1a6c05080b50046 0x218449589370432 0x236c043818b00e2))) (q (q (w 0xa1c08688a90496 0x6c41ce89310532 0x1a6449a41fd9186 0x274223bc36f0537) (w 0x3a7c39185511d7e 0xbb41658bd91342 0x6c49983c9029e 0x86419a869b0046)) (q (w 0x20cc19387eb064a 0x6c4143829903fa 0xc6c084810d1152 0x1c449889371186) (w 0x92c46d80870316 0x92c1e289368213 0x55414389f0821b 0x230c0d8cdbd0742)))) (q (q (q (w 0xbb44198109010e 0x62c038824b11b6 0x129c22741fd821a 0x6a40aa8dbc8793) (w 0xeac57287230dc2 0x230c176810d03fa 0x236c043818b00e2 0x43641981090496)) (q (w 0x7f626784bd0181 0x43649b810d09f9 0x5541d58f710351 0x6c61768dbd0362) (w 0x92c46d8477126d 0x10b47fa800e88ef 0x124c06585af0b62 0x29f43678a0f059a))) (q (q (w 0x1c8c394872b1342 0xd64454400f895e 0xf641b28477085b 0x23c44958929001e) (w 0x2d448280250276 0xbac6de815f101e 0x339443180a10f8a 0x62c038893100ee)) (q (w 0x92c46d8109010e 0x24dc34e88c3021a 0x76c0af880e88ef 0x2843e28477171a) (w 0x92c46d8ce510c6 0x24c4086810900ee 0x1e2c40744779186 0x129e65081d71252))))))))) (q (q (q (q (q (q (q (q (w 0xf641b2836d0859 0xbac16589a10e46 0x2b0c0d98287004a 0x21c1d183a114da) (w 0x124465d8648885b 0x2a5c05a89050962 0x29b4561839b14fa 0x2b946de87230e52)) (q (w 0xeac6ee893305da 0x11dc3f584a7085a 0x92c46d8109021a 0x24c449b88c3010e) (w 0x36c2084c18b00e2 0x32402c846d054e 0x12c427e410d8922 0x1a4430f410d821a))) (q (q (w 0xcba216cca70b86 0x1bac2798375063e 0xa2438086f70006 0x13c15380750306) (w 0x128c06580c90062 0x1b40868905085a 0x1ca453e86df0d9e 0x2b1c39187250e4e)) (q (w 0x24ac49882eb07ae 0x62c038886111e2 0x98c1e1880f0756 0x341cd81550a06) (w 0x236c3f584a714da 0xc646189370772 0x16bc154853d0809 0x24cc49486490b62)))) (q (q (q (w 0x271c26584c909d6 0x24c4482842d0946 0xe6c53688f1125a 0x1cac5078729152e) (w 0x1fac25383ab07ae 0x24dc46183b911b6 0x18ac3248932809f 0x124422586210c4e)) (q (w 0xd02036c931126e 0x1a6c4998075895a 0x29f454b804f00da 0xf5c56387230e52) (w 0xe6c1d5818b00e2 0xee446d87eb094e 0x230c01887c5126e 0x13e17684fc8063))) (q (q (w 0x32e6df84970be1 0x2f7420081af005d 0x3bfc230848f0072 0x112c0658ca7120a) (w 0x192c31385f50c42 0x29f401881090c92 0x24cc3948a970e46 0x1c402783d71bba)) (q (w 0x129c1d589310316 0x24dc1dc88db0fd6 0x29b428182530736 0x1d448240319186) (w 0xc449b84a3194e 0x230c6ee893314da 0x1a4430f89308063 0x230c1cd80310b86))))) (q (q (q (q (w 0x12e427e4031926e 0xac4365803480eb 0x192c21a84051d1e 0x13c434d89330c92) (w 0x283c03a85b10b5e 0x1ca43958a970d9e 0xc5c0df87c507ae 0x33946a081bb1252)) (q (w 0x3402780310276 0x1c4478892b14da 0x203c1d581090316 0x230c1dc88db0786) (w 0xc62818263126e 0xa6a01acce50379 0x39a41b6865b166e 0x327465f89171152))) (q (q (w 0xf5c3938997037a 0x1fac25384fd05da 0x1dc01883a9006a 0x4240c580711262) (w 0x230c1dc88db0756 0x19642874031926e 0xdec29a8b3700eb 0x279c48b8699126a)) (q (w 0x4240de8107108a 0x265c39187550732 0x1fac25383d70e4e 0x1c4018804f0756) (w 0x230c1dc88db0316 0x4842aa404f926e 0xe640278035037a 0x230c08489310062)))) (q (q (q (w 0x13e14c8d0e8063 0x32e2578e9d1f41 0xb12086c2eb011a 0x180c18a87990c66) (w 0x241422980810d36 0x57c4968937021a 0x350449481bf006a 0x33940dd81f311b6)) (q (w 0x218c18b87c500e2 0x62c0848931009e 0x230c01883a10646 0xd940078aa48103) (w 0x90474a89051dfe 0x1a6449a852f122e 0x23c449589370102 0xd40af880f0276))) (q (q (w 0xbac6a08929037e 0x33940dd81f311b6 0x218c18b87c500e2 0x4244988031009e) (w 0x245a040c18b1186 0x24d4010852f0a4a 0x4362948699029e 0x60e34c8aed1269)) (q (w 0x4342d0876f0e5a 0x383419a869b1266 0xe8404088a9064a 0x350449481bf126e) (w 0x33940dd81f311b6 0x218c18b87c500e2 0x4244988031009e 0x2a8a040c18b1186)))))) (q (q (q (q (q (w 0x16c477f892f0946 0x268450782cb139a 0xbac0c187230e56 0x2f44497410d8f8a) (w 0x14bc5fb89170bee 0x24cc49a84b906de 0x434294869b0d32 0x350449481bf126e)) (q (w 0x6ec0f988db05d6 0xc5c3e2807119ca 0x13c040828710c6 0x42446189310062) (w 0xdfc776410d8316 0x22a41ae81838712 0x204148839d021a 0x13c084803519ca))) (q (q (w 0xd646189310062 0x387c0c58df1173d 0xa44018804f197e 0x20649688c31262) (w 0xe8c1ac824f14d9 0x4341ce81bc821b 0x13c0848cbf0102 0x20646189310062)) (q (w 0x4ac49682291a65 0x24c4018804f10c6 0x96c68c410d9186 0x434776863319c2) (w 0x2041d0832310c6 0x24c4018804f126e 0x330c5e340819186 0x4361e784a706da)))) (q (q (q (w 0x2f442108c690ec1 0x44c11f8917125e 0x236c2538af7021a 0x29b434d89330d3e) (w 0x24dc1d083a50636 0xc4461818b00e2 0x20445480350fd6 0x6be78f8904821b)) (q (w 0x283c2d884a3095a 0x2f1c494872b1a96 0x6fc49988db0d3a 0x6ec34d86990d3e) (w 0x4240c58071126e 0x1fac4618031009e 0x1ed2129c931006a 0x22a2153c65b0cc6))) (q (q (w 0x15fa129c08104a6 0x6fc1e38bc7130e 0x62c038893715b6 0x20445480350fd6) (w 0x24d2086c10d050e 0x1c646508f2f157e 0x241434f869d0d32 0xd43f58937021a)) (q (w 0x22a40c58071047e 0x24dc34d89330102 0xac60df81ba821b 0x218c129810d125d) (w 0x230c4988031009e 0x198c3aa8bd6821b 0xf1c5e38af70e46 0x62c03889371266))))) (q (q (q (q (w 0x20445480350fd6 0x43464e8917020e 0x230c4988031009e 0x1a7449b89290d36) (w 0x129c46d4081926e 0xd43f589371186 0x20449b869f021b 0x12b40d7892e8103)) (q (w 0x352c2d88a430946 0x1cac5078699126a 0xd4027893313a2 0x20446d810d06ca) (w 0x24c40c580710062 0x1a6c1a088c3126e 0xc649b869f126e 0x1b201ac0df01b9))) (q (q (w 0x12b439887510f26 0x2184478892b0132 0xc4419818b00e2 0xd32036c24b11b6) (w 0x24da040c10f06da 0x274427e40dd8d32 0x236c0c58071126e 0x28bc39183c50496)) (q (w 0x8fc0188937069a 0x236c1b7818b00e2 0x2a92086c8a90496 0x6be17580891456) (w 0x149449985291485 0x41c74f83c50d36 0x37449a836f021a 0x20cc0c58071126e)))) (q (q (q (w 0x22a412588db0062 0x2ed42978e9281bb 0x12b424f8904821b 0x1a7449481090946) (w 0x8dc2bf4253926e 0x10142fa82a90be2 0x192432584f10a76 0x283c12985af135a)) (q (w 0x1ca439589a1152e 0x183c1b789d10e46 0x1a7434c8929126a 0xc441988f1126e) (w 0x1c412588db05da 0x37449788a90316 0x264206ec93709fa 0xdbc544877b078a))) (q (q (w 0xbb406e8401126e 0xc40c58071047e 0x92c46d8ddd1266 0x24dc497829b1152) (w 0x24142568f948537 0x29f44cb810d13ca 0xf643918727145e 0x24a449a860f06de)) (q (w 0x20cc49b869d0d32 0x37420088a90062 0x236c6ee893305da 0x175c0c580710496) (w 0x1e4c32540dd8536 0xbb404c84ad0e62 0x1d743d2810a8537 0xa941958a9a8217))))))) (q (q (q (q (q (q (w 0x2a4c4fe8a8b04ca 0x5dc0b942c597b2 0xcac02683a50762 0xa1c13283ab054a) (w 0x2a4c4fe8a8b058a 0x5ec5a542c597b2 0x2540768e57141e 0x1b640d3872b011e)) (q (w 0xdec75583d91516 0x3b629882ed0396 0x42c4318d25125d 0x1fac48284010d7e) (w 0x128c25682530f8a 0xb144d68dc90222 0x24ac49887310ede 0x374419886111e2))) (q (q (w 0x1a6c49982ed1186 0x183c0c5807111b6 0x24d4297824b0062 0x24dc34e89290d32) (w 0x18cc0c18e1e8217 0x218c14c845d0c42 0x24c449b88c31a4a 0x2243e280dd125a)) (q (w 0x62c0388099120a 0x34ca0bdc0311066 0x170c0248cf30306 0x24b449888c302f6) (w 0x24a434c869b01ba 0x2d820bdc9370d3a 0x2e8425084a30802 0x41c092886308ba)))) (q (q (q (w 0x374084893102f6 0x24d4297824b0c1e 0x24dc34e89290d32 0x1c40858099120a) (w 0x42e01888330316 0x42c3f5811101d9 0xc4419818b00e2 0x1a6c499824b11b6)) (q (w 0x1a6449a869d1252 0x279448240ed926e 0x283c4d684ad04a6 0x14fc4f783d90e56) (w 0x1a6449a883306f6 0x236c34d893305da 0x24a4307818b00e2 0x92c01889370d3a))) (q (q (w 0x27d409a410b81da 0xe5c34b413584de 0x1b431385770307 0x4d44828b9d01b6) (w 0x1cc4191879315ea 0x1fac094817b0362 0x183c07689170216 0x24cc494893505da)) (q (w 0x37434d869d0d32 0xc4419824b11b6 0x21840c580710212 0x24dc496892b11e2) (w 0x112c5f840319186 0x1b8467c8d870352 0x3a744f087510ede 0x1b61768099095a))))) (q (q (q (q (w 0x3761bf832306b9 0x3b67078ffb0189 0x1a5a084cf31044d 0x267c085c58b0c62) (w 0x4d619c833d0212 0x17c20bdcf310445 0x2dc42b785c30a2a 0x5ec4cf858b08aa)) (q (w 0x4d41c982730502 0xf46ac41358062 0x42c310821d0736 0x18c45a2845516e2) (w 0x34c0a8410b8062 0x2f41128d0701a2 0x267c798817b018a 0xc47248af50216))) (q (q (w 0x87428a8f04818b 0x2dc430a856f0b86 0x267c2a7858b08aa 0x4d4062822b0212) (w 0x1dba062c0311c92 0x16c42c5844b1f9a 0x12b4294899f19de 0x42402f8d6681a3)) (q (w 0x32543f840d3877a 0x6c40d4807102aa 0x34c3a883250dd2 0x149479884010926) (w 0x243c41e84ad01a2 0x21c06288cd11ca 0x169c31f86ad0062 0xb7464a8786818b)))) (q (q (q (w 0x34e17082ed00e2 0x32642c58f4b1499 0x1c42258c950ae6 0x278453e8f9512ea) (w 0x1004256803101a6 0x4261b788b281a7 0x37fa085c5f717ee 0x42c09ac2e105da)) (q (w 0x1d1c3af802d12b6 0xc429280d302de 0x1a02069c4ad119a 0x3d644ad85f70212) (w 0x1d9c03889971932 0x16c42c584570132 0x34c294899f01a2 0x2394487883d095a))) (q (q (w 0x1ab40188235119a 0x19d406285a70c7e 0x1c743cd810c818b 0x1e3a068c75d0eaa) (w 0x136c32c85710aee 0x2e8c0aa80d119e2 0x394a068c52f1d56 0x2b32069c77b0f4a)) (q (w 0x15d2084c11d1ef2 0x1f52085c5731592 0x43617082eb01d6 0x259a0bdce5d1229) (w 0x62e1ab85c31c26 0x188433983f90c79 0x183411a8b410d16 0x35a40c589991cca)))))) (q (q (q (q (q (w 0x18c14983530452 0xae4792418b8162 0x1a841ab8c151b4e 0x401c02f80230316) (w 0xb5c17e87988317 0xe1a125c3231ad2 0x1fb441a82538396 0x14c41be42c59bb2)) (q (w 0x259c4b58ae70ff2 0x1a6400c8dd91086 0x383c08386a50d42 0xac098812506a6) (w 0x1a644a2821b0256 0xc7e34c8966862b 0xd5c18a80711392 0xc410d83531c1e))) (q (q (w 0x176240805c862b 0x20aa197c47b1f49 0xc5219cc83f05da 0xa4c12543158d46) (w 0xdd6658864a8683 0x4bc0188e79063d 0x23aa1bec31502d2 0x24421c3c96b05da)) (q (w 0x39cc415439399f6 0xf1639686e907ae 0xf1e7398a850855 0x19cc1fc8b590061) (w 0x141418a83231be6 0x62c16f442d8d32 0x1a6418a83570526 0x11de2b980308317)))) (q (q (q (w 0x1a2c2e886110311 0x2ad466e85890a2e 0x18c23b80310b1a 0x81c025447b80be) (w 0x33741f984830252 0x8a423b859f0216 0x10b423d8c890666 0x1a9434c86a306a6)) (q (w 0x62c060805b00c6 0xc5402f83a506fa 0x170c667896688ef 0x120604c883a88f7) (w 0x11ec253c16f0061 0x2c5449d447b8d32 0x2d042f8847a89e3 0xa0c13e80e088f7))) (q (q (w 0x277c0b1818900f2 0x13ce2e881bf0e36 0x624018860d16d9 0x250227bc5d10d32) (w 0x124427ecd3b1baa 0x2af448a83c50ea2 0x11047cb43c59962 0x3940a182068883)) (q (w 0x112c1e2844101ce 0x322419982bf00d6 0x41c1d283ab09ee 0x62c03886990d42) (w 0x1a94351847709e6 0xc54253831506fa 0x39c23d868a81cf 0x1a8418a835706a6))))) (q (q (q (q (w 0xa644b340e7885a 0xc5434c80e70287 0x1a640a1831481cf 0x62e0aa8b788287) (w 0x1e6402f82c10749 0x170c2f1860d0942 0xc7c22e86210706 0xc5419185d10286)) (q (w 0x106c54a414381ce 0x11741c185c30be2 0x1a64073831506ae 0x39e34c89670286) (w 0x50e002816f0709 0x187a18acae1199d 0x12c42494357852a 0xe16218860086fb))) (q (q (w 0xf161398ab71c61 0x109a216c1130a21 0x20d2213c0651506 0x11064a0896f1526) (w 0x1fca23bc0e706c1 0x7140eb883d1ba2 0x5b46aa447b837e 0x13de1178d3089e7)) (q (w 0x18ea281c20701d5 0xa7a09ec13d09ee 0x2244002856b1d0e 0x1144250450582da) (w 0x2cc22c4c0b7083a 0x6c22cfc13109c2 0x3a6452145a18132 0x127c4ad802b005a)))) (q (q (q (w 0x27422ecc0a50bb2 0x371c4ad45e39986 0x67c1158237047e 0x183611a831b064a) (w 0x2aba307c9cd12b5 0x10545268c8308ae 0x19b6203895a8c23 0x1cc2338c52f0b59)) (q (w 0x11dc1ad46738132 0x258c7d58f8a88ef 0x24fc29782750d36 0x25941d589210d3a) (w 0x11ec4878005063e 0x24c40b783c31032 0x23344b383b911ca 0x17d414d883c8d17))) (q (q (w 0x9444b185f1025e 0x9d434d86111c3e 0x23ec438894b129a 0x25941de83c11c5e) (w 0x206423d8005063e 0x2394498816f0786 0xa6e46689670772 0xa6c308c69d127d)) (q (w 0x1c44b3890f0d16 0xa6c34981428537 0x50e4988967119a 0x2d7403ac75500e9) (w 0xf544908edd0e46 0xdec0eb81070262 0x180c12787f306c2 0x23941d581430446)))))))) (q (q (q (q (q (w 0xef41e08e2f0772 0xc7c4b283c31032 0x20f20a1c967119a 0x24c423d81c502da) (w 0xf0c40c83b911ca 0x1a2a14dc8cd12ce 0x11ee46689311d9e 0x1a2e1fa84e11905)) (q (w 0x15dc2c180c3127d 0x2cb42f3893e8d1b 0x27b420084490bde 0x243c1a9883d0856) (w 0x18c22d83a91b5a 0x15cc1ff844b00d2 0x8d423d868b08ae 0x9fc1408071129a))) (q (q (w 0xf543918a7d04e6 0xd941e1881903ae 0x50c1c487f30d1a 0x25941de83c11c5e) (w 0xeac1dc88e5063e 0x23340b7800512ce 0x3c9c23143539262 0x143c41e810702da)) (q (w 0x3b7459b86591fb2 0x1fcc46689311242 0x6dc0508a788bcf 0x33e44b145ef837a) (w 0x1a7404c893f0d36 0x1afe2258967121e 0x14a44ad8a431da9 0x20f435f8f93195e)))) (q (q (q (w 0xd8c1cc85730bde 0xd4c11185e70262 0x29f43aa89970d1a 0x75c1ea87230e4e) (w 0xd941c482730fe6 0x24c411a80710286 0x38bc1dc88e50756 0xf0c40c83bd0782)) (q (w 0xc7c4b288cd12ce 0x17dc518890e8287 0xe5c4ad8e6105aa 0x239411a8d2f1eb2) (w 0x92418f89650772 0xef41e08e2f0286 0x2522139c8cd12ce 0x9cc3a3829302de))) (q (q (w 0x1a341ea8729152e 0xee447283ab06f6 0x92414d831f12ca 0x23341de83c11c5e) (w 0x259c498869b12c6 0x4a45c142738286 0x50c12482730fe6 0x259c1de83c11c5e)) (q (w 0x180c1114273919a 0xf04717827308f6 0xb564668967077a 0x29dc4fb866d121d) (w 0x41c41e85f502da 0x14342878fd90d02 0x1c8c3938755132e 0xdec5ae83d50cb2))))) (q (q (q (q (w 0x248416a87f31dba 0x24c411a829b04e6 0x259c1dc88e50756 0x50c18f8965119a) (w 0x9ce34c89648287 0x22cc4908e69054e 0xf0c40c81d70286 0x259c1dc88e50756)) (q (w 0x1a9c4b1429b919a 0x2b1412285f7127e 0x1acc32d86f90cfa 0x5640ab8af90022) (w 0x2047a0810f0356 0x259419284f3107a 0x24c4163829b063e 0x38bc13188fb10e2))) (q (q (w 0x28bc37083bd0782 0xf5439389970e46 0x75c0a188b306da 0x23941d583c31032) (w 0x20646689670772 0x9cc4b3853f0c21 0x17ac4ad424592ce 0x27a411b823f0537)) (q (w 0x2d74340865b0bea 0x1c4122831f12ca 0x1c9c51789970102 0xdb40eb83d50e46) (w 0xee447283ab046a 0x259c46683c31032 0x39ea040c1431166 0x5b42828be11ad6)))) (q (q (q (w 0x8fc2fa829a848b 0x265c4f48681046e 0x196c3918727145e 0x8d40e28b5d07aa) (w 0xdbc1e188190756 0xee447281431166 0x308a14dc8cd12ce 0x15dc2c1893f03be)) (q (w 0xee447283ab1262 0x259c46683c31032 0xa6c122883c85ab 0xb541de893100e2) (w 0x23940a188b306de 0xa6e46689670772 0x7d44878e77127d 0x6dc53b80870f9e))) (q (w 0x29f408381bd16ea 0xf5432d872315f2 0x2043f983ab16ba 0x2f84225816d0536) (w 0x22cc1b782d51262 0x259c1dc88e50286 0x29b919a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(3,1026919682631073927),(4,1026919682631073931),(5,79174099320848),(7,3579405733429425312275255603168833065829146638),(9,827042477460455760500823244872),(12,1753174),(24,218),(25,12215115830),(26,66498631664601462463430801),(30,139100704448650),(31,65289410570967669760229511),(32,9335115471218166620317),(35,4888595568657767060404891605606545),(36,9150666050926625734753),(37,515043509127709532471063355532),(39,1058449279075737739),(40,11143175519600959127590),(41,6774572421017909044438524787998786),(46,111611974221965),(54,298117762555806730137499884599027830095903),(56,1425454),(57,129207784546474),(58,1860050973440532502),(59,1058448728715944075),(61,1080966727188471920),(64,15705022489),(65,1058466322848489614),(79,68917073685209472639901841),(93,62871780463815627174445190),(96,927837191354318991),(97,4464548965583463874585),(98,21377004023594154737338867746224010387617770905632),(101,249111617578659555307616647390831434670094),(102,188030850195478),(103,51684530623402246461054990),(104,36390070835977882412510846368526630943),(105,15938531872421481742374),(107,42041460221606552703925741808837075081),(109,153824247165833033334017361607349995044895),(110,842273747780182166),(115,1121499123834839191),(118,41210936157724181986418694601265201249),(120,279803768724178316658479456278),(121,1058448728716075162),(122,123615100178952994481725446),(123,990912328102273181),(124,936862535503962251),(128,19647073926776208520060942),(130,65289816399338940839149704),(132,26297162157928485549760526),(133,76170591763467142023053466),(134,623984649846040301572284882991),(153,7969961829223346978968),(154,747675611052908593),(155,963870386017198219),(158,76473413595262444123938998),(161,15705022647),(163,4401815256244570643064535781703824),(173,19948530528354027813552134),(188,846779546028187787),(189,100954604024632839628259342),(193,76473561164703736450670763),(195,1058466323049701515),(196,68915671624569631903293594),(197,102815746203675),(199,1058448728514699406),(202,34155991763778153507848224),(207,36572404367797585294180384),(210,299598114081900267279946555406),(215,19647110815764054913835025),(216,463043376060961994285355622414),(241,1008911879848984609),(246,106115422740637),(254,72846193301957050977468559),(258,1040450275608486038),(262,542278793642921171429886263318),(266,842269899086766219),(267,11208310918),(268,11476746374),(269,12013617286),(270,15234842758),(272,67132504457827065467285634022837059613),(273,11342528646),(274,11610964102),(275,12147835014),(282,1917155),(285,2089335797133173826439968242941962),(288,981902930159517831),(289,1058449279075721355),(290,5132029052161258770209394715377823),(291,10847144912192706764806),(293,596756014607177867081553363110),(297,8265006119715432816665),(302,819750800968704134),(303,1035927981531660455),(304,7932924206644854997131),(307,1013431426086068363),(309,2271889873848535090615370587144226),(311,8412683685340961161351),(313,16980459640),(314,9150620989088540336225),(315,9150666051479267893455),(317,4868293345967603203088656224075916),(322,72846303851798961763590289),(324,163830185680906),(326,1058442131310518414),(333,8633927494244938481696),(334,8634062632473886818475),(335,1053937981860438154),(336,8633913992245169733770),(339,544983387359043609),(344,87421241901089),(345,1053939631262097546),(346,76169411027718040785748122),(353,76171182140358783877128334),(354,1008911880251703329),(377,11806461178465904492561),(380,106115422871725),(383,1040437628540108969),(385,833264349032538255),(389,1135020358949396495),(394,76171182131347188388020363),(395,87421443252359),(399,2040042),(402,12215287987),(403,2398324455051618361358),(407,129206643695786),(409,9298023808193931870364),(411,65893393987035604224016527),(412,8855301933373747224606),(416,596756014607177867081553330315),(426,8855405529915917942896),(427,1062978719843836079),(431,5030631863352923613376155722498198),(436,123617129618052973334986786),(440,411078048925822023393198867443441444667426),(442,911196411547415064856433917999),(446,12322933991431280402446),(449,1058470170803527819),(450,297137347494756763937762803746),(451,1135039060378001455),(457,8855365002462174257199),(463,6752314571529672417431),(467,138553566347469),(472,30225396227354094496661532),(482,68915671633577930871070874),(483,23879015370789649801011222),(484,12175360039941720072202),(493,1058470171944280203),(495,1067478468093370536),(496,1058442681200550027),(497,1135039063264411782),(504,14499591248083033849922),(514,4021809089018348453932),(516,16644972664),(517,18777373921608664497711995048570707974),(518,12027736550504451858438),(524,788217906391629969),(529,8523413693231168536710),(531,529900905477604360850783690886),(533,12322780866295170981919),(534,12617969311017995788313),(539,8855328947281171587153),(540,8412701699742960402574),(542,128107534688406),(544,326708294157513406181957256344753058005006),(551,181424519471114),(553,1139539912234213546),(555,990912328303599755),(561,8634062632476034154634),(567,139100435710006),(570,100949475365906288218857486),(571,1121499123901980838),(572,127008761258150),(574,68917073743773313178796185),(576,8486213898727913283599),(589,58035339139943329654644769),(595,12550627467),(597,123314603015258981840576578),(606,1085492868750647503),(608,1026944424327389391),(609,8892357580805170086086),(614,1026944424327389329),(615,1085492868750647441),(617,1040432681274703918),(623,2028456387020017684960776139390982),(630,100949106358957323512569887),(631,279798327561762288056119066655),(632,1031447472856350753),(634,16617236399593237087901235419493253126),(635,1139513522277163178),(637,8486497687635838484680),(638,1080987069696835665),(641,37222603098597377640277620367771664520),(643,26599578080260235488075790),(644,16980066400),(655,29319845686869884500394006),(673,1121521666105204940),(676,9187505493132153921738),(681,100949106403997718168330257),(682,8670811987840037240971),(683,1121521666105114777),(684,1135030261868929055),(685,1026944424662892697),(686,125359158403281),(688,1117015867454570648),(689,819754099772031030),(693,76473192009122789901680778),(702,30226576963107594317611036),(703,11142342363015744405542),(708,8080642292017880490119),(712,9335079445721964552407),(714,626466576730762747728709083290),(715,68009641239055374371422353),(717,240186966941090537341242687500),(718,2744641),(719,8080642295316549656711),(720,463043376061025054576750100511),(721,1116998273186865207),(722,1008889889078911009),(724,34155991763780352463994912),(725,16926990841650492131713038),(732,8302030240298048897163),(736,1058442130840871051),(737,1884387),(738,136355885244595),(740,129757607059595),(746,931039717331005828323848421448),(748,2609470337554847559296864136440125992961695776),(751,31435871654542306642878486),(753,279794095989347741577211330592),(758,8560329705973861367943),(764,2454431560583041301546289728946210),(765,8633923006042299809964),(768,297137347494716231541116469282),(769,100616656593031),(770,1135044010932306022),(774,337599989571979014764540314992551408295968),(775,91282533492989152847061034),(776,16980459616),(777,1117024664621465768),(778,1117024664621220008),(785,8670987648569556943002),(788,932341891634380939),(790,1085496717511073962),(794,1058458625931321514),(795,824246703410520199),(796,986402128519151755),(797,1080994218401956012),(798,1135039063399170220),(800,1860102650487038022),(806,34155991763778151360233489),(814,11437508292489815449622),(815,945838393240854617),(823,138555110105268),(824,12987052816778924843040),(825,71946493708433412669367604883407241247),(828,111225640025567413313937456),(836,1085494515534741673),(837,9335079442423026983066),(842,542274563620424977697719017606),(855,14351864145614343323654),(856,936862532081139847),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,279805884750272098667825020966),(864,3514655),(865,3547439),(866,750248187656341085507639566350),(867,1026944424931295389),(868,122105197422654854925770786),(870,102816485294234),(872,3514641),(873,455997149047937053395895111328681188007950),(874,71032804604059206840443037),(875,3350805),(877,3547417),(878,14206428078128464511811598),(879,3416349),(880,3383583),(883,9150593972441799458873),(884,3547423),(885,14647165183078376472610),(886,932341341543014539),(887,3187015),(888,3186983),(889,3186987),(890,56826413437437686706446470),(894,8523413693231168536719),(895,14942313105852063088706),(898,74962256293718159898493070),(899,10551974489564368805902),(902,3481903),(904,26599578134329822517215302),(905,9262121027),(906,1589801458478759958),(907,299601136580997818180438376462),(908,15033229408),(909,1008911880251736097),(910,3547447),(911,65893947393870761792094364),(912,9150427321111833264248),(918,3547457),(919,86870680715294),(920,71946493676246668789299004826024402958),(921,1139531116342124698),(922,131950657454192),(923,85771169087516),(924,15052993570294320398402),(925,136348703965304),(927,15053002578592818323462),(928,3187019),(931,15704604806),(932,3023183),(934,3481935),(935,3514703),(938,3383639),(939,58035339135439730027274273),(941,986391685037965469),(943,1040450275608019079),(946,1058472370967634059),(949,34156139369260889183739936),(950,8117553768722198642827),(952,9150666051479267631279),(953,1058466321573306507),(954,299615645646426784365235789894),(955,2941263),(956,6899798441129537486876),(959,828762948495392906),(961,1058466322848464977),(966,279805883864684250897179738129),(967,36574286124867380446691360),(970,3383667),(971,3416435),(972,1026919683100868776),(974,1896081971361808440),(975,8633918497494601515146),(979,118211594076249),(980,1445717610041311280),(981,846779544618745990),(982,716158662750707862),(997,810742502202146832),(1005,83572145831960),(1006,8412683683694915084441),(1012,824246153520562329),(1023,24181431311140196295327758),(1030,7895999193299977175191),(1041,23879015370781403396653070),(1042,8296213655892576140887563882962958),(1058,12685066419),(1059,15101305018),(1061,100064820248630),(1063,12483379334),(1065,105562378387520),(1067,1121523315976560841),(1069,113258959781966),(1070,8296213649545309759541139105619982),(1071,963869287847886934),(1075,123154564431968),(1077,76171182131347190535864527),(1078,15369060486),(1079,1022417731398590602),(1083,66498742218954119836795020),(1085,1117024664621220025),(1087,138550546104488),(1089,76171182131347189529133243),(1092,13577348635934461657136),(1093,932345739992227975),(1094,824246703410585742),(1095,720663361889624199),(1096,102816552403098),(1097,36574286196931021798768688),(1098,1117024664621359281),(1099,11208417418),(1100,968361341394993287),(1101,8671010166567827783815),(1102,9150666047630171045977),(1107,87421711687819),(1164,1117015867253014617),(1165,1058466322915647623),(1166,68915671633582329186009230),(1196,864776900026572833),(1208,200118431744044),(1209,864786795631353905),(1210,12322934001327489499206),(1211,990912328907784394),(1212,113813011112078),(1213,123707272855606),(1214,11142342353119804121105),(1215,3383655),(1216,2629919),(1217,8670996659618042208395),(1218,8670983144970466771151),(1219,2629935),(1220,1292568831210160160),(1221,871584749913088801011032358944),(1222,6420237140058287759494),(1223,1058459725644046478),(1225,1292568830941724704),(1226,121508920557632),(1227,3449209),(1229,972895730904776839),(1230,9150593986187708997784),(1231,1026940026482163865),(1232,3383599),(1233,3088671),(1234,29319698112917294823981078),(1235,279803768576640410460558196758),(1237,36574286124865180886564896),(1238,12986944725439260139551),(1239,13872496542763753201752),(1240,2892063),(1241,279803768576604364068803043350),(1242,29319661219450040407744537),(1243,10335895686),(1244,8855148803293056737310),(1245,87971601793159),(1246,1058466873409683663),(1247,74962256293719262832951494),(1248,1026940026280878283),(1249,8412692695292820635790),(1250,1508768004556062768),(1251,1026937277300465809),(1252,1058448728514674830),(1253,32946918275615548856664098),(1254,11142297321521979711530),(1255,3023151),(1256,11806425149669892284448),(1257,6493907013966452818001),(1258,123616834470152191827386402),(1259,1058439931279818782),(1260,12987016787981636935697),(1261,1040450275608043655),(1263,1008911880251637793),(1264,1020099166546597742856454406176),(1265,1044962120431952007),(1267,968374535870169230),(1268,11437526296992653131814),(1269,109962371203209),(1270,118211527385238),(1271,299615645461891771488432029721),(1272,14508844018487257410519054),(1273,111610899841052),(1274,8523422700980246069390),(1275,1044962122311065775),(1276,1139543212648317130),(1277,15100739608),(1278,19647258394216945615552526),(1280,968361891486449817),(1281,968380033428299918),(1282,986376289995858059),(1283,1062978719374221482),(1284,8486367051903113371681),(1285,986394433816969373),(1286,6752269527285920596103),(1287,3514721),(1289,24181431311148993462222862),(1290,3449143),(1291,1292586425543950368),(1294,16912564358),(1295,837756952402681990),(1296,34156139261156903793066016),(1297,8412728729038447321295),(1298,1040449725382910154),(1299,15100788766),(1302,71635164107590728847581198),(1303,3383607),(1305,1445722008624758840),(1306,11843201539279130247199),(1308,2810167),(1309,195611453197918226425913270294),(1310,3449175),(1311,2810143),(1312,1044962120432017583),(1313,299615645461891771489036132384),(1314,1292563883072307222),(1315,1292563332980850710),(1316,96768768655375),(1317,1040432131183337622),(1318,1139536064883155144),(1319,9150593984536427307062),(1320,2892119),(1321,932347937941610635),(1322,15100985398),(1323,1135013221050490926),(1324,14315123807345938333762),(1325,788217906391629963),(1326,1013430327044595917),(1327,103366643826827),(1328,1139516821147566234),(1329,11179235868758369755168),(1330,29319845722916825407553568),(1331,986391133402873998),(1332,864778549226750016),(1333,100615381401734),(1334,102815008776326),(1336,16980066416),(1337,842269348257251467),(1338,1062978718233223343),(1341,19647258394225192422604814),(1342,3383631),(1343,1508759207657734176),(1344,34155733468823776454246414),(1345,1040432130981970062),(1346,2744607),(1347,510087517066008461280727531546),(1348,13208413754460270542886),(1349,19647110820264355939139598),(1350,1067478470241165512),(1351,116560246309013),(1352,117570471175457090184601610),(1353,14508844000472858901004302),(1354,16913186955),(1355,3481969),(1356,153824247165813226898073070772647151149090),(1358,1058456975791464618),(1359,129206173802669),(1360,1135039063399211180),(1361,1040445877024571527),(1362,11806208971939372072977),(1363,968361341596418201),(1364,71032804604059206840533146),(1365,64987400553562886739443847),(1366,76170480961397262013268129),(1368,968387732895285383),(1369,65289669010057027776749704),(1370,986403780672577675),(1371,102816753819802),(1372,16624574905800796888285198),(1373,720663361889640587),(1374,927828394320977935),(1375,299615645461932311582263738393),(1376,1693419986251063352),(1378,13872496542762679066649),(1379,19647258394225192691040270),(1381,1116976274834137143),(1382,10551929453568162258958),(1383,990912328639144095),(1384,972895731106103367),(1385,1589806406348177440),(1386,13872496542762075086873),(1387,1062978719844098255),(1388,13208332681418425950255),(1390,16443424979),(1391,1040432681274564746),(1392,129207784136843),(1393,129207784259693),(1394,11806425149670160719904),(1395,1058466322848465038),(1399,1139543212648317098),(1400,7084261359569871495198),(1401,9335079442422691348680),(1402,1117027412192166038),(1404,19647258430258388293386262),(1405,103915594293390),(1406,96218677321870),(1407,932356186829086879),(1408,113810124955694),(1409,1058466323049865370),(1410,1693481561116835896),(1411,1080959577744744497),(1412,1080943079768596527),(1413,3023191),(1414,1116998270905163831),(1415,8486470663288824971407),(1416,16175120486),(1417,3449191),(1419,1040449725315760270),(1420,1058469622188712090),(1421,114363102093451),(1422,1026944424931451080),(1423,6973693518111768363158),(1424,118211594215559),(1425,8412710711340798935190),(1426,936862535503962271),(1427,118211594494102),(1428,8855301946026721869968),(1429,1013428127954157718),(1430,1026944424662982860),(1431,7084297404314104045593),(1432,968389382498336903),(1433,8080646800015419990166),(1434,1116998273120706712),(1437,1139513520800653469),(1438,1026919682631073959),(1439,1013397337668722827),(1441,986376289995956366),(1442,1139539913039519898),(1443,8412683683694915035271),(1444,1058466322915647686),(1445,12986944727638752886809),(1446,6715263390866586460175),(1447,1292581477406097430),(1448,26599578134303431016529942),(1449,10551929440923711389721),(1450,15235342503),(1451,127007620407462),(1453,16926990841650492131688462),(1454,36574286084320138514333728),(1455,11806208974138932191257),(1457,1292586425275514912),(1458,29319698112917294823981070),(1459,1040428282691068039),(1460,9298240006267967332527),(1461,564565645462391544464620978314),(1463,1013413832088191132),(1464,1139539913509396685),(1465,1139539913509298381),(1467,29319698112943136233275424),(1468,102815746965565),(1469,13577312604388730871887),(1470,1085494518957400233),(1471,12987052816778052313120),(1472,1058466873409265803),(1474,74961665925842512922214550),(1475,71032472508611137922777223),(1476,10588894999310626013198),(1477,34156139261164601313984526),(1479,118761685926023),(1480,113813011087441),(1481,114363102478471),(1482,127006881923177),(1483,34156139369260888311283782),(1484,10551893430268634284049),(1485,1058449279075868826),(1486,111225344855148633803726895),(1489,10551929453568162258970),(1490,13208413754460270772294),(1491,824256049930616982),(1492,972895730502393991),(1493,1040455771153162409),(1494,1040457423172321486),(1495,16174727222),(1496,61146942257473754413815136910865662018),(1497,36574286156395326617550880),(1499,73752592536779443454320793),(1500,1026942225773822109),(1501,869297544366366874),(1502,7600923336362504347663),(1503,1040450275608510671),(1505,8855270421928506237040),(1506,100953866267494516076961806),(1507,96718234826095207838384153),(1508,1040449725516931207),(1509,9298240006267967611082),(1510,7084261368920888057889),(1511,129208052957354),(1512,1040450275608092807),(1513,9298240006267967471818),(1514,118761684787223),(1516,14508844018487257410486286),(1517,96768768688283),(1518,7564079388915934544008),(1519,968361891486376071),(1520,990912328102273183),(1521,1396180209673625622),(1522,1085496717980950733),(1523,139100435644470),(1524,1058460275534569670),(1525,72544220164529619514024140),(1526,129207381500043),(1527,932345738918355079),(1529,120960976576587),(1530,76171182131347190535807180),(1531,34155991687204313848217632),(1532,544757697290793403921059741836),(1533,118211594018951),(1534,1062978718233125037),(1535,129206173704365),(1536,972895731106177177),(1538,127008962429102),(1539,1117015867454570701),(1541,102266863665302),(1543,1044962121573015718),(1544,130305953980587),(1545,1040433780786192519),(1546,846779546028163206),(1547,16711598134),(1548,547203653097566359689537773593),(1549,1013428126947156118),(1550,932356186829086859),(1551,118761685434439),(1552,39881383643388025501506792008601681967),(1553,29319845722916825407619104),(1554,1441253589946597408),(1555,1058466873409495179),(1556,76473229046739320408719499),(1557,9335110967618539176075),(1558,1139539913039372427),(1559,827009236169709322316370542671),(1560,34156139369260888915304480),(1561,12214255646),(1562,1040450275608289415),(1563,76473229087284912872612040),(1564,846779546498138282),(1565,3579060207452397232153),(1566,65288746528717261354746001),(1567,129758144544970),(1568,12987052816778589241376),(1569,10551785325185745502233),(1570,8412701700842472407194),(1571,8670879544584166523034),(1572,53199119357155448965939336),(1573,12214599734),(1574,8670811983991410868358),(1575,1058466323519676623),(1576,4766930814040091064588401508540555),(1577,1139541007517220880),(1578,39880044870635198900265773264640671774),(1579,113809185431598),(1580,1139528365683449910),(1582,990912328907743437),(1583,8412701696994047139994),(1584,8080642281021287686286),(1585,76473708738656327737770163),(1586,12953501750),(1587,1044962121035997319),(1588,14631510227),(1589,1040455771220271273),(1590,1085463728604979342),(1591,1116992773347090489),(1592,1044962122311000233),(1594,6899902026121131114550),(1595,71032730812578761746538634),(1596,29319698112943136232964110),(1597,1040428282691272873),(1598,711654512695975969),(1599,7933036814230610911367),(1600,968388282986668167),(1601,9335079442422691332250),(1602,972895730300936330),(1603,846779545021571226),(1604,9298023808193931911324),(1605,6899906535768877908119),(1606,111225640025575111036100625),(1607,1121496924475826326),(1608,1896081971361939512),(1609,8377647825138995449960361045000223),(1610,842273197621723275),(1611,1040432681274695830),(1612,96216798019718),(1613,67707852650140067815456912),(1614,981902926938300554),(1615,8523413684433464967302),(1617,968391031765778567),(1618,67707557569739948162424879),(1620,869297544634908826),(1621,1135039063399309484),(1622,1040450824424702118),(1624,1080969473349263407),(1625,1058470171944542378),(1626,968361341193633816),(1627,119861197455510),(1628,129206173147179),(1630,11031603344631304355874),(1631,824252750724522122),(1632,1044962121573064870),(1634,584378731015244136284129812630),(1635,16174923854),(1637,8744666513181148037259),(1638,76171182131347190535766170),(1639,76171182131347188388020378),(1640,127008760782983),(1641,71032730817082911062605962),(1642,1139531115805270173),(1643,1040455769877831815),(1644,1058470170803126406),(1645,120410886193306),(1646,986405979695833227),(1647,864793393640513569),(1649,87421510402063),(1651,788217906391654539),(1652,6899906536318566621334),(1653,56524034363536096271450254),(1654,13577312602188029493265),(1655,34155733468823776722681870),(1656,12617969311018801094687),(1657,1139539913509134509),(1658,1085496717980573866),(1659,26296202859679909463449614),(1660,12322934001327489499150),(1662,8412584591307564245127),(1664,102266662387880),(1665,986391134678106271),(1666,788217906391621767),(1667,8412526042313250930856),(1668,846779546498138266),(1669,6936818044912748806298),(1670,102816082649222),(1672,846779546095444138),(1673,465521978694990563564387024926),(1674,56524108186547236784939142),(1675,810742502202261534),(1677,864790096045736000),(1678,824256600088977543),(1679,864787346394046528),(1680,7084391984856363483200),(1683,8486466157489234174016),(1684,102816753819818),(1685,101716571013289),(1686,76473708738656327804879028),(1687,968374537145409671),(1689,68915671629080378624622727),(1690,1139539913509036205),(1691,788217356300238983),(1692,842269349196808334),(1693,1080977169931051089),(1694,824254950485901447),(1695,1008893738108371040),(1697,8486430102296889712670),(1698,837770147750133895),(1699,9150287705671201398812),(1700,57128054056024804384047118),(1702,1843386),(1703,7084337941660029427745),(1704,981902927475163271),(1705,968370137823658119),(1707,968374535870038150),(1708,837756402579759239),(1709,968374535870095503),(1710,6936818038314403881103),(1711,986391685037899935),(1712,968383331963191431),(1714,846779546699481242),(1715,846779544618786955),(1716,1085468127255675049),(1717,7490220367124035223691),(1718,7600878270131204579382),(1719,435806883542358030672054009992),(1720,139101106602048),(1721,12885688384),(1722,1058470170803527855),(1723,127008962691278),(1725,36574175493945280184918033),(1726,1040445325188653191),(1727,56523923687580201645121566),(1728,96768768532615),(1729,42041784819369028507202486142413168672),(1730,9150404801458388541468),(1731,12987016787981905813536),(1732,13577348635934797389872),(1734,1139531114798727325),(1735,990912328639144093),(1736,1117024664621359272),(1737,68915671624569631903293579),(1738,255041945181199821217651351566),(1739,1121524412602171542),(1740,1058466322915647630),(1742,1117024664621293736),(1743,1044962118284271751),(1744,1117015863091470423),(1745,120406858768467),(1746,1117015867252736089),(1748,1581242),(1749,128104850071694),(1751,255044967790932804960025493521),(1753,8855364996965891448886),(1754,7600878300365559554063),(1755,8670996655768945770638),(1756,1135020365459497041),(1757,7600761199081552486428),(1758,463043377573595008880301309966),(1760,1135033563759697991),(1761,7084252339176946802713),(1762,96768768565387),(1763,9150666051479267508390),(1765,106113476067358),(1766,1135043460975173737),(1767,936862535235526801),(1768,824246703410593945),(1769,828762948495466634),(1771,127558851551271),(1773,1116991675178483832),(1775,16174809152),(1776,1058449279075877039),(1777,34155991763778151293124625),(1778,7600770212331275804806),(1779,68915893012529460567990440),(1781,968375087236792473),(1782,8412728729038313152669),(1783,124806650757288),(1784,8412557571359201657000),(1786,13872496542763753201720),(1787,124806315171975),(1788,932341891634348167),(1789,8670811983992216232071),(1790,8080642278821727559815),(1791,96768164479022),(1792,109413756493959),(1793,68915671629080378624761991),(1795,118210788769881),(1796,102815746203699),(1797,8523220017004298854539),(1798,846779546699481258),(1799,101167351849095),(1800,810742502202245148),(1802,9298240006267967250602),(1803,8855148803289835233310),(1804,65288746528713412862705809),(1805,139098824900638),(1806,1040432681274720431),(1808,968375087236694151),(1809,15680196381248863199246),(1810,869298644481982494),(1811,8671010152272834715817),(1812,8375664084311025746090),(1814,8892389092256384262289),(1815,128654941454504),(1816,1026919682631098536),(1817,8486430115490425069607),(1818,1139516821147631786),(1819,8265069139324829949967),(1821,1008893188151312417),(1822,8486367031562886520896),(1823,1035926881885814886),(1824,11437373169657520111647),(1825,3367548648892260790728930442054176270729756678),(1826,1058448728514478119),(1827,23878056036510077672480790),(1828,1139539913039011979),(1829,1040455771018895529),(1830,65289853522512868277403784),(1831,9150449852304378118278),(1832,1612352995009028134),(1834,3579060206902842753046),(1836,8855301948225745174700),(1837,747778050492341194612722188326),(1838,12322888959833724805134),(1839,1058458625931436205),(1840,932341341542989959),(1841,871585959134056316421513338912),(1842,1121523314097250473),(1843,5111749112996523358098535721697434),(1845,8670992134574984798343),(1846,1040432681274515591),(1847,9298217483321558614221),(1848,9335110967618539217053),(1849,10551893420373096783894),(1850,86441406191725022686732313),(1851,12322861933837510909966),(1852,8670956120622178189451),(1854,23878683284360327426474001),(1855,8080637777419714027659),(1856,1062978719373934731),(1857,101167351808134),(1858,990912328505090187),(1861,279803768724178326555694850080),(1863,123314123386407213708361757),(1864,34154552733070276633559054),(1867,12987449133545864831007),(1868,100616455241785),(1869,91280651564806763794784270),(1870,1072111387911702669827462397966),(1872,240186664156269352916145717279),(1873,1058460275534192779),(1874,96723363809083132045811744),(1875,8080601748622762098766),(1876,981886983952621703),(1877,710614156725252678529719926816),(1878,66196547657538609962229900),(1879,55617266144289887205113992),(1880,8523368657784717525126),(1881,1044962121572728967),(1882,76171182131335094766903466),(1883,8264857503684025696352),(1884,1058466873409683595),(1885,113643491624268673533354039),(1886,6973711525362110013470),(1888,9150512902143969075257),(1889,74960116241692341310070841),(1891,1134993977985212441),(1893,41875144472763757057525538908229812372),(1894,68917073739273562312286415),(1895,986405980031377547),(1896,986391685037818015),(1897,1026919682966642856),(1899,113648177709828271225339960),(1900,927843788423290895),(1901,65288156192370657376403591),(1903,1135030262004154401),(1904,74962256293718160435437736),(1905,61357154665405053803905041),(1906,1008893188419747873),(1907,8855301930079440609313),(1909,711652310518341665),(1911,711654513232846881),(1912,702645114417717281),(1913,8855473044873370263623),(1914,9150512885652569923662),(1915,1116994972370608217),(1916,1135043455740551257),(1917,1135024764042879065),(1918,1053965470992179231),(1921,8412683685340961185927),(1923,9150593986187239162008),(1924,1022435325195247754),(1925,1040449725315760209),(1926,1135030265761964121),(1927,279803768576604378913216659487),(1928,74962256302714915336290446),(1929,9150593952648576835612),(1930,968361891486449799),(1931,864793393237860385),(1932,968370137823649937),(1933,837755302798958625),(1934,9150666051479267262598),(1936,515044717463179285298995609736),(1937,15680241426590918516753),(1939,932332544376094855),(1940,869282149592932502),(1941,15772459210),(1942,1058470171273437386),(1943,1116998272919207993),(1944,118761685377159),(1945,711654512695713825),(1946,1134986276236419087),(1947,8265069192107898028065),(1948,1053965470993203233),(1950,864778000343957537),(1951,1135012669682884639),(1952,2398346975798534291481),(1953,8264762915442097659929),(1954,1008926176184614945),(1955,29319845682366284873023505),(1957,8412683683695116361863),(1958,16926990787607296603275286),(1959,8855364983771751915550),(1960,96723215973969593341706272),(1961,968376734893449369),(1962,5866771764153750175768),(1963,1044962121572802695),(1964,1040455773166362759),(1965,1022419930287661190),(1966,96722736381154319414001696),(1967,8855473083357954695207),(1968,71032767692543465094471831),(1970,8855446047466539458593),(1971,4746653345616207920511946324377632),(1972,9150593953745940783137),(1973,8264961087019841667105),(1974,4746653345616207920511946257268768),(1975,4178651795082777512440015679045646),(1977,824254950485975175),(1978,96768432914478),(1979,1540347076876484630),(1980,1292580927314640918),(1981,12618036865013211848726),(1982,255039526407083772286255489046),(1983,10551893412126692392977),(1984,581900130816564151434351984796),(1985,119861197004935),(1986,100953275899579284265820174),(1987,66496823744058005491163275),(1989,96722588789153246367678496),(1992,936862535235281035),(1993,972895730905047175),(1994,12322785372643577421855),(1996,10588940058398791647246),(1997,68916852234211894783967389),(1998,14508844018487257410486289),(1999,1855536378696826912),(2001,240186966941167111731060932625),(2005,11843318655411645177888),(2006,76473265944736565080580250),(2007,10588822942266880737311),(2008,1058466323519627465),(2010,8670811988390866698375),(2011,7637758287067730985103),(2012,579422134970316177487382798474),(2013,68915671611061580860604555),(2014,1058448728984510618),(2016,1040455772025577647),(2017,7932964730244871307328),(2018,26297162157915291007500302),(2020,8412526041763293757582),(2021,1139513521673158810),(2023,10551749296938616569873),(2024,1585388571379499040),(2025,529526884168629542562048714466003387629583),(2026,34155991687204313848209440),(2027,9150512907648506642489),(2031,96722736381093845670412320),(2032,1080969475833340078),(2033,100953829121806994521063503),(2034,34154552728566677006180377),(2035,12987016787981905428497),(2036,12987016787981637378080),(2037,9335110967619747274927),(2038,1040445325121503367),(2039,8670992137874325233833),(2041,9335137998015013806255),(2043,68915745429563624255717533),(2044,71031291772857638706069642),(2051,1581239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518939 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61216ac1df0c21 0x3d435c80fb00de 0x10c474786d70d76 0x1a7449f89ad0b5a) (w 0x283c08c81150d02 0x20f457c86df132e 0x19a439287270e56 0xf5414d865b0cd6)) (q (w 0x25941b782d516ba 0xeac47d88711296 0xf0c40c83b911ca 0xef41e08e2f04c6) (w 0x50c45988cd12ce 0x1be4b386990102 0x16ba07dc69d12cd 0x21747478739096a))) (q (q (w 0x1c8c39586e1141e 0xdbc29d853707aa 0x258c20780468233 0x12cc1ff84a3121e) (w 0x1a2c2d78469094a 0x21740aa8e8f0e72 0x1cac3708a0f0352 0x14dc1ea80190e46)) (q (w 0x25941b7852f0a76 0x2534498893f063e 0xeac47d88711296 0xf0c40c83b911ca) (w 0x1bc29481431166 0x259c1de83c11c5e 0x11e4b3869d119a 0x3ec49f811904e5)))) (q (q (q (w 0x21c44a580470f9e 0xee447283ab11f6 0x259c46683c31032 0x11e03781431166) (w 0x196c2ed8bd515f1 0x256c76b85f70cae 0x1c9c4bf899718e2 0x14bc1ea80190e46)) (q (w 0x36ac4b1896506de 0xeac11a869b0d32 0xf0471783b911ca 0x50c4598967077a) (w 0x21c466806f0a52 0x11e4b38611008e 0x3ee0de811f0445 0x325407d80b30e8d))) (q (q (w 0x24c4023883d02da 0x259c1de83c11c5e 0x233404087f30286 0x3ee16a8818808f) (w 0x16ba08cc0890231 0x15ec555808513a6 0x41c52c890f08d2 0x3f4c3a380870132)) (q (w 0x5540b781a9034e 0x206447d88711296 0x11c03881431166 0xf0c1dc88e501f6) (w 0xf0471780431262 0x1fcc4668967077a 0x35ac2b540818102 0x1f3c04083250ae6))))) (q (q (q (q (w 0x6408c86e1141e 0x14dc41e87230e56 0x914572852f0a76 0x1a4c4b18965127e) (w 0x1c434d86990d3a 0x22cc03780fb008e 0xf0c47288190286 0x24c41d583b9077a)) (q (w 0x21c44a588cd12ce 0x9dc307404791f6 0x64391890f1342 0x3bf406889d109de) (w 0x9141b78287107a 0x24c411a88b31872 0x1a644b28047119a 0x1c4176869d127e))) (q (q (w 0x1a6c4b1869f11ca 0x3c0c3e7406f92ce 0x256c13a8c8d0262 0x258c4a6823504ee) (w 0x24fc34c89650d36 0x39ca040c9670d3a 0x1cc2036c06d020e 0x1e4c098826f010e)) (q (w 0x8d413b808104ea 0x23ec438894b129a 0xbb449f869912ca 0x3bf434d896311ca) (w 0x2064b3869f0d3a 0x12b403686e113c1 0x96c2f6406d85da 0x8d42fa85f712b6)))) (q (q (q (w 0x1a644b2869b12c6 0x128c2ec40fb92ce 0x3ec6f181950f9e 0x2484767852f0e8e) (w 0x3bf4036890f0102 0x1a644b288cd1262 0x2394176869d127e 0x259c34d89630d3e)) (q (w 0xa7c15b869680db 0x2f841d180690b8a 0x20f40b68d5f159e 0x24c4038806f00da) (w 0x259c34c8047119a 0x2cc09581bc80d3 0x18ea040c16d00df 0xa2c2e2869708fe))) (q (q (w 0xe941d185710ae6 0x203207dc6990d36 0x34741ad836304f2 0xa2c1ce8e2f1a5e) (w 0xd945fb411984aa 0xb8448780ed095a 0x34447308f7305be 0x20441e8efd0232)) (q (w 0x9d42fb800504aa 0x239411a877112b6 0x259434d89630d3e 0x3ec34e893f0d32) (w 0x259c466804700d2 0x3147b640ed9262 0x1a5c09e8589121e 0x647ac894d15ea)))))) (q (q (q (q (q (w 0x22cc41e836f01a2 0x24fc0b681670e36 0x239434c89650d3a 0x3b434d89630d3e) (w 0x3ec0b78747046a 0x23344b3804700d2 0xc0421b41199262 0xac0118d811ece)) (q (w 0x647ac8119024e 0xdbc14580d11c5e 0x22cc61c883d0e8e 0x3b40b6816f0e36) (w 0x8d403480fb02ce 0x239402388cd1262 0x259434d89630d3e 0x259c34e893f0d32))) (q (q (w 0x55475581a680d3 0x1fcc1d1853f021e 0x11c4668f4b064a 0x644a68a4d0b16) (w 0x77c459836f01a2 0x24c4034858f1032 0x1a644b2869d127e 0x1a6c4b1869f11ca)) (q (w 0x3422076c22312ce 0x38bc076883d02da 0x24c461c82930516 0x16a2076c047119a) (w 0x28c48787cf05ee 0x15dc34d8963016e 0x24c42c7881903be 0x1a7c472869d127e)))) (q (q (q (w 0x3694326411992ce 0x1dfc30187cf0262 0xb7c1708ed30602 0x95408c82dd123a) (w 0x256c13a85f7000a 0x253411a80ed0ee2 0x259434d8963119a 0x163c40c81df0d32)) (q (w 0x1a7449f893100d2 0x3b64b3869f11ca 0x9c7dc87dd0729 0x6f479382291c1e) (w 0x5b4002812b053e 0x46434a87aa8233 0x20f40b68d5f0746 0x11c466894d00da))) (q (q (w 0x1a42c586990d3e 0x3b403889671262 0x8dc23c895a80db 0x1c8c4d082c9139a) (w 0x30e41b7828713a2 0x1c4176806d1166 0x163c40c81df01da 0x24c411a8069149a)) (q (w 0x239402388cd129a 0x259434d89630d3e 0x259c34e893f0d32 0x74c768883c80d3) (w 0x11c4668931037e 0x1a7449f869f11ca 0x18342fd406d92ce 0x11c46682c705da))))) (q (q (q (q (w 0x22cc117896512c6 0x176c217840a81db 0x2fdc75d868108e6 0x17dc6c486570cd2) (w 0x546e3895b1dae 0x8d40cf834b046e 0x25fc51789631296 0x2a5c39389970e46)) (q (w 0x25941b783d90e52 0x89c12c8dc6802b 0xc6c32d8a5f1dae 0xf643938997002a) (w 0x24fc02388cd046a 0x22cc1b7822b0d3a 0x2394076807112ca 0x259c34d86990d3e))) (q (q (w 0x31408787f2802b 0x6411b826f1e9a 0x360405180d105ba 0x5540b68227107a) (w 0x1a7449f894d1262 0x1f3c4b288b306de 0x3444149896305ee 0x2334023801505c2)) (q (w 0x1a403680ed00e2 0x1a6c34c869f11ca 0x53c10340c592ce 0x6f407280e10aba) (w 0x360405180850076 0x86c2c58a4d0b1e 0xe8c07d8ab7066a 0x34443e78293018a)))) (q (q (q (w 0x1c400a82e105ee 0x23344a6893101da 0x239434e8699008e 0x259c34d89630d3e) (w 0x560368069045e 0x36941b28eab16a5 0x34741ad89210fe6 0x89c41e82551a5e)) (q (w 0x17ec52f815502da 0x1b400a83230746 0x259449f8069045e 0x1a6434e88e512c6) (w 0x259c498869f0d36 0xd6200ac047119a 0x11e092824f0712 0x1a61ff85431751))) (q (q (w 0x1b6127838b08ed 0x3164d785f71ca1 0xf7a068c6730f25 0x3e4405d40ed8ba6) (w 0xc3c1c883e68177 0x4661e1875a81f7 0x201c41581c30f79 0x5a43bc413d9e66)) (q (w 0x61609d82528287 0x3ea122c29119e9 0xc4414240fb8402 0x94e0ff85968403) (w 0x39e2131c3f31e95 0x80c04f427382da 0x4060e58100813f 0x1a2a0d7c1cf035d))))))) (q (q (q (q (q (q (w 0x2dc4737420387fa 0xa160e88f4684ef 0x9aa14dc3f509f5 0xe741cf426b8b96) (w 0xb2602f8426856f 0x1a5205dc0050175 0x5a47dd42d582d2 0xc461f684de861f)) (q (w 0x3a06dc1d301b5 0x19d413a400f811a 0x98e1fb826284eb 0x39fa164c0050591) (w 0x2b4187431f82de 0xd4e221835e861f 0x6a2007c1dd001d 0x14a47f4435f9312))) (q (q (w 0xe441c78006872f 0xe7e04c80708723 0x34da1efc2eb1f39 0x5843d6440b823e) (w 0x10be297878e884f 0x10de1e083bd1bdd 0x35f413e80b71e21 0x6aa221c41f13c6)) (q (w 0x2bc4413447b9f32 0x12d6171826a88ff 0x4747bd44df86ee 0x13ee7f4883489e7) (w 0x2922282c69d1275 0x2244f8456b85c2 0x271c640458985d6 0x25e4546849c8b2f)))) (q (q (q (w 0x171679a88428b53 0x1f522ecc08d0fa1 0x264046884303ee 0x17c0318c448bb7) (w 0x17b678b88c48bcf 0x22e22f7c1310449 0x25144b687f9158a 0x1836765819a8bf7)) (q (w 0x183e3f0837b11a1 0x23a2308c271174d 0x11fc420463b9ed2 0x168e2d1889e88ff) (w 0x22d4473836f12d1 0x1f8c55f88e68caf 0x237446b88e311d2 0x20ec62a88408cdb))) (q (q (w 0x1a360878a3a8d17 0x27ba34ace371069 0x24443f389131dea 0x26448846b3921a) (w 0xdcc55f46bf907e 0x1b3e203850c8d97 0x18da36bcfb705bd 0x3b431246d983d6)) (q (w 0x3ad412140ed8c3a 0x2a2236fc45d0532 0x214a37bc4930eee 0x5b445d46f982d6) (w 0x1d4e34f88e28e4b 0x20ea3adcef31221 0x34023b0c8b1023a 0x1dde119822d0462))))) (q (q (q (q (w 0xc42c78bed0079 0x234a01ec8d3002a 0x76c3e347798d32 0x1dee4ac881111ba) (w 0x1e1e47384ad11ad 0x14a3c5c4ad119d 0x1e46247846d07d6 0x14346788d6d0ec1)) (q (w 0x1c6449e47618a1e 0x14343b08d428e33 0x24346c489128ec3 0x1b3a3d0c649095a) (w 0x21023d6cfe914a2 0x4bc3dac7d906f6 0x1ede1b2835d1bd6 0x345a3e2cb8f0e5d))) (q (q (w 0x3cf23e7c2fb0602 0x1c6a1dcc3b90786 0x1f3c6bf47f18d3a 0x203671280fa8fe7) (w 0x1fca1dcc3b91085 0x59c01847f38456 0xee441e8b9b1067 0x3cf47778dca8773)) (q (w 0xe3c68943b98772 0xed468b438f87ce 0xc14406838f0766 0xe3c513871a871f) (w 0x38521c7c1bf0772 0x90c184872f1cd6 0x20f416389d71bc2 0x20361c787f31d7a)))) (q (q (q (w 0x1cbc0a480291bf5 0x5416389d71a52 0x3af40bc883901ae 0x378400a40d781fa) (w 0x35e75e80d7107b 0x1cbc05180371891 0x5e406b87cf1a2e 0x1fcc1c78ebd101a)) (q (w 0x189206bc1bf0772 0x271472e4179850e 0x4742ef438f8bee 0xbbc6ca43b9880e) (w 0x222447445df811a 0x52a3e7c8e711c6 0x3e5219dc1510676 0x206a3f9c5f10802))) (q (q (w 0x1922406c83f038a 0x2cd4707486185da 0x4ac0db81bd03ea 0x401c4034863a00e) (w 0x21c61b9837b1006 0x250a439c38d1cd9 0x79c3e948898d3a 0x21c43eb48b39286)) (q (w 0x28bc32e850e90e3 0x5fc06448c18eaa 0x12e43688a0f1fce 0x5fe5d58dc68193) (w 0x1f5c3f681df0fc5 0x230e0eb88108da3 0x12bc0458e230dc9 0x2dc41ff48c99efe)))))) (q (q (q (q (q (w 0x3ec41ff48f19f62 0x391445d4905989e 0x1c74383834d010e 0x1ef2487c10f0dd2) (w 0x1e1c4ec8d9918ae 0x16c42518ddf11ce 0xb1c46d890f0ede 0x3cbc45088e90a7e)) (q (w 0x243e3f185a7030a 0x196c6cc80870b55 0x23ac34d878711b6 0x169c0c287a5158a) (w 0x10cc27a45ab8946 0x4fc1a68011011e 0x1c7438381a70282 0x11c42d586e90db6))) (q (q (w 0x235446f85b10b5a 0x169c0c2853f10a2 0x196c5624011821e 0x1d9c38e89970696) (w 0x243c03880110ede 0x228447487e3021e 0x49c42940119e5e 0x6443498332827f)) (q (w 0x6dc5f082d50752 0x279c0318025025e 0x3cc403188528283 0x3e6c16081470c42) (w 0x23846f88291074a 0x189c02041478646 0x35cc2d38d7b0416 0x23ac6ef88e71962)))) (q (q (q (w 0xe2c1c488e90fc6 0xd841b181b7028e 0x356c3de8d1f00e2 0x10646d89e7025e) (w 0x18c0a08a9d009d 0x236c02089e700c2 0x279c020802510a6 0xdfc68d404191ca)) (q (w 0x18f430b8c468283 0x32c20a3cbcb0912 0x18920c2c4c9098e 0x30720c8c61d145a) (w 0x3ac420d843388ba 0x46008882a88e3 0x672263c0371db5 0x223c5a1433f867e))) (q (q (w 0x116446d44f582c2 0x294250900711ca 0x236a2d5d00710a6 0x132c47286179b32) (w 0x185a265d007014a 0x38640a04617814a 0x187427f8633029e 0xffc435890515e6)) (q (w 0x1f8c46d900711c2 0x132424b88dd1876 0x23644c786170946 0x132c80380a50b86) (w 0x107c20980210056 0x214c2d588e50802 0x1c9446d4141a00e 0x504415812b1e4e))))) (q (q (q (q (w 0xb120a0d00710a6 0x125e80381bf17de 0x22ea265d0071bbd 0x4ac79345aba00e) (w 0x1b6e80388da8c2f 0x32c238ec0b71f69 0xa1c16588eb0c56 0x1c962e1861d0c4a)) (q (w 0x132c2fa837511cd 0x2a5c386872518ce 0x20ac04481a90dca 0x5540b3816d027a) (w 0x11645c98cdb0946 0x214c38e80710db6 0x401c0a085ab0f7a 0x520a0d00711ca))) (q (q (w 0x22439843758e3a 0x5b430b45ab85d6 0x69c08b823a8c2f 0xebc36186e90afe) (w 0x28843c9808f075a 0x314c4b986490362 0x1f0c3d887cd0faa 0x189c03887c90f7e)) (q (w 0x1894143839d0b12 0x55403885c30c3a 0x383c6cb887a8b13 0x2d5c57386510046) (w 0x2e4c12d841f18ce 0x128c2c4465188b2 0x336c0b38f331726 0x2fac26c458988b2)))) (q (q (q (w 0x20fc0c880870106 0x1ecc17588430d36 0x19442e182770b12 0x5422c8b930946) (w 0x504803837500e2 0x33a431241418c2e 0x336c2e1802d0056 0x29422c865115ce)) (q (w 0xdd627c814a84ef 0x140a082770029 0x9de34284768283 0x277a0a0c1410061) (w 0x13e680381bf17de 0x247c4af8c411279 0xd8c1408df08b13 0x1fb22e8c5d106c2))) (q (q (w 0xfec042468593de 0xdfc1ac46db8462 0x1c960a088d28e3b 0x8c35847c38d32) (w 0x1f2657380148d63 0x10740988e0f0482 0x1f0c7c986870f86 0x271c5ee8c7e8d0f)) (q (w 0xdc052841d168e 0x6fc803863709e2 0x3aba3e1c1251946 0x140401a437f86fe) (w 0x38c4e380ff0296 0xd6624807d0572 0xbc07f84130abd 0x1c1278a0d187a)))))))) (q (q (q (q (q (q (q (w 0x1c6c278837f006a 0x29401b87c317de 0x1a1c80381bf09f2 0x13fc1ba4035824a) (w 0x12f42cf872486eb 0x11645c98f2b0d36 0x6521bfc0150062 0x222c038441385da)) (q (w 0x2a5c325841305c2 0x125a25ec5b10ed2 0x304c4654035806a 0x336c25e8d590bee) (w 0x23441bf88cf1232 0x116480388bb0d0e 0xd4018803d002a 0x2d46ac4497918a))) (q (q (w 0x107413789ed1552 0xf434e84970262 0x9be00a84a30062 0x54137891b0061) (w 0x19442e188f084df 0x4c45988ca309ce 0x5413781411f26 0x1ab42608b4884df)) (q (w 0x10745988ca309ce 0x1a1c80381410262 0x541bf826f11a6 0x3cac22c803084df) (w 0x51a137c01504de 0x138431086930986 0x309c14c816f0a36 0x11647958ecf156a)))) (q (q (q (w 0x86410e862486ff 0x1164137837f092f 0x125a1bfc0150062 0x54018845904de) (w 0x541bf8773097b 0x1b7c199437f8062 0x122451280b103fa 0x36dc1d486930582)) (q (w 0x138431085c3074a 0xa641c1816f0c72 0x401c7678ab5184e 0xdfc24b84591e56) (w 0x54137803108b2 0x17c1028cda8163 0x7f622d80831f62 0x24643c487550a19))) (q (q (w 0x1004038869d10c2 0x2a0c31388cf0032 0x128c34d89f515ce 0x3a14032805f0b92) (w 0x2bcc52684db0ae6 0x22ec4c185c303fa 0x401c00a88d30eee 0x12f422d80b10ef2)) (q (w 0x2c2c28941fd8062 0x11647248b1684df 0x136c137886086ff 0x1c42008af3119e) (w 0x20c251869b0c4e 0x2c6c2e482c915ce 0xdfc00c8cdb00be 0x260c46988bb0b86))))) (q (q (q (q (w 0x401c22c8f2b097a 0xc40fe81070162 0x122432a40b1802a 0xbf416b41fd8906) (w 0x3cfa137c2550516 0xb26803871b0d3a 0x1c6c0f28dd10da1 0x1a6440f437f837e)) (q (w 0x3cc1998b9a8707 0x79418b86d08907 0x206225ec77b0e36 0x8ac59444c188ba) (w 0x50c366830e89f3 0xe920a1c293000a 0x2062187c3bd094e 0xb7c1388e1117fe))) (q (q (w 0xa4c033805f1b8a 0x1884031818e894f 0x8dc0cf45018526 0x140400a419f85be) (w 0xe941e086911c22 0x2014149830f094e 0x30ac018430f903e 0x129e40f8805002a)) (q (w 0x1dec3eb809b1119 0x14060df871b03ca 0x16c455d81f11a8d 0x2643d88a0f0ff6) (w 0x2b945638e7d0e56 0xa1c176838306fe 0xc3c03884a700ca 0x1a7440884ad079e)))) (q (q (q (w 0x3c4c2d8437f903e 0x1ec40dc81bf03e2 0xb2c04c808d0ff6 0x1c8c39589a1141e) (w 0x1941bf8d8507a6 0xbb4253828700c2 0x2044256830f00e2 0xc3e1c1881f0d3a)) (q (w 0x16c415785370809 0x1cac54b8a0f173a 0x3f541ec85fd0e52 0x203a1bfc2ed1d16) (w 0x6fc38d877b140a 0x207440485a706fe 0xe0c6c283cf061e 0x129e34e881e86ff))) (q (q (w 0xdfe1bf855f9022 0x140640883cf0a01 0x1fec44681f10f61 0x124c7ca8087011a) (w 0x6409485250802 0x2074294852f1a8e 0xabc1d8459f8706 0x2a5c1ec8b9d06ee)) (q (w 0x17fc3b787690e5a 0x29f42cf84131fd2 0x1a74408850113c2 0x1ff4409837f103e) (w 0xbb41878383103a 0xdfc256855e86ff 0xc6c02f819e86ff 0x50c52f83a50e36)))))) (q (q (q (q (q (w 0xe0c40e88150526 0x200c1d58805079e 0xdfc400881f0d3a 0x8544024143861e) (w 0x50c17082f70f62 0x30520a1c37f1002 0x9d440282931c16 0xe0c40e869d1022)) (q (w 0x200418783ab000a 0x50e40f814306fe 0x207a0cfc0611121 0xc3e40382158d3e) (w 0x1a4c6b341438286 0x20140b785730872 0x205440f84c10062 0x18820a1c1431016))) (q (q (w 0xe94469437f8c5e 0x1a6c40f44c18756 0x50e0a185019036 0x167e20080870211) (w 0x335a2e4c6530bd5 0x96438245ff8052 0x5fc1b0463999a2 0xa046e3417f84b6)) (q (w 0xa0c30a46518bd6 0xd846c24283888e 0x1cda223c38306ca 0x49c39b4687824a) (w 0x1c960a187368dbf 0x200416e82e117ed 0x85440384471faa 0xe0c40e85f7095a)))) (q (q (q (w 0x140440581430dbe 0x1d7c016841d102e 0x1b7c29287251e62 0x50c2978d470032) (w 0x157c2948383103a 0x157e25e8736888f 0x50c1e784a71022 0x1cda187c30f088e)) (q (w 0x33ac0de44478256 0x1cdc36fc0b304aa 0x1dce0a184470e4b 0x6fc04380cb1021) (w 0x26ec0de88631016 0x111c18783831e4e 0x203a065c2eb0286 0x1ec470880cb02da))) (q (q (w 0x200439b83170c06 0x50c22380dd0ee6 0x1dce7d589d08197 0x1a6c408881b097a) (w 0x201c187881f0d3a 0x50430b8240897b 0x50c22384bd1016 0x207440380cb10e2)) (q (w 0x32e0a187370706 0x111c06587251001 0x234a065c8050286 0x12cc2be42418d36) (w 0x1a042d885ad0862 0x1cac4cb8a0f1582 0x10c617683d90e4e 0x207c34d881b0abe))))) (q (q (q (q (w 0x202440984a71022 0x36141878143103a 0x111e40383830196 0x204440381430abd) (w 0xf6417b881a897b 0x1dbc40f872d0d36 0x2e43d88dbb0b62 0x6f22afc30f014e)) (q (w 0x54402816d1ff2 0x12f42af81430062 0xe0c0658d851022 0x129c2238801100e) (w 0x128c6cc880a8197 0x204450785b11fd2 0x207c7ae869d0e56 0xc3c4028031002a))) (q (q (w 0x1dfa223c8070a02 0x21c46c281430d0e 0xe0c40e844706ca 0x33cc40f4447900e) (w 0x49469985c3002a 0x361440287371cda 0x50c40a836510e2 0x12f64038383103a)) (q (w 0x204c34d84311035 0xc3c1c1881d1012 0x10c640f84a71022 0x201c2238801097a) (w 0x3fa44f98572888f 0x1cac5cd8a0f0d26 0x540d48f5d02aa 0x206c4028eab0062)))) (q (q (q (w 0x207c34e869b1022 0xe0c40e84311002 0x32c3fd8807061e 0x1cda187c447010e) (w 0xc3c1b28d851c1e 0x201c0a18383088e 0x50c253871a8287 0x6d2065c2150196)) (q (w 0x3ca204dc15d0136 0x7ac04d41438246 0xac36f8c128137 0x6d612b8fc10846) (w 0x17044e480b30435 0x7e420c421581e6 0xe0e0fa8dd0861f 0x10c604382d11789))) (q (q (w 0x1a32223c74919d9 0x2c0c01844a786e6 0x32438744bd802a 0x224177897d13e2) (w 0x310c1b98a448113 0x70c7e742ef821e 0x14060b38bba8387 0x2a9a2afc98319a5)) (q (w 0x43c739461782c2 0x1b7e2c780f68d0f 0x7941bd853f1f45 0x152c34e83a68e4b) (w 0x14bc28847498ab6 0x29fc2484511880e 0x15d42b8844b0aee 0x1d8c7e8856e8f63))))))) (q (q (q (q (q (q (w 0x6a43ff86e10896 0x272a3e1c7b102aa 0x8c4e447d788e6 0xdcc1a647fb8052) (w 0x10b629a842c869b 0x9d2198c3311495 0x113a3fec25504ae 0x1d0420680130002)) (q (w 0x2ec452c80530dde 0x16bc5bf85370af6 0x29f454b8a0f0b62 0x12b439187290e56) (w 0x1bbe05883248027 0xae411583b30631 0x107405b84a08e83 0x9c42f8480188b2))) (q (q (w 0x12ec5f4427184fa 0x202e12c8dfa84fb 0x234a407c2b91c51 0x102409c69d16d2) (w 0x346a40ad0071a42 0x1a2417e8e1d1a52 0xb5c80388e10496 0x203c1d0468984ae)) (q (w 0x203e12b82d71c3a 0x17c424885f51389 0x112c3de80270962 0xae45ff82fb0dea) (w 0x21c47082791be2 0x235c16b82e11392 0x1a2447382570dae 0x3f8a37ad007052a)))) (q (q (q (w 0x4f42588f7f150a 0x314447583c30f7a 0xadc7418b9b013a 0x1bd464b8e0f020e) (w 0x1b5c68f88d71056 0x239c12b89c911c2 0x1a2680382950d12 0x203c7b98ae110a5)) (q (w 0xa543448a4b01e6 0x17d42184689a00e 0x1a2445d443199da 0x3dfa344d007110a) (w 0x111c1be46f58392 0x401c34488e4888f 0x20667988a6a8d13 0x30bc0df8e9d0ea1))) (q (q (w 0x4ca40ec12f036e 0x3e147bf413389ce 0x2f7c3ed48638116 0x4dc04d4871914e) (w 0x21ee31b8f548137 0x26c3f584f50fb5 0xf3c36881bf10f6 0x21c42d287ed1dd6)) (q (w 0xf3c2d28eeb0da2 0x229204dc7ed037e 0x124a2d2c7b90116 0x44c45a46d18ea2) (w 0x9a416647db8fea 0x1b8c50a82391c82 0x27ea134c6e50e1a 0x112c06747eb821e))))) (q (q (q (q (w 0x177a438c61d0c3e 0x5bc49a45df8962 0x259243dcfed0e76 0x19e03385c31aea) (w 0x2dc4b28ae71269 0x19c39d8e61005a 0x2dc39d406790f6 0x892376cafd0dda)) (q (w 0xae457d8629016e 0x1bb436683a51bb6 0x34546ed406780ce 0x10c2314c611192e) (w 0x6ac3728a970e9a 0x25a42588629020e 0x144aa83410646 0x73c170808704ae))) (q (q (w 0x2b4420809d0fa6 0xb5a1a0c2c70d12 0x2b8c00a443185c2 0x1f4c0e784b11442) (w 0x1bc4208d3d0146 0x23a4125843112d2 0xeac422900704aa 0x170c033891312aa)) (q (w 0x2592037c73b074a 0x170c037893507b6 0xf046ed406f8752 0x376a218c6cd074a) (w 0xa54366818f1a72 0xa54218896c8c53 0x1fec64b88448863 0xe941d48215017a)))) (q (q (q (w 0xc041268d2b0c52 0x19c218806f18f6 0xd0464a4215852a 0x18a42188c7b042a) (w 0x19c489806f0752 0xd943c64215852a 0x325c0e789690bea 0xb1c344824b1482)) (q (w 0x2104033891312aa 0x1ba408786f48683 0x33b40a787930fee 0x278c2fa89691b22) (w 0xb8403389130812 0x38343e987fb1bc2 0x30e419a822b116e 0xb8414a8341052a))) (q (q (w 0x1f4c42087fb1bc2 0x2da434f84f88683 0xe6414a85c31872 0x8541cc8de10812) (w 0x73c7718d748863 0x92c47485c312d2 0x1f4c1a08431200e 0x28c013801b1082)) (q (w 0x378439d82d10166 0x17c0aa89550732 0xa540338913042a 0x23a40e7835e8683) (w 0xb843a08cfd06bf 0x21c42080bd17b6 0x17c0aa806712aa 0xd041d083ab042a)))))) (q (q (q (q (q (w 0x1c82033c7d3052a 0x28c39d43998166 0x8541cc805f00ce 0xa541848bda80cf) (w 0xd7a218c067042a 0x1f4c5ed82e1060e 0x55404380670862 0xa541a083a10756)) (q (w 0x259410a83991082 0x1854140815280cf 0x26c3f142158506 0xaec15c8bf88137) (w 0x1ecc0e587ae8503 0x7840e787d88577 0x83c55c42bb8576 0x30e2109c2110426))) (q (q (w 0x3b342b743418522 0x2ea1afc45b1d0a 0x288c133840f01f2 0x2ee22d835f163a) (w 0x3b6404681f70f75 0x176448840f9917e 0xd7e341889484cf 0xb46428c691641)) (q (w 0x1454222802e8733 0x52218cb850aca 0x141cc80b31392 0x2da21cccd5302da) (w 0x86c10e83071c6a 0xc1e14a816917b6 0x1b3417c8fef1bdd 0x251228ac295060e)))) (q (q (q (w 0xe6453645d99df2 0x1a0e10c88908c53 0xe661cc8d571095 0xd0c376cfbd0029) (w 0x32521ccc6290732 0x986314839904c2 0x20fc41a89b90c91 0x5d60ba819c8733)) (q (w 0x191a314ca470359 0x2a621c2c649070a 0x2f7c75b4647896e 0x1c862568b768deb) (w 0x150c45c858b0061 0x3a2c7ef4741915e 0x229434f88a11e5e 0x1a6c2a78fb1116a))) (q (q (w 0xc400a872d149a 0x14a42bb85ad0ede 0x1e3645785911156 0x22ac3c681c71865) (w 0x1d0445c88af0b22 0x3fac00a45919006 0x22e4457899f0062 0x241400988a48e83)) (q (w 0x3fac7ae88b51156 0xc400a869b0d3a 0x142c45788a3115a 0x209c0e288b9116e) (w 0x1d04637880304c2 0x22e23a0cc651142 0x150c01880151fd6 0x281a3a0c8af0e82))))) (q (q (q (q (w 0x267c143878d8c62 0xeb41d78f5106e2 0x228457282ed13a2 0x22e434d869f116a) (w 0xc400a872d0d86 0x212445685ad0ede 0x1c44018529115e 0xdc62eb8c170e82)) (q (w 0x1ebe2fe84b70329 0x283c45287830b61 0x1bfc110872b0026 0x228421082ed0f5e) (w 0x1a6c34f884b116a 0x21244568015184e 0x22dc28585291146 0x15ec2bc88a91172))) (q (q (w 0x1c42c8880306e2 0x50a110cc170e82 0x22843dc8bdf18ea 0x77c0ee88270fbe) (w 0x8840df81c703b2 0x1aac45041439006 0x312a1b8c1d70443 0x27bc4bd41438286)) (q (w 0x22dc3a080710a52 0xdc40a188b1182e 0x884401854b13f6 0x1f7c4f78be68443) (w 0x22dc29488af133e 0x30dc00a43719142 0x17dc0ca84ad114a 0xfe434d88b505da)))) (q (q (q (w 0x77c45c837107e6 0x8844558c651142 0x22dc0a188b10b86 0x22bc3a08071182e) (w 0x3c1a0a1c8030a52 0x50c44f422187e6 0x317448280148287 0x22bc5f38fe9114a)) (q (w 0x22a42bb81430a52 0xebc2fe840486e3 0x10161eb864b0c92 0x1aec54084031d1d) (w 0xa5416d8377010e 0xbd417880711eba 0x12b420282e105da 0x1a6c48288b5114a))) (q (q (w 0x212445688b7180e 0x6429488af1146 0x228445485790b4e 0x397445842f18d3e) (w 0xa5416d8c7b010e 0xb6e17082ed00e2 0x227c00a869905e1 0x1dbc3b4872d152e)) (q (w 0xbc6401814306e2 0x1ee418b8a051095 0x7640ee88270fbe 0x22a417881bf038e) (w 0x5f42cd41d99006 0x169417b828514ca 0x241445a88a51a76 0x16ac0388feb0d36))))))))) (q (q (q (q (q (q (q (q (w 0x228c42488ad0f72 0x77c2d6876f115e 0x202c10d417d8a52 0xe845cd88b102de) (w 0x299432583ab0bee 0x14a42d68769152e 0xef42b14285852a 0xa1417082db1bc2)) (q (w 0x36c038829509ee 0x155c45a88b7095a 0x228c42488ad0d36 0x16b43b18a7d115e) (w 0x77c00a889f02fa 0x228429481430032 0x5f640181d90d3e 0xfe422a858b12ed))) (q (q (w 0x5f434c856083b3 0x76448288a50b4e 0x30cc4578143002a 0x5f634f88a08287) (w 0x22aa0a1c1430061 0x22e40a182858d3a 0x39d42988b628287 0x1a747b5817c85b7)) (q (w 0x16f2178c8b90066 0xdc607f8193099a 0x1b1c03f80d908f9 0xdc40a540d9808a) (w 0x218a1b8c07f0ab6 0x3da201c6e114fa 0xbac6ca447d88aa 0x158645988e88aaf)))) (q (q (q (w 0x22ec40281df1189 0x164634f871a8ac7 0x54e1c8803702a5 0x17b21c8c43b1959) (w 0x2cea21dc5990d3e 0x10ec34f82c5037e 0x2f7c429443b8b32 0x7944614599914e)) (q (w 0x166c6e188dc8b37 0x10ec34e859b8136 0x1a742c8443b8d3e 0x25cc18b88528b23) (w 0x1f3a2fec2c705da 0x346c2e8806d0be2 0x29f46af87890782 0x112c5098491050e))) (q (q (w 0x23ac55b804119b6 0x8c043803102da 0x18fc6588025004e 0x1ef42588d1f110a) (w 0x82a020ca690142 0x15cc2928b470b6a 0x284c2258cd519b6 0x22444758287168a)) (q (w 0x5b40db88e1002a 0x9c01180870062 0x347c442863f1962 0x29a405087bd0962) (w 0x16d402083608b6b 0xc2020c023004a 0x67a2dac81519ba 0x214c03185b51a42))))) (q (q (q (q (w 0x2d3c0d540418082 0x5448280308b6b 0x9b419583b08e83 0x27445728413055e) (w 0x1dbc39684ad173a 0x5f47f48769152e 0x1a6c73888b51102 0xc43a088b9114a)) (q (w 0x22b4294889f002a 0x5dc45782f11092 0x9b652a88ab0286 0xc40b3845518bd) (w 0x50c457889f002a 0xc920a1c26d07e6 0x9b61d1819b066a 0x2b40598d4f10cd))) (q (q (w 0x1e0e0b48c948827 0x2c43381e710a5 0x1ebe10e84228017 0x1ee6059825905bd) (w 0x31da3e7cc25192d 0x374a3e9c80b043a 0x8d414a85c11c52 0x1a6c12b86990ee2)) (q (w 0x1ee458087ae8b83 0x88a3ecc2951392 0x1f6411a8dc70c72 0x1c1405c84228c73) (w 0x17043c186388e0b 0x18e603886990d36 0x18e43ecc259042d 0x170603885c10f06)))) (q (q (q (w 0x326231cc36f07a9 0x5414a87830f72 0x343454147838172 0x5063c180b90282) (w 0x5a409b81f314b5 0x1fec183413794e6 0xf940dc81bb002a 0x4dc3ec82dc860f)) (q (w 0x1c12183c307200e 0x1a94713824d046a 0x37bc5d643e58166 0x1aa40a083e51a0e) (w 0xc1c1d98a570766 0x145411a43e58b82 0x401c70683e68a2b 0x108c16982d11aba))) (q (q (w 0xc1c1f280b30a2a 0x5043d743078282 0x20f21f2c0ad0166 0x2f6c241442385a2) (w 0x35dc2118ff7002a 0xf9412682d305a2 0x50618385c10282 0x54018816d0905)) (q (w 0x63c00a424d8776 0x85a126c24d10fe 0xa544e4804f0f72 0xc1c0a0824d002a) (w 0x506038804f8b82 0x1412126c16b109d 0x8b443f42d18b4e 0xa22183c2330462)))))) (q (q (q (q (q (w 0x152c60043e58552 0x120e2c28d8e8847 0x8cc11682d110fd 0x173c56b42d18462) (w 0x2cec36d45058ba6 0x20e40f8827304f6 0x26d404380990fde 0x177c2038d950f96)) (q (w 0xbb41a18c051c7e 0x174c2e7835700e2 0xfdc1fd84d51a36 0x24ec282890b095a) (w 0x8c442f895105a2 0x21b21fbc22d0466 0x21c3d843fb8256 0x6dc0de84e5037e))) (q (q (w 0xff4139816d07f6 0x3e521fdc5051216 0x13c468b86730ea2 0x346c47b88690b8e) (w 0xb441188233045a 0x24ec71f840707f6 0x173c1ab807105a2 0x217c282890b0ba6)) (q (w 0x2eb411682330462 0x1c417683f7115e 0x346c2e985cf06ae 0x12b41188233045a) (w 0xb4449d85051216 0x20e21fbc951060e 0x21c4043809918c2 0x173c1ab807105da)))) (q (q (q (w 0x8cc1168d1b0ba6 0x141448584ad0462 0x34a168c2d11276 0xa1c2fb89cd0d86) (w 0x1a6430f89551d86 0x22bc6028e3f047e 0x1c417683f705a2 0x346c2e985cf06ae)) (q (w 0x25441188233045a 0x540188777060e 0x8cc34d887e81a7 0x34e0698231045a) (w 0xb4602481311a89 0x8b443f869f01a5 0x26da069c2330462 0x219a057c023015e))) (q (q (w 0x7ec7c3422d979a 0x8c01587c883f7 0x25b209cc0b10272 0x4e427442319e1a) (w 0x6ac70b83988273 0x1dbc3b486e9152e 0x163c77284410b5e 0x8dc12e82291542)) (q (w 0x18845ab85770c4e 0x179c2e180710ae6 0x260c219805f00c2 0x128c573808708b2) (w 0x271c24b80d31692 0x11645a480230986 0x41c01884e115ce 0x34c09c851b0162))))) (q (q (q (q (w 0x1a6c4214233802a 0x34c766849e84bb 0x12ec23284a0860f 0x1d1a183c307093e) (w 0x4e428d83070046 0x1a9c1f143078466 0xc1c01183998d3a 0x2b9c01843f78466)) (q (w 0x4e428d830707ee 0x4e405d8030860f 0x2ee06983070466 0x327400a845909d1) (w 0x2ec00a845908ba 0x2bc06984390273 0x4e425040af8176 0x4e605780bb0366))) (q (q (w 0x5ac09c802b109d 0xc405d80af02da 0x14642a289c2815f 0x8c434040bb81a6) (w 0xfe42c684e68273 0x545f280308367 0xc1e06983fe8467 0x27021fbc0d31385)) (q (w 0x34c4cf43fb81a6 0xffe0698a4c87fb 0x2cb2219c0d3168d 0x34c5b5443981a6) (w 0x117606989be8883 0x22232c0d30ab5 0x34c003400981a6 0x127e0698542800f)))) (q (q (q (w 0x2ee2274c0d30ab9 0x34c2a444f181a6 0x145606987dc8a0b 0x311228cc0d313e9) (w 0x34c3cc454381a6 0x156e0698af28a93 0x33f22aec0d31905 0x34c266458d81a6)) (q (w 0x171e0698df0899b 0x380a0c4c0d30311 0x34c6f345cf81a6 0x177e0698b228ba7) (w 0x38c22f3c0d31a65 0x34c62f46db81a6 0x130e06984c28e0b 0x16523a3c0d31551))) (q (q (w 0x34c58e459581a6 0x1e0e0698dec8eef 0x133a363c0d30d8d 0x34c7e444cf81a6) (w 0x1ebe0698f9a8f33 0x27a36ac0d30da9 0x34c769409f81a6 0x1f2606989c68f63)) (q (w 0x364a3e5c0d31305 0x34c2cb47d981a6 0x1f760698b3c8b2f 0xf12125c0d30495) (w 0x34c2d443c581a6 0x1a606980688b53 0x1d223efc0d31b6d 0x34c2af474981a6))))))) (q (q (q (q (q (q (w 0x1fbe06989048abf 0xdc206cc0d301b1 0x34c0a9437181a6 0x34e069874082a7) (w 0x210a1a6c1130699 0x173c23b47418d3e 0x33241cc22f0702 0x81241ec8ef023a)) (q (w 0x2402102cbbf015e 0xfa456c484b8d36 0x1a74479485f87de 0x23b2434c1d310c7) (w 0x1a64480486d840a 0x21c3ef88ec90f7 0x268453e82cb12ea 0xa1c0df83d90e46))) (q (q (w 0xfa46af8ed102da 0x3a5a440c2ed07d6 0x11641028a250a52 0x20f442f88ed11f2) (w 0x1d544bf8a0f0856 0xf64391872b14fa 0x23cc440882d10d2 0xfac1f480310d3a)) (q (w 0xdbc42588fd05da 0x21b441e488191fe 0x29f41f583e90856 0x25fc42f88f90eaa) (w 0x3345e8821890db 0x1dc143857f068e 0x14a4436882d1a06 0xfbc332867f0636)))) (q (q (q (w 0xdbc42588fd07da 0x23e43ca87551342 0x23b203bc97f10be 0x6fc24a8dbd0dde) (w 0x5b40de81b7010e 0x33601883eb07d2 0x23b42948b051981 0x20b4215883d10da)) (q (w 0xd2c11b8107019a 0x23e403b865b13d2 0x1d544bf899710be 0x1c8c3938a2f14fa) (w 0xeac1de83d30062 0x23fc1b789011102 0x23f417683eb07d2 0x23ec46a887b1096))) (q (q (w 0x1a7c4804077910e 0x156a03bc8bd00ee 0x11646ba40cd8106 0x2da21a3c0150062) (w 0xd1c03b43d38d32 0x2da21a3c5c3117a 0x212c2e180150d3a 0xf4c00a46ef80ee)) (q (w 0x2c4c5d288ff0b86 0x1bbc47989750e96 0x1dc1f783eb07d2 0x23b442588fd11f2) (w 0x23fa1a3c8bd068e 0x25d443146ef90f6 0x20b441e87590e9a 0x23f41f583e90b82))))) (q (q (q (q (w 0x13dc1a382c71096 0x3d722e0c0770686 0x23cc1b789750b3a 0x1a7446a886911fe) (w 0x98434f882d0d32 0x23f41f583e90b82 0x5414a89011096 0x1c4a2cec077117a)) (q (w 0x1164069847119ba 0x3fac2ce88ed1fda 0xc445e8901052a 0x1de1a38077002a) (w 0x240213ec27d0871 0x18bc5fe43478d3a 0x18946b48dee88e3 0x1a6447f447188e2))) (q (q (w 0x302c6a887128b3b 0x4bc0b0815f02ba 0x2dda2e0c0771146 0xfa437784af0a7e) (w 0x6fc55387e507d6 0x17040db81eb0f7e 0x14fe03b88a3025e 0x228c29f80b111d9)) (q (w 0x2c4451453f80ee 0x21c5a145c180ee 0x1d340f584950062 0x143425787590f7e) (w 0xfb41f583e90e22 0x1704476853f11de 0x484213803087db 0x228c1f685310fca)))) (q (q (q (w 0xfb629f88ef00ee 0x23ca0f5c1eb0831 0x1a6c47e43ed87da 0x2c448088ed0e42) (w 0x23540ef83eb07d2 0x14fe03b88a3200e 0x23e42bb8b8115bd 0x17842d780150062)) (q (w 0x1d2c53e8b130ec6 0x1a8447e8975095a 0x228c1f783eb07d2 0x8dc05888ed00ee) (w 0x1f94090838d06c2 0x14fc297853111fe 0x228c80388d503be 0x1b4c3df41df80ee))) (q (q (w 0x356c5848975095a 0x279c44388fd010e 0x24040b682610d36 0x2c401888ed117a) (w 0x215447a83eb07d2 0x1dc451900711aa 0xfb440481df11de 0x1fec38941df91e6)) (q (w 0x22f41e3888707b6 0x2c400a803111da 0x74c1f583e9020e 0x401c46a81df105a) (w 0x170c47980771146 0x23f43ba859c87db 0xfa41ab8ff30c4e 0x2c4476801507de)))))) (q (q (q (q (q (w 0x240445e80771146 0x3a7417688fc87df 0x10ac3a8869b0a7f 0x24041f788870132) (w 0xfac1f480b111da 0x23540ef882d03a6 0x23cc03b88a3200e 0xfb61f688f90b86)) (q (w 0xfbe10284e91449 0x1ba41ec856b0355 0x31b43df456b8e5a 0x25d4257808711fa) (w 0xfac1f4848f092a 0x208c0c583d68b3b 0x1d4404382e10e5a 0xa542ce89c905ae))) (q (q (w 0x74c1f583e904ae 0x401c46a81df105a 0x5405888ed11e6 0x1dc45188bd07da) (w 0x1d44083853e8317 0x10ac1e380990d36 0x23b4480818b110e 0x77c41681d30162)) (q (w 0x23541f583e911e6 0xd1c03b88a3200e 0x9541ed821680ef 0x1eb432c8bb28317) (w 0x158c225872083bf 0x2314018803d19b6 0x6420387791232 0x17dc0ef4347a00e)))) (q (q (q (w 0x3a9c62641df895a 0x1a7c46e43e987b6 0x131c6cf43eb928a 0xf8c06c8371042a) (w 0x13342688ead09fe 0x1f543fc87490b7a 0x309c35386a30d3a 0x5424181670b0a)) (q (w 0x73c0df80cb0062 0x214a06cc1cb038a 0xc4a10ac6d9114e 0x88a1b8c04b0572) (w 0x9ec0b381631f06 0xdc411582290796 0x7fc03f83f3058e 0x12a111c6a70d3a))) (q (q (w 0x88c5fc822b1fc2 0xfcc16381ff0d4e 0x1a0ffc07f07f2 0x264c0d4422380da) (w 0xb5c308831884f7 0x545b482951a6a 0x1ec46743718b86 0xf5c15b8b788797)) (q (w 0xd94391835b06c2 0xb840d4827b0dc2 0xa544e482d7010e 0xd6e12b82c70d12) (w 0x17c437285f51e45 0x22fc3dd84011732 0x1a2412b835b150e 0x5416380b10346))))) (q (q (q (q (w 0x1b844f088c487db 0xbdc5cc84b10d3a 0x22fc46988d10f76 0x2c480387791176) (w 0xdc43fd80bc898f 0xf6c263818b1392 0x68c1e583ed0b86 0x2c480380150062)) (q (w 0xfb658f83a086e3 0x92c6b487fb10fe 0x68c1b880bd1fe6 0xaf44e483db0162) (w 0x62c14a82d706ae 0x219a15ec031002a 0xfa41e5881319f2 0x1d3415e8dfb0612))) (q (q (w 0x21c22581a90dca 0xa544e48d7505ae 0x541ed80b10316 0x35641a342bd8062) (w 0x23140248d450262 0x1de41e5869d007a 0x232c46980b1117e 0xaf4469869b068f)) (q (w 0x1f3a15ec1a30b86 0x21c083872d026a 0x3fa45b289a50ede 0x12b412b82c70d12) (w 0x3bdc0948c0a826b 0x1a7446281351232 0x22fc469869b0796 0xaf412b835b0ef2)))) (q (q (q (w 0x101209ac0b1002a 0x36c25682ed0af2 0xf446288cf100a 0x2344469869d0d36) (w 0x1dc463884d0ef2 0x1b943708a970e46 0x22ec45f8ed90352 0x1c405890070346)) (q (w 0x19ac13542bd826a 0x397a135c6810cfe 0x380421985e708aa 0xdec45c87f90262) (w 0x17c21b8c36506de 0x1d7c44b84410c0e 0x32421e5cb8f0842 0x6a40d286e30cb6))) (q (q (w 0x2c6423e81551d8e 0x25b42ec83730b02 0x210c46980150062 0x103402943e98ff2) (w 0xfc4372873d0e9a 0x12b429e85390e0e 0xfa430286a3128a 0x175c4ab850b08d2)) (q (w 0x210c2948205122a 0x14e03b85f50ff2 0x265c50a8be30cf9 0x10162c285bc87d3) (w 0x1b8c0d581bf1d8e 0x25b42ec837307d2 0x14c183860b16ae 0x1c43fc85f50132)))))))) (q (q (q (q (q (q (w 0x41c3fd81270be2 0x138444b88431172 0x10845e88c350ebe 0xc450e800d171e) (w 0x81448a801511a6 0x51c46940538a52 0x22420a3c0150c42 0x234c206c16f0532)) (q (w 0x17c464580150062 0x105429281470c0e 0x18842708489060e 0x5bc22f8187184e) (w 0x234c01880530532 0x1092029c529002a 0x51e015851b097a 0x25144218c190ff1))) (q (q (w 0x2c6409681270ae6 0x13841838a1d08aa 0x14740c3c0150062 0xc40a38747122a) (w 0x2da4038896b0a52 0x234c00a80530b86 0x1aac0e68944828f 0x23ac65482870dba)) (q (w 0x210c3fc80991fca 0x234c50e812d024e 0x2454083896b1172 0xc40a383f317ea) (w 0x170c5b48071047e 0x14c4b088d3002a 0x358429241479172 0x298c16744258a52)))) (q (q (q (w 0xa1c4a285771dbe 0x188c58c85730e0a 0x149420b830708aa 0x14a421288430132) (w 0x8fc3d384e112d6 0x542e18b6900e2 0x22e4029896111a6 0x266c48a44258062)) (q (w 0x14a40a38a1d084a 0x1164796891a828f 0xdc082442597ea 0x70c3fc81bf0faa) (w 0x70e40f8c430352 0x1c34167828700e5 0x541fc81c30dca 0x258411f85c30a52))) (q (q (w 0x245404c888300a6 0x2da40388031084a 0x234c00a80530b86 0x59c0aa85291666) (w 0xc4469816d1086 0x23ac3528dcc898f 0x19847f28b130bba 0x6b431487f90dc6)) (q (w 0x2642638107024e 0x28744218425122a 0x8fc0a3815502da 0xc44b58b6900e2) (w 0x25842e188d3002a 0x25b20a3c8b900a6 0x245476384a70d42 0x1c457387f9047e))))) (q (q (q (q (w 0x1fec0158023024e 0x59c0298961002a 0xc4469816d1086 0x15b45688822835b) (w 0xb3c14386250896 0x2640d486e50e1a 0x35d2253c155047e 0x1a9c2ac44c79666)) (q (w 0x148c27084c289a3 0x129c48a841d08b2 0x6b4263807109a2 0x234c0b3816d1086) (w 0x5445c89610a52 0x6b602985c30062 0x105c18384e10a41 0x14c2e18be51c0e))) (q (q (w 0x129e01880150a52 0x131e0e5836d1475 0x131c268c6a911d5 0x1f7c3fc8843122a) (w 0x41c0118127025a 0x1bb4038823f094e 0x25844698a1d035a 0xc400a81471172)) (q (w 0x5bc448414780a6 0xc42068146835b 0x17620a3c8d3002a 0x397c00382230712) (w 0xc1c55b84551632 0x2e3c29284e11c02 0x1d9450e81311752 0x51c4698053002a)))) (q (q (q (w 0x9ea206c0310a52 0x2641b28233070e 0x13840388e01060e 0x2ea45c781350a4a) (w 0x287442181c50262 0x20cc0b7816d103e 0x23ac48a840d02aa 0x170c0a390070162)) (q (w 0x234c018852900a6 0xe1c74d8ea480a7 0x1aea0a3d00711d6 0x9ec33582e305ce) (w 0x6a437189970cfe 0x2dfc2d68e8f06e2 0x1a9c350894512da 0x1c343918763028e))) (q (q (w 0x2640d486e50dc2 0x714098813500e2 0x5b440f8a1d1086 0xc40aa883302de) (w 0x14c4ab887d002a 0x245480388eb11a6 0x25b209ac0770162 0xa641bd83a901ce)) (q (w 0x4c40948a1d0ff2 0x4d480388eb002a 0x173c10c414791a6 0x2872206c2990522) (w 0x1a8422f896d06e2 0x29ec16083870c42 0x23ac01884c10666 0xe9411b835d200e)))))) (w 0xd940a38361081a 0xdc64698135002a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(3,98967590600839),(4,98967590600843),(5,8265006115324433580065),(7,53337301812014360908795231627752177681),(8,614089290961820442122248790080),(9,53337727782236466855428567070469783581),(10,234),(12,1753174),(24,218),(25,12215115830),(26,1008920128266493985),(30,1523869),(31,65289410570967669760229511),(32,7084391984855558004800),(35,824256599686324359),(36,9150666050926625734753),(37,515043509127709532471063355532),(39,69823362131477731657113646),(40,11143175519600959127590),(41,16913195097),(46,111611974221965),(51,1116995523670302840),(52,9187446939189165613191),(54,1121499123834757255),(55,74961887160650264221007992),(56,1425454),(57,129207784546474),(58,1860050973440532502),(59,67),(61,1080966727188471920),(64,8080516178032161185927),(65,1058466322848489614),(68,279803767063804708592002768913),(77,1008911879848075288),(79,1013423727491358865),(87,14161666199),(88,1695927),(93,8006855315719552426126),(96,927837191354318991),(97,4464548965583463874585),(98,113652235457529602693070886),(100,8701433523733667265032464413892622),(101,1277980),(102,76473229046743719797670030),(103,51684530623402246461054990),(104,61312669742154085686137148401164484639),(105,14564319436),(107,6899870500373311791134),(108,8523409174778670751775),(109,18777373921610477701906416211834716191),(110,842273747780182166),(115,1121499123834839191),(118,1058470170803470504),(120,279803768724178316658479456278),(121,1058448728716075162),(122,123615100178952994481725446),(123,990912328102273181),(124,7600927855361804066831),(125,869298093518168209),(128,2398324453952106733582),(130,65289816399338940839149704),(132,26297162157928485549760526),(133,76170591763467142023053466),(134,623984649846040301572284882991),(140,1139531114798792861),(153,65894427130827612880093336),(154,138552895004827),(155,64684652634868310355468427),(156,931007081019835672894481694776),(158,864778000343892001),(159,7932964726946336424000),(160,8523359635189951356974),(161,14564114486),(163,1135025315879510073),(169,534848433988481306033139097735),(173,19948530528354027813552134),(186,4462669911486872350414054800588938),(188,129207784521771),(189,100954604024632839628259342),(190,139100435251254),(191,74962256293718160435232903),(193,76473561164703736450670763),(194,8301976199303757439023),(195,343040353138776339720598099101156859371567),(196,6899906535768945041562),(197,8670987648568080588967),(199,1058448728514699406),(200,581900130225930512271197724686),(202,34155991763778153507848224),(207,842273196212347019),(210,299598114081900267279946555406),(214,986391134946541707),(215,2398328957002448101393),(216,463043376060961994285355622414),(217,121510196519069),(218,69823804974949733793915039),(225,3189349603909191558522113473268492446820679694),(236,1139539913039593677),(239,299615645461932316532146823200),(241,1008911879848984609),(245,788217356501598353),(246,106115422740637),(253,66496713050082214595928203),(254,1085495068377850032),(255,306290688359961812109526372850179683524655),(256,8892371075658583056529),(257,1139531116678127770),(258,127008090284239),(262,542278793642921171429886263318),(265,247723820377620494),(266,7084373970457988309056),(267,11208310918),(268,11476746374),(269,12013617286),(270,15234842758),(272,1117015867454496920),(273,9187320822455069933703),(274,11610964102),(275,12147835014),(278,8265006123021014974497),(280,1135043460573347929),(281,16175087821),(282,1917155),(285,2089335797133173826439968242941962),(288,1974458),(289,1058449279075721355),(290,1085496717980688557),(291,10847144912192706764806),(293,72844680538322124993282214),(294,986390583647101062),(297,8301958157414907936913),(302,16174530590),(303,1035927981531660455),(304,118210050777247),(305,118210990121095),(307,8855364976076176875535),(308,86743637538542289527496718),(309,62476170250782487533876831007606669346),(310,66497856896849516015362202),(311,8892172917275381571719),(312,127006882013353),(313,8670956120622178230411),(314,1035928528602734689),(315,1121524412870746278),(317,19647110820264355939172366),(318,8670983143871089336518),(320,544757696995631995089851752600),(321,136355549880457),(322,139100435513398),(324,163830185680906),(326,1058442131310518414),(333,1035949424760234190),(334,8634062632473886818475),(335,1053937981860438154),(336,8633913992245169733770),(339,544983387359043609),(344,87421241901089),(345,1053939631262097546),(346,76169411027718040785748122),(347,6899906540717217112215),(349,711652313672458273),(350,837770138152591386),(353,76171182140358783877128334),(354,1008911880251703329),(356,824245603696648223),(360,614090803521196144193590124641),(362,66195625441946408410243206),(365,240186664709775253519741476889),(375,36572035410387666330664985),(376,12214255649),(377,11806461178465904492561),(380,106115422871725),(383,1040437628540108969),(385,833264349032538255),(387,14228750536),(389,1135020358949396495),(391,1013406134097363089),(392,247614305056154502556540813318),(394,76171182131347188388020363),(395,87421443252359),(399,986405978688839819),(402,12215287987),(403,2398324455051618361358),(407,129206643695786),(408,8523229028602338467990),(409,9298023808193931870364),(411,65893393987035604224016527),(412,8855301933373747224606),(413,7969808679346279465096),(415,66497598520821549844570252),(416,8670816494189987397805),(419,8855473085561743728798),(422,11437526309087280939033),(425,614090803631948683272315519126),(426,8855405529915917942896),(427,1062978719843836079),(429,581901640830118012546023940122),(431,131957033476273),(436,123617129618052973334986786),(440,623986766314846868726100525070),(442,7859263322892843270280),(446,12322933991431280402446),(447,1085496716369961130),(449,1013410532143874201),(450,61146921975065661993044060364001869858),(451,1135039060378001455),(455,299615645461887276137289482254),(456,127008157278374),(457,8855365002462174257199),(459,12987485171139580911648),(460,129207716888710),(463,95662813470735),(467,138553566347469),(472,30225396227354094496661532),(476,257522661221303457866307723295),(482,6899915544067912818842),(483,23879015370789649801011222),(484,12175360039941720072202),(485,4888632708068129704853648545235079),(489,9187559541825710022831),(493,1058470171944280203),(495,19646778751849431402987537),(496,1058442681200550027),(497,1135039063264411782),(498,163834547757066),(500,15532703502796717482006),(501,15033172032),(502,56524034390564292112203926),(503,1040453024387555530),(504,14499591248083033849922),(507,977397681265098894),(509,119311240405195),(510,119311441690777),(511,139103053766856),(513,1022603762376443580140264611857),(514,8302021240248908120221),(516,16644972664),(517,788217356300263559),(518,8670811988941159620775),(521,8265006132368273170465),(524,788217906391629969),(529,1013428127752511641),(530,76171182131347190535807111),(531,986375740105891990),(533,12322780866295170981919),(534,12618117929805699014681),(535,36574286124867380379582496),(536,41210611666414574669019477041283711111),(537,968386083359498375),(539,1139535512979595432),(540,123709622509772),(541,139103053217825),(542,128107534688406),(544,64987548258139110620332170),(545,9150666051477992497287),(547,34155991682703462462791694),(551,181424519471114),(553,1139539912234213546),(555,990912328303599755),(558,9150666051479267770566),(561,8634062632476034154634),(562,123709622419609),(567,139100435710006),(568,72846451511323793389117610),(570,100949475365906288218857486),(571,1121499123901980838),(572,127008761258150),(573,279803768244540444497489870862),(574,8670960626971792859293),(575,9150449851754554531870),(576,8486213898727913283599),(577,1013430326775996573),(587,129206173384838),(589,58035339139943329654644769),(591,136903762043084),(597,123314603015258981840576578),(602,2271889873847502041422045460684834),(606,14094557338),(608,138549874868285),(609,1085484072322023622),(611,195614173281012359341489201174),(613,16174735424),(614,123709286916241),(615,132505379938449),(616,16913408064),(617,1040432681274703918),(623,20106845326120700079711506580979965986),(628,14832836817),(630,100949106358957323512569887),(631,279798327561762288056119066655),(632,121510733349021),(633,103366957998188231465033759),(634,986376289995956359),(635,1139513522277163178),(636,1080969475833340048),(637,871577493332486215196691660830),(638,1080987069696835665),(640,986394433817034909),(641,37222603098597377640277620367771664520),(642,1121520016971997386),(643,26599578080260235488075790),(644,16980066400),(648,103367622153040725921095702),(650,968386083359547545),(652,1040449725315334286),(655,29319845686869884500394006),(673,986403230916870298),(676,98968060395688),(681,100949106403997718168330257),(682,8670811987840037240971),(683,2089303614924388980454844436455438),(684,1135030261868929055),(685,1139531116342493384),(686,1139531116342476954),(687,8670987648569691291822),(688,9150593972439249518625),(689,1008911882130784289),(693,1072108970650359255324858507286),(702,30226576963107594317611036),(703,11142342363015744405542),(708,871584749544235018415329902624),(710,869293696008708231),(712,139098825392161),(714,76472638732920062094139546),(715,968390482009923719),(716,64986847074673984699244608),(717,1008911880117485601),(719,60149335686491133622616095),(720,463043376061025054576750100511),(721,1116998273187889209),(722,7600878292668978028559),(724,1067469673812541582),(725,8782530966338704681682979587874833),(730,26599578134303431016497166),(732,8302030240298048897163),(737,1884387),(738,1134993977180282895),(739,842273747646120104),(740,1085494518957351078),(743,6899911046515666509959),(744,8597025012095827361942),(745,7121294495597609738408),(746,931039717331005828323848421448),(749,9298028296393684541455),(751,995413729243398294),(753,279794095989347741577211330592),(755,6899911046515666370695),(758,1008911882130751521),(759,968374536809668746),(764,2454431560583041301546289728946210),(765,113648325319804157141647476),(766,58034306095244256897015855),(767,127008760848519),(768,297137347494716231541116469282),(769,100616656593031),(774,5111711971772808855189187672096916),(775,1116994972370346041),(776,100617193595030),(777,1117024664621465768),(778,1117024664621220008),(779,986406526565720217),(788,16624574865262352122691598),(790,1085496717511073962),(794,1058458625931321514),(795,824246703410520199),(796,11806461178467179749408),(797,9150593972440189042721),(798,1135039063399170220),(800,1860102650487038022),(803,18777373921608059924054163248659177506),(806,34155991763778151360233489),(808,9150666051479267647654),(811,9150666030035837517881),(814,11437508292489815449622),(815,945838393240854617),(822,41210936217157393979016444960349552672),(823,138555110105268),(824,12987052816778924843040),(825,71946493708433412669367604883407241247),(828,111225640025567413313937456),(833,842273196212306054),(834,37221467107853044957138850601087918112),(835,86441110935733452277014553),(836,127005874454574),(837,41210936217137444710276021427191939102),(838,195611453197918226425913270297),(842,8265069173412978876431),(855,14351864145614343323654),(856,114363102060679),(857,41210936217151951820151936521968410656),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,279805884750272098667825020966),(863,8855364983772758269967),(864,3514655),(865,3547439),(866,750248187656341085507639566350),(867,123709890822301),(868,122105197422654854925770786),(869,299615645461932311582196629529),(870,102816485294234),(871,12618036865563303231567),(872,1945599024791339022),(874,8670956116774760177821),(875,932343540901822630),(877,98967590625448),(878,14206428078128464511811598),(879,1139531115805499549),(880,3383583),(883,9150593972441799458873),(884,3547423),(885,14647165183078376472610),(888,3186983),(889,3186987),(890,67707778719034290981707872),(891,299615645461855750389538013198),(892,8080538682834816122944),(894,8523413693231168536719),(895,14942313105852063088706),(898,986399382491603098),(902,3481903),(906,1589801458478759958),(907,299601136580997818180438376462),(908,15436873824),(909,1008911880251736097),(910,6752323580377926148246),(911,65893947393870761792094364),(912,34155733468823776722993184),(914,36573585072016539659739153),(918,3547457),(919,86870680715294),(920,71946493676246668789299004826024402958),(921,1139531116342124698),(922,131950657454192),(923,85771169087516),(924,15052993570294320398402),(925,136348703965304),(927,15053002578592818323462),(928,12953305118),(931,8670956116774760267930),(932,15101272217),(934,3481935),(935,3514703),(937,139103656788032),(938,3383639),(939,58035339135439730027274273),(941,8855473096552094556231),(943,1040450275608019079),(944,846820507706706249576388157522),(946,1058472370967634059),(949,34156139369260889183739936),(950,8117553768722198642827),(952,9150666051479267631279),(953,279803768576604373966018437152),(955,123709890977992),(956,2039994),(957,1008911880117420065),(959,828762948495392906),(961,1013431426757615773),(963,8855365002463449587776),(965,1080966171660525647),(966,1139539913039519914),(967,36574286124867380446691360),(968,826974172819597133426425659462),(971,3416435),(972,810744151738220686),(974,1896081971361808440),(975,8633918497494601515146),(976,911198830801286066893874798640),(980,1445717610041311280),(981,846779544618745990),(982,279805582297415733729571758112),(983,8080516178031825715357),(984,98967926169768),(986,9150296712868308394014),(987,74961333740315296645193758),(988,1040427732599824519),(993,542281209391555010140188172302),(994,7969961829221736202270),(996,116562259992721),(997,1058470171944542347),(1001,581901641973919734514112929930),(1003,32946918298133546993516578),(1004,6899906535768945041547),(1005,8855256894083166822423),(1006,98967590600871),(1007,1058466322848104590),(1012,824246153520562329),(1013,1013393482733314071),(1015,1058466323519627468),(1016,1139516269445480481),(1017,827014072463315075702471385119),(1021,1058448728514551943),(1022,824254950284402785),(1023,24181431311140196295327758),(1024,8670956121173276352647),(1029,8671010148973494280327),(1030,8855148809891133005857),(1031,69823841746828046554751146),(1034,7932942225441410826304),(1036,7969961814377792397450),(1038,294039691734152220993784279180682342031374),(1041,23879015370781403396653070),(1042,8296213655892576140887563882962958),(1049,12550643867),(1052,1121499123834855559),(1058,12685066419),(1059,15101305018),(1063,12483379334),(1065,105562378387520),(1067,1121523315976560841),(1069,113258959781966),(1070,8296213649545309759541139105619982),(1072,13577312604387119996975),(1075,123154564431968),(1077,76171182131347190535864527),(1079,1022417731398590602),(1080,584378731272890501937238499342),(1081,1121523313090437255),(1083,66498742218954119836795020),(1087,138550546104488),(1089,76171182131347189529133243),(1092,139104864895072),(1094,824246703410585742),(1096,102816552403098),(1097,36574286196931021798768688),(1100,968361341394993287),(1101,8671010166567827783815),(1102,9150666047630171045977),(1107,87421711687819),(1120,124825907809688310046449686),(1124,255044967754003262176997064721),(1164,1117015867253014617),(1165,1058466322915647623),(1208,200118431744044),(1212,113813011112078),(1215,3383655),(1216,2629919),(1218,8670983144970466771151),(1219,2629935),(1221,871584749913088801011032358944),(1222,6420237140058287759494),(1226,121508920557632),(1227,3449209),(1230,9150593986187708997784),(1232,3383599),(1233,3088671),(1234,29319698112917294823981078),(1235,279803768576640410460558196758),(1237,36574286124865180886564896),(1238,12986944725439260139551),(1240,2892063),(1241,279803768576604364068803043350),(1243,10335895686),(1246,1058466873409683663),(1252,1058448728514674830),(1253,32946918275615548856664098),(1254,11142297321521979711530),(1255,3023151),(1256,11806425149669892284448),(1258,123616834470152191827386402),(1261,1040450275608043655),(1263,1008911880251637793),(1264,1020099166546597742856454406176),(1265,1044962120431952007),(1267,968374535870169230),(1269,109962371203209),(1270,118211527385238),(1272,14508844018487257410519054),(1275,1044962122311065775),(1276,1139543212648317130),(1277,15100739608),(1278,19647258394216945615552526),(1280,968361891486449817),(1281,968380033428299918),(1282,986376289995858059),(1284,8486367051903113371681),(1285,986394433816969373),(1287,3514721),(1289,24181431311148993462222862),(1290,3449143),(1291,1292586425543950368),(1294,16912564358),(1295,837756952402681990),(1298,1040449725382910154),(1299,15100788766),(1303,3383607),(1305,1445722008624758840),(1306,11843201539279130247199),(1308,2810167),(1309,195611453197918226425913270294),(1310,3449175),(1311,2810143),(1312,1044962120432017583),(1313,299615645461891771489036132384),(1319,9150593984536427307062),(1321,932347937941610635),(1325,788217906391629963),(1326,1013430327044595917),(1328,1139516821147566234),(1331,986391133402873998),(1333,100615381401734),(1334,102815008776326),(1336,16980066416),(1337,842269348257251467),(1338,1062978718233223343),(1341,19647258394225192422604814),(1342,3383631),(1344,34155733468823776454246414),(1345,1040432130981970062),(1348,13208413754460270542886),(1349,19647110820264355939139598),(1351,116560246309013),(1352,117570471175457090184601610),(1353,14508844000472858901004302),(1354,16913186955),(1355,3481969),(1359,129206173802669),(1361,1040445877024571527),(1362,11806208971939372072977),(1366,76170480961397262013268129),(1368,968387732895285383),(1369,65289669010057027776749704),(1371,102816753819802),(1372,16624574905800796888285198),(1373,720663361889640587),(1374,927828394320977935),(1376,1693419986251063352),(1378,13872496542762679066649),(1379,19647258394225192691040270),(1381,1116976274834137143),(1382,10551929453568162258958),(1383,990912328639144095),(1385,1589806406348177440),(1386,13872496542762075086873),(1388,13208332681418425950255),(1390,16443424979),(1391,1040432681274564746),(1392,129207784136843),(1394,11806425149670160719904),(1395,1058466322848465038),(1399,1139543212648317098),(1402,1117027412192166038),(1407,932356186829086879),(1408,113810124955694),(1409,1058466323049865370),(1411,1080959577744744497),(1414,1116998270905163831),(1415,8486470663288824971407),(1416,16175120486),(1417,3449191),(1419,1040449725315760270),(1420,1058469622188712090),(1424,118211594215559),(1426,936862535503962271),(1427,118211594494102),(1429,1013428127954157718),(1431,7084297404314104045593),(1434,1116998273120706712),(1439,1013397337668722827),(1442,1139539913039519898),(1444,1058466322915647686),(1445,12986944727638752886809),(1446,6715263390866586460175),(1448,26599578134303431016529942),(1450,15235342503),(1451,127007620407462),(1453,16926990841650492131688462),(1454,36574286084320138514333728),(1455,11806208974138932191257),(1458,29319698112917294823981070),(1459,1040428282691068039),(1460,9298240006267967332527),(1463,1013413832088191132),(1464,1139539913509396685),(1465,1139539913509298381),(1467,29319698112943136233275424),(1469,13577312604388730871887),(1470,1085494518957400233),(1471,12987052816778052313120),(1472,1058466873409265803),(1474,74961665925842512922214550),(1475,71032472508611137922777223),(1476,10588894999310626013198),(1477,34156139261164601313984526),(1479,118761685926023),(1480,113813011087441),(1482,127006881923177),(1483,34156139369260888311283782),(1485,1058449279075868826),(1486,111225344855148633803726895),(1489,10551929453568162258970),(1492,972895730502393991),(1493,1040455771153162409),(1495,16174727222),(1497,36574286156395326617550880),(1499,73752592536779443454320793),(1501,869297544366366874),(1502,7600923336362504347663),(1505,8855270421928506237040),(1507,96718234826095207838384153),(1508,1040449725516931207),(1509,9298240006267967611082),(1511,129208052957354),(1512,1040450275608092807),(1513,9298240006267967471818),(1516,14508844018487257410486286),(1517,96768768688283),(1518,7564079388915934544008),(1519,968361891486376071),(1520,990912328102273183),(1523,139100435644470),(1524,1058460275534569670),(1529,120960976576587),(1531,34155991687204313848217632),(1533,118211594018951),(1535,129206173704365),(1541,102266863665302),(1543,1044962121573015718),(1544,130305953980587),(1545,1040433780786192519),(1549,1013428126947156118),(1551,118761685434439),(1552,39881383643388025501506792008601681967),(1553,29319845722916825407619104),(1555,1058466873409495179),(1556,76473229046739320408719499),(1558,1139539913039372427),(1560,34156139369260888915304480),(1562,1040450275608289415),(1564,846779546498138282),(1566,65288746528717261354746001),(1567,129758144544970),(1568,12987052816778589241376),(1569,10551785325185745502233),(1579,113809185431598),(1580,1139528365683449910),(1585,76473708738656327737770163),(1589,1040455771220271273),(1591,1116992773347090489),(1595,71032730812578761746538634),(1596,29319698112943136232964110),(1598,711654512695975969),(1600,968388282986668167),(1603,846779545021571226),(1604,9298023808193931911324),(1607,1121496924475826326),(1609,8377647825138995449960361045000223),(1611,1040432681274695830),(1612,96216798019718),(1613,67707852650140067815456912),(1615,8523413684433464967302),(1618,67707557569739948162424879),(1621,1135039063399309484),(1624,1080969473349263407),(1625,1058470171944542378),(1626,968361341193633816),(1627,119861197455510),(1628,129206173147179),(1630,11031603344631304355874),(1631,824252750724522122),(1634,584378731015244136284129812630),(1635,16174923854),(1637,8744666513181148037259),(1638,76171182131347190535766170),(1639,76171182131347188388020378),(1640,127008760782983),(1644,1058470170803126406),(1645,120410886193306),(1647,864793393640513569),(1649,87421510402063),(1651,788217906391654539),(1655,34155733468823776722681870),(1657,1139539913509134509),(1659,26296202859679909463449614),(1660,12322934001327489499150),(1665,986391134678106271),(1666,788217906391621767),(1669,6936818044912748806298),(1670,102816082649222),(1683,8486466157489234174016),(1684,102816753819818),(1685,101716571013289),(1686,76473708738656327804879028),(1690,1139539913509036205),(1692,842269349196808334),(1693,1080977169931051089),(1695,1008893738108371040),(1697,8486430102296889712670),(1698,837770147750133895),(1700,57128054056024804384047118),(1702,1843386),(1707,968374535870038150),(1709,968374535870095503),(1711,986391685037899935),(1712,968383331963191431),(1714,846779546699481242),(1716,1085468127255675049),(1719,435806883542358030672054009992),(1720,139101106602048),(1722,1058470170803527855),(1728,96768768532615),(1729,42041784819369028507202486142413168672),(1731,12987016787981905813536),(1732,13577348635934797389872),(1734,1139531114798727325),(1735,990912328639144093),(1740,1058466322915647630),(1742,1117024664621293736),(1744,1117015863091470423),(1745,120406858768467),(1746,1117015867252736089),(1748,1581242),(1751,255044967790932804960025493521),(1753,8855364996965891448886),(1754,7600878300365559554063),(1756,1135020365459497041),(1760,1135033563759697991),(1766,1135043460975173737),(1767,936862535235526801),(1768,824246703410593945),(1771,127558851551271),(1778,7600770212331275804806),(1783,124806650757288),(1786,13872496542763753201720),(1787,124806315171975),(1788,932341891634348167),(1789,8670811983992216232071),(1790,8080642278821727559815),(1791,96768164479022),(1792,109413756493959),(1795,118210788769881),(1796,102815746203699),(1799,101167351849095),(1805,139098824900638),(1806,1040432681274720431),(1808,968375087236694151),(1810,869298644481982494),(1812,8375664084311025746090),(1814,8892389092256384262289),(1817,8486430115490425069607),(1821,1008893188151312417),(1822,8486367031562886520896),(1825,3367548648892260790728930442054176270729756678),(1827,23878056036510077672480790),(1829,1040455771018895529),(1830,65289853522512868277403784),(1831,9150449852304378118278),(1834,3579060206902842753046),(1836,8855301948225745174700),(1837,747778050492341194612722188326),(1838,12322888959833724805134),(1840,932341341542989959),(1841,871585959134056316421513338912),(1842,1121523314097250473),(1843,5111749112996523358098535721697434),(1846,1040432681274515591),(1849,10551893420373096783894),(1850,86441406191725022686732313),(1851,12322861933837510909966),(1856,1062978719373934731),(1857,101167351808134),(1863,123314123386407213708361757),(1864,34154552733070276633559054),(1868,100616455241785),(1870,1072111387911702669827462397966),(1872,240186664156269352916145717279),(1873,1058460275534192779),(1875,8080601748622762098766),(1876,981886983952621703),(1881,1044962121572728967),(1884,1058466873409683595),(1888,9150512902143969075257),(1891,1134993977985212441),(1900,927843788423290895),(1903,1135030262004154401),(1904,74962256293718160435437736),(1906,1008893188419747873),(1907,8855301930079440609313),(1911,711654513232846881),(1912,702645114417717281),(1915,1116994972370608217),(1917,1135024764042879065),(1924,1022435325195247754),(1925,1040449725315760209),(1926,1135030265761964121),(1927,279803768576604378913216659487),(1930,968361891486449799),(1932,968370137823649937),(1933,837755302798958625),(1934,9150666051479267262598),(1936,515044717463179285298995609736),(1939,932332544376094855),(1943,1116998272919207993),(1944,118761685377159),(1947,8265069192107898028065),(1948,1053965470993203233),(1950,864778000343957537),(1951,1135012669682884639),(1952,2398346975798534291481),(1953,8264762915442097659929),(1954,1008926176184614945),(1958,16926990787607296603275286),(1959,8855364983771751915550),(1960,96723215973969593341706272),(1961,968376734893449369),(1963,1044962121572802695),(1965,1022419930287661190),(1966,96722736381154319414001696),(1967,8855473083357954695207),(1968,71032767692543465094471831),(1970,8855446047466539458593),(1975,4178651795082777512440015679045646),(1978,96768432914478),(1979,1540347076876484630),(1980,1292580927314640918),(1982,255039526407083772286255489046),(1983,10551893412126692392977),(1984,581900130816564151434351984796),(1985,119861197004935),(1986,100953275899579284265820174),(1989,96722588789153246367678496),(1999,1855536378696826912),(2006,76473265944736565080580250),(2007,10588822942266880737311),(2016,1040455772025577647),(2017,7932964730244871307328),(2018,26297162157915291007500302),(2021,1139513521673158810),(2026,34155991687204313848209440),(2027,9150512907648506642489),(2031,96722736381093845670412320),(2032,1080969475833340078),(2035,12987016787981905428497),(2036,12987016787981637378080),(2038,1040445325121503367),(2051,1581239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518939 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c12887651439 0xd8420683710f5e 0x540188365028e 0x308c4a2414791a6) (w 0x90c2bb85850756 0x90e80388eb184e 0x13843828455060d 0x30d45e4825b0722)) (q (w 0x15f4252849086e3 0x30c391866914fa 0xe941d583d516ba 0x251430886551822) (w 0x151c3fc839512d6 0x98c4f6843d1486 0xc1c4b684291752 0x255c225845500d2))) (q (q (w 0x5dc48a900711d6 0x28741b889610262 0x14c0a382430162 0x234c55b8031002a) (w 0x1e3a061c077026a 0xb9c1d8896d065a 0x3a74171806907aa 0x25142d6876f0e5a)) (q (w 0x21f42bb81b30b0a 0x5dc80388eb12ae 0x51c1218a1d0262 0x138400a88d300a6) (w 0x93c3d741b38062 0x15c2196c361081a 0x15ca14dc4e10536 0xa6c06185750366)))) (q (q (q (w 0x28740988371065a 0x14c00a80310486 0x51c09a88d30162 0x234c73380148187) (w 0x7f4353810a8367 0x13bc2e8861112d6 0x6cc14382910db6 0x5455b82b506a2)) (q (w 0x245480388eb11a6 0x7f601885730162 0xd741b0840d0365 0x234c803801503fa) (w 0x133c4f684d683fb 0x18445d586550536 0x2adc1e286db0ba2 0x13bc4b585e70d4e))) (q (q (w 0xa1c148861b1822 0x115480388eb11a6 0x51c061813103fa 0x4d405889150132) (w 0x2b1a121c0150062 0x81c1448445021a 0x10cc38184390882 0x128c35b85250a4e)) (q (w 0x124407781590802 0x29f40d48e730856 0xa8c15f87230dc2 0xe94260833307aa) (w 0x112c22a82430752 0x14006813103fa 0x234c43e80150062 0x68c09a900711d6))))) (q (q (q (q (w 0x264061881f028e 0x43603b80b1122a 0xa6422f81b30751 0xc4061810d143a) (w 0x4d44699007002a 0x43605889150132 0x161427084cd0b79 0x1f544a2854b0906)) (q (w 0x72c0e781d30ff2 0x68c08681bf0592 0x401c47588d30062 0x1f54258881c821b) (w 0x7e44b583870872 0x5401886a71632 0x2c448a900711d6 0x279c043812f036e))) (q (q (w 0x6ce09a810d1086 0xbac552813b001d 0x23ac4ab87d50416 0x6fc0588915200e) (w 0x356c03b8945103e 0x6fc0a380c30366 0x4bc4f381b7010e 0x3e09a810d1086)) (q (w 0x15cc2388a9f1955 0xa543668b9b14ea 0x34ac15c83188187 0x37ec3bf824b05ae) (w 0x117c50e813104aa 0xa540798b9b0186 0x401c09a800f00e2 0x3e46980150062)))) (q (q (q (w 0x30e007889111a5 0x72c343898116bd 0x74c06c8944821b 0x1aac47540d991a6) (w 0x3d04268896a826b 0x3b7c3fc809919de 0x10e41fe8071128a 0x2c845fd8b8f1392)) (q (w 0x3c45c805311a6 0x116448a84550896 0x287442180150062 0x5540b3816d0ada) (w 0x117c46983ab0186 0x2b52061c0150062 0x4ee371865b132e 0x25b404c8687034a))) (q (q (w 0x127c0388edf0ff2 0x2e3c4e4843907fa 0x15b450e8b2117f6 0x22e4029815502ce) (w 0x245422f8455001e 0x357c421801508b2 0x51e01888d30186 0x2e3c0d2c2630881)) (q (w 0x30c0a383a48367 0x3c0d640c391a6 0xc9a0a3c03111a6 0x43604c810d1c12) (w 0x18f411783b51871 0x210c08688eb0d52 0x24543fd812d00e2 0x98c04185250ff2)))))) (q (q (q (q (q (w 0x3cc42708307082e 0x22e40a38a1d171e 0x30c00a8621001e 0xbba086c03111a6) (w 0x207c4218c430276 0xc40aa816702da 0x25b4448814791a6 0x4341fe849f0ff2)) (q (w 0x234c00788b900a6 0x1c41708bda821b 0x2d9454b80990c92 0x3b7c7f484ad0ed2) (w 0x6b64218155128a 0x152c093875f179d 0x1a8c4b681470ff2 0x287448d8915035a))) (q (q (w 0x309c23e857317c2 0x18b4197848912d6 0x189c00788b900a6 0x234c06180150c42) (w 0x23aa061c10d0062 0x1f546dc81ed0e4a 0x2844a2810b12da 0x3c9c2d987f9093e)) (q (w 0x4b428a8525037a 0x1c40b68be11ac2 0xa640188219052a 0x436061801511a6) (w 0x1e3c2d6865b0e29 0xdcc08781cd035b 0x1a1c09d8b5a83db 0x3b1c25089150132)))) (q (q (q (w 0x251421c85851e62 0x1c4029837303da 0x105c2b98577052a 0xc1c13187f9021e) (w 0xc410c857509c2 0x30c00a88d30532 0x434421800f1172 0x25ac06d89448277)) (q (w 0x25e435188eb1842 0x15343528f310d42 0xc1c131813b12da 0x15d42b984e10aee) (w 0x3c029895710fa 0xc410c829500e2 0x30c00a88d30532 0x4ee03b810d1086))) (q (q (w 0x16842e182051229 0x23ac79f896b1106 0x1c424f86a50d42 0x4344218015052a) (w 0x4ec1ce803102ce 0xc1a086c0c311a6 0x98c5c781ed89c2 0x25b40a387f907fa)) (q (w 0x22e4029813b021a 0xa640188219001e 0x436061801511a6 0x23ac09dc6ab1289) (w 0x1fe476385a11366 0x1c40298107024e 0x234c14c8219052a 0x25ac42180c3002a))))) (q (q (q (q (w 0x70c5c48960828f 0x22e404c81470ebe 0xa540388287001e 0x5446982990432) (w 0x210c08683f90186 0x5540b3839d0d42 0x8647988ab1122a 0x30c46982990062)) (q (w 0xc42b98be1002a 0x1d7c61f414791a6 0x3c45c896b030e 0x24541f9829500e2) (w 0x2e3c2b48f311562 0x234c14c80310432 0x51c24480c3002a 0x24520a3c6a1021a))) (q (q (w 0xb2c7f4808707ee 0x1c8c39589a1141e 0x23ac1c381e5178e 0x14c2e184210d4a) (w 0x1c4143800f1172 0x234c14c8219052a 0x14144a283f9002a 0x51c2a887f90062)) (q (w 0x30c08686a112d6 0x3cf40688842830f 0x2f844758387173a 0x2f2c352862708fa) (w 0x1dc4ab887d0c3a 0x25ac0c38425122a 0x14142a889450d42 0x86414a8071028e)))) (q (q (q (w 0x5446982990062 0x25aa068c10d0186 0x175c2e18233018a 0x1e12062cb13132e) (w 0x192c156897106d2 0x210a0a3c4ad16f6 0x2d477281550352 0x165c36a8747010e)) (q (w 0x14940a3891507ee 0xd241a78677020e 0x22e44ab887d0cb6 0x11a41fc83f3001e) (w 0x1e2438786c1142a 0x3144b084211342 0x434068896d0e16 0xa64018821900a6))) (q (q (w 0x2514061801511a6 0x3fa42808558830f 0x199448a88430636 0x9426d83f71406) (w 0x49c2f885250a4e 0x61c33d85fb0bea 0x25ac22e89450b7e 0x258421086a90d56)) (q (w 0x8640078053018a 0x30c00a82990062 0x25b408683f907e6 0x1c243cb88d301a2) (w 0x1c3c507870b132e 0x3b940d58842818b 0x165c36a8087016a 0xd1448a820507ee))))))) (q (q (q (q (q (q (w 0x25ac4a28681028e 0x17c435486ab0bea 0x8dc11f89610842 0x265c3608789018a) (w 0x21f4385870f1342 0x3c45c805312ae 0xc410c829500e2 0xfcc06180150532)) (q (w 0x25b4086846907f2 0x210a062c8d301a2 0x1f5477280898112 0x8141fb8597016a) (w 0x51e40f89450842 0x65433582ad1395 0x61e2568bb31862 0x6fc76f816d1e29))) (q (q (w 0x14040a38915030e 0x25ac4a2822b064a 0x1aa435585f50c2a 0x8fc4b084210be2) (w 0x255c43e82370472 0xa1c00788b900a6 0xc410c829500e2 0xfcc06180150532)) (q (w 0x25b4086846907f2 0x210a0a3c8d301a2 0x2642ed87d517be 0x21c5588915011a) (w 0xa1c0628147059e 0xa6410c829500e2 0x316061801511a6 0x21c3c7865b0e2d)))) (q (q (q (w 0x6f42bb8945037e 0x2f840968b19036e 0x1c4143805302da 0xa640188219052a) (w 0x434061801511a6 0x22e406288eb06de 0x51e068896d001e 0x1c5c385865b0f39)) (q (w 0x210a0c3c36f059e 0x14c0c38099028e 0x1c4143800f1172 0x5446980c3052a) (w 0x31447580d112da 0x210c0b68898828f 0x6f20c3c0870132 0x70e09681958142))) (q (q (w 0x3a3c1d841fd82da 0x3642d68b7f0c72 0x1a9c4a281fd1086 0x1f546f783290d76) (w 0xe1c17582e30c12 0x1b0c50781870596 0x1a043d287a30e5a 0x10842f885f30bea)) (q (w 0x8dc11c823f12c2 0x14c4ab887d028e 0xa540388291050e 0x234c14c80310432) (w 0x23ac1b780c3002a 0x25b400788b9018a 0x2512068c07701a2 0x277c40f896b0112))))) (q (q (q (q (w 0x130c25d80b50faa 0x246c25085970daa 0x3140688915083a 0x86408683f307f2) (w 0x1c414c82870062 0x5446980c3052a 0x25142008c1a8113 0x1d443fc8db9092a)) (q (w 0x16ac083810f10e2 0x23ac0e783df05d6 0x3c45c895710fa 0x304430d844b050e) (w 0x30c14a80710132 0x22422c891511a6 0x1dc3ea80150062 0x29f47cf40c58d56))) (q (q (w 0x251473b8db903a2 0x112c02987d5018a 0x30c14a80710132 0x22422c891511a6) (w 0xf2a062c0150062 0x8fc3fc896107fa 0x1b0c37482cf0d0e 0x2582068c9150132)) (q (w 0x36611b823f0be6 0x1b7408784330ff1 0x1d4424a840101b2 0x14c787896b01a2) (w 0xa64143800f1172 0x26430d84550896 0x234c061829500e2 0xc40448459122a)))) (q (q (q (w 0xcec19240d1802a 0x2eec1fe8127006e 0x15643fc88eb02ce 0x3440df81cd03a6) (w 0x115400788d30b4e 0x31400a80310112 0x34621c81b2818b 0x362086c1cb0269)) (q (w 0x43436e83c70802 0x251406887f90fd6 0xa1c00788b9018a 0x186c22a844b0532) (w 0x30c14a80710132 0x22422c891511a6 0x2512007c0150062 0x2872062c1cd021a))) (q (q (w 0x30c4698299001e 0x28450e400f802a 0xa640298c791b72 0x116448a80c30896) (w 0x6fc0de80150112 0xc4469816d036e 0x2fa029c00f1086 0x25140fc84391e62)) (q (w 0x11540db81bd00a6 0x1164007884302da 0x30c14c82950112 0x14e018801511a6) (w 0x14a044c12d1439 0x5b404481bd010e 0x30c14c800f1086 0x3e00a803111a6)))))) (q (q (q (q (q (w 0x4c4e840538d36 0x234446285630113 0x22ec40288c70ef2 0xc5c0fc860f00ee) (w 0x233c04688bb0f76 0x2e1c02988bf01f2 0x1de4285801500e2 0x299c671824d007a)) (q (w 0x30e04381bb0062 0x3c6446586cb0fc1 0xbdc16e87bb04b2 0x22ec2d183d905c2) (w 0x20140098dfd113e 0x234428588c7007a 0x5440088bf0ef2 0x3c34f80770062))) (q (q (w 0x6fc533800f0a12 0x30c53880310376 0xc45338ce3049a 0x15ca061c087001e) (w 0x105c4f140d182e2 0x10f430e884f0b86 0xc406883ff0d1e 0x36600a803d001e)) (q (w 0x1c8207cc5670bbd 0x51e293865f0802 0xec131820701c5 0x51c220884f13da) (w 0x22c3dd828d00ba 0x1de44688087117e 0x23144148053119e 0x3c34f869d0e36)))) (q (q (q (w 0x36422a844b007a 0x116400a80310186 0x30c00a803101b2 0x157c58b85c280bb) (w 0xc40388ed908b2 0x17406cc087002a 0x32641cf405d8186 0x51e043885b0e5e)) (q (w 0x38ca0b8c56d1121 0x26434541878902 0x186c44841b38d66 0x14a40d9825b0bd2) (w 0xb14292802f0ada 0x98c20b803b170a 0x2af404383f5087a 0xc422c8bbd0d2a))) (q (q (w 0x6ca11cc0c3002a 0x1c6c210852907fa 0x11046c785270a42 0x1a6c34a8bbd0472) (w 0x3c34c869d0d3e 0x17422a80f9028e 0x30c00a803108b2 0x9540b88b2081f3)) (q (w 0x3e403882951392 0x540188459028e 0x3e602e80c3010e 0x272464c8df71ae9) (w 0x14a40d98694828f 0x1a7434c8bbd058a 0x5c634f84330a4a 0x3c2e18b7113f2))))) (q (q (q (q (w 0x51c03880c31562 0x21c02e80f90062 0x3c820d9c02d002a 0x10cc4ce8239840e) (w 0x210423f80888487 0x1dc41b882f107e 0x15fc4c389d08113 0x22404c89111fae)) (q (w 0x90c3188621050e 0x138434a80cb0e36 0x1a6c590869d177a 0x96c3af869f0d32) (w 0x8dc016801f0366 0x2af400786df0a16 0x51c03880c31562 0x21c02e80f90062))) (q (q (w 0xa0c01741b3802a 0x10842f886990d36 0x105c0f6856e8507 0x27e430e81710d1e) (w 0x6cc14185c316e2 0x1c40618ab1001e 0x17407c8031028e 0x3e424b8015010e)) (q (w 0x27241cf405d802a 0x21c397821710b6 0x54018849708b2 0x4bc536868281f3) (w 0x3e6427805d01f2 0x2245ab80990d65 0x1a6406584d5177a 0x1a54777869b0d3e)))) (q (q (q (w 0x1a740b3850b0113 0xac57387fb00e2 0x4b40148127010e 0x3c07c805d0262) (w 0x8e20a3c031002a 0x1a740b381470d3e 0x2b9c3fd8071157a 0x7409380870056)) (q (w 0x3c07c805d025a 0xc20a3c031002a 0x51c0b8c0150f1a 0x22411c4147801e) (w 0x74098850b0113 0x1c455e81270052 0x2b9c0d9c12d0ff6 0x7b6043805d0056))) (q (q (w 0x2b9c34f81670365 0x21c00a80f90056 0x6ce018800f00ba 0x170c34d82710625) (w 0x81c0d98d6f16e2 0x51c148869f0d3a 0x49c00e800f02ce 0x4b43fd8071157a)) (q (w 0x17407c802b15ce 0x51e0438031002a 0x540a38b4503d9 0xf0c34f80f90062) (w 0xef41e08b6f001e 0x22420d9c00f0786 0x15cc0d98fad1822 0x1740158ae70262)))))))) (q (q (q (q (q (q (q (w 0x51c1018087002a 0x6ce07c800f0062 0x160c2c7869f0111 0x2af40a38b450366) (w 0x3c28587fb00e2 0xa400e812d0262 0x3e40158ae7024e 0x21c018801500ba)) (q (w 0xb840098f508053 0x360446788bb118a 0x142c34d869f0d3a 0x1de44688131001e) (w 0xf440281c1118e 0x49c3f0812d1052 0xa406c88bf00ee 0x3e4096802b15ce))) (q (q (w 0x21c00a803100ba 0x8dc0ab8f4c8053 0x1ad416c8a910d5e 0xaac1d682e105ea) (w 0x2314009863907b2 0x22fc0e280970d3a 0x233c45d85a3113e 0x18ac34f8a83162e)) (q (w 0xa5c1ed86210b86 0x3c285882901b2 0xa422f804d010e 0x1de446880150062) (w 0xf440288c7109a 0x3bdc0d6405d80ee 0x10ec44f8373118a 0x41c3f08577108e)))) (q (q (q (w 0x30c0918b8113ce 0x1de4468805d02d6 0x21c00780150062 0xa64614405d8052) (w 0xc4014845f00ba 0x1e62014c00f002a 0xa540c78d390d9a 0x17bc7008cc480bb)) (q (w 0x3c00a84f70c66 0x11fa044c03102de 0xa4404440c38d32 0x7244154089802a) (w 0x36615d87e30f7a 0x3e60f38ad31fcd 0x2a92062c0c51085 0x112c63c414783c2))) (q (q (w 0x6b641c8222831f 0x16c20d9c1071eed 0x55402e41c18a62 0x7265668ba3010e) (w 0x15dc2c186711281 0x60e30c818283c3 0x17c20f6c43d181d 0x108412d875f06a6)) (q (w 0x233c1ff8c2714d6 0x233a111c03112d6 0x8e6018896b185a 0xb24411428386aa) (w 0x20fc6c781550896 0xffc2ae855b0802 0x2c3c593852714ce 0x7f4281428d9222))))) (q (q (q (q (w 0x363469d808503fb 0x60c72c81e518f2 0x14a422287f51282 0x98c2a38af5166a) (w 0xc1c03489ed1752 0x401c473844b08aa 0xc414180b11222 0x86c03d802912d6)) (q (w 0x233c19180150472 0x15cc1ce86248307 0xa3427085c30306 0xa0c4b588cf0052) (w 0x60e01880b1002a 0x21474e81fd160d 0x111459a876f1cb2 0x2ea4131854d1316))) (q (q (w 0x162c4a08f6513da 0x15dc2c1858f07fe 0x1ec038900711ce 0x88c1c8875e83fb) (w 0xd840fe81830d32 0x25ac01882830162 0x5411c821b0052 0x2247e54183919e)) (q (w 0x93c1a88549081a 0x25ac10d83230306 0x22646780150472 0xa1c0b880690485) (w 0x1b140d782cf0fa2 0x299c34e883f101a 0xb401284e10a4a 0x401c473801f1642)))) (q (q (q (w 0x1ec03882390052 0x8dc018896b0232 0x2241ae836506c6 0x85c00a8283119e) (w 0xa0c11c808906c6 0x43c2634069802a 0x60e1df83408113 0x2d220d7c2990629)) (q (w 0x51a0fec7df0b3e 0x8fc1a6414786da 0xe03b8002842f 0x1ae2111c0770d6d) (w 0x1dc2be423980ee 0xa0e03b86fe8487 0xfc2146c0770e71 0x1dc357429b80ee))) (q (q (w 0x8ee03b823a8547 0x3d2155c0770bf1 0x1dc72140f580ee 0xad603b8a90855b) (w 0x56a15dc0771d1d 0x1dc412415b80ee 0xb2603b8730857f 0x217216cc0771925)) (q (w 0x1dc06d42ef80ee 0xc5603b84aa81b7 0x191a193c0770ce5 0x1dc2d5432d80ee) (w 0x4e03b8012865f 0x20fa03bc13106c5 0x3d9477381d31ea6 0x1d5a199c94111ce)))))) (q (q (q (q (q (w 0x401c10a43418936 0xa061178280842b 0x4da16dc1cd05b5 0x8bc0c14137a00e) (w 0xd168038e4e8307 0x13a064c1dd0191 0x1a9c4ef404f84c2 0xd363e5801483bb)) (q (w 0xd4608e8f791745 0xfbc1a6c5c30699 0x285a1aac45b0ae6 0x7f60fe8acd0946) (w 0xd5622d835519b5 0xdb61aa816f1199 0x1422190c321069d 0x5bc4698805038e))) (q (q (w 0x5bc414835502ca 0x20a20b2c35502d6 0xdc61aa816f02d6 0x26142bb851f1189) (w 0x4741a884db137a 0x1284200816f02aa 0xdc40b2849d0946 0x18842d48b170032)) (q (w 0x17c22d836d00ca 0x5bc44f834d06aa 0x3364032c0b106aa 0x6aa0b2c065043a) (w 0x23043b1434d820e 0x4d21aac5b11356 0x1014271436d839e 0x1f5435584cd1e7e)))) (q (q (q (w 0xdc623281bf06da 0x73c3ea80371439 0xdc41ba86ab11d6 0xdc60078843037e) (w 0x2edc0a6833d0cdd 0x3cfc35180ff0b26 0x11943558843037e 0xdb43ea414d86e2)) (q (w 0x24da1b6c843067b 0x1aac2668f3f080a 0x119442181bf06da 0x7ec0b188d286db) (w 0x1aac79f80ff0b26 0xcf41b6814d1086 0x4343fc414d9086 0x31e2086c843029a))) (q (q (w 0x234165414d811a 0x7cc0dd433d85d6 0x249c77d8dae86db 0x249c3fc811306e3) (w 0x16c43528230872b 0x249c72e8a7d0ec6 0x4dc50e439f8b4e 0x2341b68071023e)) (q (w 0x22e41ca839f010e 0x287209bc961200e 0x1c40dc8d0502d2 0x296a1b6c087011a) (w 0xe7e6828a1d02d2 0xdb41cf855700e1 0xe54493813711d6 0x2342ab413792c2))))) (q (q (q (q (w 0x16c43bc8230811b 0xdb62d38a7d0ec6 0x6e450e816b126d 0x21c2a980711a0a) (w 0x12bc09b836d1cba 0x4de1ca89270bae 0x122c50e8d0d00d5 0x5b45f0840b0216)) (q (w 0x123c225893711a6 0x1c40f484070b4e 0x4dc0f988eb011a 0x1ae49384af072a) (w 0x15dc53381b3159d 0x28f43b185af126e 0x1ac3a58a7d06da 0x1ae4938407095e))) (q (q (w 0x1ac05680b31439 0x7cc475808d00e2 0xe5449384af026e 0x210c08e88c880d7) (w 0x8c2035c92700d6 0x1c44d68b690d42 0xcbc3b185c3002a 0x39743a88a7d06da)) (q (w 0x21f44ab88430b8a 0x175c25780c70b4e 0x22e480388eb124e 0x383c10d408d80d6) (w 0x299c139838d191e 0xc400a87f90462 0x29f43b181c10b62 0x24da063c5a7124e)))) (q (q (q (w 0x31c72e808714ce 0x1ac45c8927095e 0x41c46980c7811a 0x8c406387788217) (w 0x42c1b88daf0242 0x249c03588b9011a 0x197433f406b8b4e 0xfcc230408d86de)) (q (w 0x17443518bff0c2a 0x170c2f886a70c22 0x1463b829505ae 0x2dc011802704aa) (w 0x351205bc0231a8a 0xfb400340c78046 0x9541378d690496 0x5541ad88428217))) (q (q (w 0x4f45b483a50b86 0x1c3d7869d0572 0x42c27c80b31a56 0x28c8038023016e) (w 0x954063829505ae 0x16142b840b79c1e 0x2dc4e488d2818f 0x16b205bc69d04aa)) (q (w 0x1d54507850f1b46 0x1f9a085c7230e56 0x1ad209bc91306e6 0x11640b241b38546) (w 0x23aa0f4c91b0383 0x1f0a0e9c84303a6 0x14c428341f3895a 0xa5c740426f880e))))))) (q (q (q (q (q (q (w 0x81411087ee84e7 0x332c3478caa8443 0x9cc22f816b015a 0x28cc1ec42979702) (w 0xcac21a8600865f 0x1d8c1eb83d91fd2 0xcc464b432b8e46 0xd6e52080708663)) (q (w 0xdb609380370675 0x1fb21b8c44300e1 0x2aec433437393f6 0x14821cacbdf1a7e) (w 0x812082c1051c9a 0xfa05dc5190176 0xc1a01fc54f024e 0x1a7c007439f882a))) (q (q (w 0x1dec2138f828763 0x28409683b11836 0x79c49e43b5804e 0x3821e0c8e30f9a) (w 0x6ea070c0e9090e 0x3a609681bf076a 0x1a740f180a10561 0x3a409683b1001e)) (q (w 0xac634e800e81d3 0x13c2150c2a100e1 0xec4162871b04c6 0x49c60d43b581d2) (w 0x16143bb8f3d082e 0xed607483b1076a 0xcfe03f833f04a5 0x3ce21e2c1670079)))) (q (q (q (w 0xec4074871b08fa 0x1c6c1da83fd007a 0xec407482b1058a 0x1c20b8ab2876b) (w 0x1f603f807d060e 0x1f41e3cf3101c5 0xdb40a5815101fe 0x277c0938037076a)) (q (w 0x6fc15882c50e36 0xf1a1dac0e90762 0x1b1a1e5c1bf006e 0xf2c4ef85bd04c6) (w 0xf2e07483b1037e 0x16f4363803b078d 0x6fc1e582c501b2 0x4ca01dc0e90762))) (q (q (w 0x16f42c986c71752 0x3a41d881bf058a 0x64c01f4133876a 0x1f201fc5bd0d8e) (w 0xdb40a8814b01fe 0x49c01f89df006e 0xec40df803b0266 0xdc082403b81d2)) (q (w 0xec79e813d024e 0xee07483b1037e 0x231201fca091279 0xed47c1407d99be) (w 0x1fc0df803701c6 0xec44ef871b07fa 0x416074803b0a96 0x3f840ff810304a5))))) (q (q (q (q (w 0x38c07580a300e2 0x36403f87830a82 0xb1401d84390d4e 0xec40828f3d037e) (w 0xb0c246413381d2 0xcfc75489c908ce 0x12c1408313000e 0x4cc01c89eb0036)) (q (w 0x1e0c03f86a71902 0x1a742a085470872 0x4141628f3d01b2 0xec40df83b50076) (w 0x277a003c0e9000a 0x3a41d880d91836 0x133201cc01d0042 0xe401b82c51656))) (q (q (w 0x3a41d88021003a 0x9e43d8401d800e 0x3ce2010c2dd05be 0x9e472c87b10c6a) (w 0x2f7401680e10042 0x98c7988525060e 0x5440a580ff099e 0x7400381bf06da)) (q (w 0xb1409389df0e36 0xe61d880e90562 0x68401dc3c30079 0x13a438d81bf028a) (w 0x133c35683fd090e 0x154400389df0a8a 0xac407482c50072 0x150c273404b8762)))) (q (q (q (w 0x1c6c0df8149031a 0x52407e8d2d058a 0x1c6c00e81bf0096 0xfec21f84e9024e) (w 0x133c35683fd090a 0x154400389df0a8a 0xac407482c50072 0x224c199404b8762)) (q (w 0x1434b81750cce 0x18ec294871b0946 0x15443568485090e 0xb841fd84e90ade) (w 0xff400e8bfb01c2 0x149c210803f037e 0x151426781270096 0xac44ef82c50072))) (q (q (w 0x7600383b101d2 0x1ab400e83c300f9 0x151426785510e36 0xac4162803913be) (w 0x1e00383b101d2 0x3f0a00ec1d31289 0x15d42b881d70b72 0x48c4fd80c70196)) (q (w 0xe61d881bf036e 0x1cdc0eb842313f5 0xe40b581610df2 0x93201cc0070762) (w 0x32d40db403f800e 0x6fc003873703ae 0x28045028ef08097 0x1ef2025c1bf0096)))))) (q (q (q (q (q (w 0x28044fd81d5140a 0xec4025880710a6 0x1db2025c1bf000e 0x1a74306407d8b0a) (w 0x89c30b85850206 0x138401f804b00fa 0x6fc00383b10072 0xfe79f88428073)) (q (w 0x12e40281c51051 0xc203ec30900e1 0xf42b140398072 0xe601c83b100ff) (w 0x12e01e804b1175 0x65a01cc3b10072 0x342a063c0fd0776 0x8b40b1828f0fb2))) (q (q (w 0x1c1178229077e 0x3861d8871b0072 0x30f430884e901d5 0x31c0ce8d0b0252) (w 0x10e02181bf0072 0x1c6c01c83c30039 0x38400480430762 0x1c6c0b180c713be)) (q (w 0xec40df8039058a 0x2414c8f388013 0x1c11683b10072 0x1e411640098762) (w 0xec438d89df0012 0x1a7450e4009800e 0x31e0048043800e 0x16f40cc84ff0999)))) (q (q (q (w 0x16142c984e681c3 0x3fc26640e181c2 0x38a074c1fb0b7a 0x16dc3638045033e) (w 0x384290812901d2 0xe40df816300f2 0x1e6004854b018e 0x241d8869d11d5)) (q (w 0x27ec03c87d4818f 0xfc42180c5039e 0x31c00483b10d3a 0x6dc09788908013) (w 0x18400481bf0072 0x240df81690372 0x6da021c0430072 0x1dec09183950682))) (q (q (w 0x1c1d881bf0b36 0x1e02180390012 0x78c37a81e50b31 0x10c0038f530136) (w 0x6fc1d880390012 0x2e405781ba800f 0xc3a1844e8013 0xe617e80708007)) (q (w 0x1c2021c2f900e1 0x399403840798516 0x31e7398070818b 0x2d2c21780750ec5) (w 0x4600888dc80eb 0x1c2070c1c900e1 0x724063405d80ba 0x28f4046850e818f))))) (q (q (q (q (w 0x1b72046c997142a 0x35d403840e38132 0x3fe4c08f5c81d3 0x722081cc6b1dc1) (w 0x46c15140ff81fe 0x84410782ce820b 0x48e37481aa8237 0x244a093c021192d)) (q (w 0x2b32094cd870ce2 0xcc409341339f5e 0x14dc146412784ae 0x68c3538f44828b) (w 0x49c7b08a828297 0x2747848c0a824f 0x27612b8771024e 0x49e17b84b913c1))) (q (q (w 0x58629482051231 0x9f20bac08716c9 0x5d20c9c2050836 0x5d610280bb0a52) (w 0x65e256832b0c95 0x5c1d783ad0365 0x3dfc1be8f8b05e6 0x3243708a7d0e56)) (q (w 0x56404582f7024e 0x9cc10d408b82ae 0x183c3138e1d1cda 0x3261ec864906ca) (w 0xf4435a81050ad5 0x27400c80c905ea 0x1c43968a9704ae 0x361c06d876f0ed2)))) (q (q (q (w 0x12b41d783ad0302 0x22c3dd815702b2 0x233c15e803d100a 0x22e463884d11a2) (w 0x1cac0098a0f1881 0x20140458f8b0027 0x12b446888c7007a 0x22e46788bf118a)) (q (w 0x48a009c4ad0025 0xad4151876f012e 0x6040ac81571b0e 0x269429d82ba812f) (w 0x14ec0a2409d8a3e 0x2443ff8b65089a 0x1ad404b809d056a 0xebc1d682f513aa))) (q (q (w 0x4c048c63907b2 0x227c2d1803d100a 0x213446380310116 0x22fc46284ad11a2) (w 0x65a045c241119e 0x40c03840978f12 0x112c3a88cf8813b 0x3b6417681910592)) (q (w 0x12b442688c70346 0x36e058808a8193 0x227c081c11d0119 0x6429786710ece) (w 0x41622c857707de 0x68c082803d01a1 0x2344462806508b2 0x22ec018808b01b6))))))))) (q (q (q (q (q (q (q (q (w 0x128c0aa81748117 0x106c512854f0e8e 0x22a06dc459040a 0x68c025408b9a9a) (w 0x1262045c08b020b 0xdd2091c411098a 0x3f040384145806e 0x19c4094896882af)) (q (w 0x172c2e68b7a8253 0x606045801482eb 0x65e107857f10e9 0x68c1a380c900e1) (w 0x32646788bf0b86 0x32444f85a30121 0x12b401e88050026 0x213446388d1117e))) (q (q (w 0x2460c0869b119e 0x2ac3dd82f701f1 0x168c2bb85870b52 0x187401e80b101a2) (w 0x2442af806508b2 0xc40d185c3119e 0x5446281810d36 0x1ae03587d48123)) (q (w 0x1f5a048c09111a5 0xf446c4864b055e 0x2ae2fb837706f2 0x24645d8d4d0121) (w 0x1c62064c13104e9 0x36cc62040d18d3a 0x1cb43b1863901f3 0x14bc3b0875d0eaa)))) (q (q (q (w 0x12e417b8bf68303 0x67634e893c8333 0x67e4b481f31285 0x68662084a303d1) (w 0xa051c0a300e1 0x397424a846b00ae 0x15e04387de8007 0x68e0d381550419)) (q (w 0x8b2048c1050121 0x46c1644105828a 0xbd41ec41458d86 0x6ce3c588be834f) (w 0x6aa0d3c36b034d 0x29f43b786e91f0a 0x1de404841bb8ec6 0x73e12d8eb28393))) (q (q (w 0x148429284e1073d 0x14bc4d881a283a7 0x74a0d1c4590342 0x163c2c841d587fa) (w 0x7ee08e81a283d3 0x7f626d857703f9 0x116400480b90199 0x101c0ba87908013)) (q (w 0x14b429584ad1b0e 0x5ac22f8cda819b 0x85c51c842c82d7 0x2c9404184d882eb) (w 0x1c205cc4590172 0x230456241ff964a 0x4de3f381370226 0x3c72106c30500e1))))) (q (q (q (q (w 0x9240384217843a 0x926163825e845b 0x1c2129c29500e1 0x964038425584aa) (w 0x97e4f1807084b3 0x2fa059c0b300e1 0xb1c4c640bf858e 0x9e616b807084e7)) (q (w 0x1c213ec2c7053d 0xa4c038428185be 0x95e12b80708517 0x1c2056c0ad00e1) (w 0xb4c03840a7814e 0xa4e1808070851f 0x1c214ac2fb00e1 0x29d4038429f95fe))) (q (q (w 0xabe64c80708547 0x1c2158c2c7193d 0x341403842bd8b1a 0xb4e5ed80708587) (w 0x1c216bcc7700e1 0xb1c06042dd9392 0xb7e54180708183 0x1c2179c5d300e1)) (q (w 0x38a403842f593ee 0xbee730807085f3 0x1c217ecdfb00e1 0xb1c2af43019dc2) (w 0xc266b48070860b 0x1c2189c3e100e1 0xb1c3cf432b94e6 0xcce5b380708663)))) (q (q (q (w 0x1c219fcf5700e1 0xb1c14e43478832 0xdb67c08070853b 0x1c21bacb9b00e1) (w 0x1ec03840f381e6 0xd5e1ab807080f7 0x1c21bccd3500e1 0xb1c15942b7856e)) (q (w 0xb1e16383028567 0x1c2181cfed00e1 0x387403840818102 0x92e125807086fb) (w 0x1c206bc0d700e1 0x6d403843958dae 0xe7e6738070836b 0x1c21dacb6900e1))) (q (q (w 0x1fec03843c79bf2 0xc3e18780708797 0x1c21e8c80b00e1 0x1bc03843d7901e) (w 0x19e033807080df 0x1c21edc7fd00e1 0x1ee403843df8fa6 0x986130807087c3)) (q (w 0x1c2027c04f00e1 0xf4c03843ed8826 0x62e0c5807087a7 0x1c20f5c1eb00e1) (w 0x840384297852e 0xbfe17f80708043 0x1c205bc0b700e1 0xb4403840ff81fe)))))) (q (q (q (q (q (w 0x26004807085a3 0x1c21f7cdcf00e1 0x1c00c40718172 0x36a404888288173) (w 0x37c01683c68123 0x7fc14f800902ca 0x2dcc22c830500e2 0x100454440098b86)) (q (w 0x2440048030805b 0x1c66d488ba8013 0xc5c0f8824d068d 0x27440cc87e10f76) (w 0x20142b180130d96 0x22fc2fb8031007a 0x231c46288cb119e 0x244038836f1b52))) (q (q (w 0x2634d88d10012 0x1d8c2ad84010c81 0x11640d0808315ce 0x2446940df8a5e) (w 0x592004c8d30d3a 0x7aa0b2c459084a 0x79c16187bb143e 0x231445d85ed0ac6)) (q (w 0x220ccc1bf1b52 0x21c0fe40098ef2 0x11643ef8b030ae6 0x7ae26d835083cf) (w 0xc43ef83710499 0x36a404588291602 0xccc15741fd8012 0xbdc3dd80a70626)))) (q (q (q (w 0x201400983d905c2 0x233c45f8829007a 0x231446888bb0b46 0x29e6d4808b118e) (w 0x2cc19f835f1bfd 0xa5c10b8bd104b2 0x240fe80a683ff 0x22c41440a78686)) (q (w 0xc2045c0091b52 0x353405341fd83fe 0x7bc27a8398814f 0x29c0cc808a83df) (w 0xe7c0f780308333 0x29c0df808b0332 0xc3c126803083ff 0x201416181db0f76))) (q (q (w 0x36a445d81ff1e36 0x66405381bf0116 0x3c2c00c408b8482 0x5840d084590b62) (w 0x231c4628013117e 0x1a743958a0f11a2 0x234c018803d100a 0x22ec2d188cf13a2)) (q (w 0x36a4004808b0686 0x246d4807e8013 0x1fe22c8cda8013 0x1de41208d4d0011) (w 0x36a40e488288013 0x29e31383848117 0x13920b0cc571ee9 0x163c399819b09fe))))) (q (q (q (q (w 0x2600488cc8333 0x2404880b10065 0x2444f40918ef2 0x72611a809c8337) (w 0x250449e8da50d09 0x219c453881083b7 0x287c3f441ff83c6 0xbc46d485ed0ac6)) (q (w 0x375c24942418012 0x7f40e4424d859a 0x21bc60541c985a2 0x5ac0ef88cb013a) (w 0xc448c88bf07b6 0x72400c809111a2 0xa8204ec08b0336 0x12400282550166))) (q (q (w 0x6d60488235036a 0x7240da809d119d 0x23143bc808b0336 0x274433c8fe8813b) (w 0x3a74009876f0f26 0xa446381b3100a 0xbb4468803d117e 0x4bc048809d00e2)) (q (w 0xf63bc819b0116 0x22fa038ce9d0da1 0x77c465409d8122 0x27400c88d11232) (w 0x5ac427409d807a 0x27460988cd0062 0x1de401e819b0116 0xf66a688c5119e)))) (q (q (q (w 0xe3a025cda90096 0x57404383ed0bfa 0xf0427e87e9111a 0x3cdc3bd81e30ac2) (w 0x2e40df80911b52 0x22e004803d05e2 0x6fc04586370481 0xf4025800905e2)) (q (w 0x90401e408b9a9a 0xbc402581bf0c6e 0x2466a68009007a 0x1fa40ae8c130015) (w 0xbc46d4877b03c6 0x22c0258009007a 0x1de44678d4d0122 0x223402f8e828013))) (q (q (w 0x7fa01ec38d1ba2 0x166c0bb821503ca 0x6fc31b803d0136 0x2634d8008807b) (w 0x234a025c27510cd 0xa0c36440098012 0x18dc4538f428117 0x2460df81e30136)) (q (w 0xbba035c06b12c1 0x349c15d86e90052 0x2e5c3b5853b0f26 0x237c4288c3116f6) (w 0x1c6c4038e3d11ae 0x20ac47488dd1142 0x112c22c869f11ce 0xed431286271b1a))))))) (q (q (q (q (q (q (w 0x2412985c306ae 0x349c29484028137 0x192c223864d0f12 0x277c3de808705c2) (w 0xb7413c88d70f0e 0x1241ed82fb05fa 0x23a446e88e30bee 0x26c803807b1056)) (q (w 0xcb204dc00904a6 0x1e84322866b0cd2 0x1ca44cb8a971bea 0x241c7ef85f70e4e) (w 0x244448988591212 0x170c1ab86271d82 0xa467c409d8012 0x1e242038a7d0032))) (q (q (w 0x5762fb8b7b172e 0x64170802904f5 0x224407f815505a6 0x94c45a883f0cae) (w 0xc520bbc009079e 0xbbc2488df50cd2 0xa43708a7d132e 0x3f7c00c87230e4e)) (q (w 0x219440886e701fe 0x57445588351272 0x3fe00483cf0e36 0x1e4c49286e901c1) (w 0xb840f986490052 0x250c169856d095a 0x3fc45b806f1082 0x112c22c8177013a)))) (q (q (q (w 0x1c6c1ab86270c4a 0x94c2e183b51b1a 0x1be004809b079e 0x205c1b780131fbd) (w 0x257c4a3890d127a 0x1c6c0bb806f1162 0xed43128d8d08b2 0x26c1e782530b86)) (q (w 0xd942f3406f8012 0x1cb40248fdf0796 0x1ec6c4879301a2 0xd5c31383b506f2) (w 0x2e2a04ec0090b86 0x27449e890d095a 0x21c03382e10e36 0x9e46c6844b08b2))) (q (q (w 0xed4312862705ba 0x94c2e183570316 0x1bc03d809b079e 0x170c1e940678012) (w 0x318a033c00900ce 0x4642c787331822 0x240b383c30dbe 0x31f40e380d680df)) (q (w 0x27650580088137 0x2204dc09b0011 0xecc00440d18646 0x3861de800881af) (w 0x2207fc3bb0011 0xa6400441198522 0x59e129800882bb 0x220b7c16f0011))))) (q (q (q (q (w 0x5a4004416d82da 0x5de1ce800882d3 0x220b1c1630011 0xedc004415f82be) (w 0x6ce1d080088337 0x220dac3a50011 0xea400441c98746 0x1e603c800883cb)) (q (w 0x220fec28b0011 0xe6c00441ff877e 0x9066138008842b 0x22129c2a30011) (w 0x2984004428b999e 0xa5e6af80088523 0x2214ccc870011 0xb5c004429f9aca))) (q (q (w 0xa8e16e80088543 0x22161cd8f0011 0x2adc00442d19b1a 0xb76694800885af) (w 0x22177c5c70011 0x173c00441898312 0xbee38f800885ef 0x22179c2f30011)) (q (w 0x179c00442fd8eca 0xc3e7128008860b 0x2217cc2f90011 0x38b400443139d4e) (w 0xc7e18f8008862b 0x22191c4570011 0x1eac004432b8656 0xcce7ad8008865b)))) (q (q (q (w 0x22198c3310011 0x30e400440f781ee 0xd1e1b68008867f 0x221a8c3750011) (w 0x1ebc00440f381e6 0xdb65dd800886bf 0x2203dc07b0011 0x10c004435786ae)) (q (w 0xade15b80088087 0x221b8c5550011 0x33cc0044375886e 0x1b6036800886f3) (w 0x22040c0810011 0x39c004438f88ee 0x92e125800881cf 0x221ccc8910011))) (q (q (w 0x91400440e981d2 0x37606e8008848b 0x220d8c1b10011 0x13dc004439b8b42) (w 0xcde19b8008873b 0x221cfc5d10011 0x140400443a1876a 0x9de13b80088747)) (q (w 0x221d2c3cb0011 0xf4400443a9902a 0xed61eb80088767 0x221dbc6cd0011) (w 0xb5400443bb9a06 0xd061a0800885ab 0x22136c26d0011 0x120c00443bd87be)))))) (q (q (q (q (q (w 0x9861308008877f 0x22027c04f0011 0x50400443c194a6 0x10602080088283) (w 0x221e1c8390011 0x20cc00441ad835a 0xf2e5338008878f 0x221e8c6df0011)) (q (w 0x3f2c004405d80ba 0x60e0c1800887a7 0x220d7c1af0011 0x19c00a4009818e) (w 0xe2c116838e80cf 0x257c2798912818f 0x1d84527852f1082 0x59c00a422d8032))) (q (q (w 0xe6432782d28717 0xe2c03385c306ae 0xdd61ba8aee86af 0x24521abc3570029) (w 0x62a035c94500d6 0x59c079824b0b86 0xe9412a83588317 0xdd41e682dd044e)) (q (w 0xb4c01c82ef0366 0xc241af818b02de 0x62e00a900702ce 0x1cea033c35700ce) (w 0x19c018404b8096 0x95657082a080cf 0x59c1d282dd0291 0xa3407a82428543)))) (q (q (q (w 0x5cc1d283328487 0x3360668fe882e7 0xa3c36d8381071d 0xe62147c0c700f2) (w 0x19c00a816d02ce 0xd0469f42dd8062 0x62c02487188613 0x62e16e80670102)) (q (w 0x3cc05980ad0435 0x62c018405d80ba 0x246048859a815b 0x7f41478cbf0795) (w 0x39c195821a8167 0xc404080b30776 0x19e16e8067015a 0xe82040ccbf0379))) (q (q (w 0x19c2e1869d0d4e 0x2b627c83cc80cf 0x2ce0d48ba30b49 0x7e00d801f0545) (w 0x37bc0a4829301b1 0x3fc0c681ff05f2 0x2bc1df40d9837e 0x52073c03f021a)) (q (w 0xa54177406780ce 0x5b401840ff8526 0x239c31c89688293 0xe2c1cc416d916a) (w 0xe741db85488317 0xbfc1ee82f2831b 0xa4e51a83d483ff 0x4ca0c6c18d03c9))))) (q (q (q (q (w 0x1aac49f413386de 0x5bc10e80e8852b 0xec19f40e988b2 0x8760b1822707c6) (w 0xbec1ca8b550941 0xb761a381b3066e 0x315c15c84f916dd 0xc2179c28104f2)) (q (w 0x62c033830301d2 0x85c03342fb8716 0xc62195c18b02de 0xb4c34f839d04e2) (w 0xa0401383b30316 0xcac033838b04b2 0x97c1388614866f 0x7b61d2825903da))) (q (q (w 0xae405680d70579 0x1d8c7318944815b 0x1aac3a080b30dc2 0x64056833f09f2) (w 0xa04013833703da 0xb4c19583b304b2 0x62c0aa8067078a 0x37ba056c2fb0716)) (q (w 0xc2059c04301ae 0x58c10b40ad815a 0x2b400a40d780ce 0x2f605e82ae815b) (w 0xa04013865304bd 0xb4c03e80bd04b2 0xe2c056818b02de 0x5401882fb00ce)))) (q (q (q (w 0x13245aa83ee815b 0x7fc38d813d05e6 0x8742c882dd0742 0x2f6033830301d2) (w 0x35c065809b0529 0xe2c0338303017a 0x58204dc18b015a 0x1c6c79e813d013e)) (q (w 0x19c181809b01ae 0x26e056838b0316 0x3b94199801f0541 0x83419a86ab1c76) (w 0xbe405983e70366 0xbfc02183a11bde 0x10e0df80670d3e 0x7c27c80d9067d))) (q (q (w 0x95416983bd02e6 0x19c1e28163043a 0x1a7401f401f8086 0x62c021801f0e36) (w 0x5404d80ad0716 0x77403e82d2803f 0x62c056801f0d52 0x392c269401f8716)) (q (w 0xfe12b83010ca2 0x1ab431e8b190061 0x86c03182530d22 0x6d415c82f91c1e) (w 0x59c1da900704f2 0x95c01f82350546 0x2fda021c067003e 0x277c27e85f10bea)))))))) (q (q (q (q (q (q (w 0xd8405b802706ca 0xe5402182b71bca 0x9e41da82e101fe 0x401c11a81670546) (w 0xfc03d82570d12 0x89a01fc067003e 0x55c36d839f0056 0x7f411a8b7d0bd6)) (q (w 0xfc12b816700f2 0x1722015c067003e 0x92c01c837d05f2 0xfc12b802b04f2) (w 0xf3200fc067003e 0x5bc19f82250d4a 0x7c0188699078a 0x89a015c18b0716))) (q (q (w 0x62c015803102de 0x13e415c833e8057 0x9c06286a50632 0x96414082790146) (w 0x19c00f838b0056 0x3222015c01f0d42 0x401c07983510312 0x8d413b82f48073)) (q (w 0x1a6406382790072 0xe3c1c08021051e 0xac033801f04ae 0xd6a01fc3c70073) (w 0x9ec397802704ee 0x55402f803f1e7a 0xd9434490070072 0x9e41708087071a)))) (q (q (q (w 0xe3c1c08021051e 0x19c0158257003e 0x1e41f08224803f 0x8600f816900ce) (w 0x7c033818b009e 0xe624889068057 0x17458082350df9 0x50403c802105be)) (q (w 0xac12b801f04c2 0x594018401f80ce 0x8600a869f0b86 0xfac2978f0f1229) (w 0x3c4b6892712d6 0xc2015c44b079e 0xc3c76f802b199a 0x1a7c00f8b6f0b86))) (q (q (w 0x7241b681190042 0x863528015064a 0x8414885c30515 0xbb45634021802a) (w 0x336c13182188057 0x2ef40c08912807f 0x47456680090d2a 0x1cb43748ae51056)) (q (w 0x2600c822d0eba 0x2292021c1a50431 0x244588c590f5a 0xac00840098032) (w 0x136c00480290086 0x1c6430e857108b2 0x5742e186910d26 0x1fc414383ab168a))))) (q (q (q (q (w 0x2634e801f0076 0x268400c8029059d 0x239c32b87230526 0x20fc45a8f5f02da) (w 0xeac01d87f10012 0x722004c287003e 0x260108009064a 0x349c41581091141)) (q (w 0xc2015c019177a 0xee2004c0150012 0x23ac6e6891506de 0x25ac45c884312c2) (w 0x13e007896d124e 0x15fc16589cd030d 0x594027405d85da 0xc400f85c3009f))) (q (q (w 0x2600480150042 0x2c4c1fe8c1f1511 0x47438587e30032 0x1b7472d8107021e) (w 0x23a44508bbd047e 0x17e00f882b11c6 0x237420084ad0ded 0x41c34e83fd0a4a)) (q (w 0xee451d87e30032 0x7c450823f0d1a 0x1543ff40678bee 0xc940f2405980b2) (w 0x4c0ce40098012 0x45402a815b128e 0x9ec719823f047a 0xdbc4e88e911516)))) (q (q (q (w 0x4e00f82ed0422 0x5203cc69d120d 0x13e2e18031009e 0x1461528cbd00a1) (w 0x100424983c90855 0x15416c85250e8a 0x2a2c13d8723020e 0x2b6203dc2ed13a2)) (q (w 0x178c391866112fe 0xf9203ec23f13a2 0x2204dc2a9197a 0x4747be409f8d32) (w 0xe1c4218961122a 0x3c49381651172 0x28e00a85c30062 0x2b618e83670691))) (q (q (w 0x8400f809f0145 0xee01d8198813f 0x1a64051c6a30039 0x260108009013e) (w 0xa1c3a68cb302f5 0x8fc56686dd0dca 0x4cc4b64021823a 0x1a6c007892711d6)) (q (w 0x2643ef8cc6813f 0xc400f809f010e 0x8fc35486a1002a 0x2ebc004409f803e) (w 0x97404f8b108167 0x7204fc0090166 0x1aa434d80b38d4e 0xeda004c009013e)))))) (q (q (q (q (w 0x2ac237409f850e 0xc82055c8ad1092 0x32cc00940b7822a 0x1c8c4d082cb050e) (w 0x1a7c471836f13a2 0x257400f869912be 0x2643ef890c817b 0x2f2062c01f010e)) (q (w 0x2f641d80c50d36 0x1a6c4ae82ed0ea5 0x2f600f8961017a 0x391c54980571229) (w 0x7c0078927023a 0x1a6c02bc0150062 0x31612e801f047e 0x1a64292802d11d1))) (q (q (w 0xb647387e307fa 0x11642078b910321 0x35e115818c818f 0x1a740cf8043007d) (w 0x31c76080d702ba 0xdbc34c89690fee 0x80c183802d07b2 0x47458987230032)) (q (w 0x1c2c4d08107021e 0x2d141668a930d3e 0xc400f823f00ae 0x1a647eb402d802a) (w 0x235c34e89071d42 0x2643ef80190d3e 0x15c01680870052 0x8fc00a80310b86)))) (w 0x30c748402d803e 0x8fc34f882b007f 0x21c83f003e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,55497358127634859519078475643517779974),(3,1761313),(4,1035927981934231706),(5,8265006115324433580065),(7,2064599),(8,614089292142457112030476435520),(9,2821357361623003680415747057209636162382323726),(10,234),(12,1753174),(14,1135030264285872161),(15,46),(16,2810213797994897181658174380931803740297748494),(20,1761295),(21,38219645824560844143699809809333608480),(22,39881505278421199946588777413595103263),(24,218),(25,12215115830),(26,1008920128266493985),(28,100953571006960863132860430),(29,9335038907273910132890),(30,75263897277147432445157409),(31,344397660487678334077455683948595797803022),(32,864778549227036736),(33,5132043895954684027284526159085582),(35,824256599686324359),(36,9150666050926625734753),(37,9150621011631817179270),(39,623996742056120854418201755695),(40,50180385232885341968731618868463976482),(41,1974487),(44,24181431171528607846744075),(46,50183022305175722226365433067197554730),(47,337598327469131288010440805486488222777376),(50,14698537099),(51,23112269577672252704292417460055641640658998124558),(52,131955825238128),(53,76170813146919522501001248),(54,136901479964807),(55,9335169514414970069149),(56,30409132963114783496673342188215861262),(57,129207784546474),(58,2454411750218014355008347789533206),(59,968374537145335943),(60,139102046126158),(61,30511255452425652224720055076017507873192063262734),(62,279805581301187953913584017440),(63,1058466323318300826),(64,6752278533935486582922),(65,1058466322848489614),(68,23878683261842329021177881),(69,2028448957264014182868043046445090),(70,127243907022870158676254742),(72,67706930272389691435655201),(75,560805281397808215825753889614347641307168),(77,32946918167524209728962570),(78,120409476645021),(79,12147965995),(81,1135044008181219361),(83,61149295034321960945753504327458455586),(85,7464553186813987338964473079078966),(86,1396151622304178214),(87,14161666199),(88,1695927),(89,1135039610134708257),(91,1396146123605008403),(92,704545),(93,1040449725315358862),(94,39050737890005836811689121705892438048),(95,7600707155339020124207),(96,927828394321764399),(97,9334917292491650048030),(98,72843610496519671149625376),(100,8486470648441726771297),(101,1277980),(102,7464798344880946989632405675565088),(103,51684530623402246461054990),(104,12282405043),(105,14564319436),(109,4766938251352914051496491885002783),(110,100617461899414),(111,5132031527738662961512994283642912),(112,16980091061),(113,23878019120503932116525078),(115,623989789957791243010957361185),(118,1058470170803470504),(120,279803768724178316658479456278),(122,15089589791726120427526),(123,120960977551517),(124,7140002453970639841746503871152160),(125,869298093518168209),(128,2398324453952106733582),(129,127243907022870158676254751),(130,304928395736612480356750402445950864932897),(133,794823699591872109683300106262),(134,9298172435226562838561),(140,15772000427),(141,166029410197518),(145,1040445326933696657),(147,124523824041332731275378705),(148,871584749913088770774127009824),(153,299607786041963093164753674254),(154,16913276992),(155,562208948899739891632966866540585575628855),(156,931007081019835672894481694776),(157,16913014880),(159,7932964726946336424000),(161,14564114486),(162,1072086299564922611997035716622),(163,11806208971389616201745),(164,1302683),(165,1085487369848889375),(166,240186966941230172021448769553),(169,534848433988481306033139097735),(174,15771984011),(175,10671595675),(178,9298240006267967594703),(181,1058466323317907595),(183,14698111115),(184,16980222122),(186,36573806464473370882072601),(187,12013887643),(188,129207784521771),(190,139100435251254),(191,74962256293718160435232903),(193,129204831494301),(194,8301976199303757439023),(199,61356564410153483244929038),(201,1058472921126330575),(202,716157013214765191),(203,11142914320168420458531),(205,12953559197),(208,871580820129416288927610495008),(209,4766908537161725260207902129643542),(211,11806425149669825126432),(214,136901479989383),(215,1135039063265132683),(216,53801368229771473083162638),(218,12617859226),(221,874050957662197947152369704974),(224,129207314800774),(225,968361341395017863),(228,12617924762),(231,1044962121572868231),(233,8523382169133892862102),(234,8523382168583398432918),(236,1139539913039593677),(237,337599989490953373892478477224549462433824),(238,1085473073916936225),(239,299615645461932316532146823200),(240,7140034650688970015761707878244384),(241,1008911879848984609),(242,11946770586),(243,4766908537162942745316768503562271),(244,1139532216457740321),(245,63774047033422727061168154),(247,8670983144966842458250),(249,542281209981927381692559122446),(253,4766908537161725260207903673155615),(256,8892371075658583056529),(257,1139531116678127770),(258,127008090284239),(265,247723820377620494),(266,12684976283),(267,1117024664486494342),(268,11476746374),(269,12013617286),(272,614089292400855664595276783768),(273,1823976541990764550),(275,12147835014),(280,1135043460573347929),(281,16175087821),(282,1917155),(284,1841990940500246534),(285,255045873156951779398740230154),(288,129207382007947),(289,2028471242602720564410139835326470),(290,132506923581613),(291,10847144912192706764806),(292,1035927981128998959),(294,6775072593529606585026371066912782),(302,16174530590),(305,118210990121095),(307,8855364976076176875535),(308,86743637538542289527496718),(309,62476170250782487533876831007606669346),(310,8117414169228445196442),(311,255044967754003262176997089294),(313,6309498121124226056239),(314,1035928528602734689),(315,136904835522726),(317,19647110820264355939172366),(318,1053936882281431087),(321,1824012830304206920),(322,139100435513398),(324,163830185680906),(325,9298240006267967193242),(326,1837523629186318408),(331,120409141100703),(332,103364831731866),(333,1769969634775760968),(334,8634062632473752592431),(335,103366509641882),(339,544983387359043609),(341,299613227610234533879222730786),(342,411077715827796721407849408258558233034758),(344,8523413684433464639535),(345,1053939631060500527),(346,14351814606019314769930),(349,15052993577442286829597),(351,1012721393541430119660534341646),(353,120960977617053),(354,1008911880251703329),(355,833264348562579503),(356,8782530966035846037480816169443342),(360,139102919147677),(362,8080520681630714650758),(363,12416622746),(365,29319661219454987001913369),(375,100617327837352),(376,12214255649),(379,828762948294205575),(382,129208053096587),(386,828762948294066311),(387,14228750536),(388,8265006123571911639073),(389,1135020358949396495),(392,247614305056154502556540813318),(393,986401578494771278),(394,1085496714423672977),(395,87421443252359),(399,120410885709963),(401,120960977576075),(402,12215287987),(403,8782530970267713599941270992846879),(406,103364428906630),(407,36574286084320138245832736),(408,1053940179675463727),(412,8855301933373747224606),(413,7969808679346279465096),(414,11142189240628413808657),(418,1116993323573264518),(422,1288112508703596558),(425,614090803631948683272315519126),(426,2454411749009051610380375347691542),(436,123617129618052973334986786),(440,1058445978661765259),(441,10201333784),(444,139103993348269),(447,1085496716369961130),(449,1013410532143874201),(450,61146921975065661993044060364001869858),(451,1135039060378001455),(456,127008157278374),(457,8855365002462174257199),(459,12987485171139580911648),(460,12215206042),(461,53801368292831764477640735),(465,120409476710557),(467,138553566347469),(468,968374535870005312),(472,1761473),(475,12148097178),(477,120408470012063),(480,113810192195723),(481,136901480063111),(482,14698127515),(483,1286299),(488,139102919409821),(489,139099832139930),(497,1135039063264411782),(500,15532703502796717482006),(501,15033172032),(510,119311441690777),(511,139103053766856),(514,8302021240248908120221),(516,16644972664),(533,12322780866295170981919),(536,41210611666414574669019477041283711111),(537,968386083359498375),(540,123709622509772),(553,1139539912234213546),(561,8634062632476034154634),(570,100949475365906288218857486),(572,127008761258150),(573,279803768244540444497489870862),(575,9150449851754554531870),(591,136903762043084),(602,2271889873847502041422045460684834),(606,14094557338),(613,16174735424),(616,16913408064),(623,20106845326120700079711506580979965986),(630,100949106358957323512569887),(631,279798327561762288056119066655),(632,121510733349021),(637,871577493332486215196691660830),(638,1080987069696835665),(648,103367622153040725921095702),(676,98968060395688),(684,1135030261868929055),(685,1139531116342493384),(703,11142342363015744405542),(708,871584749544235018415329902624),(714,76472638732920062094139546),(715,968390482009923719),(717,1008911880117485601),(730,26599578134303431016497166),(737,1884387),(746,931039717331005828323848421448),(767,127008760848519),(769,100616656593031),(776,100617193595030),(777,1117024664621465768),(788,16624574865262352122691598),(790,1085496717511073962),(798,1135039063399170220),(811,9150666030035837517881),(822,41210936217157393979016444960349552672),(842,8265069173412978876431),(856,114363102060679),(857,41210936217151951820151936521968410656),(858,14315123789751604543522),(862,279805884750272098667825020966),(863,8855364983772758269967),(865,3547439),(868,122105197422654854925770786),(871,12618036865563303231567),(877,98967590625448),(878,14206428078128464511811598),(880,3383583),(883,9150593972441799458873),(884,3547423),(885,14647165183078376472610),(888,3186983),(889,3186987),(898,986399382491603098),(902,3481903),(908,15436873824),(909,1008911880251736097),(910,6752323580377926148246),(918,3547457),(919,86870680715294),(922,131950657454192),(927,15053002578592818323462),(928,12953305118),(932,15101272217),(934,3481935),(935,3514703),(938,3383639),(941,8855473096552094556231),(953,279803768576604373966018437152),(957,1008911880117420065),(963,8855365002463449587776),(974,1896081971361808440),(980,1445717610041311280),(986,9150296712868308394014),(987,74961333740315296645193758),(994,7969961829221736202270),(996,116562259992721),(997,1058470171944542347),(1005,8855256894083166822423),(1006,98967590600871),(1007,1058466322848104590),(1017,827014072463315075702471385119),(1036,7969961814377792397450),(1058,12685066419),(1065,105562378387520),(1067,1121523315976560841),(1072,13577312604387119996975),(1077,76171182131347190535864527),(1081,1121523313090437255),(1083,66498742218954119836795020),(1087,138550546104488),(1092,139104864895072),(1101,8671010166567827783815),(1102,9150666047630171045977),(1165,1058466322915647623),(1208,200118431744044),(1219,2629935),(1226,121508920557632),(1227,3449209),(1230,9150593986187708997784),(1232,3383599),(1233,3088671),(1235,279803768576640410460558196758),(1241,279803768576604364068803043350),(1243,10335895686),(1254,11142297321521979711530),(1255,3023151),(1256,11806425149669892284448),(1261,1040450275608043655),(1263,1008911880251637793),(1272,14508844018487257410519054),(1276,1139543212648317130),(1278,19647258394216945615552526),(1287,3514721),(1289,24181431311148993462222862),(1290,3449143),(1294,16912564358),(1299,15100788766),(1303,3383607),(1309,195611453197918226425913270294),(1310,3449175),(1311,2810143),(1313,299615645461891771489036132384),(1326,1013430327044595917),(1333,100615381401734),(1341,19647258394225192422604814),(1342,3383631),(1344,34155733468823776454246414),(1349,19647110820264355939139598),(1351,116560246309013),(1354,16913186955),(1355,3481969),(1359,129206173802669),(1361,1040445877024571527),(1362,11806208971939372072977),(1366,76170480961397262013268129),(1368,968387732895285383),(1372,16624574905800796888285198),(1376,1693419986251063352),(1379,19647258394225192691040270),(1381,1116976274834137143),(1382,10551929453568162258958),(1390,16443424979),(1391,1040432681274564746),(1392,129207784136843),(1394,11806425149670160719904),(1395,1058466322848465038),(1414,1116998270905163831),(1420,1058469622188712090),(1431,7084297404314104045593),(1439,1013397337668722827),(1442,1139539913039519898),(1444,1058466322915647686),(1446,6715263390866586460175),(1448,26599578134303431016529942),(1453,16926990841650492131688462),(1458,29319698112917294823981070),(1464,1139539913509396685),(1467,29319698112943136233275424),(1471,12987052816778052313120),(1472,1058466873409265803),(1479,118761685926023),(1482,127006881923177),(1489,10551929453568162258970),(1502,7600923336362504347663),(1505,8855270421928506237040),(1513,9298240006267967471818),(1516,14508844018487257410486286),(1523,139100435644470),(1524,1058460275534569670),(1529,120960976576587),(1562,1040450275608289415),(1568,12987052816778589241376),(1591,1116992773347090489),(1596,29319698112943136232964110),(1613,67707852650140067815456912),(1618,67707557569739948162424879),(1621,1135039063399309484),(1624,1080969473349263407),(1625,1058470171944542378),(1627,119861197455510),(1628,129206173147179),(1631,824252750724522122),(1635,16174923854),(1638,76171182131347190535766170),(1640,127008760782983),(1645,120410886193306),(1659,26296202859679909463449614),(1683,8486466157489234174016),(1697,8486430102296889712670),(1700,57128054056024804384047118),(1707,968374535870038150),(1720,139101106602048),(1729,42041784819369028507202486142413168672),(1731,12987016787981905813536),(1740,1058466322915647630),(1742,1117024664621293736),(1744,1117015863091470423),(1746,1117015867252736089),(1753,8855364996965891448886),(1754,7600878300365559554063),(1756,1135020365459497041),(1760,1135033563759697991),(1766,1135043460975173737),(1768,824246703410593945),(1795,118210788769881),(1805,139098824900638),(1808,968375087236694151),(1817,8486430115490425069607),(1827,23878056036510077672480790),(1834,3579060206902842753046),(1846,1040432681274515591),(1849,10551893420373096783894),(1850,86441406191725022686732313),(1864,34154552733070276633559054),(1868,100616455241785),(1870,1072111387911702669827462397966),(1873,1058460275534192779),(1884,1058466873409683595),(1888,9150512902143969075257),(1912,702645114417717281),(1917,1135024764042879065),(1926,1135030265761964121),(1927,279803768576604378913216659487),(1939,932332544376094855),(1943,1116998272919207993),(1944,118761685377159),(1958,16926990787607296603275286),(1959,8855364983771751915550),(1960,96723215973969593341706272),(1975,4178651795082777512440015679045646),(1985,119861197004935),(2018,26297162157915291007500302),(2026,34155991687204313848209440),(2027,9150512907648506642489),(2036,12987016787981637378080),(2051,1581239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518939 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x350c41580c300f9 0xa43ef80190d3e 0x20fc4218043010e 0x2f400f80c5005a) (w 0x170c0048031002a 0x7c04f86dc805b 0x10e0078927023a 0x21c04c87df1229)) (q (w 0x54018801f0086 0x38c48a40438d36 0xedc0b2811d050e 0x54018800f124e) (w 0x2d242ca801880af 0x161c4ca81e70f92 0x237204fc4590ae6 0xa2402c869d0f0e))) (q (q (w 0x1a6404f88d700be 0xba417286eb0e02 0xca4473885111be 0x7c34f8cb1168a) (w 0x1f2c2cb821880bf 0x354224409f9966 0x13439a8417005e 0xad42a780450676)) (q (w 0x22451d87f5020e 0x80c183809f1222 0x25a432b81330032 0x253c35a86990c26) (w 0xbb417382e310ea 0x8ac124832900be 0x32c45a280bd047e 0xe4a017c01f0d3e)))) (q (q (q (w 0xbc04380990fbe 0x8fc02180570d3e 0x240188015017a 0xbe016801f0b86) (w 0x210c34f869b0671 0xb600f802d005e 0x3bc0ac83af0475 0x27c45638bd91006)) (q (w 0x32cc22c828707a2 0x36cc142402f915a 0x1a6445b85f70c96 0x2ac7484043916a) (w 0x1e4c021802f14f6 0x22d44568329028a 0x21c3ef8db4805f 0xbc4504043803e))) (q (q (w 0x54018801f0d3e 0xbb40be40459172 0x1a6c45a8043008a 0xb445888271172) (w 0x242e18031002a 0x1aa4059402d803e 0x1af2021c69b005a 0x373448a844b047e)) (q (w 0x1c644358ccd12c2 0x1a94355803112d6 0x28c02740458b86 0xbc405c8007008a) (w 0x11600f8043005a 0x7a434e826d0e35 0x114070869f0062 0x5401681bf0012))))) (q (q (q (q (w 0xb633186288013 0x2b9c25180870041 0x144c2008dc11692 0x285451e834f0cc6) (w 0x47411f8ba30dc6 0x249c4b088431172 0x170c00f8031001e 0x1a7c010c00902aa)) (q (w 0x32cc5588218808b 0x1622027cae108b2 0xb3c0278699047e 0x6143868763014a) (w 0x27c437286e11962 0x11644fc81550352 0x86448d84a3050e 0x13e00f816f1966))) (q (q (w 0x6420081eb0ab5 0x21c0148ae70106 0x170c22c869f009e 0x187a027c03102aa) (w 0x4c1b383af014e 0x274457282ed050e 0x2574471881700ba 0x1b943868a97003e)) (q (w 0x1d6a009c6e10e46 0x198c015851305da 0x4c11f8629059a 0x13c1e2801f0426) (w 0x84018869b0d3e 0x1b8c51e811d0b86 0x645d186e50e1a 0xab2015c00902aa)))) (q (q (q (w 0xbb40d380ad016e 0x38cc484885915ca 0x26404a86bf177a 0x285438687230056) (w 0x2e8c37186e50dc2 0x13c0aa801f0032 0x24010869b0d3e 0x41c1fe85228057)) (q (w 0x195c0448f4d0fea 0x2c3202bc01f11ce 0x23a442980670866 0x10ac200805705da) (w 0x112c2b686990726 0xb3416782870c4a 0x1d3408d8013047e 0xa40d486e50e1a))) (q (q (w 0x55400f8b710056 0x1a7c027816f078a 0x2401080310d36 0x14457240138b86) (w 0xae17681a70afe 0x189c4e689cf0c91 0x246c30e82870946 0xfa027c4591966)) (q (w 0xfe00f882b047e 0x15fc015809b0f51 0x1e24066402b85da 0x1c3c4d0874f141e) (w 0x1a7441a8f4f0056 0x350c03e836b06ce 0xfc01480930032 0x20fc176804f105e)))))) (q (q (q (q (q (w 0xc40b7869b0e5e 0x20ec11f80451056 0x7c0098821106e 0x4e01080090b86) (w 0x170c01783250361 0x22d417680311162 0x37c45b402b803e 0x6426486991156)) (q (w 0xa46da8b4d1b32 0x1a7c450802b010e 0x4c413869b0062 0x2142009c01f0042) (w 0x52010c211032e 0x10e427d40138026 0x3ae43e2402b8a52 0x17c420a851b07fe))) (q (q (w 0x74c08383e90bea 0x283c39380310056 0x1a7c41589d10e56 0x3d3c620402b803e) (w 0xac418802f9c36 0x283c165828702e2 0x1c8c39582371342 0x11fc42089d11d22)) (q (w 0x20ac34d883f05da 0x7c00980150d3e 0x29f4126402b905e 0x3f5439185f51342) (w 0xaa01fc2ed13a2 0x32e4430402b8d32 0x1ca44d08a970596 0x2a92022c2ed0e46)))) (q (q (q (w 0x2943d980450186 0x107c48d8ae70946 0xc401584590382 0x5434f882b003e) (w 0xae34d883f0026 0x27443958a0f005d 0x20c4415847f1082 0x1a6c41f869f0052)) (q (w 0xbe34c802b003e 0xc4027c89b0381 0xac043802f00a3 0x1882015c013002a) (w 0x752017c45f02ba 0x199c3ce4057968a 0x6a434b85290dc6 0x1cd40aa821513b6))) (q (q (w 0x162c1918b4502e2 0xc43fa81d50c62 0x17e0b881d480bb 0x13bc256828706e6) (w 0x41c087805d007e 0x12d202ec031003e 0x265c1f4867f086a 0x1b8c176865b063a)) (q (w 0x6ac1098a8b16b6 0x17600f85d700ba 0xa1c3fb810700bd 0xbb427781011516) (w 0xc400f805d12d2 0x5c40bb839a80bb 0xe1202fc031168a 0x27f402682a50136))))) (q (q (q (q (w 0x276c083821717b2 0x1e4c02f83fd03aa 0xbb443c89530592 0xdbc1b583671596) (w 0x1a7c2eb805d0cae 0x15a02ec031003e 0x3dbc3f38155020e 0xe4c7eb810104f6)) (q (w 0xc434f801f00ba 0x4c00a802b0d36 0x19f429984b480bb 0x196c18e89690cfe) (w 0x47467b8a8b13a2 0x1b8439186e3132e 0x25c4444067959a 0xbb45728bd9054a))) (q (q (w 0x19c760865706de 0x2b3410986e10e46 0x175c02e8019023a 0x1a6c01580130d3e) (w 0x1d8c1cb405d803e 0x1a7437089db11ba 0x5540b781a9042e 0x41c08787e300ae)) (q (w 0x1fca03ec69f11ce 0xfa411b85f50c86 0x11b414640839476 0x26cc23d8b7f0a6e) (w 0xda434e88dd01e2 0x214400f82e50106 0x1a7c47488e711be 0x1d8c372874d0dc6)))) (q (q (q (w 0x35c2041c1ab0dc2 0xfa42fa824d095a 0x1d3438686e30d3e 0xac00f81ab0dca) (w 0x361c4ca40898026 0x75409f82410aee 0xa1c0b88089161a 0x1b843b1808317b2)) (q (w 0xac018807d0356 0x1a6c47388d7003e 0x5434f805d11d2 0x1e1c620407d8026) (w 0x2b3437087631ae2 0x174474807d0032 0x17634d802b0d3e 0x474046852f00f1))) (q (q (w 0xa41ec80190e4e 0x2ef41c989131fae 0xac34f805d0132 0x17634c801f0d36) (w 0x114c5f484bf04e5 0x2ec1fe80db1f06 0x1a7c00f801111ba 0x540c986990056)) (q (w 0x17400982050836 0x329402283d88023 0x36c25189410dce 0x106c22c82211692) (w 0x64c00880290062 0x5434f801f0d36 0x1a6402e802b0026 0xc40d18d708023))))))) (q (q (q (q (q (q (w 0x142022c69f023a 0x1144744051810e 0x1a6402e80150d3e 0x11601580110032) (w 0x34c0a8869d0411 0xf4401180a50036 0x13c0ec83651596 0xc403384590382)) (q (w 0x11434c805d0bae 0x2b34372870d0042 0x1a7c00880190056 0x14400f8013002a) (w 0x1a6c02e8013002a 0x1bcc02682888023 0xa944ed86b5042e 0x2f641328c6f06ee))) (q (q (w 0x41c7238a8b13fa 0xc4176805f03a6 0x4144402b803e 0x1ad437886f3048e) (w 0x2f641328377054a 0x67238a8b13fa 0x1c0c123821f0511 0x9ec02a82230df6)) (q (w 0x11617684ef1d22 0xac00c80f90509 0x22d417682c90ede 0x228445688490286) (w 0x7c45288b70d3e 0x209c00f8db50d36 0x4434c8013002a 0x1dbc0d082848057)))) (q (q (q (w 0x7c17682c90062 0x22844568849104e 0x1a6445b80150d3e 0x4c01582050032) (w 0x445f380110286 0x4c00a802b00a2 0xae35288ea8023 0x26c4b8847300b1)) (q (w 0xa9437583850f02 0x274457282cb06ce 0x1c8c4ab8915070e 0x9a44b58a970e1a) (w 0x2b3410986e50dc2 0x62026c3cf023a 0x19d4015804d001e 0x3fa2015c01f0bae))) (q (q (w 0x1aac48a89450462 0x1b844b5876311d6 0xac0078019159a 0x19a026c0130022) (w 0x25b443e892706de 0x7c015804d001e 0x210c00880130bae 0x44268802b8022)) (q (w 0x14cc18e84b4809b 0x40c67b8a8b07d2 0x84c371896d06de 0x3c00c811d159a) (w 0x1a8431f85d7003e 0xac0088013009a 0xc2a015c0111086 0x210c00f802b0022))))) (q (q (q (q (w 0x29c310402b8022 0xdbc1b38287054a 0xe1c57289d10596 0x4ea026c87d11d6) (w 0x134352896d0346 0x1b8454b870d0e46 0x175c00f8acd0dca 0x54018845912d6)) (q (w 0x1360078927023a 0x21c573841f1439 0x540078a95009a 0x4c01580110062) (w 0x25140fd896c8027 0x3c35386a10032 0x4401580130062 0x22e40088843002a))) (q (q (w 0x15dc12040118022 0x30d40dd82171b0e 0x10a439f4013895a 0x84065856501ea) (w 0x55436183d100ae 0x2d943b780170896 0x26cc7f48a811e1e 0x138400985290a2e)) (q (w 0x401c00f84ad03e6 0x4e00c86990bae 0x5e120868f005d 0x4c461a8353039d) (w 0x2372010c21b04b6 0x840d888d70026 0x401c00c80690052 0x4e00b8699003e)))) (q (q (q (w 0x2d94225815519b5 0xae25680991e1e 0xe6c1b28e6d0435 0x14bc6d288e9007e) (w 0x7c04c84ad0056 0x1f9a015c50b200e 0x235c1b2837b1cda 0x90c13d404da00e)) (q (w 0x12cc25b804d1582 0x1e9400681291882 0x6c40a2821b0ede 0xe4c46b88591212) (w 0x244c297801f200e 0x14603782d0809f 0x3d411c811716a1 0x15e425b828d0622))) (q (q (w 0x14bc0948c410af6 0xeac189832c80ab 0x1cb44e88ae5009a 0x23c04a80550ede) (w 0x216446b8913009e 0x401c00f802b1212 0x112015c0510196 0x41c08b836106ca)) (q (w 0x86c000800d04b6 0x24e40d882ed008b 0x219434a83eb1286 0xd0c00f802b120e) (w 0x4c00b86990bae 0x3a6413d402b8022 0x19ac2da86c9020e 0x1b8c4cb85d50cb2)))))) (q (q (q (q (q (w 0xa0c15f80f50efa 0x15ec2bc82bb0536 0x253c2eb812916fe 0x401c473891110ea) (w 0x186c1e9404d92d2 0x5fc1b08cdb1786 0x39d408381550fea 0x1dbc3748e730352)) (q (w 0x2274006825b009a 0x1cd435f89111282 0x7c009850b0056 0x1a6402880cb002e) (w 0x32aa009c0310022 0x57401781b50582 0x73a015c24102de 0xbe1f1825b04ee))) (q (q (w 0xb6c10d88730ff1 0x245447584ad0736 0x444a29007003e 0xac017801912d6) (w 0x4480380130d5a 0x96c03b40138062 0xac351802107c6 0x401c475402f8d3a)) (q (w 0x4c008869d009b 0x264022839a809f 0x25b443e8957122a 0x7c17685d70686) (w 0xbc00c804f12d6 0x4c351869d0056 0x4643ee40138022 0xd8c0f282d704a2)))) (q (q (q (w 0x4c018402f86ba 0x11634c88428027 0x5c01f80210f6d 0x11435680310052) (w 0x20bc00f88351e9e 0x20fc00890071056 0x860098a270026 0xd943da8e6d0e5d)) (q (w 0x14bc0188773002e 0x20d402288410d5a 0x401c415883f105e 0x4c0108831144e) (w 0x2e3a009c01f0022 0x1cc24f84610ada 0x6b407681190516 0x6bc1f1806d0786))) (q (q (w 0x4400985c30d32 0xd9417b8b2e8043 0xc1c131866d0fc6 0x9d406481f309c2) (w 0x401c46b88e911ba 0x10c407580c0807f 0x83c03d8203133a 0x9ec74884ef02aa)) (q (w 0x81c3a8836504fe 0x180c74e86111c42 0x12c0428131049e 0x7c1768051200e) (w 0x11430186b2808b 0xde401f81b105de 0x5c025871916e2 0x4c2e180310052))))) (q (q (q (q (w 0x1a40108011003e 0x3c34e800f0022 0xc9c3a884748043 0xe1c4a289270132) (w 0x255c4b5891511d6 0x7c34c896110fa 0x840098011200e 0x11629781de807f)) (q (w 0x235c47488dd11b2 0x250a027c8e311ce 0x161c6c1405583b6 0x1540f98add09ca) (w 0xc1202ac0991b4a 0x152402a8389024a 0xde41cd80d10436 0x7c01880170b86))) (q (q (w 0x290c1b2830480ab 0x1acc024852f024a 0x243448389131206 0x170c1bc801f00aa) (w 0x2fca024d007009e 0x1dbc27686cf03c2 0xf5202ac7510eba 0xc9a02bc377075a)) (q (w 0x56411180570d92 0x1ba473981a9022e 0x1cd400680550e5a 0x248c44e895d1036) (w 0x21d435f891112d2 0x5c0278049129e 0x401c00f803100a2 0xfc01080130022)))) (q (q (q (w 0x8c40ef89448093 0x25b44938961122a 0x8401f804912d6 0x12634e803f8026) (w 0x1d44276844b17a5 0x24544758387064e 0xe9c4b0887d12ae 0x1242e1801f124e)) (q (w 0x448038021007e 0x381c7f440218026 0x3a74038876f0802 0xbb4014872f0262) (w 0x210201fd0071056 0xfc4188699008a 0x7c0088031002e 0x20fc41780131076))) (q (q (w 0x8442180211e9e 0x8442180211c36 0x1ba41a68e9c8027 0x4e00980148043) (w 0x137c33f403f8d42 0x1b8c32c89970cf6 0x26472a81ab0b6a 0x4e44d182be808b)) (q (w 0xd842758365051a 0x17d430385e5060e 0x128c25484a50caa 0x18b440f844b18f2) (w 0x914317831506fe 0x80406e887f0232 0x11408381110ff2 0x175c17082eb0faa)))))))) (q (q (q (q (q (q (q (w 0x6431f804d0132 0x25144ab887d0062 0x25b400f80531e1a 0x3a6409c40458d36) (w 0xc3432a85f50bca 0x37443f82450c5e 0x1fe42518db90402 0x1e9408381111882)) (q (w 0x11401080010ede 0x25b443e8957128a 0x13404c85d70686 0x7c02980190d36) (w 0x44009803f002a 0x1a6c48a80130d4e 0x132c00840018026 0x28fc28840218026))) (q (q (w 0x137415540459ce6 0x19fc33d86cf06ee 0x1d2c2528997147a 0x12620384ed16ee) (w 0x39436d80250e39 0x2d9404280470946 0x18940aa83c702ee 0x494018800519b6)) (q (w 0x28f43674037806e 0x13b4024874b0cb2 0xb8417180370896 0x5e44f840378132) (w 0x1d4421580030896 0x11408b8037064e 0x1ac203826f0ff2 0x255c00789271e1a)))) (q (q (q (w 0x8cc34d896110fa 0x7c04c85c3048a 0x25142048275001a 0x4466386a70d36) (w 0x84000803f0026 0x6009825d002a 0x7c032821b0661 0x4405880008007)) (q (w 0x1c6c1e2803a8003 0x1c0df869f001b 0x8dc1c881528023 0x2ae427880fd044e) (w 0xc6c143826d10fe 0xf1404c80fb0306 0x1fe41d1809d0336 0x32c54a89150faa))) (q (q (w 0x71c0e8801111d6 0x1c0df83eb039a 0x405c82f1023a 0x1a7409a4011803e) (w 0x32008c0310022 0x400381bf0d3a 0x128c0678398801b 0x1d2404c844b080a)) (q (w 0x24541c3858501ee 0x6fc00f801d0ff2 0x3406583c50002 0x440e581c5079e) (w 0x4600a80310002 0x1aa4000800d0165 0x3f12008c0110062 0x238c693823f005a))))) (q (q (q (q (w 0x1562009c11d177a 0xf1435580218d3e 0xc400080110012 0xc41e280ca805b) (w 0xbc40038013038a 0x55400f80010172 0x4601680110012 0x44803800d11d5)) (q (w 0x76803801c8027 0xe9c08681251439 0x740038a950ff2 0x400680130396) (w 0x460188011200e 0x4e1e281230e09 0xc1c16180af0209 0x277c03281bf09e2))) (q (q (w 0x1ab200ec2c50e36 0x114411a801d10ae 0x277c008801308b2 0xb6000871b001a) (w 0x240b280350005 0x1c6c1e2802d0b86 0xe00680110002 0xc0038a5d01cd)) (q (w 0xe00680110002 0x2600180210001 0xf14000800700fd 0xb1c6ce8aa28043) (w 0xac42f4822907ce 0x8d414e82b308f2 0x9b427884110042 0xf141d1809d0336)))) (q (q (q (w 0x1c0df801f0012 0x1a9480380650002 0xc35580030022 0x170c0b280148013) (w 0x44001869f0012 0x10442f440038062 0x114411a801d0c0e 0x440ee80130042)) (q (w 0x52c000871b0006 0x10a004c0010006 0x4004871b078e 0x1a9c00880b10006) (w 0x600186a90006 0x4018800d1085 0xc00087408007 0xe10c83988003))) (q (q (w 0x261dd8d490391 0x9f2006c699001d 0xcc41cc8325045e 0x186c66d80308023) (w 0x17fa00eccd10027 0xe6400e81bd0026 0x41b8800f0006 0x269a009c0150d32)) (q (w 0x370445c8efb0226 0x643fc8915128a 0xc18b81c312d6 0x4c34c800106e2) (w 0x3c035401d802a 0x52400e80130d32 0xd943b940138002 0x28744398adf1df6)))))) (q (q (q (q (q (w 0x23ac48a89450056 0xc400a896b001e 0x239a00ec001003e 0x1a6400e40218082) (w 0x7c46e8401d8026 0x101c2258b771df6 0x249c66d806b095a 0x3c48a894512c2)) (q (w 0x400e803112d6 0x40a480130d32 0x3454a80028027 0x2bc25e400d8d32) (w 0x34016cf27003b 0x40a480130002 0x340588012801b 0x1c18f8002801b))) (q (q (w 0x6fc0db81b90046 0x34009c0310002 0x2e054800a806b 0xd4090803d03c5) (w 0x6fc0008149036e 0xdc400a400d801a 0x4da01ac0010006 0x1c9c48988a5132e)) (q (w 0x3cbc7a887730e46 0xd5201bc2ed1b42 0x47c00c8da51e5e 0x1040de8107025a) (w 0x2374450878711d2 0xa7c0a7403b91ce 0x82c1fe8845151e 0x2d1410180090036)))) (q (q (q (w 0xa40de81b700a2 0x7c09681c3001e 0x1f0200dc0150002 0x284c4d08913024e) (w 0x13f40de80870596 0xbb401b8317023e 0x368404640378076 0x1f1c0de8317020e)) (q (w 0x2684165833d010e 0x22ac4e887230e4e 0xdc48389430dce 0x6c00c8cdb0896) (w 0x3401d801f05da 0x401a8399050e 0x70c658801a806f 0x3401a803b003e))) (q (q (w 0x15c045401b8002 0x42c2bd85791ea2 0x1f6c3fa8e5500ea 0xf64b48875129e) (w 0x32c427e82671425 0x14440d803d062e 0x336c44e844b12d6 0x250432b801b0032)) (q (w 0xe6414380371222 0x3401a803b003e 0xa00dc0310002 0xb400d803100ca) (w 0x40a480010036 0x540b583448037 0x3400083a90062 0x86c004402d8036))))) (q (q (q (q (w 0x7c0078029002e 0x202014c0150002 0x86c00483bb010e 0x400f802902d6) (w 0x5c39a4009802a 0x5400482ed070e 0xc4016801b003e 0x38840288c9a8013)) (q (w 0xc4012800f1e62 0x244c2978902801f 0x1d443b784910b62 0xeac14382968053) (w 0x1cb43618ae50596 0x1d440148038805b 0x3c66d844b005a 0x6540db8f270062))) (q (q (w 0x32c409581bd010e 0x84793819509fa 0x336a014c12b037a 0xc4007889d031e) (w 0x250448884fd010e 0x6f40db81950052 0x7c004812b1e4e 0x52400d800d0002)) (q (w 0x52400940098002 0x82006c0010012 0x6fc0dc8dd10122 0x240008149001a) (w 0xa006c6a10013 0x22001c00106e2 0x1e6c135400f8d36 0xd2c7a88a2f05c6)))) (q (q (q (w 0x44c1538e550216 0x23ac45c891510fa 0x4e797896d0ff2 0x1fe40098dc102e9) (w 0x1a6c018803312da 0x3694009401b8c7e 0x532009c019062e 0x8c448a87d51b72)) (q (w 0x336c22580130053 0x646d2801a8027 0x6418b80288033 0x112c00780130bae) (w 0x400f805319b6 0x3400480350c7e 0x14c004400d8062 0x6600789448027))) (q (q (w 0x2a7c556400d801a 0x34416a845f1702 0x4bc0db802f068a 0x6c17e804a8037) (w 0xb635083448037 0x336c225800f0051 0x5ac016812b032a 0x4350801f0026)) (q (w 0x36018800d0012 0xb400b801b02d5 0x2600480010d42 0x3600a800d0031) (w 0xc05a87df0061 0x3e00a800d0002 0x52400780b10019 0x24001400d8002))))))) (q (q (q (q (q (w 0x6fc0db81b90046 0x260188001001a 0xe62007c31f08c5 0x3c018401380c2) (w 0x6fc0dc8009001f 0x524000800d000e 0x8c00540098002 0x6fc1e081b70372)) (q (w 0x166c18b83088017 0x24005815f0ef6 0x2512004c001001a 0xa005c44b0052) (w 0x54004800da00e 0x661d88008802f 0x7dc00dc0a10371 0xc40058cda8053))) (q (q (w 0xa400c869f0d4a 0x4004801f002e 0xc2005c0010292 0x5400c800b00fe) (w 0x32005c0010292 0x40db81b90046 0x2600581bf0012 0x3a006c0130021)) (q (w 0x40dc80070012 0xcc2003c00b037e 0x1c1e0821b0012 0x7c0db81b90046) (w 0x52400581bf0002 0x355c00140078002 0x29aa004c0010482 0xc09786a70056)))) (q (q (q (w 0x1c00080090b06 0x2fc0fc81b68013 0x86c0f28cbf037a 0x7c004816b0006) (w 0x1a004c0070002 0x24018400b8d3a 0xf042dd8ea28013 0x1c0008009136e)) (q (w 0x7e400d4009802a 0x51c4c3833c801f 0x1fe448a88b90faa 0x3c00f800b11d6) (w 0x241cc8287000e 0x16ec35840118002 0x4405a8f270372 0x4600480070002))) (q (q (w 0x206465b8b190871 0x4e00081bd000e 0x14343408b951b81 0x1c9c32c8755132e) (w 0xbac552832f0e46 0x23ac3ea837b0a6a 0x1a744b689270ff2 0x3c9c00780050026)) (q (w 0x4ac0de8025004e 0x1c00480110d46 0x1600a801f0002 0x6dc08f80030019) (w 0x1c1c181f50372 0x14001c01f0002 0x263558006800b 0x23ac06581d70ff1))))) (q (q (q (w 0x140038b3f03de 0x2c00480030002 0x2cfc10d83310062 0x6e40118007003e) (w 0x2400281bf036e 0xfe443b40038002 0x1a747788cab0c7a 0x188435382c10042)) (q (w 0x57402d80631ba2 0x1c00f80bf06e2 0xc0db81b90046 0x140df80010532) (w 0x6fc0db801d0012 0x540008009000a 0x10292 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h73 h95 h97 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3135 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3136 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2518939 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3943,(R u1 Z8 1),(R u1 Z8 1)⟩,Z820,Z1746,Z2670⟩,⟨⟨(R Z295 u66 66),Z4017,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z504,(R Z4101 u62 62),Z504,Z504⟩,Z1214,(R u98 Z2154 98),Z3521⟩,⟨Z681,Z1424,Z2357,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R Z900 u2 2) 18),Z1792,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z331,Z4035,Z331,Z331⟩,Z1074,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z544,(R Z4119 u53 53),Z544,Z544⟩,(R u57 Z1251 57),(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨Z723,(R (R Z1495 u95 95) u125 125),Z2379,Z3862⟩⟩,⟨⟨⟨Z177,Z3979,Z177,Z177⟩,Z936,(R u98 Z1837 98),Z2872⟩,⟨⟨Z350,(R Z4054 u29 29),Z350,Z350⟩,(R u82 Z1120 82),Z2042,Z3337⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,(R u82 Z1334 82),Z2250,Z3661⟩,⟨Z778,Z1535,(R Z2511 u53 53),Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3997 u45 45),(R u65 Z232 65),(R u65 Z232 65)⟩,Z966,(R Z1900 u97 97),(R u61 (R u57 Z2930 57) 61)⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,Z1182,Z2091,Z3460⟩,⟨⟨Z648,(R Z4157 u62 62),Z648,Z648⟩,(R (R Z1392 u95 95) u123 123),Z2272,Z3756⟩,⟨Z794,(R u128 Z1650 128),(R (R Z2620 u55 55) u59 59),(R Z3924 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,Z827,Z1764,Z2680⟩,⟨⟨Z308,Z4022,Z308,Z308⟩,(R (R Z1048 u29 29) u53 53),(R u98 Z1948 98),Z3117⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1218,Z2166,Z3538⟩,⟨Z695,Z1428,Z2362,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3965 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),Z1799,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z335,(R Z4040 u45 45),Z335,Z335⟩,(R u18 Z1083 18),Z2016,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z548,(R Z4124 u45 45),Z548,Z548⟩,Z1288,Z2223,Z3617⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2446,Z3868⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z948,Z1850,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z377,(R Z4058 u29 29),Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),Z2046,Z3357⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,(R (R Z1363 u31 31) u59 59),Z2255,Z3680⟩,⟨Z782,Z1546,(R u34 (R u18 Z2551 18) 34),Z3910⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),Z1905,(R u57 Z2968 57)⟩,⟨⟨Z404,Z4077,Z404,Z404⟩,Z1189,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3467⟩,⟨⟨Z658,Z4163,Z658,Z658⟩,Z1398,Z2309,Z3761⟩,⟨Z804,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3952,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),Z1778,Z2693⟩,⟨⟨Z315,Z4026,Z315,Z315⟩,Z1058,(R (R Z1982 u47 47) u55 55),(R u128 Z3218 128)⟩,⟨⟨Z519,Z4110,Z519,Z519⟩,Z1227,(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨Z713,Z1437,Z2367,Z3831⟩⟩,⟨⟨⟨Z159,Z3970,Z159,Z159⟩,(R u82 Z912 82),(R u34 Z1811 34),Z2787⟩,⟨⟨Z342,Z4044,Z342,Z342⟩,(R u18 Z1095 18),Z2021,Z3318⟩,⟨⟨Z558,(R (R Z4128 u45 45) u53 53),Z558,Z558⟩,(R u82 Z1316 82),Z2230,Z3632⟩,⟨Z752,(R (R Z1525 u29 29) u62 62),(R (R Z2460 u47 47) u64 64),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3987,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,Z1880,(R u128 Z2902 128)⟩,⟨⟨Z385,(R Z4063 u29 29),Z385,Z385⟩,Z1161,Z2055,Z3397⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1369,Z2259,Z3688⟩,⟨Z786,Z1617,(R u98 (R u82 Z2583 82) 98),Z3914⟩⟩,⟨⟨⟨Z256,(R Z4007 u53 53),Z256,Z256⟩,(R u82 Z997 82),(R u34 Z1916 34),(R Z3015 u121 121)⟩,⟨⟨(R u1 Z424 1),(R Z4083 u45 45),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1197,(R u34 Z2128 34),Z3493⟩,⟨(R Z665 u73 73),Z1403,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨Z808,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3956 u53 53),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z862 65) 82),Z1782,Z2736⟩,⟨⟨Z320,Z4030,Z320,Z320⟩,Z1069,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,Z1234,Z2205,Z3577⟩,⟨Z719,Z1479,Z2371,Z3854⟩⟩,⟨⟨⟨Z173,Z3974,Z173,Z173⟩,Z922,(R u98 Z1826 98),Z2801⟩,⟨⟨Z346,(R Z4049 u62 62),Z346,Z346⟩,(R u82 Z1113 82),Z2031,Z3327⟩,⟨⟨(R Z564 u73 73),Z4133,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u82 Z1325 82),Z2236,Z3641⟩,⟨(R (R Z774 u95 95) u111 111),Z1530,(R u128 Z2477 128),Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,Z962,Z1892,(R u61 (R u57 Z2918 57) 61)⟩,⟨⟨Z392,Z4068,Z392,Z392⟩,(R Z1178 u119 119),Z2063,Z3434⟩,⟨⟨Z620,(R Z4152 u62 62),Z620,Z620⟩,(R Z1388 u95 95),Z2266,Z3721⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),Z2604,Z3919⟩⟩,⟨⟨⟨Z275,Z4013,Z275,Z275⟩,(R u82 Z1007 82),Z1929,Z3091⟩,⟨⟨Z472,Z4091,Z472,Z472⟩,Z1210,(R u98 Z2145 98),Z3500⟩,⟨Z677,Z1412,Z2342,Z3789⟩,⟨Z812,(R u98 Z1739 98),Z2655,(R Z3939 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,Z1751,Z2671⟩,⟨⟨(R Z296 u66 66),(R Z4018 u29 29),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R u128 Z3114 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4103,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1215,(R u98 Z2157 98),Z3524⟩,⟨Z689,Z1425,Z2358,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),(R Z1794 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,Z1076,Z2011,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z545,Z4120,Z545,Z545⟩,Z1262,(R Z2220 u123 123),Z3614⟩,⟨Z724,(R (R Z1496 u95 95) u125 125),Z2380,Z3863⟩⟩,⟨⟨⟨Z184,(R Z3980 u62 62),Z184,Z184⟩,Z938,(R u98 Z1839 98),Z2878⟩,⟨⟨Z351,(R (R Z4055 u29 29) u45 45),Z351,Z351⟩,(R u82 Z1121 82),Z2043,Z3339⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,Z1341,Z2252,Z3665⟩,⟨Z779,Z1536,(R (R Z2538 u97 97) u121 121),Z3907⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3998 u45 45),(R u65 Z233 65),(R u65 Z233 65)⟩,Z970,(R Z1901 u97 97),(R u61 (R u57 Z2931 57) 61)⟩,⟨⟨Z401,Z4073,Z401,Z401⟩,Z1184,(R (R Z2112 u73 73) u97 97),Z3463⟩,⟨⟨Z652,(R Z4158 u53 53),Z652,Z652⟩,(R (R Z1393 u95 95) u123 123),Z2274,Z3758⟩,⟨Z795,(R u128 Z1651 128),Z2623,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3949,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,Z829,Z1768,Z2681⟩,⟨⟨Z309,Z4023,Z309,Z309⟩,Z1051,(R u98 Z1949 98),(R Z3121 u123 123)⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,Z1222,Z2170,Z3539⟩,⟨Z700,Z1429,Z2363,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),(R u34 Z1800 34),Z2781⟩,⟨⟨Z336,Z4041,Z336,Z336⟩,(R u18 Z1087 18),Z2017,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z555,(R Z4125 u45 45),Z555,Z555⟩,(R u18 Z1299 18),Z2224,Z3618⟩,⟨(R (R Z749 u31 31) u47 47),Z1500,(R (R Z2456 u47 47) u64 64),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,Z949,Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z378,(R Z4059 u29 29),Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),Z2047,Z3359⟩,⟨⟨Z613,(R Z4143 u53 53),Z613,Z613⟩,(R (R Z1364 u31 31) u59 59),Z2256,Z3683⟩,⟨Z783,Z1548,(R u34 (R u18 Z2557 18) 34),Z3911⟩⟩,⟨⟨⟨Z244,Z4003,Z244,Z244⟩,(R u18 Z983 18),(R u34 Z1906 34),(R u57 Z2969 57)⟩,⟨⟨Z405,(R Z4078 u62 62),Z405,Z405⟩,Z1190,Z2117,Z3488⟩,⟨⟨Z659,(R Z4164 u62 62),Z659,Z659⟩,Z1399,Z2311,Z3762⟩,⟨Z805,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),(R Z3930 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3953,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),Z1779,Z2695⟩,⟨⟨Z316,Z4027,Z316,Z316⟩,Z1063,(R (R Z1983 u47 47) u55 55),(R u128 Z3219 128)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1230,(R (R Z2196 u47 47) u59 59),Z3566⟩,⟨Z715,Z1442,Z2368,Z3832⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3971 u45 45),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z914 82),(R u34 Z1812 34),Z2788⟩,⟨⟨Z343,(R Z4045 u53 53),Z343,Z343⟩,(R u82 Z1103 82),Z2025,Z3319⟩,⟨⟨(R Z559 u73 73),(R Z4129 u45 45),(R Z559 u73 73),(R Z559 u73 73)⟩,(R u82 Z1319 82),Z2231,Z3633⟩,⟨Z761,Z1527,(R u128 Z2473 128),Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3988,(R u1 Z207 1),(R u1 Z207 1)⟩,Z953,Z1881,(R u128 Z2903 128)⟩,⟨⟨Z387,(R (R Z4064 u29 29) u62 62),Z387,Z387⟩,Z1167,Z2056,Z3399⟩,⟨⟨Z617,Z4149,Z617,Z617⟩,Z1370,Z2261,Z3708⟩,⟨Z787,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3916⟩⟩,⟨⟨⟨Z261,(R Z4008 u53 53),Z261,Z261⟩,(R u82 Z998 82),(R u34 Z1917 34),(R Z3016 u121 121)⟩,⟨⟨Z429,Z4085,Z429,Z429⟩,Z1199,(R u34 Z2134 34),Z3495⟩,⟨(R Z666 u73 73),Z1404,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z809,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),(R Z3935 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),Z1789,Z2745⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,Z1070,(R Z2006 u111 111),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,Z1235,Z2211,Z3578⟩,⟨Z720,Z1481,Z2374,Z3858⟩⟩,⟨⟨⟨Z174,Z3975,Z174,Z174⟩,Z924,(R u98 Z1827 98),Z2802⟩,⟨⟨Z347,(R Z4050 u29 29),Z347,Z347⟩,(R u82 Z1114 82),Z2039,Z3328⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,(R u82 Z1328 82),Z2240,Z3642⟩,⟨(R (R Z775 u95 95) u111 111),Z1532,(R u128 Z2481 128),(R Z3902 u29 29)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,Z963,Z1893,(R u61 (R u57 Z2919 57) 61)⟩,⟨⟨Z393,(R Z4069 u45 45),Z393,Z393⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z3439⟩,⟨⟨(R (R Z643 u29 29) u45 45),(R Z4153 u53 53),(R (R Z643 u29 29) u45 45),(R (R Z643 u29 29) u45 45)⟩,(R (R Z1389 u95 95) u123 123),Z2267,Z3722⟩,⟨Z791,(R u128 Z1645 128),(R (R Z2615 u55 55) u59 59),Z3921⟩⟩,⟨⟨⟨Z276,Z4014,Z276,Z276⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4093 u53 53),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1211,(R u98 Z2148 98),Z3505⟩,⟨Z678,Z1413,Z2344,Z3792⟩,⟨Z814,(R u98 Z1740 98),Z2656,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3945 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,Z825,Z1752,Z2678⟩,⟨⟨(R Z298 u66 66),Z4019,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,(R u98 Z1943 98),(R u128 Z3115 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4104 u45 45),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1216,(R u98 Z2160 98),Z3525⟩,⟨Z692,Z1426,Z2359,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),(R Z1795 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z333,Z4038,Z333,Z333⟩,(R u18 Z1081 18),Z2013,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R (R Z1285 u73 73) u121 121),(R (R Z2221 u111 111) u123 123),Z3615⟩,⟨(R Z745 u31 31),(R (R Z1497 u95 95) u125 125),Z2381,Z3864⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z940,(R u98 Z1840 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z352,(R Z4056 u29 29),Z352,Z352⟩,Z1126,Z2044,Z3341⟩,⟨⟨Z607,(R Z4140 u62 62),Z607,Z607⟩,Z1349,Z2253,Z3670⟩,⟨Z780,Z1542,(R (R Z2539 u97 97) u121 121),(R Z3908 u45 45)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3999,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z972 18),(R Z1903 u97 97),(R (R u57 Z2936 57) u59 59)⟩,⟨⟨Z402,(R Z4074 u53 53),Z402,Z402⟩,Z1186,(R (R (R Z2114 u73 73) u97 97) u121 121),Z3464⟩,⟨⟨Z653,(R Z4160 u53 53),Z653,Z653⟩,Z1394,Z2275,Z3759⟩,⟨Z796,(R u128 Z1652 128),Z2624,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z830,Z1770,Z2682⟩,⟨⟨Z310,(R Z4024 u45 45),Z310,Z310⟩,Z1053,Z1955,(R u128 Z3214 128)⟩,⟨⟨Z517,Z4108,Z517,Z517⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨Z703,Z1430,Z2364,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),(R u34 Z1803 34),Z2782⟩,⟨⟨Z340,Z4042,Z340,Z340⟩,(R u18 Z1089 18),Z2019,(R u128 Z3316 128)⟩,⟨⟨Z556,(R Z4126 u45 45),Z556,Z556⟩,(R u18 Z1306 18),Z2228,Z3619⟩,⟨(R (R Z750 u31 31) u47 47),Z1512,(R (R Z2458 u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨Z194,(R Z3985 u29 29),Z194,Z194⟩,Z950,Z1856,(R u128 Z2899 128)⟩,⟨⟨Z379,(R (R Z4060 u29 29) u53 53),Z379,Z379⟩,(R (R Z1154 u31 31) u55 55),Z2052,Z3378⟩,⟨⟨Z614,(R Z4144 u53 53),Z614,Z614⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3684⟩,⟨Z784,Z1552,(R u34 (R u18 Z2560 18) 34),Z3912⟩⟩,⟨⟨⟨Z249,Z4004,Z249,Z249⟩,(R u18 Z985 18),(R u34 Z1910 34),Z3010⟩,⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,(R u34 Z2122 34),Z3489⟩,⟨⟨Z660,(R Z4167 u62 62),Z660,Z660⟩,Z1400,Z2320,Z3763⟩,⟨Z806,(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),Z1780,Z2699⟩,⟨⟨Z317,Z4028,Z317,Z317⟩,Z1064,(R (R Z1984 u47 47) u55 55),Z3223⟩,⟨⟨Z524,(R Z4113 u62 62),Z524,Z524⟩,Z1232,Z2198,Z3572⟩,⟨Z716,Z1446,Z2369,Z3833⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3972,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),Z2789⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,(R u82 Z1107 82),Z2026,Z3321⟩,⟨⟨(R Z560 u73 73),(R Z4131 u45 45),(R Z560 u73 73),(R Z560 u73 73)⟩,(R u82 Z1322 82),Z2233,Z3635⟩,⟨(R Z772 u111 111),Z1528,Z2474,Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3989,(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,Z1886,(R Z2908 u119 119)⟩,⟨⟨Z388,Z4065,Z388,Z388⟩,(R Z1176 u95 95),Z2058,Z3403⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1375,Z2262,Z3716⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3917 u62 62)⟩⟩,⟨⟨⟨Z262,Z4009,Z262,Z262⟩,(R u82 Z999 82),(R u34 Z1922 34),Z3071⟩,⟨⟨Z460,Z4087,Z460,Z460⟩,Z1200,(R u34 Z2135 34),Z3496⟩,⟨(R Z670 u73 73),Z1406,(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨Z810,(R u98 Z1736 98),Z2647,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z866 65) 82),Z1790,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z329,(R Z4033 u62 62),Z329,Z329⟩,Z1071,(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,(R u57 Z1239 57),(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z721,Z1490,Z2375,Z3860⟩⟩,⟨⟨⟨Z175,(R Z3976 u53 53),Z175,Z175⟩,Z934,(R u98 Z1828 98),Z2805⟩,⟨⟨Z348,(R Z4051 u29 29),Z348,Z348⟩,(R u82 Z1115 82),Z2040,Z3333⟩,⟨⟨Z573,Z4135,Z573,Z573⟩,(R u82 Z1329 82),Z2241,Z3644⟩,⟨(R (R Z776 u95 95) u111 111),Z1533,(R Z2483 u111 111),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,Z1894,(R u57 Z2922 57)⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,(R (R Z1180 u95 95) u119 119),(R u57 Z2067 57),Z3445⟩,⟨⟨Z646,Z4154,Z646,Z646⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3724⟩,⟨Z792,(R u128 Z1647 128),(R (R Z2616 u55 55) u59 59),Z3922⟩⟩,⟨⟨⟨Z287,(R Z4015 u62 62),Z287,Z287⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,Z1212,(R u98 Z2151 98),Z3506⟩,⟨Z679,Z1421,(R (R Z2354 u45 45) u62 62),Z3794⟩,⟨Z816,(R u98 Z1742 98),Z2664,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z826,Z1763,Z2679⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,Z1023,(R u98 Z1944 98),(R u128 Z3116 128)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1217,(R u98 Z2161 98),Z3536⟩,⟨Z694,Z1427,Z2361,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R Z1796 u97 97),Z2753⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,(R u18 Z1082 18),Z2014,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z547,(R Z4123 u62 62),Z547,Z547⟩,(R (R Z1286 u73 73) u121 121),(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1498 u125 125),Z2435,Z3866⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z941,(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z353,(R Z4057 u29 29),Z353,Z353⟩,Z1129,Z2045,Z3352⟩,⟨⟨Z610,Z4141,Z610,Z610⟩,Z1355,Z2254,Z3672⟩,⟨Z781,Z1545,Z2541,Z3909⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z973 18),(R Z1904 u97 97),Z2965⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1187,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3465⟩,⟨⟨Z654,(R (R Z4161 u53 53) u62 62),Z654,Z654⟩,Z1395,Z2307,Z3760⟩,⟨Z797,(R Z1653 u95 95),Z2636,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3951 u45 45),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z833 1) 18),Z1777,Z2692⟩,⟨⟨Z314,Z4025,Z314,Z314⟩,Z1057,(R (R Z1979 u47 47) u55 55),(R u128 Z3217 128)⟩,⟨⟨Z518,(R Z4109 u53 53),Z518,Z518⟩,Z1225,(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨Z705,Z1432,Z2365,Z3830⟩⟩,⟨⟨⟨Z139,Z3969,Z139,Z139⟩,(R u82 Z910 82),(R u34 Z1810 34),Z2783⟩,⟨⟨Z341,Z4043,Z341,Z341⟩,(R u18 Z1094 18),Z2020,Z3317⟩,⟨⟨Z557,(R Z4127 u45 45),Z557,Z557⟩,Z1311,Z2229,Z3620⟩,⟨Z751,Z1514,(R (R Z2459 u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3986 u29 29),(R u1 Z200 1),(R u1 Z200 1)⟩,Z951,(R (R Z1877 u45 45) u53 53),(R u128 Z2900 128)⟩,⟨⟨Z381,(R Z4061 u29 29),Z381,Z381⟩,(R (R Z1155 u31 31) u55 55),Z2053,Z3395⟩,⟨⟨Z615,Z4145,Z615,Z615⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3686⟩,⟨Z785,Z1606,(R u98 (R u82 Z2577 82) 98),(R Z3913 u53 53)⟩⟩,⟨⟨⟨Z255,Z4006,Z255,Z255⟩,(R u18 Z986 18),(R u34 Z1912 34),(R Z3013 u121 121)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,(R u34 Z2125 34),Z3491⟩,⟨Z664,Z1401,(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z807,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),Z1781,Z2733⟩,⟨⟨Z318,(R Z4029 u53 53),Z318,Z318⟩,Z1065,Z1985,(R Z3228 u125 125)⟩,⟨⟨Z525,(R Z4114 u45 45),Z525,Z525⟩,Z1233,Z2200,Z3575⟩,⟨Z718,Z1478,Z2370,Z3835⟩⟩,⟨⟨⟨Z172,Z3973,Z172,Z172⟩,Z917,(R u34 Z1814 34),Z2800⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,(R u82 Z1109 82),Z2028,Z3325⟩,⟨⟨(R Z562 u73 73),(R (R Z4132 u45 45) u62 62),(R Z562 u73 73),(R Z562 u73 73)⟩,(R u82 Z1323 82),Z2235,Z3639⟩,⟨(R (R Z773 u95 95) u111 111),Z1529,(R u128 Z2475 128),Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3991,(R u1 Z212 1),(R u1 Z212 1)⟩,Z961,Z1887,(R u61 (R u57 Z2917 57) 61)⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z3420⟩,⟨⟨Z619,(R Z4151 u62 62),Z619,Z619⟩,Z1381,Z2265,Z3719⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),Z2594,Z3918⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4010,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1000 82),(R u34 Z1924 34),Z3086⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,Z1202,Z2140,Z3498⟩,⟨Z671,Z1407,Z2329,Z3787⟩,⟨Z811,(R u98 Z1737 98),Z2652,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3960 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z890 18),Z1791,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z330,(R Z4034 u29 29),Z330,Z330⟩,Z1072,(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,(R u57 Z1245 57),(R Z2218 u111 111),Z3602⟩,⟨Z722,(R Z1494 u95 95),Z2378,Z3861⟩⟩,⟨⟨⟨Z176,Z3977,Z176,Z176⟩,Z935,(R u98 Z1836 98),Z2859⟩,⟨⟨Z349,(R Z4053 u29 29),Z349,Z349⟩,(R u82 Z1119 82),Z2041,Z3335⟩,⟨⟨Z588,(R Z4136 u53 53),Z588,Z588⟩,(R u82 Z1331 82),Z2242,Z3651⟩,⟨Z777,Z1534,Z2488,Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3996,(R u65 Z231 65),(R u65 Z231 65)⟩,Z965,Z1898,(R u61 (R u57 Z2929 57) 61)⟩,⟨⟨Z399,Z4071,Z399,Z399⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2080 57),Z3452⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,(R Z1391 u123 123),Z2270,Z3745⟩,⟨Z793,(R u128 Z1648 128),(R (R Z2619 u55 55) u59 59),Z3923⟩⟩,⟨⟨⟨Z288,(R Z4016 u62 62),Z288,Z288⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z498,Z4099,Z498,Z498⟩,Z1213,(R u98 Z2152 98),Z3517⟩,⟨Z680,Z1423,Z2356,Z3800⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
