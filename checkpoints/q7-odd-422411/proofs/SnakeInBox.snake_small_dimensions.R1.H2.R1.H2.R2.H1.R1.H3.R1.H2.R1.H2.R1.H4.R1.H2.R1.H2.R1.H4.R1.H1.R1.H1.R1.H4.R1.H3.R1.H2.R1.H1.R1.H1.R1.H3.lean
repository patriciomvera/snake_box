import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146124410372118) (lf 134706483716307) (lf 141838208024582)) (node (lf 10403111059) (lf 1441187618644951072) (lf 3326245) (lf 10403111059)) (node (lf 8043618172539877081226) (lf 14027432081) (lf 3539325) (lf 8043618172539877081226)) (node (lf 3691307015) (lf 68725718605853) (lf 2031736) (lf 3691307015))) (node (node (lf 13356032135) (lf 106115288703129) (lf 1117027414004367540) (lf 13356032135)) (node (lf 47832447049751) (lf 1630343) (lf 3506497) (lf 47832447049751)) (node (lf 1288046537603203086) (lf 133605361344659) (lf 102264782405656) (lf 1288046537603203086)) (node (lf 15637881001) (lf 123709890928797) (lf 15637881001) (lf 15637881001))) (node (node (lf 13624500363) (lf 35738222026797) (lf 1711436585126035516) (lf 13624500363)) (node (lf 1253401) (lf 13758980235) (lf 3408215) (lf 1253401)) (node (lf 53328528793617) (lf 1540279456911474710) (lf 100066161770526) (lf 53328528793617)) (node (lf 352271) (lf 15101198496) (lf 352271) (lf 352271))) (node (node (lf 9731956871) (lf 106115557073053) (lf 3326211) (lf 9731956871)) (node (lf 50031738740763) (lf 13960298638) (lf 3309929) (lf 50031738740763)) (node (lf 88521223381137) (lf 1794139) (lf 119859653066816) (lf 88521223381137)) (node (lf 63225878470707) (lf 1941613) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 9799024774) (lf 66524816023607) (lf 66528306159701) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 178126521466952) (lf 3506487) (lf 7748434236364146507923)) (node (lf 103914386137229) (lf 1728595) (lf 86871082516496) (lf 103914386137229)) (node (lf 1384489) (lf 68725987057693) (lf 1384489) (lf 1384489))) (node (node (lf 92919001391241) (lf 136902151184553) (lf 1693419988130267224) (lf 92919001391241)) (node (lf 87421443301511) (lf 5973352521) (lf 3195205) (lf 87421443301511)) (node (lf 10671579287) (lf 1089990970954113170) (lf 123155503644696) (lf 10671579287)) (node (lf 3288702989) (lf 139103053652125) (lf 3288702989) (lf 3288702989))) (node (node (lf 112709673787531) (lf 68723570860085) (lf 139104597410012) (lf 112709673787531)) (node (lf 101715094446217) (lf 6241787981) (lf 3359067) (lf 101715094446217)) (node (lf 53328528777241) (lf 14430126278) (lf 136350046027806) (lf 53328528777241)) (node (lf 4362477609) (lf 15571108038) (lf 4362477609) (lf 4362477609))) (node (node (lf 711647915559436422) (lf 139100905906333) (lf 3547567) (lf 711647915559436422)) (node (lf 102814874558611) (lf 53331750395921) (lf 3391859) (lf 102814874558611)) (node (lf 123705863938193) (lf 1558295504352788506) (lf 138551351017536) (lf 123705863938193)) (node (lf 3825639445) (lf 16980484269) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 4764917767) (lf 66524816023593) (lf 136905641320661) (lf 4764917767)) (node (lf 117108525703317) (lf 14228750536) (lf 3359035) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 119856431841296) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 139103322218715) (lf 7046897705) (lf 7046897705))) (node (node (lf 5033385995) (lf 1414163272303001642) (lf 136905641238713) (lf 5033385995)) (node (lf 118209782161559) (lf 15638012103) (lf 3342661) (lf 118209782161559)) (node (lf 18144022470681) (lf 7852499029) (lf 100066027552796) (lf 18144022470681)) (node (lf 15906250925) (lf 1585320401323098192) (lf 15906250925) (lf 15906250925))) (node (node (lf 918828891648401546) (lf 68723839311925) (lf 1139544861982818492) (lf 918828891648401546)) (node (lf 828750302635278472) (lf 14832738507) (lf 3375457) (lf 828750302635278472)) (node (lf 35736342700049) (lf 53332287348821) (lf 123157516910646) (lf 35736342700049)) (node (lf 11879686289) (lf 1908841) (lf 11879686289) (lf 11879686289))) (node (node (lf 7674638247921714299016) (lf 1532087) (lf 3408159) (lf 7674638247921714299016)) (node (lf 120409073885339) (lf 14027432081) (lf 3375481) (lf 120409073885339)) (node (lf 123708011454617) (lf 990912328639266970) (lf 136353804124246) (lf 123708011454617)) (node (lf 12685090997) (lf 15839592656) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 136901614297269) (lf 139104933028053) (lf 11208351879)) (node (lf 47830836387863) (lf 1646791) (lf 3350935) (lf 47830836387863)) (node (lf 1302559) (lf 120410819158163) (lf 138548129792016) (lf 1302559)) (node (lf 15637749927) (lf 139103053766861) (lf 15637749927) (lf 15637749927))) (node (node (lf 10403045515) (lf 12550824091) (lf 16712007864) (lf 10403045515)) (node (lf 118209782145159) (lf 1044949476249747592) (lf 3162443) (lf 118209782145159)) (node (lf 18144022437905) (lf 16443482325) (lf 123155772080156) (lf 18144022437905)) (node (lf 401451) (lf 15101296848) (lf 401451) (lf 401451))) (node (node (lf 2080497671) (lf 139100906021037) (lf 3219847) (lf 2080497671)) (node (lf 50029859676187) (lf 15906611405) (lf 3514795) (lf 50029859676187)) (node (lf 88521357631641) (lf 66526426882073) (lf 119859250413626) (lf 88521357631641)) (node (lf 864788446778294416) (lf 1908905) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 1812127763) (lf 1581121) (lf 3178789) (lf 1812127763)) (node (lf 6862900449933387776138) (lf 1843409) (lf 3187075) (lf 6862900449933387776138)) (node (lf 1482925) (lf 1810525) (lf 1835104) (lf 1482925)) (node (lf 1499191) (lf 129757943038128) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 134156727763122) (lf 1138823)) (node (lf 14161207443) (lf 869298094524989600) (lf 3359031) (lf 14161207443)) (node (lf 85837127663781805736280084) (lf 15101206729) (lf 3383707) (lf 85837127663781805736280084)) (node (lf 12282306727) (lf 68725987057749) (lf 2064508) (lf 12282306727))) (node (node (lf 7305658333200028598407) (lf 136902151184565) (lf 1135041812513849524) (lf 7305658333200028598407)) (node (lf 87421443301523) (lf 14430036103) (lf 3522881) (lf 87421443301523)) (node (lf 88521357582479) (lf 981902380739747986) (lf 105563317338136) (lf 88521357582479)) (node (lf 12483649674) (lf 139103322218701) (lf 12483649674) (lf 12483649674))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 139104664527037) (lf 7453250302387237781643)) (node (lf 84628054252200188107210760) (lf 14698504331) (lf 3424599) (lf 84628054252200188107210760)) (node (lf 53330676293663) (lf 1540279456911376406) (lf 105563719991326) (lf 53330676293663)) (node (lf 319503) (lf 2900067) (lf 319503) (lf 319503))) (node (node (lf 10671497359) (lf 139101174472877) (lf 3350935) (lf 10671497359)) (node (lf 87421711769747) (lf 13960265870) (lf 3244397) (lf 87421711769747)) (node (lf 106113677893785) (lf 1558296054712647754) (lf 123158187999296) (lf 106113677893785)) (node (lf 133602945163411) (lf 68726792233005) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 1105927) (lf 66524279136297) (lf 68727329415253) (lf 1105927)) (node (lf 86321931657363) (lf 1679561) (lf 3522871) (lf 86321931657363)) (node (lf 121506572181645) (lf 63227757764691) (lf 100065222246416) (lf 121506572181645)) (node (lf 3825541159) (lf 105181121517887267174711324) (lf 3825541159) (lf 3825541159))) (node (node (lf 110511187435657) (lf 136902151184537) (lf 1693419988130267192) (lf 110511187435657)) (node (lf 118208171548823) (lf 7047094345) (lf 3227973) (lf 118208171548823)) (node (lf 10671546511) (lf 1744981) (lf 1245208) (lf 10671546511)) (node (lf 7315365933) (lf 9298167940976811344076) (lf 7315365933) (lf 7315365933))) (node (node (lf 95118293049483) (lf 33539064438813) (lf 139104597409980) (lf 95118293049483)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3391835) (lf 6789122479188201341064)) (node (lf 35736342732817) (lf 14430126230) (lf 102266795671606) (lf 35736342732817)) (node (lf 4362477585) (lf 15571108006) (lf 4362477585) (lf 4362477585))) (node (node (lf 97316510998665) (lf 1581243) (lf 3375385) (lf 97316510998665)) (node (lf 120407060603027) (lf 53331750363153) (lf 3424627) (lf 120407060603027)) (node (lf 123708011454621) (lf 121510733439179) (lf 119861129461846) (lf 123708011454621)) (node (lf 7852204085) (lf 15906480301) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 66524816023577) (lf 136905641320629) (lf 11208302727)) (node (lf 954862087519248530) (lf 1630279) (lf 3391803) (lf 954862087519248530)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 123154966773776) (lf 8117414157133615939724)) (node (lf 7046766601) (lf 123709890977949) (lf 7046766601) (lf 7046766601))) (node (node (lf 9597722763) (lf 1414163272303001626) (lf 16712106216) (lf 9597722763)) (node (lf 118208171532435) (lf 13490512009) (lf 3162439) (lf 118208171532435)) (node (lf 18144022470673) (lf 14832804051) (lf 102265050841116) (lf 18144022470673)) (node (lf 15906349229) (lf 1585320401323098144) (lf 15906349229) (lf 15906349229))) (node (node (lf 1171471) (lf 68723839311901) (lf 3162371) (lf 1171471)) (node (lf 828750302635262088) (lf 15906480331) (lf 3408225) (lf 828750302635262088)) (node (lf 53328528744465) (lf 53332287348809) (lf 1490998) (lf 53328528744465)) (node (lf 106114751733905) (lf 197919140020264) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7674638256168252850316) (lf 1532063) (lf 3440927) (lf 7674638256168252850316)) (node (lf 120407194820755) (lf 15101206729) (lf 3424633) (lf 120407194820755)) (node (lf 8265006124671624741008) (lf 120960977617050) (lf 123159932829786) (lf 8265006124671624741008)) (node (lf 12416622741) (lf 15839592624) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 101717107875993) (lf 139104933028021) (lf 13355835527)) (node (lf 47832447000599) (lf 13490512007) (lf 3375425) (lf 47832447000599)) (node (lf 1288047087694594070) (lf 133605361377491) (lf 85772107743256) (lf 1288047087694594070)) (node (lf 12416589993) (lf 121510733389981) (lf 12416589993) (lf 12416589993))) (node (node (lf 11476787339) (lf 846779546229620890) (lf 2072701) (lf 11476787339)) (node (lf 7895918115861830975622) (lf 1663051) (lf 3342667) (lf 7895918115861830975622)) (node (lf 35736342749209) (lf 14832803989) (lf 1277980) (lf 35736342749209)) (node (lf 401447) (lf 123709823778976) (lf 401447) (lf 401447))) (node (node (lf 87420906365067) (lf 139100906021021) (lf 3260675) (lf 87420906365067)) (node (lf 50031738724379) (lf 15906480269) (lf 3539297) (lf 50031738724379)) (node (lf 88521357631633) (lf 66526963769429) (lf 123157785346106) (lf 88521357631633)) (node (lf 1466419) (lf 16712016041) (lf 1466419) (lf 1466419))) (node (node (lf 5570256915) (lf 1441187618913452080) (lf 3195173) (lf 5570256915)) (node (lf 8043618172539944263826) (lf 15101206673) (lf 3219847) (lf 8043618172539944263826)) (node (lf 12081004712) (lf 53332555817037) (lf 136354475212896) (lf 12081004712)) (node (lf 1396146674501828646) (lf 1990771) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 1204359) (lf 66524279136309) (lf 2007157) (lf 1204359)) (node (lf 12013756563) (lf 630857) (lf 3408183) (lf 12013756563)) (node (lf 85837127663781805736280076) (lf 123709085524113) (lf 83572547584016) (lf 85837127663781805736280076)) (node (lf 12282290311) (lf 53332555767837) (lf 138555109113976) (lf 12282290311))) (node (node (lf 84122371432583) (lf 136901614280857) (lf 1135043461982617780) (lf 84122371432583)) (node (lf 100615582834835) (lf 1646665) (lf 3547567) (lf 100615582834835)) (node (lf 10805829783) (lf 1089988771796639890) (lf 117657945423896) (lf 10805829783)) (node (lf 7315234859) (lf 123709890863261) (lf 7315234859) (lf 7315234859))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 139104664395965) (lf 86321394720907)) (node (lf 84122774184073) (lf 119860459298954) (lf 3490135) (lf 84122774184073)) (node (lf 18143888220177) (lf 1540278906820018198) (lf 123155906297886) (lf 18143888220177)) (node (lf 1450033) (lf 1982691) (lf 1450033) (lf 1450033))) (node (node (lf 10671480971) (lf 139101174472861) (lf 3449251) (lf 10671480971)) (node (lf 87421711769739) (lf 13557612686) (lf 3285391) (lf 87421711769739)) (node (lf 123705863938201) (lf 1558296054712647706) (lf 1572928) (lf 123705863938201)) (node (lf 837769598330101906) (lf 200118431744044) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 2617368583) (lf 66524279136281) (lf 68727597867061) (lf 2617368583)) (node (lf 99516339626131) (lf 1745097) (lf 3211577) (lf 99516339626131)) (node (lf 6936696433977169445004) (lf 63228026216531) (lf 102264245534736) (lf 6936696433977169445004)) (node (lf 7046766631) (lf 123709890978005) (lf 7046766631) (lf 7046766631))) (node (node (lf 900812294652502150) (lf 136901614182553) (lf 1693419988130136120) (lf 900812294652502150)) (node (lf 100615582834823) (lf 5436416009) (lf 3260741) (lf 100615582834823)) (node (lf 720663361889681550) (lf 6241820755) (lf 136349643374616) (lf 720663361889681550)) (node (lf 15906218155) (lf 8265136760400524181660) (lf 15906218155) (lf 15906218155))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 139104597278908) (lf 95118293082253)) (node (lf 720660063086346376) (lf 5436448781) (lf 3244381) (lf 720660063086346376)) (node (lf 53328528777233) (lf 14430027926) (lf 105565330604086) (lf 53328528777233)) (node (lf 106114751766673) (lf 15570878630) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 1581239) (lf 3391773) (lf 6493974569610265067656)) (node (lf 102814874558603) (lf 15101206733) (lf 3506547) (lf 102814874558603)) (node (lf 106113677861009) (lf 121510733439131) (lf 123159664394326) (lf 106113677861009)) (node (lf 12416622771) (lf 138554371571884) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 13355786375) (lf 94300641436780481642561560) (lf 139104664576213) (lf 13355786375)) (node (lf 1237015) (lf 179225227747334) (lf 3440955) (lf 1237015)) (node (lf 8117414155484147122316) (lf 118211795902611) (lf 1179664) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 139103053766869) (lf 11879653543) (lf 11879653543))) (node (node (lf 10403029131) (lf 1414163272302936090) (lf 136905574121656) (lf 10403029131)) (node (lf 118209782145171) (lf 15638077641) (lf 3211591) (lf 118209782145171)) (node (lf 35736342749213) (lf 16443416787) (lf 105563585773596) (lf 35736342749213)) (node (lf 8707709976289488486540) (lf 1585320401323032608) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 2080514063) (lf 139101174472891) (lf 3187075) (lf 2080514063)) (node (lf 1269787) (lf 14832771277) (lf 3440993) (lf 1269787)) (node (lf 53330676293657) (lf 66526963769431) (lf 136351656640566) (lf 53330676293657)) (node (lf 12953460905) (lf 2040041) (lf 12953460905) (lf 12953460905))) (node (node (lf 7674638256168252850312) (lf 1499295) (lf 3490079) (lf 7674638256168252850312)) (node (lf 120407194820747) (lf 1712329) (lf 3449251) (lf 120407194820747)) (node (lf 160532187676712) (lf 120960977551514) (lf 1785946) (lf 160532187676712)) (node (lf 16443187381) (lf 15839396016) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 136901614297257) (lf 139104664330421) (lf 11208417415)) (node (lf 47830836371475) (lf 118210990497927) (lf 3408193) (lf 47830836371475)) (node (lf 1288047087694594062) (lf 120410953375891) (lf 86871619387416) (lf 1288047087694594062)) (node (lf 11879653513) (lf 139103053766813) (lf 11879653513) (lf 11879653513))) (node (node (lf 13624270987) (lf 1548349) (lf 68727329235005) (lf 13624270987)) (node (lf 7896026202252887867526) (lf 181424519471114) (lf 3277139) (lf 7896026202252887867526)) (node (lf 53328528793625) (lf 16443416725) (lf 136349911810076) (lf 53328528793625)) (node (lf 401423) (lf 15101296800) (lf 401423) (lf 401423))) (node (node (lf 9731956875) (lf 106115557138589) (lf 3285391) (lf 9731956875)) (node (lf 32437673615379) (lf 14027415751) (lf 3162467) (lf 32437673615379)) (node (lf 88521357598865) (lf 66526963769417) (lf 1523770) (lf 88521357598865)) (node (lf 32439284441139) (lf 16712016073) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10403094675) (lf 1441187618913452064) (lf 3227941) (lf 10403094675)) (node (lf 8043618172539944263818) (lf 1712273) (lf 3391869) (lf 8043618172539944263818)) (node (lf 1368103) (lf 68725987057755) (lf 138553498501216) (lf 1368103)) (node (lf 1396146674501828630) (lf 1666395641519816754) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1204363) (lf 35737953558553) (lf 68727597867123) (lf 1204363)) (node (lf 14161240211) (lf 696393) (lf 3424567) (lf 14161240211)) (node (lf 86322065875085) (lf 14027399313) (lf 85771570872336) (lf 86322065875085)) (node (lf 100066833784966) (lf 68725987057741) (lf 100066833784966) (lf 100066833784966))) (node (node (lf 110511187370119) (lf 106115288604825) (lf 2039929) (lf 110511187370119)) (node (lf 118207768879251) (lf 5436416071) (lf 3178821) (lf 118207768879251)) (node (lf 87421577519247) (lf 1089990970819895442) (lf 119856968712216) (lf 87421577519247)) (node (lf 4094042157) (lf 139103053717661) (lf 4094042157) (lf 4094042157))) (node (node (lf 95117487743115) (lf 33539064504349) (lf 139104127525053) (lf 95117487743115)) (node (lf 101715094462613) (lf 7315497035) (lf 3539287) (lf 101715094462613)) (node (lf 35736342732825) (lf 118211661586583) (lf 1294366) (lf 35736342732825)) (node (lf 4362477613) (lf 15638225095) (lf 4362477613) (lf 4362477613))) (node (node (lf 10671480967) (lf 139100905971869) (lf 3514795) (lf 10671480967)) (node (lf 120407194837147) (lf 1712209) (lf 3359091) (lf 120407194837147)) (node (lf 106113677893777) (lf 1558296054712582170) (lf 136352327729216) (lf 106113677893777)) (node (lf 4094107701) (lf 16980484301) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 4764852231) (lf 66524816023605) (lf 139104933028083) (lf 4764852231)) (node (lf 99516339658901) (lf 1745101) (lf 3277113) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 12470512453668838203410) (lf 105562780467216) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 123709890977997) (lf 3825606697) (lf 3825606697))) (node (node (lf 1812062219) (lf 9150449853405433594024) (lf 1693419987324829752) (lf 1812062219)) (node (lf 118207768879239) (lf 14027399367) (lf 3293509) (lf 118207768879239)) (node (lf 1318945) (lf 5973385237) (lf 86871887822876) (lf 1318945)) (node (lf 12685025453) (lf 1843297) (lf 12685025453) (lf 12685025453))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 139104060407996) (lf 112710479126669)) (node (lf 828750302635278484) (lf 14027432139) (lf 3318163) (lf 828750302635278484)) (node (lf 53330676293661) (lf 118211594469526) (lf 117659958689846) (lf 53330676293661)) (node (lf 12953460909) (lf 15168225446) (lf 12953460909) (lf 12953460909))) (node (node (lf 7674566190327676371080) (lf 1581215) (lf 3359007) (lf 7674566190327676371080)) (node (lf 120407060603019) (lf 1712333) (lf 3252619) (lf 120407060603019)) (node (lf 123705863905425) (lf 120960977617098) (lf 1753174) (lf 123705863905425)) (node (lf 12685058227) (lf 15906709681) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 101717107974297) (lf 139104664576181) (lf 10134610055)) (node (lf 30238650343447) (lf 14430052551) (lf 3522875) (lf 30238650343447)) (node (lf 8117414157133615890572) (lf 133605361361107) (lf 136349106503696) (lf 8117414157133615890572)) (node (lf 12416524455) (lf 121510733455517) (lf 12416524455) (lf 12416524455))) (node (node (lf 13624254603) (lf 1414162721943142426) (lf 16712106168) (lf 13624254603)) (node (lf 118208171532423) (lf 14027399305) (lf 3342663) (lf 118208171532423)) (node (lf 53328528793629) (lf 14295916693) (lf 119857237147676) (lf 53328528793629)) (node (lf 3288686631) (lf 1585320401054597152) (lf 3288686631) (lf 3288686631))) (node (node (lf 2080497675) (lf 139100906021045) (lf 3195139) (lf 2080497675)) (node (lf 32437673631771) (lf 15906513101) (lf 3490145) (lf 32437673631771)) (node (lf 53330676293649) (lf 53332287348761) (lf 105565599039546) (lf 53330676293649)) (node (lf 11879653521) (lf 1908937) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638256168252833928) (lf 105565600006302) (lf 3522847) (lf 7674638256168252833928)) (node (lf 120409073868939) (lf 14027399313) (lf 3539321) (lf 120409073868939)) (node (lf 1417385) (lf 120410617757850) (lf 136354072559706) (lf 1417385)) (node (lf 16443220149) (lf 15570960560) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 136901614297241) (lf 1135043461982863540) (lf 13355901063)) (node (lf 47830836371463) (lf 1761479) (lf 3440961) (lf 47830836371463)) (node (lf 1288047087694561294) (lf 133605092909203) (lf 100065759117336) (lf 1288047087694561294)) (node (lf 15637815465) (lf 139103322218709) (lf 15637815465) (lf 15637815465))) (node (node (lf 13624369291) (lf 35738222026805) (lf 1711436585662906428) (lf 13624369291)) (node (lf 7896026205551422750854) (lf 14698520779) (lf 3359063) (lf 7896026205551422750854)) (node (lf 35736342749201) (lf 1540279456911474758) (lf 138548935098396) (lf 35736342749201)) (node (lf 352295) (lf 123709823778976) (lf 352295) (lf 352295))) (node (node (lf 87420906365063) (lf 139101174472885) (lf 3293443) (lf 87420906365063)) (node (lf 32437673615371) (lf 13960298694) (lf 3211625) (lf 32437673615371)) (node (lf 123705863954585) (lf 66526963769369) (lf 136351925076026) (lf 123705863954585)) (node (lf 63225878454323) (lf 16712016041) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 14161191059) (lf 1441187618913386528) (lf 3309861) (lf 14161191059)) (node (lf 8043618171440365453450) (lf 123709085556881) (lf 3416479) (lf 8043618171440365453450)) (node (lf 3691323431) (lf 53332555816989) (lf 1982578) (lf 3691323431)) (node (lf 1396146674501730326) (lf 1666395641519685682) (lf 1396146674501730326) (lf 1396146674501730326))))))
set_option maxRecDepth 65536 in
private def p2574519 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb822c3c2e705c1 0x11ba2c4c2e5055e 0x162e24d846f8a06 0x128a2c6c0e10235) (w 0x119c25044a388d2 0x13ca23ac4750502 0x164624f858f89ea 0x13522c9c2810856)) (q (w 0xedc279c4f309ea 0x11bc2684595885a 0x124628184908b2f 0xa422ccc03d0011) (w 0xa422cdc2f105ee 0x11a423b459d8582 0x167e070811c88ef 0x4fc28945a18286))) (q (q (w 0x8240fd45a38286 0x169e157834c8b4b 0x16a609e8097023d 0x126a0f6c1ed03c9) (w 0x5c41de45ab8922 0x9fc2c5811e8b5b 0x117425682888b5f 0x12b6110817a88bb)) (q (w 0x16c627e84ff09a5 0x135a2d9c2f90781 0x16d625084d789b2 0x5ea181c3030781) (w 0x119424345b784be 0xed2243c1ff08cb 0x13fc24e45b98b2e 0x140c26445bb89fa)))) (q (q (q (w 0x124a2dec4d10993 0x16fe238849389fe 0xa422e0c0e50011 0xe8c1cf85c385e6) (w 0xb7a2e2c3bd0782 0xe3c2e145c7853e 0xe8c1cf82908b87 0x12b611384ac8b93)) (q (w 0x172e1cc82bf06e9 0x222e6c31b0691 0x1c07d45cf80ca 0xbb414840fb81fa) (w 0xbb60b885c481fb 0x10b2241c5030905 0x120c24d45d18b22 0x8ca2eac1ff0ba7))) (q (q (w 0x119c24445d783b6 0x130e27a84c288cf 0x176e1a185d988e6 0x11ca25fc503097d) (w 0xe6414845dd88ca 0x178625f84d08bbf 0x15ea27ec4ff09f9 0x15462a885630412)) (q (w 0x5d424684fb08f5 0x178e2538288891b 0x118e0ba84630901 0x7a614481e90962) (w 0x5d2240c40f086d 0x85222cc45908f6 0x16d413f447b891a 0xc7618e834a891b))))) (q (q (q (q (w 0x132a2f2c2c30011 0x17a626085e789fe 0xdba2f5c40f0865 0x90c29f45ed8586) (w 0x94c2c1453f848a 0x11d408f42538a76 0x6540cc83f688eb 0x17c615082e28bdf)) (q (w 0x13ae24a84f509d5 0x139a27ac2cf0589 0xb5c1f644e78a06 0x76216bc3f707e6) (w 0x13fc24245038336 0x173a2f9c4e9090b 0x68415c45f580ce 0x2dc05980088bef))) (q (q (w 0x17e627c84528167 0x10b2204c4090859 0x13fc27445fb86be 0x17f6104856489d3) (w 0x114c00045ff8b02 0x7c171445388aa 0x81c104852c88ab 0x16ae2d582348c03)) (q (w 0x125a301c2f50521 0x8342fd446988d2 0x17ee1048280892f 0x1816202823d0899) (w 0x177a303c2090a85 0x18261b785df872a 0x1122305c01f0011 0x1082306c44f03ee)))) (q (q (q (w 0x183e227844903ee 0xc92308c1e10465 0xbd41714613866a 0x185e1eb83f08c2b) (w 0x12e230cc339089d 0xe342e144b989f2 0x186e17c83b88b87 0xb8a30ec20d0acd)) (q (w 0xa7c172461f8532 0xe3e1c782908c43 0x132a311c29705bd 0xccc1484485890a) (w 0x108a313c5a70c4b 0x7d6219843903ea 0x10b21c6c38d071d 0x4941de438f86b2))) (q (q (w 0x3f617980fc8847 0x129a179c2f905bd 0x129e14480010bf2 0x111622281f70849) (w 0xef22fcc3330779 0xeca314c3c105aa 0xfc172448d891a 0x18b618d834a8c57)) (q (w 0x68621981a1086d 0x18be08d85970765 0x11c2318c0990235 0x12140fe463389fe) (w 0x121618681e106ca 0x18d615a82af0799 0x47a31bc1b30891 0x9f231cc1fd0bba)))))) (q (q (q (q (q (w 0xb641f645d18ba2 0x54159802c8c77 0xb61ea83f6802b 0x1634265c6330995) (w 0xfda319c0e106ce 0x18ea31ec1c507a2 0x18ee1fb83f10362 0x46a2cbc597076d)) (q (w 0x4cc28d463f81ae 0xa7c1a746418a0a 0xfc01c82e0869f 0xd942de83b28c87) (w 0x118424c84ba8c8b 0x131225dc001057a 0x244065446788ce 0x19262ee81fc8c8f))) (q (q (w 0x46a325c5970235 0xf2a2edc0a10bb6 0xa22326c18307b2 0x9406544b18962) (w 0x16ee2dd84408c9f 0x122a262c4d90989 0x28408d448b894a 0xf2c0cb8438894b)) (q (w 0x60c1e5419787b6 0x12ac14444d987b6 0x194615083ce8957 0x1122219c3d50865) (w 0x12bc1444653881e 0x195607b8376895f 0x112232bc0a103f9 0xe7c2244395872a)))) (q (q (q (w 0xa7c1a44659882a 0x19761ea83f08cb7 0x2222c3390889 0x1184000445f88be) (w 0x115e22b800088c3 0x5d2000c45b0001 0x11f40ba445b88f2 0x5d623f817488f3)) (q (w 0x11b2144c4a90511 0x13e426e446d89fe 0x11fe27c84b288fb 0xa2222bc4fb08ad) (w 0x13bc23c428989f6 0x12a627784aa88f3 0x117a000c4e50001 0x133c257445f899e))) (q (q (w 0x118624c84608957 0x129224cc24304f9 0xf416244af81b2 0x133e17182df0967) (w 0xfc41fb81b107d9 0x1396208843289bb 0xefa277c5bb04fd 0x164421743bf82d2)) (q (w 0xfc40e283d10502 0x73c0bd44f987ea 0xf440be83cc89f7 0xf5431d44ff8526) (w 0xf840e284ee8b77 0xf861ea83f107ee 0x113c1ec81af03b1 0x7661f383f107ea))))) (q (q (q (q (w 0x13be05a80b90011 0x8a6111822902f5 0x10b232fc0190011 0x128c278827d0c0a) (w 0x5ea330c4c7097e 0x53c246466384ba 0x6460c883d28ccb 0xa42333c0ab0695)) (q (w 0x5ea334c3a70752 0x20c193466b83a2 0xf92336c34d0692 0xf5c1e443e589c6) (w 0xfd415a83f289c7 0x60e0c183cc856b 0x19be14583d709b9 0x64621481910859))) (q (q (w 0xe2a338c0830011 0xeca1c5c4a9099a 0x1992254c43f0b62 0xa8c1a644cd8486) (w 0x22604580888547 0x16c61ba80870649 0xdcc20180d50bad 0xe6c1cb82908baf)) (q (w 0x80c2028434872f 0x128c27e827d087e 0xb9c1da84db09a6 0x2dc151439b87c2) (w 0xe6e1ea839a87c3 0xf2c1e48021030d 0x134e1ee82908043 0xf54219833903e9)))) (q (q (q (w 0x16c62d8836e83eb 0x9f2332c1f102f5 0x3ac1b94673848a 0x19de122827e8ceb) (w 0x34212bc2570899 0x106c0bd46798052 0xe6e122839a8cf7 0x19f616c82d306dd)) (q (w 0x10da33fc2d50521 0x1340364681843e 0x1a161f4844a8d07 0x12ec25b82850529) (w 0x44018807908c2 0xd0419f836306ca 0xa1602e800880f3 0x166417144b780c2))) (q (q (w 0x1a261cb83748d0f 0xd0419f80110529 0x1e618680788023 0x10fa01dc03b05c1) (w 0x13cc1d9468b880e 0xa2614484b489e7 0xeb22dbc2630b6d 0x28408f468d851a)) (q (w 0x1a4600c81868d1f 0x180a349c2d307e1 0xf7426e42ef85de 0x188a301c29105ea) (w 0x66c1fb462385ea 0x171c25982e28337 0x2842c644b3853e 0x7960f781e48d2b))))))) (q (q (q (q (q (q (w 0x4820f7c69309b9 0x48607083670996 0x1e21b3c2d10c49 0xecc26884bf0992) (w 0x18960c2865080f3 0xf32328c3210ce9 0x196a33ac1850542 0x1a4e14f834d0106)) (q (w 0x183a276c4c509d9 0x10d234bc28f07ce 0xd0210ec3db043a 0x38c0964699861a) (w 0x1a76186833e8d37 0xd1234fc4070ba1 0xd22350c3630bd2 0x105c2264349852e))) (q (q (w 0x1a961f482288d47 0xd92353c3910c35 0x7433846a981b6 0x1ab602d80088d57) (w 0x6a4166832f03d1 0x40e0828103031e 0xb12082c2130aa9 0x11020c7c2e505e2)) (q (w 0x37c23041a9849e 0x72422d41e981ba 0x16ac33b42cd838e 0xe8414842f1848a) (w 0xdfc266432f874a 0x71c0e48174874b 0xecc2de8362838f 0xda42f4833e8393)))) (q (q (q (w 0x11861308662867f 0x1f6089807d022d 0x472266c1af07e9 0xa64148455581b2) (w 0xe400445bd8b96 0x198e0a6852e8bd3 0x9fa357c5df06e5 0x175414045ab8b56)) (q (w 0xdd4199867e8bab 0x13d4171467f86ee 0x6b60d6817a89eb 0x61a103c2070ba9) (w 0x6661e483cf0332 0x1756121814b04fd 0xf3a18fc31f0789 0xabc33f46b1853e))) (q (q (w 0x662359c2e505c2 0x7841ff4199853e 0x1ade0f081fa8d6b 0xf3235cc29f0699) (w 0x6c1e746bb853e 0x172c14846bd8032 0x1b060e586768d7f 0x1954192833306e9)) (q (w 0xc00380bc8cab 0x1b1619983248d87 0x1aba14dc29b0c29 0x3f230ac291062e) (w 0xef4363c3c10742 0x1b2e03385f08d93 0x1722366c2c505c9 0xfec1e246cf8532))))) (q (q (q (q (w 0x1b4e05083408da3 0x158c2a181410a1d 0x18e605086388dab 0xc9e1b68333064d) (w 0x8a279c4f30859 0xccc19140238542 0x186630c84208daf 0x107a36cc0270199)) (q (w 0x3f41fb441f8c32 0x1b6e207844a8c33 0xbfe17f83050521 0xb542e485df0759) (w 0x5ea36ec3390cd2 0xac06646df83ae 0x19ba371c16d0dc3 0x113a337c28d01fa))) (q (q (w 0xfca36ec44b0dba 0x3f41dc46e587aa 0x1ba6133844c8dcf 0x1142375c2d1099d) (w 0x1a82376c66904d2 0xd6429446ef861a 0xd5c2bd46f186aa 0x1492378c6f10a5a)) (q (w 0x1bc42b8856d06be 0x15e41ab852a8adb 0xf7c16b43578ade 0x14240ab85448ae3) (w 0xe4c1de45a38b46 0x1bce04780d28de3 0xc9a20ec41d0521 0x9b42a94327810e)))) (q (q (q (w 0x168e2d186d48deb 0x15c21cac4150729 0x1407c457182ee 0x52429a40f98006) (w 0x1b56033829a8293 0x13720fbc1f70869 0x1a1216dc3f105b6 0x112a26ec3e9083e)) (q (w 0x13b41ff441f883e 0x1bde0f081fc89db 0x1132349c6930011 0x110c1f946378c6e) (w 0xf7c21c4443886a 0xf9c36e83f48df3 0xf7421b84190522 0xfbc21a46fb8872))) (q (q (w 0x35c29b43ef8896 0xfbe1f786fa8dfb 0xfba37fc3d50041 0x1bec0e786f90cf6) (w 0x1bf22dbc5b707df 0xf7c221467b81c2 0xfbe1f785b703aa 0x8a41f744438d4a)) (q (w 0xfcc21886848453 0x8a413181cf07de 0x25c29242298886 0xd7c2c043ef8142) (w 0x38429744318a56 0x364299444381b6 0x147c04c854e8a4b 0x144a1f7c54707de)))))) (q (q (q (q (q (w 0xfda2a7c139027a 0xac42e645b785fa 0x173615785cc8563 0x22352c0a103fd) (w 0x6fc0ff46f9815e 0x11cc2498465046a 0x13c1d546fb88e2 0x11d21d5c111021a)) (q (w 0x1ad237ec1cb00aa 0x57c1e046b5861a 0x1c061bc811282bf 0x384381c0550239) (w 0x1c1e1c184aa8e0b 0x1c261c383830961 0x17c2383c3870e0d 0xb0c17045f180c2))) (q (q (w 0x37c229470b80ba 0xf9623c83e488a7 0xf0223cc04d02f5 0xe8417f470d85f6) (w 0x57a1d0c3c1077a 0x5ac1de470f85f2 0x1c4e17f83c08e23 0x1aa238ac2b50bbd)) (q (w 0x103c22646a986fe 0x136c23486108e2f 0x82c0bf81fa8e33 0x7ee06e845282ff) (w 0xf0e22d847d0785 0x1132229c6350c2d 0xfac269445b882a 0xfae2cd83f507ee)))) (q (q (q (w 0x1b7223ec04d00e5 0xefa269c3f5056a 0x5bc1de43bf8726 0x14c610485308e37) (w 0x1c762c2837d0aed 0x13c413e843d0859 0xffe18683fe887b 0x154a38fc3d90b6d)) (q (w 0x192425247218412 0xa2414a46498142 0x16be02a85ae8513 0x1c8e0d981af0dc9) (w 0x16ba1f5c1d107d5 0x36431745af8396 0x1c9610485808c5f 0x41630081050a3d))) (q (q (w 0x147e300861d0a45 0x15fa30ec09b0a55 0xa4c34e4727881e 0x18be1bf862e8d3b) (w 0x72c28b82090a15 0x1442285c27f04fa 0x145228cc51906fa 0x6e413f472980aa)) (q (w 0x11bc249849b046a 0x1c1428a41b988e2 0x6f40e082f08e0b 0x91407081b90b3e) (w 0x1cae0ca83f285e3 0x1a92396c3d50871 0x74423e46a58ba6 0x1a96352828088fb))))) (q (q (q (q (w 0x6ec243472f8286 0x61401141bb88e6 0x8e01280ad00c2 0x32a0c2c2fd08f9) (w 0x99c088447d811e 0xf641fb4487811e 0x86e10d86788e63 0x1ba0ebc1d70e3d)) (q (w 0x55c2834679808a 0x104c21b471f829e 0x8241aa842e886f 0x14c6298853c8e67) (w 0x8b611683db0869 0xf6e2c1837d0ae9 0x14d239ac4130869 0x98c26e4737826e))) (q (q (w 0x157438285468e73 0xdfc2dc85548e0b 0x16e60a085148aab 0x1cee09b81410a0d) (w 0x198e39d86630a11 0x14e239dc1370c7d 0x1c142ba473d8266 0x50c09e85228e0b)) (q (w 0x50c0aa851c8e7f 0x1d0e14a83428e83 0x1d160a081530a39 0x1d14284813d0a09) (w 0x59c0e682828e8b 0x1ce60bc873882cf 0x1d1e34c85d90b19 0x59a2f8c2e70be1)))) (q (q (q (w 0x384286416784c2 0x47c08d80550a22 0x196c19a866c8e93 0xf6416b466d853e) (w 0x14da3a5c17703aa 0x1ce23a6c63f0b1a 0x5e426e47398452 0x1d3e0b083a089bb)) (q (w 0x1bf22d7c13f0b5d 0x4dc31746fd827e 0x155609b85548c5f 0x14aa354c6a90a75) (w 0x4e4283475186b2 0x1906320851c8ea7 0x1d4e32081310ea5 0x15123a8c7510add))) (q (q (w 0x198e33185130e7a 0x8ca39ec3550af1 0x14aa3aac24f01ae 0x51428447578262) (w 0x5163a986410a5e 0x190639f87410a85 0x14820a9c1530a1d 0x1a22290c55702aa)) (q (w 0x9b42b2468981de 0x1d4e09b85468e83 0x148a35fc2970d7d 0x9d42a3415382a6) (w 0x22c0b080ca8eb3 0x1cde39b85428197 0x14ba3adc1610219 0x14be39b814f0286)))))))) (q (q (q (q (q (q (q (w 0xdca0a1c1430ac9 0x10401d4737873a 0x10618a80088077 0x12a218ac213071d) (w 0x111c38a438f880e 0x1c5617782de888f 0x1d760ab81550a09 0x1c7c29a814d0a1d)) (q (w 0x1c7e17e82e2829b 0xa8a385c2fd0e15 0x4fc28a40b98172 0xf4171475f8a8e) (w 0x1c07b8654807b 0x1d8619b80cc8cab 0x18423b1c3130cb5 0x25c29544eb89d6))) (q (q (w 0x195616186548ecb 0xae42f78013030d 0x14aa009c3d7079a 0xb4425942b9841a) (w 0xb4c1ba44b38b8e 0x1da60a585048ecf 0x141a3b5c38d0771 0x4b23b6c14702a2)) (q (w 0x1da428d476f80ca 0x1da636580088a37 0xf541e581950ae1 0xcbc1de45718dfe) (w 0x3440f980928ee3 0x169c1484093819a 0x146e3b6851a8ee7 0x16022a6c51f0a99)))) (q (q (q (w 0x5c1a642b98572 0x4d4283401b8036 0x1d5c2a34507827e 0x3841b247578a76) (w 0x15123b6c58d0996 0x153e3a285290a9e 0x151c3a2c1430af1 0x55e0ab85148eeb)) (q (w 0x150a3bbc5790aca 0x4c629a85230262 0x1de62a381350a75 0x55429541318262) (w 0x15e23bec5650ef7 0x104c219415782ae 0x14a40a885128eff 0xfac16b475d8eba))) (q (q (w 0xf0216bc3d509ca 0x15e2182c30502de 0x14bc2bc477d8efa 0xa2e145868c8a5f) (w 0x14de2b0814f0a6d 0x54e3ae81530ac5 0x1592346c1050501 0x53c2b2475d8ef2)) (q (w 0x1dfc0bd47798a76 0x1e062ec83448eff 0x149608d858d0a49 0x43a3c1c055023d) (w 0xf140cb4785808a 0x162e2c5811c832f 0x4522eac0d70baa 0x35c08e407f80fe))))) (q (q (q (q (w 0xc00380ba8f0f 0xcb403d84a68f13 0x13361f484cc894f 0xb220cc4190865) (w 0x1ba0d8c65d0362 0x31606280910b36 0x47a33cc05d0cf1 0x129a3c5c4c708ee)) (q (w 0x4e429144a7801e 0x13d627a82e48f1b 0x1e3e0f080d70c91 0xda2275c4eb0d69) (w 0x1b3c26744cb8996 0x66e1ef819a8d9f 0x12be06c84cb095d 0xdca0cdc19b0871))) (q (q (w 0xd0203fc0eb00fe 0x69411a44398bb2 0x4142a641a58356 0xd042ec811a820b) (w 0x19f41ba830901aa 0x9a422741ab85a6 0x17ac0cb423587d2 0x132c2cf419787be)) (q (w 0x6c40bd42d381c2 0x10640cb841b05de 0x126429c44198866 0x156220dc5630ab6) (w 0x1b32292c74d0a4a 0x4ec103454d8006 0x2641a0474d812e 0x4ec318479186b2)))) (q (q (q (w 0x1e5617e83f48f27 0x3323cbc37d0765 0x1d40838799802e 0x7da083c02500ee) (w 0x88c39a41f183e2 0x1c6c18285c883ef 0xe7c1eb86188447 0x59436443058b92)) (q (w 0x7141e8859282cb 0xb8a1cfc3f507e2 0x21c191459380c6 0x197a30cc33306da) (w 0x19fc1bb86350642 0x100c19c859a8cbf 0x24079808500d2 0xb7c172865f06da))) (q (q (w 0xce411c840280d3 0x18d41cb829101f2 0xdb403480670032 0xb7c16a82e50cbe) (w 0xe417a867e8033 0x6617282df0032 0x1a61a883530961 0x3ce17482eb0bc5)) (q (w 0x3e62c183810a75 0x8e629d81350ac9 0xba62af82090aad 0x1d52175c73f0ac5) (w 0x119c37b43818b7e 0x162c13f44678686 0x162e0b086e08963 0x432028c16100a1)))))) (q (q (q (q (q (w 0x166c30f40e981d2 0x197e09f87828c3f 0x19fe05087810d1d 0xbaa276c4ed0681) (w 0x190429485450276 0x86610c843685d7 0xb8a21bc09b0685 0x18fa167c2e5059e)) (q (w 0x141c2b243818702 0x163c39945078a8e 0x19061aa83b28a53 0x1b8614683110d5d) (w 0x9b428a813f0ac9 0x1cfe13785468e6b 0x1e0e0e982270505 0x1e0a09bc1370af1))) (q (q (w 0xe6434b416d82da 0x1a5e0b7870c8733 0x41a09ac1350ba9 0xa3430f410782c2) (w 0x187e1f3844e8bab 0x6aa062c1610189 0x72c25841ab85b2 0xd5427942d980aa)) (q (w 0x13ce2c085790963 0x14e22a0c6070a81 0x97c351460781b6 0xd8c06a870084bf) (w 0x14842ad46a386d2 0x3ec01a81168a43 0x1cac1e540358202 0x14fc2b240fb87b2)))) (q (q (q (w 0xe4080453f8aba 0x15062a085488203 0x194a174c2e90a95 0x19ca0d9c7170366) (w 0x165c08e45498412 0x32e05380ca8a97 0x4422cbc4170dd1 0x1b141bb4035806a)) (q (w 0xb0c344465386ea 0x1c40b080148d13 0x52c289401580e6 0x1c60a685390ac6) (w 0x188a081c2a90205 0xf614b82ef007a 0x536334861f0521 0x95612a825b0261))) (q (q (w 0x1602074c08b01d1 0x96e2b285530bf6 0xe7a154c6db0afd 0x7cc066439f8412) (w 0x110c29941f381a2 0x36633d855901b2 0x110e28a81330a75 0x6822acc5d90f21)) (q (w 0x75439841a1881e 0x184430286b483ab 0x1592207c4e90926 0xc5429344e98276) (w 0xc562b585610aee 0x149e098871b0a0d 0x9f41da81030765 0x11b424d84d104fe))))) (q (q (q (q (w 0x40e121847108de 0x14b428b82230af5 0x88e0a3814b029e 0x1c5c24081a10cc9) (w 0x116e1d3845a8343 0x14e2236c74b09f5 0x6cc0d04481828e 0x143c0b2878c8343)) (q (w 0x4fc0b2850489f7 0x4b227dc4fb0276 0x14aa28bc05f0152 0x14b62b785470f26) (w 0xbaa2b5c3d50ce9 0xe822ecc26d04ea 0x5c22a45fb82d2 0x9b413a85a288ab))) (q (q (w 0x85e10b847c8c0b 0x1bc2cd80910199 0x86c0bd447d809a 0x9d4297821708fa) (w 0x4bc3028061004a 0x1862ec80ad04da 0xf02056c6eb05bd 0x9b42978217825e)) (q (w 0x9b4297850705f6 0x12401d80428437 0xee02e86430582 0x131c25f84a30879) (w 0x79422284028087 0x39402d812c8093 0xb062da867283cb 0x1ac40cc801d0545)))) (q (q (q (w 0x12cc3b182ee8547 0x66e1ef819a85f7 0x1c0a0f2c15b03c9 0x70c39741338266) (w 0x10f610681fe87bf 0x11f63aa85bf0f0d 0x1cba1acc359086d 0x3cc1db44378412)) (q (w 0x128424684d70706 0xf02079c677048a 0x36c29a44b382e2 0x15fc18d85d68b7f) (w 0xf6146803c8bb3 0x166c14882970b25 0x1adc0db8230852f 0xe4436741b783c2))) (q (q (w 0x15c40fb83c48b27 0xb820fbc26d07aa 0x77c11943c585f2 0xe8c2c941df848e) (w 0x164e0d8877e848f 0x1416284813b0a09 0x14140a8813f0a39 0xc6e18d857e82a3)) (q (w 0x15fa209c4130afd 0x100c2bf4417882e 0x10861fd84208807 0x15fa200c4010afd) (w 0xc4c2bf4415882a 0xc5e18b857e8627 0xca2192c3fb0649 0xc842bf432987f6))))))) (q (q (q (q (q (q (w 0x1046208857e8643 0x184a0f1c1e30afd 0x19642bf450587f6 0x14761fd860e8a13) (w 0x15fa272c4e50afd 0xfec0fa4395872a 0x175e2eb857e83eb 0x15fa2d8c3fb0b61)) (q (w 0x18542bf46058ca2 0xc9e1fd83268c1f 0x107a26ec3fb09b9 0x17342bf441f87f6) (w 0x184e316857e8b9b 0x15fa158c2b10afd 0xfec33646158e2e 0x188e1fd87388c3f))) (q (q (w 0x19521ccc3fb0731 0x17ac2bf462d87f6 0x6600c857e8bd7 0x15fa10cc2190afd) (w 0xfec32942d785ae 0x6ce0d9857e87f7 0x15fa12fc25f0afd 0xbec2bf45978b2e)) (q (w 0x116e22d857e85f7 0x15fa024c0490afd 0x164c2bf41a18342 0x11341f3841c8aff) (w 0x23408a441d889e 0x164e2d28576811b 0x1d922d2c73d0b01 0x1d4c29d417182e2)))) (q (q (q (w 0x18c418685588ca3 0x5ac36387108ab3 0xf5c2e4857882d7 0x1602010c0fb0042) (w 0x1c407dc565073e 0x7440e786170cd2 0x105420284d305de 0x841d78727088a)) (q (w 0xaa40d784468043 0xe7e1f481b38366 0xac615885cd07e1 0x16042bc85fd0961) (w 0x6bc038844b080a 0xde41f481d1039e 0x15bc15a8391073a 0x177c15885df07d2))) (q (q (w 0xbbc26642b187d2 0xfa41ca82b1089e 0xfe20d9c3e90366 0x9ea158c30703a2) (w 0x128c2c08209036e 0x10aa0dbc4690916 0x111c1048637080a 0x8f40db84f70b02)) (q (w 0x6bc1f483f307a2 0x15940d9841909ba 0x9642ae81b30c46 0x6ce0d9841909ba) (w 0x157435a85f30ded 0x15bc06780950aea 0x5dc0fc8179045e 0x13c434c8314836f))))) (q (q (q (q (w 0x1bdc2448483098a 0x6dc290856d0c3a 0xa2a0dbc56f025e 0x6cc0db422f84d2) (w 0x6de09785c50c46 0xfa426e822f0a39 0x9ee0d9822f851a 0x1c418081d107e9)) (q (w 0x5e421082910dda 0x14f2145c62307d2 0x1c2111c5670446 0x1bb40d7828d8f2a) (w 0xa2c19d833d08a2 0x188c1f481b704f6 0x1e520dbc12f0b8a 0x1bb413dc07103a2))) (q (q (w 0x4bc2e2862307d2 0x171411781b7080a 0x13720dbc12f0366 0x146c2b2422f84d2) (w 0x5e412c841e8517 0x6de1f481b7056b 0xa44180c2ef0c2d 0x6dc1f4844b082a)) (q (w 0xc1e1f4844f0752 0x73e1f481cf09a5 0xc1e0e7830700e1 0xc560e883e909a5) (w 0xe8c1484307860e 0x112c20a83070606 0x6dc09783e9089e 0x142407e83f48607)))) (q (q (q (w 0x98c0d7828d07d2 0xfa40db830304d2 0x9a41f4828c836f 0x4bc2e28263035e) (w 0xc0e09785c4851b 0xfa426e82fb089d 0x6de0d981b7051a 0x12c08984530cd1)) (q (w 0xc1e1f4804b81ca 0x61c183831500e1 0x4bc0e781770012 0x17f4111430783f2) (w 0x7440d181b5009a 0x6dc139800707d2 0x22c06741a3839e 0x147c10181a300e2))) (q (q (w 0x68e09781cf036e 0x1c411a86d50cd1 0x9cc07f41b5839e 0x145c02f80250d06) (w 0xc1c00181b503a2 0x73c28f81b30346 0x1b7207fc1b7025e 0x11c03680730056)) (q (w 0xae1f481d100b6 0x61c015804b00e1 0x3fc05480a30012 0x6dc28f83e902ee) (w 0xae0fc812f039e 0x6dc2a881430a81 0x171401581f9039e 0x156a015c28d025e)))))) (q (q (q (q (q (w 0x11e2ab8533029e 0xfa4015822904f5 0x1c61ee82b08097 0xfa403886690469) (w 0x1594015804b02ae 0xae181802b0452 0x12e36881770dfd 0x9a41f482a903f2)) (q (w 0xc040a64071845e 0x1c413483e908b6 0x3fe13181ce80e3 0x50e27b842f0b01) (w 0x15820a6c3d1085d 0xed42ad41778b7e 0x10142248379060a 0x12842c784d70856))) (q (q (w 0xba42ab827d093e 0x61e1f983d10abe 0x18441da86070ae5 0x126c250849109ae) (w 0xed406d87188347 0x9f420d85610a6a 0x36c2bb41a38346 0x18440bb85310412)) (q (w 0x15441da84db08d2 0xde418281f90346 0x6bc26682e7030e 0x12c15a84dd047a) (w 0xac07f81b300e2 0x9f20d1c1f907d2 0x13320dac42b0b22 0x7e402584dd05f2)))) (q (q (q (w 0x15842948572836f 0x184427584950aee 0xffc0df8592839f 0x120c24884e70462) (w 0x73c0bb850b0936 0x6dc30f87950ade 0x7840d18637080a 0xfcc17383d1030e)) (q (w 0xad411e81af099a 0xfa40fc804b09ba 0x3fc038802b0366 0x159410481b48097) (w 0xf4407f802b0b02 0xfa437283e907e6 0x841e38714830f 0x12c16a83f105a2))) (q (q (w 0x6cc2258339075a 0xfa40c381af089e 0xed2010c1f900e2 0xb9c0c3c4a109ae) (w 0x1c8c17483f504fa 0x9641f485570ab6 0x1ccc0bb41a3835e 0x1604234858f0466)) (q (w 0x68c1da84db09aa 0xb9c01580ff06f2 0xf44199840303b6 0xeb417d856f07e6) (w 0x6bc03883f505aa 0x6cc1f484490d0a 0x7e40258021080a 0x101434287230af2))))) (q (q (q (q (w 0x142437340218042 0x185c2e4407187d2 0xfa428480fd00e2 0x3ea010c04b0042) (w 0xce407e84050056 0x8f4154844f0896 0x3fc02583e90042 0xaa407f85fe80e3)) (q (w 0x12c1f48021047a 0xbec279856e81f7 0x101403880fb06f2 0x8f4227844b0552) (w 0x6cc015804b0042 0xf8c220402187d2 0x12b401280d28057 0x1c60aa84808097))) (q (q (w 0x14ac03881490ac5 0x3ee21c811e80e3 0x15ea07fc5e1076d 0x82413e41498e3a) (w 0x101c1e8842a82ab 0x5542da864082ef 0x6be14285a28347 0xf601e859d0e29)) (q (w 0x6ce04184b705c9 0x15d429d85550af1 0x9b40b9810f036b 0x2c416f82f305ce) (w 0xcdc19980390066 0x151c0d987150622 0x2e4041800900a6 0x384265403385ca)))) (q (q (q (w 0x144428687490367 0x5cc35181b4836f 0x8f42f382f90aea 0x197c02a85af08e2) (w 0xdc3a0851505ce 0xaec18486930586 0x2c401982e304da 0x2c604a85470172)) (q (w 0x2c20b9c1b30b19 0xcc05c80830b32 0x15840b985568067 0xcc02e871e8163) (w 0xce04180b90012 0x2e6191828f0d99 0x1b4431a83170521 0x5c1e78455059e))) (q (q (w 0x2400b80b902e7 0x2e635580330106 0x86c37881af05c9 0x4bc001826d0586) (w 0x114315810e8367 0x4bc00181af0b46 0x43a0d7c26d0eba 0x6ba087c037007e)) (q (w 0xc8c19b812f077a 0x15d20d7c1b30dae 0x36423885e706d2 0x16bc05841b38a4a) (w 0x4540b0823d036e 0xdc01f81b3021e 0x9b418480950576 0x1b5c2a38789035e))))))))) (q (q (q (q (q (q (q (q (w 0x2e41388323066e 0x160a01bc0830066 0x16bc360823d08b6 0x1454237849b0aca) (w 0xb9201fc26d0e92 0xfc2ae40b180ba 0x90c0dc403f8162 0x2c62b2855d0a76)) (q (w 0xdc01f852501b2 0x254191832904e2 0xcc05c81af04da 0x1c5201bc0830a8e) (w 0x2e401b82c3062e 0x15e41aa80fa807f 0xb942c0861b00a6 0xc9428283330d02))) (q (q (w 0x6bc1848095007e 0x15bc16185470f12 0xcc04180b9006e 0xd14029878a8067) (w 0xb0c14983090d66 0x168a01bc36d0ade 0xe4c15782b30cf2 0xdc097821b0d12)) (q (w 0x1e0408d403784da 0xdd406a80ef0eba 0xa4c1368309006e 0x151c04a856f0586) (w 0x1e1201bc033068e 0x9c4292403f82c2 0x1d1408d80d5007e 0x9b41a284c708ee)))) (q (q (q (w 0xa4c184856f0e36 0x2e619183370dae 0x15bc39a87810e91 0xdc05c830904e2) (w 0x2ec1498547012a 0xcc1a38083003e 0x20c019801f0012 0xd5407f83408067)) (q (w 0x15e201bc5810af2 0x2e62a385150282 0x2fc00f801d02e5 0x153205dc0330106) (w 0xcc05f8017003e 0x20c05d8323051e 0x3661aa81c88177 0x3ee28985190769))) (q (q (w 0x2ec18883470e29 0xbbc22a8008822b 0x45416183110106 0x740cc41158176) (w 0x1ac405d86d10066 0xf200ec0bb0da2 0x2ec1a3801d0626 0x2400b84f4803b)) (q (w 0x2ec00e8115068e 0xbbc22a401d8106 0x3f419984228067 0x57c05e40bb803a) (w 0x48c17141158106 0x2ec00e83470782 0x48c22a81148247 0x7413a80bb003a))))) (q (q (q (q (w 0x45613a801c8177 0x1b5a091c0bb0af1 0x2dc0cc414186d6 0x3fa0afc115003a) (w 0x15b422a834105ce 0xc2404a856f017a 0x3fe08a80bb0106 0x57e07f86d102bd)) (q (w 0x57c189803d0011 0x20c07f80b7068e 0xcd421940ff803a 0xd1c34382ef02bf) (w 0x3fc00e8083016e 0x57c01940b78246 0x20c07f80b7017a 0xb12019c123022a))) (q (q (w 0xafc19140b782e6 0x36c1b440bd851e 0x36e2b985390ab6 0x14ec2c0837f01b1) (w 0x43c21985790aea 0xb1419b8335024a 0xaec05d83090646 0x2ac05e81410ade)) (q (w 0x1794041801d0066 0x7404180330152 0x4a409586b28067 0xcc35940a9803a) (w 0x36600e80830bea 0xa4c1a383450add 0x173a07fc309012a 0xb92091c2e5002e)))) (q (q (q (w 0x36400e81270066 0x20c06c80f50c16 0x1942c340d9803a 0x2542728009006e) (w 0xcc05d801d0612 0x36419183290ade 0xde00f83470106 0xcc01b80830245)) (q (w 0x1aac05b4033803a 0x19c00f82cf05ca 0x43a00fc01d0ce2 0xbdc14b8367066e) (w 0xb3c137815300e2 0x1b0c1a382e505c6 0xcc09781150176 0xde00e801f00ca))) (q (q (w 0x2ec17e826f0eed 0x2a2033c033003a 0x1aa429b40718586 0x130402385e701b6) (w 0x43c07f826f04e6 0xcdc17082e30576 0x1c419186d700ce 0x7c03280370156)) (q (w 0x2ec00e80830612 0x196c00ec033025e 0x7e1368003017e 0x26c21e40338df2) (w 0x196c00e86b8806f 0xe5c0758110808f 0x1c612383b880cf 0x20e2b2813b0a55)))))) (q (q (q (q (q (w 0x148c28781390a85 0x2d418e40a982a2 0x2de35c856e816b 0x2205dc15b0d35) (w 0xd541db40d98642 0x7f42ee811a81b7 0x100c202843e81ff 0xe0423881db09fa)) (q (w 0x43e12780a10c7e 0x4560ae80630259 0x46e1be81870ce5 0x48e19c86690849) (w 0x7a092c20b07c9 0x8a40fb401f800e 0x4a6293852e824f 0x4740e081bd0b55))) (q (q (w 0xbbc170412b8372 0xc5c096c2c30072 0x14540e581348273 0x15942a3855d0a76) (w 0x9c413682990d12 0xc5c38a870b04ea 0xb0c359805306ee 0x4ee16186b2826b)) (q (w 0x4d401c82c30b11 0x145416c85648283 0x14fc38581518a8e 0x4e43ae81410c12) (w 0x9d409a80d501de 0x4d613682c304e2 0xd5c2c0821f0e59 0x128426b83b706aa)))) (q (q (q (w 0x15e4173856f0d82 0xf14170862102ae 0xf209cc26d0aca 0xfec14f834f0622) (w 0x1942a385af012a 0x159412281390072 0x1c2c13680070b06 0x14542ae82c3026a)) (q (w 0x4d4023862d0e16 0x168c27d8506807b 0x1afc2d382de8273 0xdd4370801d0bbe) (w 0xb0c00383fb06ee 0x177a0a0c03d026a 0x190a0adc3270692 0x56c1b7831105de))) (q (q (w 0x50401e81350586 0x1c2c094815082b7 0x9d4136844d047a 0x16c419a80ef01aa) (w 0x4d40ad803d06de 0x177a094c1410586 0x50401c81290b12 0x129201ec03d0586)) (q (w 0x154c094c0a10f02 0x15742a48580826b 0x5062c185530aca 0x14ec0f0872908f9) (w 0x160c2a9855d0a8e 0x19402e80b882b7 0x4bc378415d8276 0x170c259415f82ba))))) (q (q (q (q (w 0x141c0a281618b5a 0x19402e815d02be 0x19fc2a9405d8276 0x4ec02980190526) (w 0xfec01e856f00ba 0xdd41848047000e 0x1942a382c306ee 0xf1433140078276)) (q (w 0xe407782c30e16 0x151a00cc00701ea 0x1a02ec00701ea 0x43c29d4065825a) (w 0xde42ae85530b06 0x19418b86090bda 0x15bc2c480f701de 0x6401e80390c42))) (q (q (w 0x19600382c300ba 0x35430483090269 0x6417282930b12 0xb0c310856f00ba) (w 0xe6003803d0072 0x3bc01c870b02b5 0x19400c80f501ee 0x15d2003c03d000e)) (q (w 0x694220401985e2 0x4f439f4039849a 0x1762dc873e807b 0x3fa009c2990025) (w 0x1072032c20d012e 0x7ca07ac2670cd2 0x14aa07bc0af004a 0x3fe2bc803d807a)))) (q (q (q (w 0x3fa087c26f0ead 0x51207fc10f0bf6 0x9bc07f854f02d6 0x5ac221854681ff) (w 0x342087c12f0e1a 0xa411380cb0066 0x1dca065c12f01fe 0x31c0368075009e)) (q (w 0xa0c01a80910192 0x31e00d800880eb 0x1182096c4790225 0x32c0bd41358196) (w 0x4bc09a82830442 0x31c341413b81fe 0x1da063c009004a 0x4341cb80c90b4e))) (q (q (w 0x31c00f80ef0226 0xa0c07f813b009a 0x19a063c12f026a 0x31c053808b0dc6) (w 0x19e09780ff026a 0x1343ad80870695 0x21e053808b02f6 0x13c1d581010029)) (q (w 0xccc14886690b36 0xd41a5834d0b16 0xd62cd8076802b 0x40409640778216) (w 0x244064807700ea 0xa0c1108087002a 0xa0c11080870066 0x32c09780ff021e))))))) (q (q (q (q (q (q (w 0x9ac065846100ce 0xce057864e802b 0x19e04780a7019d 0x19c004801f019d) (w 0x5ec110808f0066 0x734065812f01fe 0x1d841a54015802a 0x43c09b401f8126)) (q (w 0xcc00a853a8067 0xcc32885448067 0xff200ac10f002a 0x2e2019c17f0786) (w 0x1b6200ac10f002a 0x9bc00a4067815e 0x5ec14e85f6802b 0x13e027804d0522))) (q (q (w 0x4bc012801b00dd 0x6c1e085a28037 0x6e1f08015025e 0x6c037c3c105d5) (w 0x6e1f08015025e 0xf8400a812f00dd 0xcbc085806680df 0x24402740678776)) (q (w 0x9407b80d1019a 0x1bc05780670b46 0xf8400a812f0036 0x6c1e0852e8037) (w 0x6e1f08015025e 0x141a027c0150ee9 0x5409785a30ee2 0x19e00d82b707c2)))) (q (q (q (w 0x9417585fb0261 0x19e1f0801500ce 0xf8400a84e90a8d 0x24407e406f8a56) (w 0x1bc05780cd0036 0x2bc00f8067025e 0x19c002812f00de 0x1de2002c3e1009e)) (q (w 0xd2a00dc579002a 0x7e05980050082 0x2ac3bd80150ac9 0x15e400d801f03ca) (w 0x79405d8008803f 0xa5a020c063000a 0x104059859b0076 0x1dba00fc01f0036))) (q (q (w 0xc7c0cc403b81ca 0x2400281f9069e 0x4bc01d82750aa6 0x540a980ab000a) (w 0x18a2002c01b003e 0x199a00dc005025e 0x1b2414580ab0c4e 0xf0409783bd002a)) (q (w 0x6e002812f0036 0x5429d81470ac9 0x6c09783a10a56 0x17e4333401f800a) (w 0x1409782ff003e 0x1600282170036 0x1400a85fb0eb9 0x141c09786c88037))))) (q (q (q (q (w 0x1dd400a80050036 0x11ea002c015000a 0x7142db40158316 0x1da4150818e8037) (w 0x145c073805f0006 0x55c0a7853b025e 0xebc3be87750aca 0x16ec37780488007)) (q (w 0xa4c15d80f506f2 0xb840bd803f0eb6 0x75c0c280c505c6 0x15bc09785d505fa) (w 0x7404a8045000a 0x3940f2805b0aea 0x9d413980030012 0x55c0a7853b0eea))) (q (q (w 0x1c1d7877d0aca 0x452001c0030012 0x14ec00180a301c6 0x1dd43be8157029e) (w 0x34a001c3af0aca 0x1ab405f401f8116 0x1b400f80d1002e 0x74c014800504da)) (q (w 0x98412e817b044e 0x34a00bc12f0006 0x89c01480170212 0x4bc12e826102f6) (w 0x1ac37940178006 0x1340bd82210506 0xc00b816d025e 0x33c2e080be803f)))) (q (q (q (w 0x1d6c0b3826d0096 0x4bc0b3817b011e 0xc00b816d000a 0x41c2f44029803e) (w 0x1bdc201403b80e6 0x151c2ae81ed0142 0x80c2a980e501da 0x943cc8682807f)) (q (w 0x10b4202803f0012 0x136c26a848b0b1e 0x186401d82e70762 0x4bc3ad811706f2) (w 0xd54101801f04da 0x142b7822b0b02 0xa4110817b039a 0x96001801702da))) (q (q (w 0x9404880c90069 0xa4110817b039a 0xc00b816d025e 0x162c0914025803e) (w 0x8ac11084850806 0xde413685530406 0x33c3ad80d50c32 0x2042a385750142)) (q (w 0x157407180eb010a 0x22c074807d0eb6 0x4bc00b801f004a 0x9b42a980050ade) (w 0x16001803d0006 0x5e0ca819f0799 0x16001800500b9 0xc002826f0ca1)))))) (q (q (q (q (q (w 0x1604115872c8007 0x11c2b7800586aa 0x8412f817a803f 0x642012c26d0aa6) (w 0x18542268581080a 0xdec255826509c2 0xecc196837907b6 0x130c26882a70682)) (q (w 0x11bc32585db0b1e 0x157434a80e108e6 0xc317853b04d6 0x154c023856f0142) (w 0x15d4137854704da 0x16023856f000a 0x11c41bc840f07b5 0x157434a80e10eda))) (q (q (w 0x15d4002830d04d6 0x11c2b780a10006 0x9bc2a3826d0aa6 0x8dc0df8200800b) (w 0x11c4239849308ca 0x15bc0508003094a 0x7841378547008e 0xa613685530aba)) (q (w 0x113404882290841 0x58c13284870222 0xa406a80d70a76 0xa62ae826f0a8e) (w 0x804320824b0029 0x1194268861103be 0x11c4239846f0926 0x14ec06b873b0f1e)))) (q (q (q (w 0xc0148379073a 0x15bc05080c104f2 0x141378547008e 0x9b42a9855d03c2) (w 0x190412480148053 0x134430880390402 0x11bc24984fd08ca 0x1294324847108e6)) (q (w 0x117200ac1e10142 0x11ec247824d0056 0x7ac21f402b842a 0xd4c015c02b03ce) (w 0x19041d9818b06a2 0x119426886f70402 0x11c4239846f09fa 0xd44276403583c2))) (q (q (w 0x80201dc30b0816 0xfe245803d8386 0xc1a983b309b6 0x154c023856f0142) (w 0x106137854704da 0x1bfa01fc03f0a01 0x1b442c0802b0312 0xd4347803f0082)) (q (w 0x160c01d82790182 0x2842ae81e10052 0x9bc2a380470ade 0xae001826d0aa6) (w 0x5d4100800d08bd 0x1a2c26d824d0916 0xac320820b040a 0x37c01a868f007e))))) (q (q (q (q (w 0x9e4060801501ba 0x15740f080290b06 0x151c023856f0142 0xc136855304de) (w 0x19042b88580801b 0x3432b848909ae 0x78401486d10006 0x151c13685530aba)) (q (w 0x36023856f04de 0x15bc034805903d1 0x561378547008e 0xae1db82a7094d) (w 0xbc05084670da6 0x135c26286490c72 0x540f086570912 0x78400186390c92))) (q (q (w 0x151c13685530aba 0xe1c023856f04de 0xd60148583001a 0x154c00180150949) (w 0x15bc137854704da 0x119401e4015808e 0x15740f0801508e6 0x151c13685530142)) (q (w 0xe1c023856f04de 0x560148583001a 0xedc14982e705c5 0x11bc26184d10686) (w 0xee029800308e6 0xd0a01ec4890079 0x131426b86d30056 0xec25280df007a)))) (q (q (q (w 0x15bc0508003002a 0x7841378547008e 0xe1c13685530aba 0x560148583001a) (w 0x1a41a182a7076d 0x154a015c3870e12 0x118a01dc26d0302 0x7a4308824d0492)) (q (w 0x8040c5802b0076 0x124c23284c309a2 0x1a3c238847308de 0x160c0068035002a) (w 0xc2ae81e10052 0x154c023856f0142 0x9ac137854704da 0x11fc14a8128801b))) (q (q (w 0xa9438485e303d2 0x2f400482910016 0xdcc1ba83090586 0xc08880910116) (w 0x9b42a980470ade 0xe0c1c3826f0a8e 0x14ec135855d02c6 0x5600283790712)) (q (w 0x24148802701a1 0xc5c00e82c3017a 0xde4302837306ea 0x5ec11383890a76) (w 0x11c00a826104ba 0x341c4853b02c6 0xa9c1444015800a 0x2c00f864b0bb6)))))))) (q (q (q (q (q (q (q (w 0x35407780eb0012 0xe1c1c1853b002a 0x15bc05080030712 0x151c1368553008e) (w 0x9200ac00504de 0xc32582e703aa 0x154c023856f0142 0x34137854704da)) (q (w 0x7600a858306f2 0x1cdc20086bd0535 0x1c004801d01aa 0xc30281ab0522) (w 0x151c13685530142 0x14226844f04de 0x18542c0835508b6 0x542c1800d04ca))) (q (q (w 0x9e023856f06f2 0x9c29d80d70039 0x9bc2a3826b0aba 0xd540d08580803b) (w 0xde400a8583003a 0x5600680470ade 0x12f418782870e85 0x1ec22b8001096a)) (q (w 0xd041a1802f001e 0x11dc25f868f094a 0xc1d984db09a2 0x154c023856f0142) (w 0xd84137854704da 0x7c00a8005001a 0xb427282ee8003 0x15c409386d108da)))) (q (q (q (w 0xf4a002c26d0452 0x64c255800d89c2 0x10bc15682c90662 0x30c1db83b3092e) (w 0x83423584d109e2 0x16a439f400f86be 0x11bc24181ff0386 0x16041068003001e)) (q (w 0x154c000852b000a 0x25c39f400f84da 0x14ac1368553001e 0x8f40aa40018002) (w 0x136c20284a3089a 0x18f2007c3b70b2a 0xedc12d842f05ce 0x120c26b849b09e2))) (q (q (w 0x109c0fc86f70912 0x10ba00ac0010006 0x126c278825b0c7a 0x7621380010006) (w 0xf4a00fc18907a5 0x95c2ae86b7031a 0x84270801f02f6 0xaac16485830956)) (q (w 0x10241db8405080e 0x163c26b842d085e 0x126c24f84a10906 0xeda00fc00306f2) (w 0x120c26b801d05ce 0xfda00ec0030912 0x3c20e82e707ae 0x71400085650006))))) (q (q (q (q (w 0x13e43b383ec804f 0x101c078859505ce 0x160c1ed82530282 0x8f41bc8179004e) (w 0x7c12d856502aa 0x4001842703f2 0x6b40ed823a804f 0xb9c27384f90066)) (q (w 0x3c4216859509e2 0x94c0a0840704a2 0x5ec010858307b6 0x96c0aa81a7047a) (w 0xc00e8427003e 0x9c0fc80010aca 0x96c0e28730803b 0x4001842703f2))) (q (q (w 0x101c0078582804f 0x7401382e70b2a 0x1594001801f06f2 0x91434f401d8002) (w 0x9e1608796803f 0xfaa014c37d00f1 0xd54014402b89ca 0x29407580888053)) (q (w 0x1c2016c32103c6 0x11c2b7402f85f2 0x14c38f87288067 0x130c34e82de806b) (w 0x152c23982bb05ce 0xc34070859f05a6 0x12ec149833e8077 0xdec01d8057006a)))) (q (q (q (w 0x1d1c322809d013e 0xc342bc858106aa 0x157407080470ade 0xf605887048077) (w 0x1564295869702ca 0x15742c0856f01c2 0xee08c803b008e 0xfe2b282f10b05)) (q (w 0xf640c140418aba 0x19a41778012808b 0x6f41d24013874e 0x160429d83550b42) (w 0x19a4024c5790162 0x38412380ad0532 0x1834335404b8ade 0x133c1f381d907ea))) (q (q (w 0x384024404d808a 0x1a5c29640498ade 0x38402480b10e0a 0x12608c855d008e) (w 0x116c027c23d02a1 0x5ec0eb81d90522 0xa6402480f5046a 0x11c070804b009a)) (q (w 0x12601d81190aba 0x38408c86690079 0xf4027844c807b 0xbd417e82ef082a) (w 0x4642ae80e10092 0x9da01dc5650076 0x10401d803d8232 0x1c343ba403b8aea)))))) (q (q (q (q (q (w 0xec08c812f0272 0xce1aa80328077 0x189400380b50011 0x10a415283d28083) (w 0x5ec20284df01ea 0x137422684590a76 0x12611e82410486 0xcac14885bd09c5)) (q (w 0xd8429d838b01d6 0x7042d5404b8876 0x9fc24d846f0f0e 0x12ac0e3804d81ae) (w 0x1894004804b070a 0x6f4026404f800e 0x3ac0dc811d0a76 0xa4418c86af01aa))) (q (q (w 0xb24024804f054a 0x13dc32080db06f2 0x241aa864d09b6 0xe6400386d10c4a) (w 0x47c04f81fa8093 0x13e16681bd023a 0xe7403f8051090d 0x137429d817b01d6)) (q (w 0x13c13f823d0486 0xe6402484a308ee 0x1b4431280090c9a 0x1c1c0064049800e) (w 0x13dc06d84290556 0x19da006c35509b6 0x342518477009e 0x160c1228407071e)))) (q (q (q (w 0x84c107852b0092 0x1042b783550422 0x90c026400d8da2 0xaac1fb804b038a) (w 0x10bc17382c907a2 0x136c27b864101b6 0x8fc027404986aa 0x128c23b827d0502)) (q (w 0x242c183990092 0x1894003800d003e 0x1042b783550aba 0x362bc85810da2) (w 0x7e01d85810e42 0x154c1aa80a10029 0x11c2b7801f0af2 0x160401d800d0aba))) (q (q (w 0x362b281190eea 0x1c18d84ef069d 0xd0c1498034803f 0x134423b84bf023e) (w 0x6c28a404189b6 0x90c02681030266 0x177c29d83d701ae 0x2200dc379073a)) (q (w 0x183c19083d70cea 0x12600385cb06e6 0xa440bd82990089 0xf9c1f48417082a) (w 0x4aa022c44f089a 0x12406a8045047a 0x11dc027401b8036 0x12a424684db081a))))) (q (q (q (q (w 0x11612283550c82 0x16bc06d85f10a29 0x3ca020c3550082 0x14540a881cb03f6) (w 0x10404c852b0046 0x14ec30280090016 0x91402283790712 0xd542ae801b0b06)) (q (w 0x46400f856f000e 0x342c085790076 0x18401680088017 0x46400582eb0a5e) (w 0xf401d8007001a 0xefc29d400b8aca 0xec353800a801b 0x19bc1c6861a8037))) (q (q (w 0x2c01d801b003f 0x6e0b487128017 0x10d2011c19b0afd 0x5ea016c413044a) (w 0x864393839f043a 0xf6101872c8077 0x10604a80a1016d 0x3639482f90019)) (q (w 0x12cc1e682b90299 0xd0c14982e30d22 0x7542c0826d0aa6 0x163c000857905f2) (w 0x5843a840458986 0x32024c0010af2 0x114239868f0c7e 0x16042bc80a10092)))) (q (q (q (w 0x15bc13685530002 0x56a006c0470aba 0x14ac17681650d2e 0x15d40f080e100ca) (w 0x9b42bc855d0b02 0x400686f50232 0x1bec1638124808b 0x6a4319803903ba)) (q (w 0x160c07c8381049e 0x11c427e849301c2 0x91c01240398a76 0x1a52012c2f903aa) (w 0x15bc0b580a10072 0xe62ba85810aba 0x3e40b882bb0241 0x5ac2d985c7006a))) (q (q (w 0xbe40128039053e 0x154c2bc855d0aea 0x9b40068001008a 0xc2bc4001800a) (w 0x16ca002c0010007 0x1cfc0028001025e 0x16041ac852a8003 0xee41ee863a800b)) (q (w 0xda006c2f90ed6 0xaec172402589fe 0xd141b180530526 0x11dc25f84c9023e) (w 0xe6a01bc4db09a2 0x42b2403986fa 0x40058546808b 0x4fc1d085148093))))))) (q (q (q (q (q (q (w 0x12e09785470472 0x44419b808b0649 0x10ba026c39d0e6e 0x1d442958005004a) (w 0x52c29d40258ade 0x39c026404f8a2a 0x14ac11e857502b2 0x15bc04d81a300f2)) (q (w 0x5600a801d008e 0xa440ac80950c8d 0xa642b780050686 0x5c0ce86bb0526) (w 0x1cc42f781d90a06 0x5ec17381d707b2 0x4c2cb8661001e 0x17fc01081f9002a))) (q (q (w 0x3642eb40058b02 0xb9c2ba86cb000e 0xedc1bc837f003a 0x101424884d70766) (w 0x12642e8849b0942 0xcc002853b0486 0x15e42ae85ff0b02 0xc02480450002)) (q (w 0x65c37f4005805e 0x140fc86d1001f 0x1600283d50bd6 0x4e09786c9009d) (w 0x8a00ac0050b05 0xf2a00bc4e501fa 0x1adc0be858102ee 0x126c24f84830b1e)))) (q (q (q (w 0x160c39286d10ce6 0xc2ae8045000a 0xd8c01882bc803b 0x178c18484b906ca) (w 0xd6c1ae82cb0cce 0xdf43cb811b0882 0x91405586130aea 0x10141bc85d88047)) (q (w 0x9c2e883b30aea 0x13f426b80230862 0x127425084910992 0x160410485490936) (w 0x42011c2450af2 0xc2415585e308fe 0x135c0a185d701b6 0xe1c2ba84050922))) (q (q (w 0x128c1bc80430706 0x9c2e8849b0942 0x169410485490346 0x8c2b785790b02) (w 0x157400a82450092 0x46001801d008a 0x163c023870f0049 0x126c24f8483097e)) (q (w 0x5042a385810bfe 0x44000800b03f2 0x4c2b24015800a 0x4bc00880010e1a) (w 0xb741b84011802a 0xdca009c2ef0632 0x1da407382ef062e 0x1c29d860504ee))))) (q (q (q (q (w 0x1b442ba83790712 0x15742c180390736 0x15e400185710aca 0x4400281f90002) (w 0xbe42dd83b88007 0x154c0018011000a 0x400587590007 0x2e0008774800b)) (q (w 0x232008c4190009 0x6c416d817b03e2 0xe2429d80eb0026 0x15e42b285830736) (w 0xf2400481f50aba 0x15ac00386d109b2 0x14001841907aa 0xfc2ba40138002))) (q (q (w 0x106400980158aba 0x1972009c0050002 0x104430182ef0cfa 0xec0f183210806) (w 0x1e2b580070012 0x1c00084190029 0x1e00280130006 0x151a004c1ef05c1)) (q (w 0x640224007800e 0x4400685830aba 0x162a38007000a 0x12c02240078016) (w 0x9d40008005000e 0xe13880018006 0x2002c2730001 0x954000400784d6)))) (q (q (q (w 0x2e00385648003 0x3ea006c04b0ee9 0x4617382f905fa 0x15bc34b872f0af1) (w 0x3c14f852b0bfe 0xd439485650e9a 0x1c36881c3037a 0x47c0dd84748027)) (q (w 0x15942ff8041002b 0x1b44009800f000e 0x1a32007c5530a8e 0x70c0de81ff0ba6) (w 0x10dc2c240138c02 0x159a00cc5690afa 0x762b085630052 0x8e2b984370aed))) (q (q (w 0xb8c15d82930d41 0x14c01b801105c2 0x824352401180aa 0x8c18680110292) (w 0x460508019003a 0xc3425781690a69 0x5200cc5610a1e 0x1cba00ec5650bfe)) (q (w 0x15e42b280238bfe 0x28400e81c3037a 0x1b442b882a30ade 0x6f4008401f803e) (w 0x1ca2008c56f0386 0xaec00c801302de 0x7c00883c50b66 0x15c400e805300aa)))))) (q (q (q (q (w 0xa8c2b780a1001e 0x154c2a380070da2 0x9e4006400f8006 0x2e002800b001e) (w 0x2a4000845b0035 0xf7a000c00b0eba 0x154c2bc8015037a 0x15bc2b285470006)) (q (w 0x11c20c810507de 0xbaa006c02f0006 0x22000c00d0002 0x145400a82fd00a6) (w 0x1cb410186fd0aa6 0x15942a3800307aa 0xc000804707de 0x6f40e182068003))) (q (q (w 0x25c00a4009802a 0xa7c2958553006a 0x242a9400d8006 0x41400683ef0a56) (w 0x151c2b280030002 0x1c00285470106 0xb5c01586de8003 0x400583d5005a)) (q (w 0x84116817a8013 0x2c1ea802d0e4e 0xf400a400d8002 0x15bc05080090e52) (w 0x154c0068565008e 0x6f401140098a8e 0x28400e85790386 0x242b280470ade)))) (q (q (w 0x1dd400185470aa6 0x2434b80008013 0x2c00b8008801b 0x154c050801c8017) (w 0x11c2b7800d0e52 0x1d72005c5470016 0x24000800b0e9e 0xc00585650ebe)) (w 0x7000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574519 : (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) p2574519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h53 h55 h59 h61 h95 h108 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u39 := (R u63 (R u55 (R u23 Z2826 23) 55) 63)
  have u103 := (R (R (R Z4109 u39 39) u53 53) u117 117)
  have u115 := (R (R (R Z4153 u51 51) u53 53) u117 117)
  have u120 := (R (R (R Z4158 u53 53) u56 56) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1367 u31 31) u59 59),Z2946,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),Z3496,(R u65 Z443 65)⟩,⟨Z670,(R u120 Z2053 120),Z3879,Z670⟩,⟨(R u23 Z934 23),Z2339,(R (R Z4160 u53 53) u117 117),(R u23 Z934 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1432,(R Z3015 u114 114),(R u65 Z130 65)⟩,⟨Z531,(R u115 (R u103 Z1791 103) 115),Z3618,Z531⟩,⟨(R (R Z750 u31 31) u47 47),Z2109,Z3924,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2368,(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1502,(R (R Z3201 u61 61) u64 64),(R u65 Z239 65)⟩,⟨Z565,(R u103 Z1882 103),Z3718,Z565⟩,⟨Z786,(R (R Z2193 u47 47) u59 59),Z3964,Z786⟩,⟨(R u55 (R u23 Z1145 23) 55),(R (R (R Z2486 u108 108) u111 111) u128 128),(R u55 (R u23 Z1145 23) 55),(R u55 (R u23 Z1145 23) 55)⟩⟩,⟨⟨(R u103 Z333 103),Z1540,Z3327,(R u103 Z333 103)⟩,⟨Z634,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3799,Z634⟩,⟨Z814,Z2276,Z4069,Z814⟩,⟨Z1248,Z2753,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1401,Z2968,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3578,Z455⟩,⟨Z714,Z2064,Z3897,Z714⟩,⟨Z970,Z2345,Z970,Z970⟩⟩,⟨⟨Z184,Z1438,(R (R Z3092 u59 59) u64 64),Z184⟩,⟨Z543,(R u34 Z1810 34),Z3633,Z543⟩,⟨(R u95 Z762 95),(R Z2116 u97 97),Z3931,(R u95 Z762 95)⟩,⟨(R u18 Z1088 18),Z2375,(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨Z277,Z1507,(R (R Z3224 u125 125) u128 128),Z277⟩,⟨Z605,(R u34 Z1916 34),Z3733,Z605⟩,⟨Z790,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3979,Z790⟩,⟨(R u23 Z1187 23),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u23 Z1187 23),(R u23 Z1187 23)⟩⟩,⟨⟨(R Z347 u87 87),Z1546,Z3339,(R Z347 u87 87)⟩,⟨Z650,Z2026,Z3835,Z650⟩,⟨Z818,(R (R Z2302 u47 47) u61 61),Z4078,Z818⟩,⟨(R u18 Z1302 18),(R u120 Z2794 120),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1412,Z2994,(R u1 Z103 1)⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3589,Z498⟩,⟨Z720,Z2091,Z3908,Z720⟩,⟨(R u18 Z985 18),Z2358,(R u18 Z985 18),(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u31 31) u61 61),Z3112,(R u1 Z212 1)⟩,⟨Z548,(R u98 Z1828 98),Z3641,Z548⟩,⟨Z778,(R u34 Z2134 34),Z3944,Z778⟩,⟨(R u82 Z1115 82),(R (R Z2456 u47 47) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1513,(R Z3229 u128 128),(R Z296 u66 66)⟩,⟨(R Z616 u108 108),(R u98 Z1936 98),Z3758,(R Z616 u108 108)⟩,⟨Z794,Z2224,Z4041,Z794⟩,⟨(R u120 Z1224 120),Z2647,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1592 95) 127),Z3462,Z402⟩,⟨Z654,(R u103 Z2041 103),Z3858,Z654⟩,⟨Z822,(R Z2324 u111 111),Z4122,Z822⟩,⟨(R u82 Z1325 82),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1424,Z3003,(R u65 Z126 65)⟩,⟨Z519,(R u115 (R u103 Z1778 103) 115),Z3613,Z519⟩,⟨Z724,Z2097,Z3917,Z724⟩,⟨(R u82 Z1000 82),Z2363,(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1485 95),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z231 65)⟩,⟨Z558,(R Z1850 u108 108),Z3661,Z558⟩,⟨Z782,(R u98 Z2160 98),Z3952,Z782⟩,⟨(R u55 (R u23 Z1133 23) 55),(R (R (R Z2482 u108 108) u111 111) u128 128),(R u55 (R u23 Z1133 23) 55),(R u55 (R u23 Z1133 23) 55)⟩⟩,⟨⟨(R u23 Z317 23),Z1535,Z3320,(R u23 Z317 23)⟩,⟨Z622,(R u98 Z1948 98),Z3763,Z622⟩,⟨Z804,Z2233,Z4055,Z804⟩,⟨(R Z1229 u87 87),(R u120 (R u115 Z2680 115) 120),(R Z1229 u87 87),(R Z1229 u87 87)⟩⟩,⟨⟨(R u1 Z417 1),Z1606,Z3488,(R u1 Z417 1)⟩,⟨Z665,(R u120 (R u103 Z2045 103) 120),Z3866,Z665⟩,⟨(R u82 Z910 82),Z2329,(R (R Z4136 u53 53) u117 117),(R u82 Z910 82)⟩,⟨Z1341,(R (R u120 Z2911 120) u128 128),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R (R Z2961 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R Z1658 u128 128),Z3572,(R u65 Z447 65)⟩,⟨Z694,(R u120 Z2054 120),Z3881,Z694⟩,⟨(R u115 Z952 115),Z2341,(R (R Z4161 u53 53) u117 117),(R u115 Z952 115)⟩⟩,⟨⟨Z139,Z1433,(R Z3016 u114 114),Z139⟩,⟨Z539,(R u115 Z1792 115),Z3619,Z539⟩,⟨Z755,(R Z2112 u97 97),Z3925,Z755⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2369,(R (R (R Z1075 u81 81) u87 87) u117 117),(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z244,Z1503,Z3221,Z244⟩,⟨Z590,(R u103 Z1893 103),Z3719,Z590⟩,⟨Z787,(R (R Z2195 u47 47) u59 59),Z3966,Z787⟩,⟨(R u55 (R u23 Z1148 23) 55),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u55 (R u23 Z1148 23) 55),(R u55 (R u23 Z1148 23) 55)⟩⟩,⟨⟨(R u103 Z335 103),Z1541,Z3328,(R u103 Z335 103)⟩,⟨Z645,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3813,Z645⟩,⟨Z815,(R (R Z2297 u47 47) u61 61),Z4070,Z815⟩,⟨Z1277,Z2773,Z1277,Z1277⟩⟩⟩,⟨⟨⟨Z88,Z1403,Z2971,Z88⟩,⟨Z486,(R u98 Z1735 98),Z3579,Z486⟩,⟨Z715,Z2067,Z3901,Z715⟩,⟨(R u18 Z972 18),Z2354,(R u18 Z972 18),(R u18 Z972 18)⟩⟩,⟨⟨Z185,Z1439,(R (R Z3093 u59 59) u64 64),Z185⟩,⟨Z545,(R u34 Z1811 34),Z3635,Z545⟩,⟨(R u95 Z767 95),Z2117,(R (R Z3935 u53 53) u117 117),(R u95 Z767 95)⟩,⟨(R u18 Z1094 18),Z2376,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z281,Z1508,(R (R Z3225 u125 125) u128 128),Z281⟩,⟨Z612,(R u34 Z1917 34),Z3735,Z612⟩,⟨Z791,(R (R (R Z2219 u108 108) u111 111) u123 123),Z4034,Z791⟩,⟨(R u23 Z1190 23),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u23 Z1190 23),(R u23 Z1190 23)⟩⟩,⟨⟨Z391,(R u127 (R u95 Z1583 95) 127),Z3432,Z391⟩,⟨Z651,Z2029,Z3837,Z651⟩,⟨Z819,Z2307,Z4114,Z819⟩,⟨(R u18 Z1303 18),(R u120 Z2795 120),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1413,Z2995,(R u65 Z117 65)⟩,⟨(R Z510 u66 66),Z1746,Z3591,(R Z510 u66 66)⟩,⟨Z721,Z2093,Z3909,Z721⟩,⟨(R u18 Z986 18),Z2359,(R u18 Z986 18),(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1470 u31 31) u61 61),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u65 Z221 65)⟩,⟨Z551,(R u98 Z1829 98),Z3642,Z551⟩,⟨Z779,(R u98 Z2148 98),Z3945,Z779⟩,⟨(R u82 Z1120 82),(R (R Z2458 u47 47) u64 64),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z300,Z1516,Z3317,Z300⟩,⟨(R Z617 u108 108),(R u98 Z1937 98),Z3759,(R Z617 u108 108)⟩,⟨Z795,Z2228,(R (R Z4045 u53 53) u117 117),Z795⟩,⟨Z1225,(R (R (R Z2670 u50 50) u51 51) u56 56),Z1225,Z1225⟩⟩,⟨⟨Z403,(R u127 (R u95 Z1595 95) 127),Z3463,Z403⟩,⟨Z657,(R u103 Z2042 103),Z3860,Z657⟩,⟨Z828,(R (R Z2325 u111 111) u125 125),Z4124,Z828⟩,⟨(R u82 Z1328 82),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1428,Z3004,(R u65 Z127 65)⟩,⟨Z522,(R u103 Z1779 103),Z3614,Z522⟩,⟨(R (R Z747 u31 31) u47 47),Z2102,Z3918,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2364,(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1498 u125 125),Z3177,(R u65 Z232 65)⟩,⟨Z560,Z1852,Z3670,Z560⟩,⟨Z783,(R u98 Z2161 98),(R (R Z3956 u53 53) u117 117),Z783⟩,⟨(R u55 (R u23 Z1136 23) 55),(R (R Z2483 u108 108) u111 111),(R u55 (R u23 Z1136 23) 55),(R u55 (R u23 Z1136 23) 55)⟩⟩,⟨⟨Z328,Z1536,Z3323,Z328⟩,⟨Z628,(R u98 Z1950 98),Z3764,Z628⟩,⟨Z805,Z2235,Z4056,Z805⟩,⟨Z1235,(R u115 Z2682 115),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1628 u31 31) u64 64),Z3489,(R u1 Z424 1)⟩,⟨Z667,(R u103 Z2046 103),Z3868,Z667⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2331,Z4139,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2912,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1398,Z2965,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),Z3574,(R u65 Z449 65)⟩,⟨Z695,Z2055,Z3895,Z695⟩,⟨(R u115 Z963 115),Z2342,Z4167,(R u115 Z963 115)⟩⟩,⟨⟨Z172,Z1436,(R Z3017 u114 114),Z172⟩,⟨Z541,Z1799,Z3620,Z541⟩,⟨(R u95 Z756 95),(R Z2114 u97 97),Z3929,(R u95 Z756 95)⟩,⟨(R u18 Z1083 18),Z2370,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨Z275,Z1504,Z3222,Z275⟩,⟨Z593,(R (R Z1903 u97 97) u117 117),Z3722,Z593⟩,⟨Z788,(R (R Z2196 u47 47) u59 59),Z3972,Z788⟩,⟨Z1182,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z1182,Z1182⟩⟩,⟨⟨(R u103 Z341 103),Z1542,Z3333,(R u103 Z341 103)⟩,⟨Z646,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3823,Z646⟩,⟨Z816,(R (R Z2299 u47 47) u61 61),(R (R Z4074 u53 53) u117 117),Z816⟩,⟨(R Z1282 u81 81),(R (R (R Z2776 u50 50) u53 53) u56 56),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1404,Z2978,(R u1 Z100 1)⟩,⟨Z491,(R u98 Z1736 98),Z3582,Z491⟩,⟨Z718,Z2076,Z3902,Z718⟩,⟨(R u18 Z974 18),Z2356,(R u18 Z974 18),(R u18 Z974 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1440,(R (R Z3094 u59 59) u64 64),(R Z191 u66 66)⟩,⟨Z546,(R u34 Z1812 34),Z3637,Z546⟩,⟨(R Z772 u111 111),(R u34 Z2122 34),Z3938,(R Z772 u111 111)⟩,⟨(R u82 Z1109 82),Z2377,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z287,Z1509,(R (R Z3226 u125 125) u128 128),Z287⟩,⟨(R Z613 u108 108),(R u34 Z1918 34),Z3745,(R Z613 u108 108)⟩,⟨Z792,(R (R (R Z2221 u108 108) u111 111) u123 123),Z4035,Z792⟩,⟨Z1222,(R (R (R u115 Z2645 115) u119 119) u123 123),Z1222,Z1222⟩⟩,⟨⟨Z400,(R u127 (R u95 Z1586 95) 127),Z3452,Z400⟩,⟨Z652,(R u103 Z2039 103),Z3840,Z652⟩,⟨Z820,Z2309,Z4115,Z820⟩,⟨(R u82 Z1316 82),(R (R Z2804 u114 114) u117 117),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1420,Z2997,(R u65 Z118 65)⟩,⟨Z512,(R (R (R Z1769 u33 33) u39 39) u51 51),Z3593,Z512⟩,⟨Z722,Z2094,(R (R Z3913 u53 53) u117 117),Z722⟩,⟨(R u82 Z997 82),Z2361,(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1471 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R u65 Z225 65)⟩,⟨Z554,(R u98 Z1837 98),Z3644,Z554⟩,⟨Z780,(R u98 Z2151 98),Z3946,Z780⟩,⟨Z1126,(R (R Z2459 u47 47) u64 64),Z1126,Z1126⟩⟩,⟨⟨(R u23 Z308 23),Z1530,Z3318,(R u23 Z308 23)⟩,⟨Z618,(R u98 Z1942 98),Z3760,Z618⟩,⟨Z796,Z2229,Z4048,Z796⟩,⟨(R u120 Z1226 120),(R u120 (R u115 Z2678 115) 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z404,(R u127 (R u95 Z1598 95) 127),Z3465,Z404⟩,⟨Z659,(R u120 (R u103 Z2043 103) 120),Z3861,Z659⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2326 u111 111) u125 125),(R (R Z4128 u53 53) u117 117),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1329 82),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1429,Z3010,(R u65 Z128 65)⟩,⟨Z525,Z1781,Z3615,Z525⟩,⟨(R (R Z748 u31 31) u47 47),Z2103,Z3919,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),Z2365,(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z3196,(R u65 Z233 65)⟩,⟨Z562,(R (R (R Z1875 u33 33) u39 39) u53 53),Z3703,Z562⟩,⟨Z784,(R u98 Z2163 98),Z3959,Z784⟩,⟨(R u55 (R u23 Z1139 23) 55),(R (R (R Z2484 u108 108) u111 111) u128 128),(R u55 (R u23 Z1139 23) 55),(R u55 (R u23 Z1139 23) 55)⟩⟩,⟨⟨(R u103 Z330 103),Z1538,Z3324,(R u103 Z330 103)⟩,⟨Z630,(R u103 Z1985 103),Z3765,Z630⟩,⟨Z808,Z2240,(R (R Z4060 u53 53) u117 117),Z808⟩,⟨Z1236,(R u120 Z2690 120),Z1236,Z1236⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1629 u31 31) u64 64),Z3491,(R u65 Z437 65)⟩,⟨Z668,(R u120 (R u103 Z2047 103) 120),Z3874,Z668⟩,⟨Z917,Z2332,Z4140,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1400,Z2966,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R u34 Z1720 34),Z3575,(R u65 Z450 65)⟩,⟨Z702,(R u120 Z2056 120),Z3896,Z702⟩,⟨(R (R Z964 u81 81) u87 87),Z2343,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨Z176,Z1437,Z3071,Z176⟩,⟨Z542,(R u34 Z1800 34),Z3632,Z542⟩,⟨Z761,(R Z2115 u97 97),Z3930,Z761⟩,⟨(R u18 Z1087 18),Z2374,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z276,Z1506,Z3223,Z276⟩,⟨Z594,(R u34 Z1911 34),Z3724,Z594⟩,⟨Z789,Z2211,(R (R Z3976 u53 53) u117 117),Z789⟩,⟨(R u23 Z1184 23),(R u115 Z2623 115),(R u23 Z1184 23),(R u23 Z1184 23)⟩⟩,⟨⟨(R u103 Z344 103),Z1545,Z3337,(R u103 Z344 103)⟩,⟨Z648,Z2011,Z3833,Z648⟩,⟨Z817,(R (R Z2300 u47 47) u61 61),Z4077,Z817⟩,⟨(R u18 Z1299 18),(R u120 Z2793 120),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1407,Z2992,(R u1 Z101 1)⟩,⟨Z497,(R u98 Z1739 98),Z3585,Z497⟩,⟨Z719,(R Z2089 u33 33),Z3903,Z719⟩,⟨(R u18 Z981 18),Z2357,(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1442,(R (R Z3096 u59 59) u64 64),(R u1 Z205 1)⟩,⟨Z547,(R u98 Z1826 98),Z3639,Z547⟩,⟨Z777,(R u34 Z2132 34),Z3940,Z777⟩,⟨(R u82 Z1113 82),Z2435,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z288,Z1510,(R (R Z3227 u125 125) u128 128),Z288⟩,⟨(R Z614 u108 108),(R u98 Z1932 98),Z3756,(R Z614 u108 108)⟩,⟨Z793,(R (R Z2222 u111 111) u123 123),Z4039,Z793⟩,⟨(R u120 Z1223 120),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z401,(R u127 (R u95 Z1589 95) 127),Z3460,Z401⟩,⟨Z653,(R u120 (R u103 Z2040 103) 120),Z3854,Z653⟩,⟨Z821,(R (R Z2323 u111 111) u125 125),(R (R Z4119 u53 53) u117 117),Z821⟩,⟨(R u82 Z1319 82),(R u120 Z2898 120),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1423,Z2998,(R u65 Z125 65)⟩,⟨Z518,(R u103 Z1777 103),Z3596,Z518⟩,⟨Z723,Z2096,Z3916,Z723⟩,⟨(R u82 Z998 82),Z2362,(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1473 u31 31) u61 61),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z227 65)⟩,⟨Z556,(R u98 Z1838 98),Z3651,Z556⟩,⟨Z781,(R u98 Z2152 98),Z3951,Z781⟩,⟨(R u23 Z1130 23),(R (R Z2460 u47 47) u64 64),(R u23 Z1130 23),(R u23 Z1130 23)⟩⟩,⟨⟨(R u23 Z314 23),Z1533,Z3319,(R u23 Z314 23)⟩,⟨Z621,(R u98 Z1943 98),Z3762,Z621⟩,⟨Z797,Z2230,Z4050,Z797⟩,⟨(R u120 Z1227 120),(R u120 (R u115 Z2679 115) 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z405,(R u95 (R Z1600 u87 87) 95),Z3467,Z405⟩,⟨Z664,(R u103 Z2044 103),Z3864,Z664⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),Z4131,(R u82 Z906 82)⟩,⟨(R u82 Z1332 82),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1430,(R Z3013 u114 114),(R u65 Z129 65)⟩,⟨Z530,(R u115 (R u103 Z1789 103) 115),Z3616,Z530⟩,⟨(R (R Z749 u31 31) u47 47),Z2106,Z3923,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2367,(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1501,(R (R Z3200 u61 61) u64 64),(R u65 Z238 65)⟩,⟨Z564,(R u103 Z1880 103),Z3716,Z564⟩,⟨Z785,(R (R Z2191 u47 47) u59 59),Z3960,Z785⟩,⟨(R u55 (R u23 Z1142 23) 55),(R (R Z2485 u111 111) u128 128),(R u55 (R u23 Z1142 23) 55),(R u55 (R u23 Z1142 23) 55)⟩⟩,⟨⟨Z331,Z1539,Z3325,Z331⟩,⟨Z632,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3794,Z632⟩,⟨Z810,Z2242,Z4063,Z810⟩,⟨Z1242,(R u120 Z2691 120),Z1242,Z1242⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1630 u31 31) u64 64),Z3495,(R u65 Z441 65)⟩,⟨Z669,Z2052,Z3875,Z669⟩,⟨(R u23 Z922 23),Z2333,(R (R Z4159 u53 53) u117 117),(R u23 Z922 23)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574519 ok2574519)
