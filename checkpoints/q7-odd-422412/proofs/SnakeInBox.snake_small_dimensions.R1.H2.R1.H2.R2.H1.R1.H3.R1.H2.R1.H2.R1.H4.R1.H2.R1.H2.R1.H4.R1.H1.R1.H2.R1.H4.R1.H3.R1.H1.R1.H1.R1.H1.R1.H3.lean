import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1428681 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443449557) (lf 86871619387416) (lf 9518817198302440800262)) (node (lf 53328528793629) (lf 1013431976714764496) (lf 128654538260526) (lf 53328528793629)) (node (lf 97318524477583) (lf 1958119) (lf 128658296356966) (lf 97318524477583)) (node (lf 1728707) (lf 1949918) (lf 1728707) (lf 1728707))) (node (node (lf 9731956871) (lf 123709622395033) (lf 95667980976156) (lf 9731956871)) (node (lf 123708011454609) (lf 131407277777123) (lf 138550948364346) (lf 123708011454609)) (node (lf 8855234388183685070992) (lf 133605898215603) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416071) (lf 3260741) (lf 5436416071) (lf 5436416071))) (node (node (lf 10671546503) (lf 999919527894007962) (lf 119857371365406) (lf 10671546503)) (node (lf 10847144904496058220550) (lf 9150634525732254580904) (lf 16644595832) (lf 10847144904496058220550)) (node (lf 11584825526706189451290) (lf 9298276040563618513076) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15906513101) (lf 3375473) (lf 15906513101) (lf 15906513101))) (node (node (lf 121506840682651) (lf 139103053717661) (lf 15033720928) (lf 121506840682651)) (node (lf 129205167038635) (lf 139104396091627) (lf 133055537627226) (lf 129205167038635)) (node (lf 139100906021037) (lf 942171) (lf 139100906021037) (lf 139100906021037)) (node (lf 16174948557) (lf 86871082516496) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 4764852231) (lf 1540279456911474710) (lf 12886147096) (lf 4764852231)) (node (lf 53328528777241) (lf 1859683) (lf 138550143057966) (lf 53328528777241)) (node (lf 1071952929991475342) (lf 1657386792527921200) (lf 133056611369066) (lf 1071952929991475342)) (node (lf 1679555) (lf 3244315) (lf 1679555) (lf 1679555))) (node (node (lf 11745353871) (lf 1794139) (lf 119857237147676) (lf 11745353871)) (node (lf 1400995) (lf 1071984270166999206) (lf 15033958496) (lf 1400995)) (node (lf 16308986035) (lf 133605831098546) (lf 16308986035) (lf 16308986035)) (node (lf 14564335817) (lf 3359063) (lf 14564335817) (lf 14564335817))) (node (node (lf 720660063086346376) (lf 68725718605853) (lf 128653464518686) (lf 720660063086346376)) (node (lf 127004935774343) (lf 131407546245291) (lf 1876054) (lf 127004935774343)) (node (lf 846779546229620890) (lf 2039929) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999913480043151502) (lf 3506545) (lf 999913480043151502) (lf 999913480043151502))) (node (node (lf 1288047087694594062) (lf 1843423) (lf 16644333688) (lf 1288047087694594062)) (node (lf 1053944578930204834) (lf 130307900154029) (lf 126458870415456) (lf 1053944578930204834)) (node (lf 106115557073053) (lf 745531) (lf 106115557073053) (lf 106115557073053)) (node (lf 63227757764691) (lf 13087408144) (lf 63227757764691) (lf 63227757764691)))) (node (node (node (lf 13355835527) (lf 66526963769431) (lf 123155503644696) (lf 13355835527)) (node (lf 106113677910169) (lf 860261) (lf 119859250413626) (lf 106113677910169)) (node (lf 106114751783081) (lf 132506789224625) (lf 136355548954736) (lf 106114751783081)) (node (lf 1745101) (lf 3473695) (lf 1745101) (lf 1745101))) (node (node (lf 5570224147) (lf 122610379350227) (lf 136349911810076) (lf 5570224147)) (node (lf 1417385) (lf 62129454243913) (lf 16913006716) (lf 1417385)) (node (lf 16443154611) (lf 112434676543674628493180980) (lf 16443154611) (lf 16443154611)) (node (lf 15772262603) (lf 3318163) (lf 15772262603) (lf 15772262603))) (node (node (lf 50029859676187) (lf 123709890978005) (lf 138549069316126) (lf 50029859676187)) (node (lf 15503515783) (lf 131407411765419) (lf 16643981398) (lf 15503515783)) (node (lf 102816283967642) (lf 16712106200) (lf 102816283967642) (lf 102816283967642)) (node (lf 1071978770662473870) (lf 3375481) (lf 1071978770662473870) (lf 1071978770662473870))) (node (node (lf 122606352326807) (lf 1843297) (lf 11677491246) (lf 122606352326807)) (node (lf 12685025453) (lf 9298240007367613317292) (lf 136354475212896) (lf 12685025453)) (node (lf 12953551024) (lf 139104664527037) (lf 12953551024) (lf 12953551024)) (node (lf 119860996235458) (lf 15369109520) (lf 119860996235458) (lf 119860996235458)))) (node (node (node (lf 92919001325703) (lf 136904298930389) (lf 136349643374616) (lf 92919001325703)) (node (lf 106113677893777) (lf 1941733) (lf 128655343566906) (lf 106113677893777)) (node (lf 132504104607917) (lf 1085498367650955440) (lf 138555109113976) (lf 132504104607917)) (node (lf 1630279) (lf 3522863) (lf 1630279) (lf 1630279))) (node (node (lf 47830836387863) (lf 999920078253867210) (lf 102265185058846) (lf 47830836387863)) (node (lf 1876141) (lf 136904835915945) (lf 1876163) (lf 1876141)) (node (lf 1458326) (lf 139104664576213) (lf 1458326) (lf 1458326)) (node (lf 6241787981) (lf 3514795) (lf 6241787981) (lf 6241787981))) (node (node (lf 120409073901723) (lf 139103053766861) (lf 1597603) (lf 120409073901723)) (node (lf 15637749927) (lf 1062978719843958954) (lf 15369715802) (lf 15637749927)) (node (lf 106115557187741) (lf 1024107) (lf 106115557187741) (lf 106115557187741)) (node (lf 62128917192777) (lf 3416479) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 999886538786652302) (lf 1585320401054597152) (lf 123156980039726) (lf 999886538786652302)) (node (lf 26941189349415) (lf 16175194287) (lf 16108003440) (lf 26941189349415)) (node (lf 581699) (lf 139104597409980) (lf 581699) (lf 581699)) (node (lf 14564368595) (lf 133050571571216) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 1335431) (lf 14564368533) (lf 10939990040) (lf 1335431)) (node (lf 18144022437905) (lf 1013431976714764448) (lf 131953073193006) (lf 18144022437905)) (node (lf 1071953480082866342) (lf 16040911023) (lf 131956831289446) (lf 1071953480082866342)) (node (lf 1859779) (lf 3227907) (lf 1859779) (lf 1859779))) (node (node (lf 96217938911367) (lf 136904298930329) (lf 102265050841116) (lf 96217938911367)) (node (lf 8264866511433774596240) (lf 131407277777063) (lf 1597632) (lf 8264866511433774596240)) (node (lf 1466419) (lf 134156727894226) (lf 1466419) (lf 1466419)) (node (lf 7047028807) (lf 3293509) (lf 7047028807) (lf 7047028807))) (node (node (lf 86871620378758) (lf 1810525) (lf 123155906297886) (lf 86871620378758)) (node (lf 11745435815) (lf 9150666052578913616040) (lf 16913031292) (lf 11745435815)) (node (lf 103916399648939) (lf 9150688575524852891828) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906611405) (lf 3441009) (lf 15906611405) (lf 15906611405))) (node (node (lf 121508719763613) (lf 139103053652125) (lf 15704809578) (lf 121508719763613)) (node (lf 129205167055019) (lf 132507057873101) (lf 136354072559706) (lf 129205167055019)) (node (lf 139100906021021) (lf 942139) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101206729) (lf 10939924496) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 4765048839) (lf 1540279456911376406) (lf 13087473688) (lf 4765048839)) (node (lf 53328528777233) (lf 133606435250403) (lf 12886425658) (lf 53328528777233)) (node (lf 1450033) (lf 1657386792527724592) (lf 136355146301546) (lf 1450033)) (node (lf 1745091) (lf 3359007) (lf 1745091) (lf 1745091))) (node (node (lf 783713206245908614) (lf 6241869907) (lf 123155772080156) (lf 783713206245908614)) (node (lf 1466531) (lf 1071983720075411622) (lf 15705047146) (lf 1466531)) (node (lf 1089973376486105250) (lf 2007157) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 15638077641) (lf 3424599) (lf 15638077641) (lf 15638077641))) (node (node (lf 972865490711134344) (lf 53332555702301) (lf 131951999451166) (lf 972865490711134344)) (node (lf 11745419399) (lf 130307900334251) (lf 15704342614) (lf 11745419399)) (node (lf 103366643826858) (lf 1693419988130267224) (lf 103366643826858) (lf 103366643826858)) (node (lf 1071971074081079438) (lf 3539313) (lf 1071971074081079438) (lf 1071971074081079438))) (node (node (lf 1288047087694561294) (lf 1827035) (lf 16912769148) (lf 1288047087694561294)) (node (lf 11879686315) (lf 139104396091565) (lf 128657893703776) (lf 11879686315)) (node (lf 139101174472877) (lf 2072701) (lf 139101174472877) (lf 139101174472877)) (node (lf 63228026216531) (lf 9664380944) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 11208417415) (lf 53332287348761) (lf 15369175064) (lf 11208417415)) (node (lf 106113677910161) (lf 958565) (lf 123157785346106) (lf 106113677910161)) (node (lf 106114751783057) (lf 1085498367919587536) (lf 138554572243056) (lf 106114751783057)) (node (lf 1876173) (lf 3522847) (lf 1876173) (lf 1876173))) (node (node (lf 5570256915) (lf 121510733439131) (lf 138548935098396) (lf 5570256915)) (node (lf 1482921) (lf 136905372803303) (lf 14630469699) (lf 1482921)) (node (lf 16443220149) (lf 139104933028083) (lf 16443220149) (lf 16443220149)) (node (lf 129207314784459) (lf 3375457) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 50031738740763) (lf 123709890977997) (lf 11678277678) (lf 50031738740763)) (node (lf 8486285992611741450374) (lf 1071986469458690250) (lf 16912449622) (lf 8486285992611741450374)) (node (lf 1548349) (lf 16712007896) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 3424633) (lf 1712209) (lf 1712209))) (node (node (lf 87421577519247) (lf 1585320401323098192) (lf 13087653934) (lf 87421577519247)) (node (lf 15906250925) (lf 16175194347) (lf 138553498501216) (lf 15906250925)) (node (lf 12953551008) (lf 139104664395965) (lf 12953551008) (lf 12953551008)) (node (lf 133055135768770) (lf 126453501706256) (lf 133055135768770) (lf 133055135768770)))) (node (node (node (lf 1812062219) (lf 123709622493337) (lf 138548666662936) (lf 1812062219)) (node (lf 123708011454621) (lf 2007269) (lf 131953878499386) (lf 123708011454621)) (node (lf 106114751733905) (lf 1990771) (lf 106114751733905) (lf 106114751733905)) (node (lf 15503777927) (lf 3391803) (lf 15503777927) (lf 15503777927))) (node (node (lf 87421443301511) (lf 999920078253867162) (lf 12886196254) (lf 87421443301511)) (node (lf 1876149) (lf 136905372803241) (lf 15705071722) (lf 1876149)) (node (lf 1360022) (lf 139104664576181) (lf 1360022) (lf 1360022)) (node (lf 14832738507) (lf 3539297) (lf 14832738507) (lf 14832738507))) (node (node (lf 102265185861787) (lf 139103053766813) (lf 1335382) (lf 102265185861787)) (node (lf 11879653513) (lf 1071985919098699946) (lf 126458467762266) (lf 11879653513)) (node (lf 139101174472891) (lf 1024091) (lf 139101174472891) (lf 139101174472891)) (node (lf 53331750363153) (lf 3383707) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1318945) (lf 123710025179297) (lf 11677769774) (lf 1318945)) (node (lf 1360113478899417102) (lf 16040943847) (lf 16242221170) (lf 1360113478899417102)) (node (lf 680003) (lf 139104597278908) (lf 680003) (lf 680003)) (node (lf 14832804051) (lf 136349106503696) (lf 14832804051) (lf 14832804051))))) (node (node (node (node (lf 1597575) (lf 16443482325) (lf 95667712540696) (lf 1597575)) (node (lf 53328528793625) (lf 1013431976714698912) (lf 133052584837166) (lf 53328528793625)) (node (lf 1071953480082866318) (lf 1958063) (lf 133056342933606) (lf 1071953480082866318)) (node (lf 11953940565911115726914) (lf 3482023) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10671480967) (lf 1008925627771322520) (lf 13087506460) (lf 10671480967)) (node (lf 319523) (lf 131407143526567) (lf 1572950) (lf 319523)) (node (lf 12550840499) (lf 134156727894194) (lf 12550840499) (lf 12550840499)) (node (lf 14027399367) (lf 3342661) (lf 14027399367) (lf 14027399367))) (node (node (lf 1253401) (lf 68725987057755) (lf 15369224222) (lf 1253401)) (node (lf 11342766215) (lf 131407546245347) (lf 14630469718) (lf 11342766215)) (node (lf 103916399648923) (lf 9298262528114529304756) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040730827) (lf 3457393) (lf 16040730827) (lf 16040730827))) (node (node (lf 1302559) (lf 8265136760400524181660) (lf 16107462768) (lf 1302559)) (node (lf 837765199746654370) (lf 139104127639757) (lf 138553095848026) (lf 837765199746654370)) (node (lf 106115557138589) (lf 876635) (lf 106115557138589) (lf 106115557138589)) (node (lf 16174948553) (lf 95667175669776) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 10134610055) (lf 1540278906820018198) (lf 10201251864) (lf 10134610055)) (node (lf 53328528744465) (lf 8634112179769926238370) (lf 13087752250) (lf 53328528744465)) (node (lf 62125695688721) (lf 1657386792259289136) (lf 138554169589866) (lf 62125695688721)) (node (lf 1679561) (lf 3408159) (lf 1679561) (lf 1679561))) (node (node (lf 97316511015049) (lf 6241869851) (lf 15369207836) (lf 97316511015049)) (node (lf 1859747) (lf 1908841) (lf 16107700336) (lf 1859747)) (node (lf 7852204085) (lf 68727597867123) (lf 7852204085) (lf 7852204085)) (node (lf 15638143177) (lf 3539287) (lf 15638143177) (lf 15638143177))) (node (node (lf 1269787) (lf 68725987057693) (lf 133051511095326) (lf 1269787)) (node (lf 15503581351) (lf 130307900137643) (lf 16107044950) (lf 15503581351)) (node (lf 103366643826842) (lf 1693419987324829752) (lf 103366643826842) (lf 103366643826842)) (node (lf 1071978771065159822) (lf 3309941) (lf 1071978771065159822) (lf 1071978771065159822))) (node (node (lf 88521357615255) (lf 14967070879) (lf 102266258800686) (lf 88521357615255)) (node (lf 12684992683) (lf 8855504637150434525356) (lf 131956428636256) (lf 12684992683)) (node (lf 139101174472861) (lf 8389566573) (lf 139101174472861) (lf 139101174472861)) (node (lf 102158438020455122562727954) (lf 119856431841296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)))) (node (node (node (lf 13355901063) (lf 66526426882073) (lf 128653061865496) (lf 13355901063)) (node (lf 123708011454623) (lf 1876195) (lf 15369453626) (lf 123708011454623)) (node (lf 132504104607919) (lf 1085498367919587504) (lf 136355683172466) (lf 132504104607919)) (node (lf 1876181) (lf 3326247) (lf 1876181) (lf 1876181))) (node (node (lf 116560313417877) (lf 121510733373595) (lf 10940039198) (lf 116560313417877)) (node (lf 1876137) (lf 132506789404873) (lf 14631329882) (lf 1876137)) (node (lf 12013854871) (lf 136905641320661) (lf 12013854871) (lf 12013854871)) (node (lf 15772377291) (lf 3440993) (lf 15772377291) (lf 15772377291))) (node (node (lf 85232590957988797898440714) (lf 139103322218715) (lf 12483584058) (lf 85232590957988797898440714)) (node (lf 1384489) (lf 1071986469458690218) (lf 123159932829786) (lf 1384489)) (node (lf 106115557187765) (lf 136905574121688) (lf 106115557187765) (lf 106115557187765)) (node (lf 62128917192781) (lf 3449251) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 122606218043535) (lf 1585320401323098144) (lf 11677646894) (lf 122606218043535)) (node (lf 15906349229) (lf 16175194343) (lf 15436914790) (lf 15906349229)) (node (lf 106115489988768) (lf 139104127525053) (lf 106115489988768) (lf 106115489988768)) (node (lf 1744981) (lf 128652524994576) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1171471) (lf 136903762026649) (lf 86871887822876) (lf 1171471)) (node (lf 106113677861009) (lf 57731273252903) (lf 133053390143546) (lf 106113677861009)) (node (lf 132504104607913) (lf 7852679251) (lf 132504104607913) (lf 132504104607913)) (node (lf 1035937878814244998) (lf 3350935) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 10671562903) (lf 999920078253801626) (lf 13087522846) (lf 10671562903)) (node (lf 1026919682631073954) (lf 136904835670185) (lf 16107724912) (lf 1026919682631073954)) (node (lf 11946737814) (lf 139104933028053) (lf 11946737814) (lf 11946737814)) (node (lf 15906480331) (lf 3424615) (lf 15906480331) (lf 15906480331))) (node (node (lf 119857371906203) (lf 139103322218709) (lf 14630469667) (lf 119857371906203)) (node (lf 15637815465) (lf 1941613) (lf 128657491050586) (lf 15637815465)) (node (lf 139100906021045) (lf 1024059) (lf 139100906021045) (lf 139100906021045)) (node (lf 62128917192721) (lf 83572547584016) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 18144022470681) (lf 123709890961569) (lf 15369355310) (lf 18144022470681)) (node (lf 1360113478899384334) (lf 1958123) (lf 16644874360) (lf 1360113478899384334)) (node (lf 1630403) (lf 139104060407996) (lf 1630403) (lf 1630403)) (node (lf 16443416787) (lf 138548129792016) (lf 16443416787) (lf 16443416787))))) (node (node (node (node (lf 13020446854) (lf 1540279456911474758) (lf 102264782405656) (lf 13020446854)) (node (lf 53328528793617) (lf 1013431976446263456) (lf 136351119769646) (lf 53328528793617)) (node (lf 1071953480082833550) (lf 1657386792527921232) (lf 131957099724906) (lf 1071953480082833550)) (node (lf 1646787) (lf 3547567) (lf 1646787) (lf 1646787))) (node (node (lf 11745222791) (lf 1117012018828214424) (lf 10469687324) (lf 11745222791)) (node (lf 1368227) (lf 1071984270166999238) (lf 14631305306) (lf 1368227)) (node (lf 16308936883) (lf 134156727763122) (lf 16308936883) (lf 16308936883)) (node (lf 15638012103) (lf 3277139) (lf 15638012103) (lf 15638012103))) (node (node (lf 119307817394327) (lf 53332555816989) (lf 126454441230366) (lf 119307817394327)) (node (lf 15503532199) (lf 131407546245323) (lf 15033172054) (lf 15503532199)) (node (lf 102816351084699) (lf 9298276040562678857908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1071978771065159878) (lf 3482023) (lf 1071978771065159878) (lf 1071978771065159878))) (node (node (lf 1288047087694594070) (lf 15101321435) (lf 16241680498) (lf 1288047087694594070)) (node (lf 1053937981860438178) (lf 139104127639725) (lf 15369764960) (lf 1053937981860438178)) (node (lf 139101174472885) (lf 876603) (lf 139101174472885) (lf 139101174472885)) (node (lf 1728595) (lf 102264245534736) (lf 1728595) (lf 1728595)))) (node (node (node (lf 11208351879) (lf 1777753) (lf 119856968712216) (lf 11208351879)) (node (lf 106113677910173) (lf 8929260084949279064226) (lf 12482953274) (lf 106113677910173)) (node (lf 106114751783085) (lf 132507057856689) (lf 133057014022256) (lf 106114751783085)) (node (lf 1745097) (lf 3440927) (lf 1745097) (lf 1745097))) (node (node (lf 114909770817679) (lf 6107586587) (lf 128653330300956) (lf 114909770817679)) (node (lf 1482915) (lf 66528037642343) (lf 16241918066) (lf 1482915)) (node (lf 12685058227) (lf 68727597867093) (lf 12685058227) (lf 12685058227)) (node (lf 14698520779) (lf 3244381) (lf 14698520779) (lf 14698520779))) (node (node (lf 32437673631771) (lf 105181121517887267174711324) (lf 136350046027806) (lf 32437673631771)) (node (lf 127005338427527) (lf 131407411962027) (lf 16241279062) (lf 127005338427527)) (node (lf 103366643761306) (lf 16712106216) (lf 103366643761306) (lf 103366643761306)) (node (lf 1071978771065127054) (lf 3252619) (lf 1071978771065127054) (lf 1071978771065127054))) (node (node (lf 122606352326811) (lf 1826975) (lf 12886327342) (lf 122606352326811)) (node (lf 15906218155) (lf 9298226494919463764140) (lf 133055940280416) (lf 15906218155)) (node (lf 9298010295745849426076) (lf 139104664527069) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 133605361361107) (lf 123154966773776) (lf 133605361361107) (lf 133605361361107)))) (node (node (node (lf 13356032135) (lf 66526963769369) (lf 133051108442136) (lf 13356032135)) (node (lf 106113677893785) (lf 1908965) (lf 126456320278586) (lf 106113677893785)) (node (lf 106114751766673) (lf 1085498367919390896) (lf 138554706460786) (lf 106114751766673)) (node (lf 1026937276964864194) (lf 3457327) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 1237015) (lf 120410684874907) (lf 95668115193886) (lf 1237015)) (node (lf 1482925) (lf 136904835915977) (lf 15033983072) (lf 1482925)) (node (lf 1458342) (lf 136905641320629) (lf 1458342) (lf 1458342)) (node (lf 1053962173263995074) (lf 3490145) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 120409073885339) (lf 139103053766869) (lf 1573027) (lf 120409073885339)) (node (lf 11879653543) (lf 1071986469458493610) (lf 14630559834) (lf 11879653543)) (node (lf 106115557187757) (lf 1024115) (lf 106115557187757) (lf 106115557187757)) (node (lf 62127843418129) (lf 3473785) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 999887088878010510) (lf 1585320401323032608) (lf 119858445107246) (lf 999887088878010510)) (node (lf 1433647) (lf 1974511) (lf 15705350250) (lf 1433647)) (node (lf 12953452704) (lf 139104597410012) (lf 12953452704) (lf 12953452704)) (node (lf 6241820755) (lf 131951059927056) (lf 6241820755) (lf 6241820755)))) (node (node (node (lf 25840603766799) (lf 136904298930377) (lf 10940022812) (lf 25840603766799)) (node (lf 123708011454617) (lf 1612345848116297766) (lf 136351925076026) (lf 123708011454617)) (node (lf 132504104607889) (lf 134706483585203) (lf 132504104607889) (lf 132504104607889)) (node (lf 1646665) (lf 3227973) (lf 1646665) (lf 1646665))) (node (node (lf 10268893319) (lf 990912328639266970) (lf 10603905054) (lf 10268893319)) (node (lf 1368103) (lf 8855486620552901755048) (lf 16241942642) (lf 1368103)) (node (lf 1531963) (lf 139104933028021) (lf 1531963) (lf 1531963)) (node (lf 14832771277) (lf 3285391) (lf 14832771277) (lf 14832771277))) (node (node (lf 1286173) (lf 139103322218701) (lf 14631067738) (lf 1286173)) (node (lf 1400875) (lf 68727060930667) (lf 131956025983066) (lf 1400875)) (node (lf 103916399599773) (lf 942187) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101206733) (lf 85771570872336) (lf 15101206733) (lf 15101206733))) (node (node (lf 18144022470673) (lf 123709890896033) (lf 126455514972206) (lf 18144022470673)) (node (lf 97318524510375) (lf 16040943791) (lf 16913309820) (lf 97318524510375)) (node (lf 1663171) (lf 1958111) (lf 1663171) (lf 1663171)) (node (lf 14832836821) (lf 85772107743256) (lf 14832836821) (lf 14832836821))))))
set_option maxRecDepth 65536 in
private def p1428681 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146e1f7810d08f1 0x13c21c5c3db0715 0xf4a28ec4e9055e 0xa2c153451f87aa) (w 0xf4c1ea83b48a43 0x1496157834a8a47 0x8e2293c38b0765 0xe1c1c94529836a)) (q (w 0x14ae07181088727 0xe42296c1290271 0x7421e3c397078e 0x60c169452f8332) (w 0x23413c453182fe 0xd9c248453383ba 0x14c034453586ca 0x14de055800680a7))) (q (q (w 0xc9a29cc2e10625 0x130c003453b8666 0x88c1aa453d88d6 0x14fe14b829b09fa) (w 0x12822a0c52704ed 0xe6a2a1c49106b6 0x1154003439b87b2 0x117c00343d9891a)) (q (w 0xf6402b8455896a 0x128c22b800688bf 0x118425b800688af 0x9740f1819688c3) (w 0x128e141828704be 0x65c12f81df0509 0x9a425182210436 0x97c12e81968437)))) (q (q (q (w 0xdf4079817484bb 0x6bc11e454582d6 0xe141cb454784b2 0x15260ef8196872f) (w 0x152e0bf81810471 0x153614c829b06ed 0xe3c1d5c3d50755 0xea22a8c20b0a9f)) (q (w 0x15561e8855387b6 0x65a1c3c3870731 0x36405e425984b2 0x125410d84a08733) (w 0x116c05e4557891a 0xa6c1bc445b8992 0x11ac05e45598532 0xccc1a8446b89fe))) (q (q (w 0x5c4075814a8ab7 0xcdc1cc455d82ae 0x29c1a883530536 0x1e602c80788733) (w 0x5c22afc05908a9 0xccc1924561822a 0x159613483808ac7 0xd4c09980dd0179)) (q (w 0x4da2b3c0f106a2 0x14fc2b380a70156 0x5cc0bb83490446 0x5f40ce453f813e) (w 0x159e0978136833b 0x13722b4c55100d5 0x14d629a849906d2 0xd7422681290871))))) (q (q (q (q (w 0x1a2b5c45106ae 0x11cc003456d887a 0xf1c035456f88a6 0x29c069457181fa) (w 0x554092814a81a7 0xa5c14d834e8ae7 0xe161c283c48aeb 0xf1623a8211090d)) (q (w 0x10ac279824909a9 0x3b407a82d68493 0x15e602b80a28aef 0xd2177c29905dd) (w 0x7940cb40358406 0x2b414a828e83cb 0xa3e0da81d08407 0xdda2bdc20504c9))) (q (q (w 0x95c12c457d85c2 0x15fe100834284b3 0x7ca2c0c0d70209 0x8141be458383fa) (w 0x5fc0c082408b0b 0x94014856e8b0f 0xa600b8006804b 0x7221dec3d50779)) (q (w 0xb022c4c00f002e 0xb06189831701ba 0xa042c5c1c50701 0x163e17b83808b1b) (w 0x15222c8c21f032d 0x100c00341e383c6 0xbfc14644038816 0x4cc1a3440b8606)))) (q (q (q (w 0x6fc141454986e6 0x6340c88227050e 0x164e0948150850f 0x5ca2cac157029d) (w 0xa0a2cbc17701e2 0xa322ccc2850352 0x77413c428d852a 0xee61dc83c88b37)) (q (w 0xf2617e81b5038d 0x8222cec25506f5 0x9d22cfc0670a9e 0x19a2d0c0670a4e) (w 0x4a419445a38072 0x169e07a83768b4b 0x16a6098831f0685 0x16422d5c09702e5))) (q (q (w 0x4cc0a545918432 0x149c13c45ad8262 0x16c602780668b5f 0x168c01c82130aa1) (w 0xc142c081088aa3 0x16ce094846c8b03 0xc921dbc3b9076d 0x76418343b98252)) (q (w 0x153c03541d98562 0x16bc03342b18412 0x16be08d81768a9f 0x10822dac0d701a5) (w 0x5b40b945b78102 0x16ee1b4846c8b73 0x91c24481630841 0x4a42dd45bd848a)))))) (q (q (q (q (q (w 0x16fe193826b08ee 0x54402e815908dd 0x169409482cb0296 0x1706062813a8597) (w 0xb2e23b82cb0b75 0xb2a2e1c1590b55 0x612165c26b04de 0x16dc13a43a5874a)) (q (w 0x17160b685aa8b6f 0xe0210dc09f0435 0xb2e16585c785fa 0x460e68011038d) (w 0x172618383b704e5 0x5c22e5c09f02e5 0x31c15445cd823a 0x174629380688b9f))) (q (q (w 0x114c2e9c011000d 0xd6c24445d588e6 0x176604a846e8baf 0x4dc09c801301a5) (w 0x173e15c85ce8bb7 0xe022eec1fd06a1 0x16442ee45df85e6 0x27c23745dd832e)) (q (w 0x11cc13581f08bc3 0x178e0c885c70596 0xcc41d183b10799 0xd340ea812d030a) (w 0xf440ec83070696 0x11b20ecc2af0782 0xdc1b483078a5a 0x7641ed83a90412)))) (q (q (q (w 0xd4424383c506b6 0x7bc0fc81fd08ee 0x11d42f1819703ea 0x11cc23e847b08e2) (w 0xb2c0f382dd0636 0x11e20ecc48308fe 0x171c0ec81f584d2 0xea601b852c83b3)) (q (w 0xd6c23b43c18412 0xb8424481ef07b7 0x764296c2e3032e 0x766165847d08e6) (w 0xd4a2f1c2fb0701 0xba405e45e58572 0xd440fe8337032e 0x8a40f881f90bca))) (q (q (w 0xb2c239847d08a6 0x49c19245e783b2 0xba42e780bd066e 0x11f422981ef032e) (w 0xbec14582cb08e6 0x179c23b42e983b2 0xe7c0c242e985d2 0x11cc11481f0873f)) (q (w 0x9ac23b45cf8596 0xa9c01482a88bcf 0xa617d80b10586 0xaaa2f4c1270179) (w 0x17a400380c90336 0xa40fe832505f6 0xa2c17482cb0b9e 0x114c23e847303b2))))) (q (q (q (q (w 0x6f40e085d28053 0x9ac17d81ef032e 0x11cc229802908ee 0x14b423e81d90596) (w 0xa6165847308fa 0x8e2064c33306ed 0xafa0d9c1b304a6 0x49c19341c181b2)) (q (w 0xe420241d9866e 0xba61ad85e68597 0x50c07243378b8e 0xc9c0dd857705ae) (w 0x122419980c906f2 0x114c2e3837f066e 0x11f423981970052 0xe8e1d18184866f))) (q (q (w 0xde2291c5230695 0x16da296c3270286 0x16da2bbc24304c6 0x15dc1be81630b7a) (w 0xd2c1e983d5076a 0xb5c2dd852d0656 0xabc13781b1086e 0xf141ad848906fe)) (q (w 0x7d4243848308fe 0x11cc0cb83370b8e 0x171c2f3802908fa 0xb060f082c083eb) (w 0xaec07581d90179 0x78416b8313062e 0x65c0fa82f30362 0x114c23e802908e6)))) (q (q (q (w 0x11cc0cb80290582 0x7660fa82f308fa 0x171a0fac1ff06a1 0x35c09b42c18b7e) (w 0xba61748488866f 0x7642e382c10672 0xb060d8819683b3 0xf6a1e9c1d304f1)) (q (w 0xc8c19c8489036a 0xbec014828b05a6 0x11cc23e82c103b2 0x76414582fb05a6) (w 0x155410341d98052 0x4e400981368583 0xf5617e85648673 0xa32101c1830405))) (q (q (w 0x2ac095428d815a 0x4ae0c081f08157 0xd120f8c29b0685 0x2a407243438536) (w 0x3a605480e881cb 0x7ca073c0a901cd 0xa6c1a041f38302 0xd1614d83468683)) (q (w 0xbb20dbc17f036d 0xa5c15f42ed8532 0xa5e14b82c2857f 0x151a161c29905e1) (w 0x6042c142f184d6 0xf6e14d857e868f 0x16a2205c0ad0815 0x8142a444538536))))))) (q (q (q (q (q (q (w 0xa4e14983308a5b 0x3020f6c17b03d9 0xfc2e040a5814a 0xcc613585288183) (w 0x15b2251c2690945 0xe0c0004435886a 0x6161d081848003 0xe7a000c3cf0001)) (q (w 0xefc0c24383879e 0xe7e1d883a2830b 0x1a1cac39d0729 0x2bc00340a7814e) (w 0x2b60568006815f 0x1a054c0a9000d 0x1194003439d88ce 0xe8e20f80068743))) (q (q (w 0x1a1d8c469000d 0xf8c00343bf88c6 0xe00180bc800f 0xa3205ec4590179) (w 0xa5420543cf8306 0x102e0fe845287c7 0x2b220fc29b0a59 0x12e405e40ad8306)) (q (w 0xe7625f839c817b 0xe8a1d0c4bd0741 0x13041d843a3884a 0xefe25d83be8763) (w 0x1542003c3e9000d 0xb0429243e9810a 0x12041b284768583 0xd94240442587aa)))) (q (q (q (w 0x8e4100858c88a7 0x10940f782510646 0x11cc146847d032e 0xc29b41ef87aa) (w 0x118e02e814c88b3 0x11960a680ed01cd 0xa0411380470271 0x64409481df050a)) (q (w 0x7be21281ef04a6 0x7bc113c36708d9 0xee20f7c3d50902 0xd6423684890666) (w 0xa3424081ef06ce 0x10da0f7c3d508e6 0x7f419442858bb2 0x9a40f74425864a))) (q (q (w 0x119e180838083df 0x10da234c2f50701 0x3cc17744c180d2 0x7ba177c3130632) (w 0xee20f7c26908ce 0x4ac19143138656 0x14a6001856e8633 0x10a296c0510b45)) (q (w 0x151e09c813701a2 0x164a2a4c15b06f9 0x167a232c12908ca 0xd8423b45518072) (w 0x11cc23e819704a2 0x1212128c1ef090a 0x15b60f7855586c2 0x9a4233457788ee))))) (q (q (q (q (w 0x8542f084048aff 0x16360fe837a8b07 0xb6c2c9c0ef0585 0x3c05345a985a6) (w 0xe404182b08b6f 0xd7c24045bb842a 0x16f22dfc3310b7b 0x168c026823d036a)) (q (w 0xe410483ad0726 0x79c2f08405050a 0x1ec23a85830b7e 0x7bc24282510506) (w 0x8dc2ea428384ce 0x11dc1418486850b 0x7e42df42838ada 0x65c2b684770506))) (q (q (w 0x1214128847308fa 0x3c4090428383de 0x5d2202c17702e6 0x8e22b6c11902ae) (w 0xd420e2c1c50bba 0x155423b4583867a 0x99c0e282808aab 0xdda0e2c1970432)) (q (w 0x7141c04219867a 0x11f4128857704ce 0x16a20e2c28308e6 0x4cc1be4251836a) (w 0xa0e2dc846e8267 0x65a294c47d0a51 0x1082130c26104c6 0x1ec04082638506)))) (q (q (q (w 0x148617d85208507 0xa4a2bbc28b05a5 0x4b61a5834d025a 0x7b2149c33b0649) (w 0xc6103820b0062 0xe9c0ec819f0309 0x11ec103803103ce 0x14a2018c48508e2)) (q (w 0x5cc0bb81670236 0x22c23783e50a8a 0xebc127418580f6 0xbcc29c419f8706) (w 0x7b618e852483b3 0xa4077818d0585 0xbec145857705b6 0xaac0d382a88053))) (q (q (w 0xd360ad814e849f 0x6ca1c1c54100cd 0x6ce133819103e6 0x5d41d3c0eb01cd) (w 0xb4c07082c2875f 0xad417742c385b6 0x82215ac18d05ea 0x88610782210596)) (q (w 0x164a165c129026d 0xbbe16982db0386 0xd42238c2b306a5 0x7cc11c447b8686) (w 0xb9c0b0837c8a73 0x15de17d82028a8b 0x7160c781910389 0x164e15f80b30685)))))) (q (q (q (q (q (w 0x8e215ac1a90569 0x65a2d4c1c3037a 0x4a40a645bf837e 0x173e17583788b83) (w 0x176a2e9c15702e1 0x64429c45d58252 0xafa128c25105de 0x9426045d981ba)) (q (w 0x6bc29c44c1803a 0x12142e385bc8bbb 0x179e07780e48bc3 0xde2010c0210add) (w 0x7f419845e985ce 0x840e641fd840a 0x96410c81968bd7 0x7742f583e48433))) (q (q (w 0x9460da82508bd7 0x8f22f6c3b70615 0x6d417e8331050a 0x81c260852e850b) (w 0xcc411e81e7009a 0x992103c1b505fa 0x74c2f544c1831e 0x17ae04c81728a5f)) (q (w 0x171c2f7c3590901 0x8bc03345f18912 0xd9c2d945f38412 0x1204233828d064a) (w 0x121c2f883330b8e 0xa22d9c5e108e6 0x175c23b85ef036a 0xc2014c5e10912)))) (q (q (q (w 0x74c0ea81c70332 0x14941b6832f0b92 0xecc1da85530a3e 0x11dc0da82fd055e) (w 0xc429782728063 0x120c18d82fd036a 0xd6c2f7847708fe 0x11e4244802908ea)) (q (w 0x5ca014c5b30bc2 0xc4c236403182b6 0xed428f83670a4a 0x11b4018846e838f) (w 0x71c13a807b06ce 0xe0417e8481051a 0x16cc014846708fe 0x120c2f0847908e6))) (q (q (w 0x17842ad85f08053 0x7562438029041e 0xa40ea83490789 0x7840f2402988f2) (w 0xa62c7802883ab 0xdc18341e185d2 0x9ce03d817283cb 0x1552174c39f0799)) (q (w 0xea4033430784d6 0x11b41378437045e 0xf04135847706d2 0xe4c2a9836908da) (w 0x11d413a83bb0766 0x19e135830708ee 0x83c117c55b0789 0x78418380670627))))) (q (q (q (q (w 0x78414184790052 0x11e4014826f086e 0xe4c2a982068053 0x11e413c83bb0766) (w 0xa4121828503a6 0x9ac1c0406784d6 0x15c1ae846c83c3 0x8f40da85ee840f)) (q (w 0x1084103826b0912 0x1224122824d08ee 0x81e014824308f2 0x9e2141c0e505a9) (w 0x7842aa43078a46 0xc6c17e85bc8637 0x7942cf431b890a 0x10dc115822d06d2))) (q (q (w 0x11dc1c0826f08ea 0x81a0f2c0290636 0x83c23c831b045e 0x64417641e583ca) (w 0xcbe17e8452845f 0x119a0f2c47703ca 0x7921b6c1e504d6 0xedc186439f83c2)) (q (w 0x89a186c1dd0b36 0x3d417682f1028a 0x12041bb837b064a 0x72411b8464844f) (w 0x79c16080210332 0x166c0e983e50b4a 0xd9c0e3846d04f2 0x89c1958333090e)))) (q (q (q (w 0x120414682f70906 0x11fc1898067073e 0x794135847506da 0x11e423982070636) (w 0x98a010c0290486 0x8403d8207030a 0x8623c80290486 0xa601c81eb0561)) (q (w 0x17ba033c5650041 0x616244806705fa 0x71e23b832f00cd 0x10dc01b802500f1) (w 0x16940f382210412 0xd9c1e8846d0aa6 0x120c113832b0a4a 0xc0417b847f051a))) (q (q (w 0x87c243847500ce 0x83c240831b03de 0x71c12a8281050a 0x71413481e3030a) (w 0x8623e84730042 0x8ea012c1df0b21 0x16c11e406780b6 0x1e6079837880b7)) (q (w 0xd3c0c2c2010685 0x7742f6859a838b 0x77e0558136838f 0x4dc09c80130085) (w 0x7ae06b81de83cb 0x10120f7c1f90255 0x12c03b80db005a 0x1de00980a6805b)))))))) (q (q (q (q (q (q (q (w 0x53a06dc0590481 0x7e4191420780ae 0x4bc1bd41f98402 0x88601c8568825f) (w 0x5ca096c2e90259 0x144034416582ca 0x124c09484ee844f 0x107211bc35d06ae)) (q (w 0x96411d42638116 0xd4c2c98350850b 0x8f40fd85be851b 0xbe408242b18482) (w 0xba62e384ea8583 0xb4e16d85e705a5 0x7440e681a50561 0x7360e18264834b))) (q (q (w 0x13f2158c37b06f2 0x4642e942f98aea 0xb4e17982d28627 0x14da18dc333069d) (w 0xcbe09d81370082 0xa121b6c0f305d9 0x161c0c782570b1a 0xa16100822484af)) (q (w 0xe720cec1a70339 0x43c0d3c4fb0006 0x43c22c439f8222 0xc1ec43b58222) (w 0x16dc08143b7892a 0xc21a4105820a 0x8140f843c1888a 0x8c05743c586f2)))) (q (q (q (w 0xb9c1e285448047 0x7ec09543c582c2 0xf362c281f083f7 0xd02095c4250255) (w 0x91c2194341879a 0x85c20743cd848a 0xb3c1e743d189c6 0x10a412684e487b3)) (q (w 0x3bc2a4424d879a 0x1086199837887cb 0x6402580350091 0x5540b940198076) (w 0xee0e182ec806b 0xb6a024c2ff0a55 0x934124404b81c6 0xde401d837a8387))) (q (q (w 0x3400981068077 0x4ec09b853706fe 0x97412c82648493 0x9361028261037e) (w 0xd3c1a881ad0381 0x63c0e0835284bb 0x70612e83430402 0x81a100c2af0611)) (q (w 0x56c0b8420782c6 0x11341b0844084c3 0xb84099857c886f 0xde4126837c8267) (w 0x114e02b823a849b 0x10d2232c19b0869 0xa2c17d82ab01a2 0xdfc0e5428b88ca))))) (q (q (q (q (w 0x29c09b41c98392 0x101a155c5370397 0xbe217dc49f042a 0x1042232c4e70422) (w 0x13c2236c211042a 0x106623684190426 0x134426382170819 0x4440bb42178832)) (q (w 0x4c418f80aa88db 0xafc18882c0863f 0xc141c042c18356 0x43c0b581708623) (w 0x47408c83c088df 0x67416081ce88e7 0xb060c183e2833b 0x16ba0b2c09702c9))) (q (q (w 0x9ac2e343e3813a 0x1f603e852c88ef 0x95a1e2c0b70789 0x15d412e4257832a) (w 0x66059801884bb 0x692128c2fd04a1 0xc140ce41a584d6 0xf2613583c8833b)) (q (w 0x94222cc0bd08b1 0x16040ce425184d6 0x11f611a81b6833b 0xc9621283450649) (w 0x4ea1a2c16702e1 0x2f40534425801a 0xaa4127829688ff 0xa5e04785b8849f)))) (q (q (q (w 0x4da154c2b3069d 0x4c409c44818a6e 0xc1d84483869e 0x11c021448789fa) (w 0x2dc07385728913 0x13460948462892b 0x148e19280c7079d 0x14ae17583410b9d)) (q (w 0x14b62ea80d70595 0x13f427d832d09fd 0xa5400180ac8a5f 0x155609284588a8b) (w 0x5c2087c10f0ba5 0x1740a745698222 0x160618285648afb 0xb0a2c2c1dd0bd9))) (q (q (w 0xb0e0c1817f0312 0x46c08b80350781 0x57c2aa458d82ee 0xb620afc151029e) (w 0x155216cc2d70aee 0x52a2bbc1170236 0x157407345938252 0xb2c00981388b67)) (q (w 0x155409c45b78252 0x16f600980c50b73 0x1722dfc34106f1 0x164c1e245c984aa) (w 0x7c2070c15701c2 0x8be01d85bf045e 0x15f21e2c5a905d9 0xcf40fa45cf846a)))))) (q (q (q (q (q (w 0xb6e16d82ec83eb 0xd4a007c00f0849 0x10a0d4c1ab0352 0x4941a141ab8446) (w 0x31421a43438252 0x8bc07985be884b 0x175e08683e0886b 0xf022f0c0cd026d)) (q (w 0x1552212c155084a 0x179e09c813b018e 0x109609b81570849 0xaec0e2c1c506a5) (w 0x10940ad856a8bdb 0x104c0018402884b 0x169e2d3837a8807 0x13de27b8003077d))) (q (q (w 0xc922f7c0030151 0x13c21445f18a8a 0xd3a2fac06900a6 0xc3e0b88379061e) (w 0xc08c80bd0395 0xc3c14d833f08b2 0xc3e0b881190b9a 0x11640e5c0030395)) (q (w 0x2f41a482f90bef 0x17e6187816702d6 0xbdc18a8371069d 0x17e415d811d061e) (w 0xc3e0ad814a8577 0xc561b1835f0931 0x1a2fcc00308c1 0xf722fdc3a30116)))) (q (q (q (w 0x123a045c08b0112 0x17f620384390072 0x20e041808507dd 0x5ca2fcc4e70bf1) (w 0x24c0ba45ff82ce 0x4dc03b81388c03 0xb0416780e680ef 0x180e00f80688583)) (q (w 0x412302c01f087d 0x88c1a8410581c6 0x181e02681a48447 0xb8e17181b105ad) (w 0x1772095c12b0651 0x646133819104a6 0xdea129c3670995 0x5ac22d43298666))) (q (q (w 0xbcc18b45dd82ce 0xf1c07d431785c2 0x3ac07982d6878f 0x97409881c085af) (w 0xc9c11881fa8c13 0x17620fdc1270676 0x8c62ad831b035a 0x77a193c1270525)) (q (w 0xb1c29c45d98186 0x4542ed4539867a 0x46c2ee460b8566 0x1776252817302ee) (w 0x18361ac835b09b9 0x129a307c35709c1 0x12c6258826b06b6 0x6000838900a9))))) (q (q (q (q (w 0x143202ac0ef029d 0x9ac26a438986be 0x5e40bd820c8c23 0x7c13583ec82f3) (w 0x836115859e82f7 0x1422115c35b0c1d 0x1652307c35906ae 0x2f2309c5d301d6)) (q (w 0x174053814d02aa 0x11c01f835301b2 0x25c09c81370aba 0xd8428b40a78122) (w 0x9ac115c22b09ca 0xe7230bc1290c2b 0xfc1cc853d06ae 0x4e409b855d008e))) (q (q (w 0x115230cc4b10c2e 0x1442d0461b86b6 0x1464272821100a3 0x9ac0e1861b0866) (w 0x185c09c8037007e 0x12c404b807b0c32 0x52c01f80a88387 0x109421e856b0272)) (q (w 0x70e25880910386 0x1182219c23709e5 0x70c2198139007e 0xd0e10283428387) (w 0x8921c4c3890a2d 0xd441a781ff035a 0x6c00480008963 0x1ac104820b0066)))) (q (q (q (w 0xecc1c985530b46 0x17ba000c0390776 0x7342104009817a 0xd94284401b8652) (w 0xd84226403386c2 0x10861b084ae839b 0x142a28bc3610739 0x129a2d0c51105c2)) (q (w 0x91c02844218842 0x17be073814a80a3 0xdfc2a2800905a9 0x1560b080548c33) (w 0x15411f82cd01cd 0xdec0a6837d0816 0x81c12d816300ae 0x654132854c80ab))) (q (q (w 0xd7c2d041638326 0x91426f41938a2a 0x9141f641958a26 0x135c0cf420787fa) (w 0x2402e8150833f 0xb3602685c0847f 0xc6c10782ad0619 0xd7427243fd8ab6)) (q (w 0x153606381de8a27 0x4aa2d0c369094d 0x170609485b7015a 0xa9e0c1817d054d) (w 0x6a106c22d0419 0x17ca00dc55b043a 0xeec1d983930aa6 0x8b41068274845b))))))) (q (q (q (q (q (q (w 0x13741af84e0841b 0x15542ed40338066 0x13761b084ce845b 0x145c22a45f3898a) (w 0x116411f44558b82 0x145e0018006847f 0x77a30dc13108b1 0x18761a9855b01b2)) (q (w 0x2a2289c3690a25 0x110230fc14b0672 0x1432310c26b04de 0x139630684e506ca) (w 0xe8a1b2c3650891 0x96c1be40038006 0xb5407682828747 0x7bc19140ed86fe))) (q (q (w 0x60c0bf82d283df 0x1836135842085a7 0x129c1b485c10915 0x7ba306c26b0c1a) (w 0x220f7c55b0666 0xd9c27b462381d6 0xd9c28444f7876e 0x116218ac315093a)) (q (w 0x56c2ac822f023a 0x133c1af84ca845f 0x14260b5852a8997 0x14ae0b581670a89) (w 0x91e1238541044d 0x15060b5816709ed 0x142e24f83670a15 0x189622483670871)))) (q (q (q (w 0x189e040808707bd 0x12622ebc5d70895 0xd64250462986ba 0x11642f844a186ce) (w 0x17de05e85f68be3 0x7ee19d81fb06f5 0x18ae05980b70241 0x98e313826307c1)) (q (w 0x150a316c0d70275 0x2042d845138a26 0x10e41b484408a87 0xf9c02783de8b63) (w 0x113c108830c8c5f 0x175c22583e1087e 0x3b629580ec8c63 0x59413280e505c5))) (q (q (w 0x75418b81190c32 0xdf41bc82050536 0x9ac1bf82e101da 0x6c42bd40e585a6) (w 0x3cc16b837d06f2 0x5cc0b8809d0242 0x1882076c26b06fe 0x8fa0eac26f06ca)) (q (w 0x1362102c0350ada 0x11ac2f8823f86b6 0x7c12342d38456 0x131426682d783ba) (w 0xb8e1f58427087e 0xd9603d809d0386 0x18821fec10d07f9 0x9820e6c26f039a))))) (q (q (q (q (w 0x70c0b74427823a 0x25e0bb8171012e 0x9ac2d885c10399 0x59c2fb456d84de) (w 0x39429a457b82d6 0x1152072c60d04d6 0x46407285b9007e 0x17140b1857b02e2)) (q (w 0xca072c60d04d6 0x164c29a401b8036 0x15ec1bc801b0682 0x3ac31585c502c6) (w 0x5c409080f301da 0x15ec0b9809d01ca 0x183413585c502c6 0x39617184748037))) (q (q (w 0xc5c00f81d3048d 0xda429a83e70846 0xecc1e9831681db 0x8442fa838b0a6a) (w 0x3b424884e302f6 0x9ac2e282630ada 0x3b613082bb04de 0x91e2628369091d)) (q (w 0x474010826101da 0x183400d83e304d6 0xf9c1fe849a81db 0xb8e1b08369093a) (w 0xc5e2cd85270be9 0x124426f83ed02f6 0x2cc30e820f05c6 0x11c09d42e384c6)))) (q (q (q (w 0x37406b835307a7 0xb8c0ad826102e6 0x126a171c3e30b8a 0xda41f3842305ae) (w 0x5ec108831685af 0x124426f84e307da 0x9bc131826b05ae 0x9ac2b682e308aa)) (q (w 0x9bc2e283e30182 0x84076860d0036 0xf8c13180ed01ca 0x1714137826b0036) (w 0xda424940e58c1a 0x1202076c11d04c2 0x13b428d80fd017e 0x89c1c8839701da))) (q (q (w 0x10ac13584d500fe 0xf8c1f7801f0b8a 0x183423c826f0886 0x6c06080e5096e) (w 0x1fe0e182048037 0x306235823f0bed 0x3960b285ab02d2 0x29a076c26b0a25)) (q (w 0x3b410283130aaa 0x9ac13780e50aea 0x2ec05c82d2814f 0xd6c269407f80fe) (w 0x144c03f8165898a 0x183413780e5014e 0x144a03fc26b0036 0x123a053c26b0036)))))) (q (q (q (q (q (w 0x3020b4c4d306ba 0x5dc01a8405022e 0x39403f80a706ca 0x9bc00d860d04d6) (w 0x4dc30b851280ff 0x2c4059809701ae 0x9ac03f816504d6 0x13ca03fc01b0c1a)) (q (w 0x1fc13584d506b6 0xdea00dc01b0042 0x127203fc33f0962 0x102204bc36106d2) (w 0xda420340a7810a 0xd8c27040c1881e 0xca204bc0970922 0x105a072c3330962))) (q (q (w 0x8320b2c40f06c2 0x12940e1c0390426 0x129c21d8409014e 0x9ac13880f70036) (w 0x1ac2938532840b 0x70c0bd83ed09be 0x89e13585f30426 0x9ac11380390be5)) (q (w 0x9c407b801b01ca 0x5cc072809902ca 0x9c407b801b0576 0x1772113c16d04d6) (w 0x173422d423f8132 0xdf41bd82eb0676 0x9d42998243099a 0x1a4166848e85a7)))) (q (q (q (w 0xb4c1dd839300a6 0x14e11f83eb003e 0x76c0dc81f7033d 0xe2c1d9827904ea) (w 0x5ec1f685bb00d6 0x138c2f584b30072 0x14a0cfc05f0386 0x131426e84c502da)) (q (w 0x85c0b6836b033e 0x14e13880f70036 0x85c10683a90181 0x3dc00d840d081e) (w 0x89c029816504e2 0x9ac13880f70036 0x5b407281cc80a7 0xa2c0ea40e584e2))) (q (q (w 0x112c31882af088e 0x7ec239419f889e 0x5b42f5819f02e2 0x3dc00d805301ca) (w 0x9cc02981cd04e2 0xda426d405382da 0xc6c0ef40e5892e 0x17da063c0c70572)) (q (w 0x28c08d811700fe 0x10c203fc17102e6 0x392028c4e300a2 0x76429084df055e) (w 0x7dc125812d055a 0x25c29a836304ea 0xecc0cc81a103a6 0xfa42a785510a3e))))) (q (q (q (q (w 0x150c027838f0716 0x12cc26b84290922 0xdac06080510386 0x14401c80c080a3) (w 0x1461388217048e 0x5cc051857708c5 0x1440ad812d82e2 0xc22028c27102c6)) (q (w 0xb7414f814101f2 0xddc15681230512 0xc6c29d84b10646 0xe6c1de83850666) (w 0xe3c1c8809703ce 0x13c2a18551071a 0x70c214849109be 0x9c407b801b0182))) (q (q (w 0xda420740f984d6 0x39407c85fd0072 0x9ac13880f70036 0x1874063820f048e) (w 0x54c0ad81670af6 0x14c02882bb02c6 0x9c407b801b04d6 0x3dc00d805100fe)) (q (w 0x9c4135805302c6 0x73421284d080a3 0x9ac02980510b62 0x21404083fe80a3) (w 0x1004044841c80ff 0x6c029805100fe 0x28a028c27101ee 0x14e0b98171023e)))) (q (q (q (w 0x1802028c0510409 0x1c4316407f822e 0x145a044c17302e2 0x2341ef40c787e2) (w 0x1fa045c08b07fe 0x9bc028407f82d6 0x39600f806a80a3 0x15d408c861b0c15)) (q (w 0x65207cc35106a6 0x9d413582070b36 0x48e2aa861e823f 0x84c04c811f0232) (w 0x12d420784c5025a 0x5c40b9827109b2 0x13fc26181228283 0x83c07c82168247))) (q (q (w 0x464091824504ea 0x134a07cc17104e2 0x47c1ad841b0426 0x3b4135814101f2) (w 0x3e613880f70036 0x4b413a84650991 0x50407c8099079a 0x3dc00d817304d6)) (q (w 0x1aa07cc0ed04e2 0x4b401c809902f6 0x188426c840f098a 0x9ac0b980f70036) (w 0x48e09281e4823f 0x100c1f8803901c9 0x46422d85f708e6 0x168c00f83dc81cb))))))))) (q (q (q (q (q (q (q (q (w 0x180c21f411980d2 0x4642b5414187d6 0x1574309804d0282 0x6c09180e50242) (w 0x1322072c27101ee 0x1114209842d00fa 0x47c0728099025a 0x6c0b9817104d6)) (q (w 0xeec1c9827101ee 0x185203ec0ed01f2 0x1f40b880d70596 0x13ea03ec27301da) (w 0x151414d83b906ae 0x5540ab85f708d6 0x3b204cc07d01da 0x712072c07d02b2))) (q (q (w 0x2cc06b80dd0596 0x16dc021813881f3 0x9ac11581198252 0x3dc00d80e502de) (w 0x2c4059807d04e2 0x234200407d8132 0x2141ee4087810e 0x1f2043c08707c2)) (q (w 0x159c0ef407d84de 0x14403e8204811b 0x151c2ed405184de 0x26617c845880fb) (w 0x11dc072c4a10c51 0x8f4008845e823f 0x8a41ae80e5036a 0x4b61ae84228247)))) (q (q (q (w 0x48e09682f70245 0x82402681e70475 0xeec1c980390b46 0x4b613c83b30aa6) (w 0x6d417e80110a79 0x4b40e984a10a1a 0x740d24011810a 0x1ac0da82fd009a)) (q (w 0x12841c9850d0b46 0x4412182750776 0x130c22880850072 0x17aa08fc11f09fe) (w 0x11642b1414182da 0xca42d381670a56 0xaf411241538666 0x56618d855b03f2))) (q (q (w 0x7e203ec12900f9 0x6b419482250a56 0xccc18d855b0962 0x171c08f84e4832b) (w 0xc5208fc21300a2 0x28a0cfc09708ee 0x5c408b80f30746 0x150427b81a182e6)) (q (w 0xc9c29a804504e2 0xe042e38301079e 0x142208fc051023e 0xb8414141a5816e) (w 0x11a40d2820305e6 0x47e08f819e8373 0x1f607b804500fa 0x163a0e6c60f0711))))) (q (q (q (q (w 0x171c0e641d580a2 0x1f40edc05103b3 0xb0412183e480fb 0x79c1d985a504ea) (w 0x1342d185510716 0x4a41c08593029a 0x7960ad8213010a 0x56c2ac81a10459)) (q (w 0x119c138804503ef 0x14408f807d01ee 0x5cc030805283f7 0x53400484950266) (w 0xaec0d285550296 0xca029c15b0ab2 0x7940fd81338b8e 0x1f6028811f00fa))) (q (q (w 0x4dc09c80c50085 0x90419082ee818b 0x74c1e4411f847a 0x1341f4854f0332) (w 0x6d417e80c5023e 0xe41098085008a 0x394286411f8b1e 0x14408f80e58942)) (q (w 0x4208fc51300fa 0x17c09681d30246 0x5dc0b8816f00c6 0x84c0428051023a) (w 0x4603e80b10166 0x18e059854d0405 0x18c00882510629 0x46289807d023e)))) (q (q (q (w 0x28c12d83c506f9 0x5c401d811b063e 0xdda031c0b102e6 0xecc17682750486) (w 0x824026855305e2 0x47e0f3840b0b3e 0x47c191837300cd 0x3140ac806302da)) (q (w 0x171c18082f7079e 0x84c042804504e2 0xe0403e80b10072 0x14d2008c01100a2) (w 0x67c02880110b8e 0x4402281188023 0x66c007828e80c7 0x94410185e70086))) (q (q (w 0x73405a80b105fa 0x18c11580450b1e 0x18e008807d00a2 0x96c229825703e5) (w 0x42cd40c580ae 0xfb422e84b309be 0x28c02f81c3018a 0x9840b9811b023a)) (q (w 0x4fc031815b03ca 0x9c4109807d0022 0x6042804500a2 0x148c09b401182d2) (w 0xa941e7405f8166 0x11408c801080c7 0x1f602884668023 0x8b2042c4830389)))))) (q (q (q (q (q (w 0x48e2ba811f8626 0xafc0c781ad08f5 0x4b62ed8125038a 0x17b2008c01103b5) (w 0x8ec115413f8166 0x5be129848e82d3 0x63e030823300b9 0x652029c42700a5)) (q (w 0x6820cdc31b0572 0x1e401d419f82d6 0x1442e3816e8077 0x5ac2f440798002) (w 0x696199825c8343 0x5ac17383410341 0x2ae05585da8343 0xd4419f81df01b2))) (q (q (w 0x63c0ba41ad86a6 0x5d607780eb0a92 0xc041e780e70b4a 0x4a42c9814d0b8e) (w 0x56c02880f70702 0x1552008c01100f2 0x98409c813b01ae 0x132a03cc15b0ab2)) (q (w 0x400880510b8e 0x1442e386248003 0x52a0c7c0010023 0x4a42db84250152) (w 0xd5c22640a9887a 0x40c780a908a2 0x48e09f8122838b 0x7dc08d80c50145)))) (q (q (q (w 0x5cc13083610882 0x9c4054844d02b6 0x7de23b805c83cb 0x63c0e2805103c9) (w 0x403e80f7008a 0x16940ba814c8003 0x1160ad81290b26 0x13c00f85d10b35)) (q (w 0x13e24c842f07ea 0x171a0bac0f30241 0x5c069418f80a2 0x7160f58176802f) (w 0x8e20f2c18f01c9 0x35c09b82c7063e 0x1054090837b06fa 0x3041b3819f04b6))) (q (q (w 0x14413880f70702 0x5040b881d5080e 0x40f2816d0b56 0x63c1b384148183) (w 0x5da0cfc001080e 0x156c11881a507a6 0x60412c815283d7 0xa8410e83230632)) (q (w 0xccc0f582b9056e 0x142a0a9c31b0ab6 0xbe417b81530b8e 0x7940288381033e) (w 0x5dc08d854083d7 0x13c0fdc09d02e6 0x30410883670a0e 0x7540f581e5033e))))) (q (q (q (q (w 0x13e0c7816f031e 0xf9a102c10d0619 0xabc108820503f6 0x13c24d8497091e) (w 0x7540f581e5033e 0xa027c18f00fa 0x165c21681670236 0x204313817302ee)) (q (w 0x3040f2804f00f6 0xe02001c18f062a 0x42027c2bb02a6 0xd5c20b40038006) (w 0xc000841b0232 0x11c1a983b08023 0x14b409c80d902ee 0x4a416585b70baa))) (q (q (w 0xc008807d01ee 0xd1c1a181688103 0x4ec0a2804706a2 0x7040b88177026e) (w 0x48c09680b301f2 0xc02880f70aea 0x14641ab85148183 0x1f400880810182)) (q (w 0x125415283248023 0x178c09482cb0702 0x3061af83be8103 0x4a42ea85c700bd) (w 0x441a4805101ee 0x460ed800300fa 0x17e0d3835708d5 0xa94149855d0011)))) (q (q (q (w 0x4a416585930a5a 0x9840ad85590702 0x1524030834c8247 0x14c090817501d6) (w 0x5cc05182610246 0x3140b2405382b6 0xc008815b00a2 0x14c06b82cb0002)) (q (w 0x14413880f70146 0x440ad817304c2 0x156408f40538006 0x7741d040c582b6) (w 0xdc01f8383000e 0x140d4824c800f 0x1c09d80d30b12 0xd34121804d0b9e))) (q (q (w 0x5d407585490b7e 0x1f4062862b0242 0x156402880f70246 0x56c0b9807b04c2) (w 0xc00880530b86 0xd4c2e38434800f 0x56c0b98079008e 0xb2c06e80b10166)) (q (w 0x474028805301ae 0x440018261000e 0x5340fb8494800f 0x45c08d85770806) (w 0x5cc0038141013a 0x156400080f704c2 0x1e008800302b6 0x312029c09d0b19))))))) (q (q (q (q (q (q (w 0x3161308469023a 0xb6408bc35f0891 0x3ac2a4834d0b9e 0x56c22683c102ea) (w 0x11c03c411b8c56 0x4760ad817306a6 0x47422782af0c61 0x111c08d80b101ba)) (q (w 0x98c062844b00fa 0x14c00882610b86 0xc00384010152 0x602880f70002) (w 0xe1128187065d 0xa3a003c1bb08f9 0x56c2a0401184d6 0x1f605b81a080a7))) (q (q (w 0x702054c2bb027d 0x15d430440b78aea 0x4617e80108237 0xcd411281870555) (w 0x16dc1cc846704ba 0x4a40a681570596 0x2041ec8324823b 0x5440aa8381023a)) (q (w 0x24409c806d029a 0x7540ec811d8252 0x9c4028800103ca 0x64202411f81ee) (w 0x5da00cc08b0bf6 0x3dc0ed84670a5a 0x22e08f81e500a2 0x8bc2df82c90701)))) (q (q (q (w 0xd340a680eb024a 0x47e045815b00a2 0x3cc073822f0295 0x4860ad84950b7e) (w 0x1b409080e100f1 0x98400080f7023e 0xcf400140e18116 0x35c06e834f06a6)) (q (w 0x15641a686130012 0xe130809102b6 0x6ec0df85890a6d 0xdf40fa82650312) (w 0x1e409d813901e6 0x18ac001806d00b2 0x3dc13080e10576 0x22c0ad805104e2))) (q (q (w 0x5cc0008093011e 0x10d2001c08b02b6 0xc18a40098c56 0x434157830c8007) (w 0x125c24f83e7011f 0xf401640e18936 0xb60bb820f042e 0xe02885c70005)) (q (w 0xf60b3862b02e1 0x4f409582cf00c5 0x164c0a6806d00b2 0x140202cc15b0252) (w 0x142c1fa8507011e 0x1ec031c0e106ce 0x1441c080590126 0x24410b808b0006))))) (q (q (q (q (w 0x14423382710002 0x23e02885c703aa 0x56406482c5079d 0x66c19981950962) (w 0x9c4048808f0193 0x22c00183810002 0xebc2c9408f80a2 0x23c03180e182b6)) (q (w 0x119c07b808b0006 0xc9c27b406380a2 0xa5c00c410d879e 0x23c138802d00c6) (w 0x3dc02880010116 0x119c086401983aa 0x38400c807f0b5e 0x144001800101ee))) (q (q (w 0x1442e3808b011e 0x54c0cd82308003 0x415d857502ee 0x9c40018381011e) (w 0xba2000c08b00a2 0xf5c1c2820105be 0x13c428e84e90696 0xcb407b851b08ce)) (q (w 0x13bc04984f109e6 0x404884c70832 0x25400084ed012a 0x661ae84928007) (w 0x13cc07b8003023a 0x13ba001c001012a 0xa016c4f306ae 0x1b40a740038b1e)))) (q (q (q (w 0x2407982c900f2 0xf40ad85bf04c2 0x124a004c3810126 0x3dc004806386c6) (w 0x26000809509de 0x177c03fc35f09d5 0x25427780030012 0xd9c17440098002)) (q (w 0xe0402c808f8926 0x404a80030012 0x26000802c8007 0x2600483d50399) (w 0x13cc1ae81190925 0xb600080090006 0x2fc276851b0ae1 0x4e409b858f006e))) (q (q (w 0x2741f7801f046e 0x3dc22184f3005a 0xb6001807b0002 0xc9401bc57f079d) (w 0xf5407284950252 0xb6004802d01ee 0x166195859d0881 0x24600181170899)) (q (w 0x112c2df82dd0401 0x113c07b803d0bae 0x164292409382b6 0x24c1e1851f06c2) (w 0x178c22385df0896 0x110c050844f02b6 0x10e202cc44d0002 0xb4048805906c6)))))) (q (q (q (q (q (w 0x110c04f8401042a 0x113421f844f0002 0xdc02240598006 0x3dc0ad859301ce) (w 0x16431280010886 0x110c1ea8003005a 0x13ba01bc0030002 0x166000804580fe)) (q (w 0xd1c140858b0471 0x56c12a859d07b6 0x16407b8033092a 0xd3203fc315005a) (w 0x3ec03480df009a 0xc241e583870726 0x13b42df851d05ba 0x984062810b0c56))) (q (q (w 0x407b83ef003e 0x1a6016815b00f6 0x6641e4802f0021 0x6d430385a28023) (w 0x741d6839305fa 0x135400882210416 0x85c208803906c2 0x1ec2f18069013a)) (q (w 0x12dc273807f006e 0x18c00084ef098e 0xfda008c00109de 0xfe41fd83f303da) (w 0x3ec0858260803b 0xc741a5402f81be 0x18e18485110a1e 0xc2c1ca81d70749)))) (q (q (q (w 0x141428180a503d2 0x18c14881a3053a 0x884104801d0016 0x5e41c883850a3e) (w 0xe4035838f0756 0x74c12a82808017 0x64c1b0830b09c6 0x2c10782150a2a)) (q (w 0x354130810b01fa 0xe5c017830f0aaa 0xe40358391070a 0xf42df82dd0ab2) (w 0x7c2005c15b01ee 0xfb200ec59d03fa 0x2c00f83f906c2 0xf400e85f302ca))) (q (q (w 0x3dc0ad85e30bbe 0x1fc03e803700f6 0x4404f80a1005a 0xfe41b183e68017) (w 0x125c0f68208803b 0xd8c17d849f0936 0x16ec0f38330805f 0x147c1d5802f0a2a)) (q (w 0x25c01c806b071e 0x105c1b18406805f 0x18c00f802e80c7 0x7604b8255003a) (w 0x742678363091d 0x27c00581b90bc6 0x3dc03f80110142 0x2e01b802d00f6))))) (q (q (q (q (w 0x56c09485b30b25 0x761b384928023 0x2c07b84eb0022 0x462e38001005a) (w 0x39c07785c90a91 0x56c0948593029a 0x16ec3178550805f 0x10541b3840680c7)) (q (w 0x18c00f862e80d3 0x19a031c2150aa2 0x954034806303ce 0xbc0b785350a16) (w 0x28404f83d501ee 0xdc00580110136 0xe016800300f6 0x472005c5c700b1))) (q (q (w 0xe6402381190b1e 0x4a416581390aba 0x2c07b84f30032 0xe02008c0010006) (w 0x2c008804f0192 0x732005c0030aea 0x1522008c22b08ee 0xcc12a819106da)) (q (w 0x4415d83d504c2 0x86200cc0030016 0xc5404b81b30a96 0x9f406b817106e2) (w 0x6b4055825d043e 0xf42ba801903be 0x2c05080030576 0x2a008c0f70022)))) (q (q (q (w 0x392008c0110afe 0x25400881190b8e 0x66001800b0a7e 0x8f40f3804d0aa1) (w 0x1a429a816f0b52 0xb617681bd0c4a 0x1644017c1810645 0x3d401682e5058a)) (q (w 0x83c13e83770652 0xaec1c0855b0666 0x1ec00881190032 0x254001853f0aea) (w 0x2e0b980038016 0x3e405e80990395 0x3c42ba834902aa 0x5cc0ad81c48023))) (q (q (w 0x6600180090bfe 0x641db8363034d 0x17fc0b9815b02d6 0x14b2004c0030012) (w 0x7427540198102 0x2400c80e4803b 0xc0bb85c701ee 0x95420f83188033)) (q (w 0xa1c0fc81970b32 0x12342ab802d8946 0x86c016403786d6 0xf3c01b83670976) (w 0x7405a846702b6 0x640b9815b0012 0x2a001c0010006 0x171c00c800300a6)))))))) (q (q (q (q (q (q (q (w 0x2618880208007 0xc0c12740038006 0x2cc2ec400b819a 0xb619b85da8033) (w 0x116c24382110bf1 0x4dc07f814a806f 0x29c21d403d8aaa 0x13e18281d0809b)) (q (w 0x14e255835f095d 0x40a02cc5a10915 0x4c409740638186 0x5fc0d7859080cf) (w 0x1044041844280d3 0x634260407d810e 0x2060ad856080ff 0x262017c183005d))) (q (q (w 0x18141f54083824e 0x246071857c810f 0x1aa02bc05702bd 0xa035c01f078e) (w 0x644019409386a6 0x32c02440998362 0x14602884a88093 0x73c0e482fd000d)) (q (w 0xbd4153400784fe 0xf40b8409d8566 0x55401ec10f0ad2 0x77413b40a58176) (w 0x5742d683788157 0x2d606583a08167 0x341d040bb8276 0xed425640bb8176)))) (q (q (q (w 0x13e40838137024a 0xc1405a80bb097a 0x29e05384a8816b 0xdbc12d859d0145) (w 0x440bb40bb86ea 0x174c073401182e6 0x4ca05ec14f074e 0x401040bf84d2)) (q (w 0x12fc04b8105018b 0xcc05f84ef05fa 0xe7c24240c98842 0x2fc27780010ae6) (w 0x32604b84210192 0x108406480e30189 0x2fc2778033012e 0x1ec0188420817f))) (q (q (w 0x2aa018c0970456 0x90c16e84d50b0a 0xfb403380b30b96 0x137c0858113076a) (w 0x56c1878081020a 0x38c17f84b509b2 0x8ac04b80310842 0xc601980bf06c2)) (q (w 0xd8425a810b0209 0x25c01982ff017e 0x7fc1aa83d08103 0xac403f82bf038e) (w 0x157c04a80cf09aa 0x18403d84df02b6 0x44c1f681110122 0xd3403380610b5a))))) (q (q (q (q (w 0x2cc16e8115006a 0x41418784d9076a 0x38c25a82ff02b6 0x424011805c80ff) (w 0xd4033806100fe 0xd341878105076a 0x38c01880810842 0xcc115809705fe)) (q (w 0x2fc1b084b509b2 0xc601c84c48047 0x19401986210b8d 0x1aa019c0bf06c2) (w 0x2840b283ed0062 0x1ec00084d5013e 0x37c13081730216 0x8c01080bf06c2))) (q (q (w 0x25c0ad8033086e 0xcc02e40318456 0x8ac0ad8031029e 0x26c0b94031812e) (w 0x426a803102b6 0x25c11580230042 0x8e21080bf06c2 0x14da018c2230085)) (q (w 0xaf4130828d0316 0x4a405485e501ba 0xaa019c353001a 0x174c087802b8aee) (w 0x494019803588b2 0xd2019c575001a 0xd62ba800d024a 0x10ca015c02b04c1)))) (q (q (q (w 0x17601080398116 0x49401581850062 0x4a400680330aea 0xac244846c8057) (w 0x360068033006a 0x115a015c2ff0095 0x161c011400d801a 0x14dc094807500e6)) (q (w 0x99c011400d801a 0xc400d80428063 0xac06040318252 0x4a41ce80ad0062) (w 0x10a015c53702fe 0x423040318a7e 0x13c2b784570062 0x3429b817f02fa))) (q (q (w 0x36c011400d8056 0xac13680228057 0x14dc0bf81810252 0x9ac011400d801a) (w 0xf740e183ee8057 0x1f400f817b010e 0x28c030837c803f 0x184c130840502ea)) (q (w 0xaa018c1610576 0x15dc2bc402b8252 0x56c13080bd02e6 0xd62bb81768067) (w 0xd402680a70885 0x76201ac07b00fa 0xdda021c02b0252 0x8ec11e8347058e)))))) (q (q (q (q (q (w 0x53c16882408097 0x7d4258837303e6 0x8d416c404b8096 0xdea026c4b106de) (w 0x51c026837d0a72 0x14a025c04b028a 0xe04021804b0066 0xac01f81290aea)) (q (w 0xce006804101ee 0x8c019802b0011 0x4a40e640098252 0x78c01285828067) (w 0x95412f81b6804b 0xa0404c85908083 0x15d401281c90082 0x3c00281290066))) (q (q (w 0x34004802b002a 0x46a002c02b0b8e 0x11642f6813b0bce 0x2600281250252) (w 0x1182006c06f0c25 0x4ec01080d10116 0x4a40028313025a 0x135200ac10f0162)) (q (w 0x131c02b801f0052 0x28c22184ef0822 0x8431185770116 0x4942e98173006a) (w 0x85c0ab80b90162 0x54094810f0036 0x15dc01885be802b 0x49409485d301e6)))) (q (q (q (w 0x6c0ab80b90162 0x1bc00a401f821e 0x560ab861302e6 0x5400f800d02e5) (w 0x154011400d82ae 0x1e42bb80050146 0x22400d817302e2 0x56c2ac84590ad2)) (q (w 0x5600681250252 0xdc183401b8072 0x2c0ee84f5055e 0x13f429784e7018e) (w 0x44c08880b5052a 0x4a400d8021007a 0x1ec00a800d024a 0x14a2005c17102e6))) (q (q (w 0x173408a85f90002 0x3409281710016 0x17c08880628017 0x174092812906fe) (w 0x54006800b0286 0xd2417c80088017 0x2e00680150016 0x3605280c30bed)) (q (w 0x1254057809d0585 0x341bf85f701a6 0x15ba00ac34905f2 0x2c19c84610002) (w 0x2c09b855d001a 0x3425c8076801b 0xb5418a400b8016 0x4dc2f080ff0406))))) (q (q (q (q (w 0xdfc19d83450262 0x11bc2fb400d86f2 0x2c2ac8569001a 0x92429880e8801b) (w 0xdfc08880c30206 0x17dc13581628037 0x5ac0b681670036 0x922006c00b001a)) (q (w 0x4440618019005e 0x5ac1b881670bee 0x2ec01140198532 0x1c41a28113007e) (w 0x3409385ff0276 0x6e155813700ce 0x6c2468363097d 0x6e0058137024e))) (q (q (w 0x60c0bf818905b5 0x32c07f82ab06fe 0x17dc1a285610036 0x3400c85690532) (w 0x2c076846f0016 0x124c1b48610801b 0x3401080010016 0x5cc0ad80108033)) (q (w 0x12240ce80928023 0x6e00980cd0202 0xc142c0800d0701 0x43c0618554801b) (w 0x2a00fc13b0272 0x3c003402384d2 0x4b42da80170a92 0x2c400884670b2a)))) (q (q (q (w 0x2540d540078ba6 0x364049801d001f 0xc042da85db02ee 0x84000800305fa) (w 0x4e1c081350026 0x5dc04680f10105 0x4dc1a485af02e6 0x5c050808e802f)) (q (w 0xea00bc0030002 0x77c2e380e50666 0x5c00181710c56 0x16a00ec0210026) (w 0x156c0f7827d00d2 0x25423383cf01ca 0x171c00185750136 0x400e808d011e))) (q (q (w 0x39200ec0210026 0x23406e85c70636 0x740b98177080a 0x840018013002e) (w 0xc5423381a48027 0xc07280130276 0x4e2c7800d0b8e 0x4e00982690031)) (q (w 0x119c17e852d0089 0xe040ad800102e2 0x3401080130016 0x171c1ac84ea802f) (w 0x8400084f30016 0x6a000c013002e 0x5c407f814900da 0x30c065847f02aa))))))) (q (q (q (q (w 0x43c00f8009026e 0xc2ba80110002 0x6009800b002e 0x5e00082690005) (w 0x4ea00cc5650001 0x21200dc137000a 0x1a00ec11b0546 0x1e413080f301d6)) (q (w 0x341348005003a 0x5c00d80190002 0x56c05b40058026 0x171c18084950bde) (w 0x9a400c80050aba 0x5c00d8001001a 0x3c1cc40058026 0x4a42db855d0272))) (q (q (w 0x5c008801b000a 0xbdc000c0130002 0xe0413d800a800b 0x6c0088399000a) (w 0x1600980010626 0xad400780470509 0x158401684710552 0x540aa81710bbe)) (q (w 0x4e400280a908fe 0x6c18980090b7a 0x4c2ba80110576 0x4c01180030002) (w 0xe2db84570003 0x12aa002c00100a5 0x142003c48b06ce 0x1a004c00104d2)))) (q (w 0x78402c40078002 0x1e00382fd0002 0x2601080090b8d 0x115c00480270091) (w 0x12000c001000e 0x80070006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1428681 : (runProg 5 (evenMask 217) (s1428681,get4 s1428681 0) p1428681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  intro h32 h61 h69 h73 h91 h92 h95 h103 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428681 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z2157 98),Z3919,(R (R u1 Z18 1) u2 2)⟩,⟨Z781,(R Z2482 u128 128),Z4029,Z781⟩,⟨Z1161,(R u127 (R u103 Z2849 103) 127),Z4153,Z1161⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u103 Z333 103),Z2267,Z3943,(R u103 Z333 103)⟩,⟨Z823,Z2621,Z4064,Z823⟩,⟨Z1231,Z2958,Z1231,Z1231⟩,⟨(R u34 Z1800 34),Z3637,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R u91 Z555 91),(R Z2328 u125 125),Z3971,(R u91 Z555 91)⟩,⟨(R Z941 u27 27),Z2697,Z4100,(R Z941 u27 27)⟩,⟨(R Z1468 u31 31),Z3013,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u98 Z1943 98),Z3826,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z701,Z2374,Z4000,Z701⟩,⟨Z1058,Z2781,Z4130,Z1058⟩,⟨Z1535,(R u63 (R u61 Z3136 61) 63),Z1535,Z1535⟩,⟨(R u103 Z2040 103),Z3897,(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2193 u47 47) u59 59),(R Z3925 u32 32),(R u1 Z101 1)⟩,⟨Z790,Z2488,Z4033,Z790⟩,⟨(R Z1181 u95 95),(R (R Z2881 u55 55) u64 64),Z4159,(R Z1181 u95 95)⟩,⟨(R u98 Z1731 98),Z3445,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u103 Z346 103),Z2276,Z3951,(R u103 Z346 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2642 u123 123),(R Z4070 u32 32),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u91 Z1274 91),(R (R Z2964 u123 123) u125 125),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R u98 Z1836 98),Z3716,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z612 u92 92),Z2339,Z3976,(R Z612 u92 92)⟩,⟨Z953,Z2730,(R Z4117 u107 107),Z953⟩,⟨(R Z1494 u95 95),Z3071,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u103 Z2006 103),Z3831,(R u103 Z2006 103),(R u103 Z2006 103)⟩⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R u127 (R u103 Z2416 103) 127),Z4014,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1074 u69 69),Z2789,Z4135,(R Z1074 u69 69)⟩,⟨Z1540,(R u63 (R u61 Z3140 61) 63),Z1540,Z1540⟩,⟨Z2067,Z3905,Z2067,Z2067⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2229,Z3931,(R u65 Z127 65)⟩,⟨Z809,(R u34 (R u18 Z2557 18) 34),Z4055,Z809⟩,⟨Z1213,Z2904,Z4163,Z1213⟩,⟨(R u98 Z1739 98),Z3464,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2303,Z3959,(R u1 Z421 1)⟩,⟨(R u82 Z906 82),Z2653,(R Z4078 u32 32),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z2990,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u103 Z1881 103),Z3756,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨Z622,Z2356,Z3980,Z622⟩,⟨(R u91 Z963 91),Z2742,(R Z4122 u107 107),(R u91 Z963 91)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u103 Z2010 103),Z3858,(R u103 Z2010 103),(R u103 Z2010 103)⟩⟩,⟨⟨Z757,Z2435,Z4020,Z757⟩,⟨(R u82 Z1113 82),Z2805,Z4139,(R u82 Z1113 82)⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),Z3221,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z1654 u92 92) u95 95) u128 128)⟩,⟨(R (R Z2112 u73 73) u107 107),Z3911,(R (R Z2112 u73 73) u107 107),(R (R Z2112 u73 73) u107 107)⟩⟩⟩,⟨⟨⟨Z175,Z2261,Z3938,Z175⟩,⟨Z817,(R u98 (R u82 Z2586 82) 98),Z4060,Z817⟩,⟨Z1223,(R Z2910 u128 128),Z4167,Z1223⟩,⟨Z1746,Z3543,Z1746,Z1746⟩⟩,⟨⟨Z519,(R Z2323 u125 125),Z3965,Z519⟩,⟨(R u82 Z912 82),Z2682,Z4090,(R u82 Z912 82)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2997,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R u34 Z1916 34),Z3763,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z660,Z2363,Z3992,Z660⟩,⟨(R u82 Z1000 82),(R Z2751 u125 125),Z4126,(R u82 Z1000 82)⟩,⟨Z1529,(R u63 (R u61 Z3126 61) 63),Z1529,Z1529⟩,⟨Z2028,Z3875,Z2028,Z2028⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z2460 u47 47) u64 64),Z4025,(R Z776 u95 95)⟩,⟨Z1130,(R u127 Z2841 127),Z4146,Z1130⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u98 Z2145 98),Z3915,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z2158 98),Z3921,(R u65 Z26 65)⟩,⟨Z782,(R Z2484 u128 128),Z4030,Z782⟩,⟨(R Z1177 u95 95),(R u127 Z2850 127),Z4154,(R Z1177 u95 95)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3321,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z343,Z2268,Z3945,Z343⟩,⟨Z825,Z2627,(R Z4066 u32 32),Z825⟩,⟨Z1235,(R (R Z2959 u123 123) u125 125),Z1235,Z1235⟩,⟨(R u34 Z1802 34),Z3639,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z2329,Z3972,(R (R Z560 u73 73) u107 107)⟩,⟨(R u91 Z948 91),Z2699,Z4102,(R u91 Z948 91)⟩,⟨Z1478,Z3015,Z1478,Z1478⟩,⟨(R u98 Z1948 98),Z3828,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z713,Z2375,Z4008,Z713⟩,⟨Z1064,Z2782,Z4131,Z1064⟩,⟨Z1536,(R u63 (R u61 Z3137 61) 63),Z1536,Z1536⟩,⟨(R u103 Z2042 103),Z3899,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2195 u47 47) u59 59),Z3927,(R u1 Z104 1)⟩,⟨Z792,Z2525,(R Z4050 u32 32),Z792⟩,⟨Z1182,(R (R Z2883 u55 55) u64 64),Z4160,Z1182⟩,⟨(R u98 Z1732 98),Z3460,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R Z347 u69 69),(R u61 Z2282 61),Z3952,(R Z347 u69 69)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2646 u123 123),(R Z4074 u32 32),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1286 u73 73),Z2965,(R Z1286 u73 73),(R Z1286 u73 73)⟩,⟨(R u98 Z1837 98),Z3719,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z616 u92 92),Z2344,Z3977,(R Z616 u92 92)⟩,⟨(R u91 Z960 91),Z2733,(R Z4119 u107 107),(R u91 Z960 91)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u103 Z2007 103),Z3832,(R u103 Z2007 103),(R u103 Z2007 103)⟩⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R u127 (R u103 Z2422 103) 127),Z4016,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2794,Z4136,(R u82 Z1103 82)⟩,⟨Z1541,Z3177,Z1541,Z1541⟩,⟨Z2076,(R Z3907 u107 107),Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2230,Z3933,(R u65 Z128 65)⟩,⟨Z811,(R u34 (R u18 Z2561 18) 34),Z4056,Z811⟩,⟨Z1216,(R Z2906 u128 128),Z4164,Z1216⟩,⟨(R u98 Z1740 98),Z3467,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2309,Z3960,(R u1 Z424 1)⟩,⟨(R u82 Z907 82),Z2678,Z4083,(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z2992,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1886,Z3758,Z1886,Z1886⟩⟩,⟨⟨Z634,Z2357,Z3982,Z634⟩,⟨Z966,(R Z2747 u125 125),(R Z4123 u107 107),Z966⟩,⟨Z1500,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1500,Z1500⟩,⟨Z2011,Z3860,Z2011,Z2011⟩⟩,⟨⟨Z761,(R (R Z2456 u47 47) u64 64),Z4021,Z761⟩,⟨(R u82 Z1115 82),(R u127 Z2834 127),Z4140,(R u82 Z1115 82)⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z3222,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩,⟨(R (R Z2114 u73 73) u107 107),Z3912,(R (R Z2114 u73 73) u107 107),(R (R Z2114 u73 73) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2262,Z3939,(R u1 Z205 1)⟩,⟨Z819,(R u98 (R u82 Z2587 82) 98),Z4061,Z819⟩,⟨Z1225,Z2912,Z1225,Z1225⟩,⟨(R u103 Z1791 103),Z3591,(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩,⟨⟨Z543,(R Z2325 u125 125),(R Z3966 u32 32),Z543⟩,⟨(R u82 Z914 82),Z2691,Z4094,(R u82 Z914 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2998,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1936 98),Z3764,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2365,(R Z3996 u107 107),(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1008 82),(R Z2752 u125 125),Z4127,(R u82 Z1008 82)⟩,⟨Z1530,(R u63 (R u61 Z3127 61) 63),Z1530,Z1530⟩,⟨Z2029,Z3881,Z2029,Z2029⟩⟩,⟨⟨Z777,Z2468,Z4026,Z777⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 Z2843 127),Z4148,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3226 u125 125) u128 128),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u98 Z2148 98),Z3916,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z2160 98),Z3922,(R u65 Z27 65)⟩,⟨Z784,(R Z2485 u128 128),Z4031,Z784⟩,⟨(R Z1179 u95 95),(R u127 (R u103 Z2852 103) 127),Z4155,(R Z1179 u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3335,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u103 Z344 103),(R Z2271 u107 107),Z3948,(R u103 Z344 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2633,(R (R Z4068 u32 32) u107 107),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1262 91),(R (R Z2960 u123 123) u125 125),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u98 Z1826 98),Z3641,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z565,Z2332,Z3974,Z565⟩,⟨(R u91 Z951 91),Z2727,(R Z4114 u107 107),(R u91 Z951 91)⟩,⟨Z1479,Z3016,Z1479,Z1479⟩,⟨(R u103 Z1987 103),Z3829,(R u103 Z1987 103),(R u103 Z1987 103)⟩⟩,⟨⟨Z724,Z2377,Z4010,Z724⟩,⟨(R Z1070 u69 69),Z2787,Z4132,(R Z1070 u69 69)⟩,⟨Z1538,(R u63 (R u61 Z3138 61) 63),Z1538,Z1538⟩,⟨(R u103 Z2043 103),Z3900,(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2196 u47 47) u59 59),(R Z3929 u107 107),(R u65 Z125 65)⟩,⟨Z795,Z2537,Z4052,Z795⟩,⟨Z1192,(R (R Z2884 u55 55) u64 64),Z4161,Z1192⟩,⟨(R u98 Z1735 98),Z3462,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z385,(R u61 Z2286 61),Z3954,Z385⟩,⟨(R u82 (R u65 Z866 65) 82),Z2647,(R Z4075 u32 32),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1303 18),Z2966,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1839 98),Z3724,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z618,Z2345,Z3978,Z618⟩,⟨(R u91 Z961 91),Z2736,(R Z4120 u107 107),(R u91 Z961 91)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u103 Z2008 103),Z3848,(R u103 Z2008 103),(R u103 Z2008 103)⟩⟩,⟨⟨Z751,(R u127 Z2424 127),Z4018,Z751⟩,⟨(R u82 Z1107 82),Z2802,Z4137,(R u82 Z1107 82)⟩,⟨Z1542,(R u61 Z3182 61),Z1542,Z1542⟩,⟨Z2089,Z3908,Z2089,Z2089⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2233,Z3935,(R u65 Z129 65)⟩,⟨Z813,(R u98 (R u82 Z2577 82) 98),Z4058,Z813⟩,⟨Z1217,(R Z2907 u128 128),Z4165,Z1217⟩,⟨(R u98 Z1742 98),Z3506,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2311,Z3962,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z909 82),Z2679,Z4084,(R u82 Z909 82)⟩,⟨(R u91 Z1381 91),Z2994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u103 Z1892 103),Z3760,(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨Z643,Z2358,Z3986,Z643⟩,⟨Z970,(R Z2748 u125 125),Z4124,Z970⟩,⟨Z1527,(R (R Z3123 u92 92) u128 128),Z1527,Z1527⟩,⟨Z2025,Z3861,Z2025,Z2025⟩⟩,⟨⟨Z768,(R (R Z2458 u47 47) u64 64),(R Z4023 u107 107),Z768⟩,⟨(R u82 Z1120 82),(R u127 Z2837 127),Z4142,(R u82 Z1120 82)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3223,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2117,Z3913,Z2117,Z2117⟩⟩⟩,⟨⟨⟨Z300,Z2265,Z3940,Z300⟩,⟨Z820,Z2604,Z4062,Z820⟩,⟨Z1226,(R u61 Z2918 61),Z1226,Z1226⟩,⟨(R Z1796 u107 107),Z3613,(R Z1796 u107 107),(R Z1796 u107 107)⟩⟩,⟨⟨(R u91 Z544 91),(R Z2326 u125 125),Z3968,(R u91 Z544 91)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2693,Z4096,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z3003,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z3787,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2367,Z3997,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1009 82),Z2753,Z4128,(R u82 Z1009 82)⟩,⟨Z1533,(R u63 (R u61 Z3128 61) 63),Z1533,Z1533⟩,⟨Z2031,Z3895,Z2031,Z2031⟩⟩,⟨⟨Z778,Z2474,Z4027,Z778⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u103 Z2846 103) 127),Z4150,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3227 u125 125) u128 128),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2151 98),Z3917,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z2191 u47 47) u59 59),Z3924,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨Z786,(R Z2486 u128 128),Z4032,Z786⟩,⟨(R Z1180 u95 95),(R (R Z2880 u55 55) u64 64),Z4158,(R Z1180 u95 95)⟩,⟨(R u98 Z1730 98),Z3339,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u103 Z345 103),(R Z2273 u107 107),(R Z3950 u107 107),(R u103 Z345 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2641 u123 123),(R Z4069 u32 32),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1265 91),(R (R Z2961 u123 123) u125 125),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u98 Z1828 98),Z3703,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z598,Z2333,Z3975,Z598⟩,⟨(R u91 Z952 91),Z2729,(R Z4115 u107 107),(R u91 Z952 91)⟩,⟨Z1490,Z3017,Z1490,Z1490⟩,⟨(R u103 Z2005 103),Z3830,(R u103 Z2005 103),(R u103 Z2005 103)⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R u127 Z2411 127),Z4012,(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1072 u69 69),Z2788,Z4134,(R Z1072 u69 69)⟩,⟨Z1539,(R u63 (R u61 Z3139 61) 63),Z1539,Z1539⟩,⟨Z2064,Z3902,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2223,Z3930,(R u65 Z126 65)⟩,⟨Z806,Z2538,(R Z4054 u107 107),Z806⟩,⟨Z1210,Z2898,Z4162,Z1210⟩,⟨(R u98 Z1736 98),Z3463,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z388,(R u61 Z2295 61),Z3956,Z388⟩,⟨(R u82 Z903 82),Z2652,(R Z4076 u32 32),(R u82 Z903 82)⟩,⟨(R u82 Z1319 82),Z2977,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u103 Z1880 103),Z3745,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨Z621,Z2354,Z3979,Z621⟩,⟨Z962,Z2739,(R Z4121 u107 107),Z962⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u103 Z2009 103),Z3854,(R u103 Z2009 103),(R u103 Z2009 103)⟩⟩,⟨⟨Z754,(R u127 (R u103 Z2428 103) 127),(R Z4019 u32 32),Z754⟩,⟨(R u82 Z1109 82),Z2804,Z4138,(R u82 Z1109 82)⟩,⟨Z1551,Z3220,Z1551,Z1551⟩,⟨Z2096,Z3909,Z2096,Z2096⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2242,Z3937,(R u65 Z130 65)⟩,⟨Z815,(R u98 (R u82 Z2583 82) 98),Z4059,Z815⟩,⟨Z1222,(R Z2909 u128 128),Z4166,Z1222⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3540,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z512,Z2320,Z3963,Z512⟩,⟨(R u82 Z910 82),Z2681,Z4086,(R u82 Z910 82)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2995,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R Z1903 u69 69),Z3762,(R Z1903 u69 69),(R Z1903 u69 69)⟩⟩,⟨⟨Z654,Z2361,(R Z3988 u32 32),Z654⟩,⟨(R u82 Z997 82),(R Z2750 u125 125),Z4125,(R u82 Z997 82)⟩,⟨Z1528,(R u63 (R u61 Z3125 61) 63),Z1528,Z1528⟩,⟨Z2027,Z3862,Z2027,Z2027⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z2459 u47 47) u64 64),Z4024,(R Z775 u95 95)⟩,⟨Z1129,(R u127 (R u103 Z2840 103) 127),Z4144,Z1129⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩,⟨(R u34 Z2122 34),Z3914,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩,⟨⟨⟨Z308,Z2266,Z3942,Z308⟩,⟨Z822,(R (R Z2616 u55 55) u59 59),Z4063,Z822⟩,⟨Z1228,Z2948,Z1228,Z1228⟩,⟨Z1799,Z3635,Z1799,Z1799⟩⟩,⟨⟨(R u91 Z546 91),(R Z2327 u125 125),(R Z3970 u107 107),(R u91 Z546 91)⟩,⟨Z917,Z2696,Z4098,Z917⟩,⟨Z1447,Z3004,Z1447,Z1447⟩,⟨(R u98 Z1942 98),Z3823,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z671,Z2369,Z3998,Z671⟩,⟨Z1023,Z2755,Z4129,Z1023⟩,⟨Z1534,(R u63 (R u61 Z3135 61) 63),Z1534,Z1534⟩,⟨(R u103 Z2039 103),Z3896,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩,⟨⟨Z779,Z2476,Z4028,Z779⟩,⟨Z1156,(R u127 Z2847 127),Z4152,Z1156⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u127 Z3260 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2154 98),Z3918,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1428681 ok1428681)
