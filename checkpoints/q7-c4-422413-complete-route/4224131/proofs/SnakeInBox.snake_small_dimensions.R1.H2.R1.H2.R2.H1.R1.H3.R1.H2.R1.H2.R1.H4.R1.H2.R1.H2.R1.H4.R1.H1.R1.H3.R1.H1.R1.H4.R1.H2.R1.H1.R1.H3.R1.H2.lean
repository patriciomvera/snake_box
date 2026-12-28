import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 90119) (lf 792729753094504590) (lf 127558852821190) (lf 14362001438)) (node (lf 96216999387275) (lf 35737953558581) (lf 942135) (lf 12214829110)) (node (lf 84122774184073) (lf 15638012103) (lf 3506479) (lf 16108003440)) (node (lf 1482915) (lf 16443449557) (lf 3424633) (lf 1482915))) (node (node (lf 4764917767) (lf 35737416572945) (lf 136905372803241) (lf 12886237248)) (node (lf 114910844559501) (lf 35738222026781) (lf 16712007896) (lf 12885688384)) (node (lf 10537361555) (lf 1679437) (lf 3522881) (lf 136355548954736)) (node (lf 127005338427527) (lf 1777753) (lf 105562780467216) (lf 127005338427527))) (node (node (lf 1138699) (lf 132504104607913) (lf 132507057627309) (lf 1335410)) (node (lf 14161207443) (lf 106115557105825) (lf 3178761) (lf 16643981379)) (node (lf 1288047087694561294) (lf 8707854109071898132620) (lf 3490127) (lf 1288047087694561294)) (node (lf 15637815465) (lf 136903762026649) (lf 105563317338136) (lf 15637815465))) (node (node (lf 86321394720907) (lf 12148170901) (lf 64329148555315) (lf 11677876270)) (node (lf 100615582834823) (lf 1630279) (lf 3440927) (lf 131955757547606)) (node (lf 53330676293649) (lf 132505178579089) (lf 3359083) (lf 53330676293649)) (node (lf 15906218155) (lf 1585320401054597152) (lf 10469621788) (lf 15906218155)))) (node (node (node (lf 1204359) (lf 96218677297294) (lf 1908841) (lf 15435874334)) (node (lf 95667176464518) (lf 66524816023605) (lf 13798705061769037660214) (lf 14362001466)) (node (lf 720660063086346376) (lf 14027399305) (lf 3211577) (lf 16644874360)) (node (lf 1482925) (lf 5973401671) (lf 3375485) (lf 1482925))) (node (node (lf 10134610055) (lf 97318524526737) (lf 9150666052578913616040) (lf 14362001443)) (node (lf 7674638247921714299016) (lf 68723839311925) (lf 1711436585126035516) (lf 12885770304)) (node (lf 51131384569883) (lf 6241787981) (lf 3227973) (lf 16644014200)) (node (lf 8486322021408760414342) (lf 53332287348761) (lf 126453501706256) (lf 8486322021408760414342))) (node (node (lf 5033385995) (lf 1466419) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 29138736029715) (lf 106115489988768) (lf 3326221) (lf 1876046)) (node (lf 53328528793629) (lf 1504245711217672206) (lf 3277145) (lf 53328528793629)) (node (lf 58827831894059) (lf 1810643) (lf 126454038577176) (lf 58827831894059))) (node (node (lf 112711552835723) (lf 16443154581) (lf 68727329415221) (lf 105565330604086)) (node (lf 118209782145159) (lf 127008023044231) (lf 3178789) (lf 827488)) (node (lf 106113677861009) (lf 131955422757008) (lf 3342701) (lf 106113677861009)) (node (lf 12684992653) (lf 893029) (lf 10469851164) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 108807751456828358694338600) (lf 16643981342)) (node (lf 82209907429036952849072140) (lf 33539064422427) (lf 8121032793) (lf 868410)) (node (lf 972865490711117960) (lf 8560262142083443769480) (lf 3522875) (lf 15435972710)) (node (lf 1368103) (lf 119311441748119) (lf 3539325) (lf 1368103))) (node (node (lf 13355901063) (lf 132503030849705) (lf 1630362445917274154) (lf 1335397)) (node (lf 1543675923) (lf 106115557138589) (lf 3260675) (lf 12885917760)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3211591) (lf 6936696433977169445004)) (node (lf 3825606697) (lf 53332287234073) (lf 136349106503696) (lf 3825606697))) (node (node (lf 10403045515) (lf 100067571941522) (lf 132507057856689) (lf 11677581358)) (node (lf 954862087519248530) (lf 811075) (lf 3211543) (lf 933966)) (node (lf 35736342749201) (lf 53331750412361) (lf 3473761) (lf 35736342749201)) (node (lf 94569476931722) (lf 68725987057749) (lf 136349643374616) (lf 94569476931722))) (node (node (lf 918828891648401546) (lf 3825655831) (lf 136355885383892) (lf 12214599734)) (node (lf 1253401) (lf 5973286983) (lf 3309861) (lf 933984)) (node (lf 319523) (lf 117661972979858) (lf 3457393) (lf 319523)) (node (lf 1360113478899417126) (lf 1941733) (lf 10469998620) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 62125695688721) (lf 136904835915977) (lf 12215148598)) (node (lf 114908697059465) (lf 1414162721943142426) (lf 136905574121688) (lf 1015866)) (node (lf 32437673631771) (lf 12175202411205714526218) (lf 3408193) (lf 933994)) (node (lf 100616656707719) (lf 118761685926038) (lf 9663922192) (lf 100616656707719))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 62129722712141) (lf 1335402)) (node (lf 12013707411) (lf 35738222010417) (lf 3482023) (lf 15435874371)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3342667) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 119311441764505) (lf 10939990040) (lf 11879653543))) (node (node (lf 13624500363) (lf 3825639445) (lf 132506722107568) (lf 15369355310)) (node (lf 30238650343447) (lf 1745097) (lf 3391773) (lf 14362124374)) (node (lf 53328528777233) (lf 62127843434513) (lf 3178857) (lf 53328528777233)) (node (lf 7315365933) (lf 14832803997) (lf 95667980976156) (lf 7315365933))) (node (node (lf 43433863553039) (lf 12282380454) (lf 991319) (lf 12214681654)) (node (lf 84626873552489231146975240) (lf 7047159881) (lf 3244331) (lf 15436914790)) (node (lf 1400995) (lf 14832804051) (lf 3342709) (lf 1400995)) (node (lf 97318524510375) (lf 7047274535) (lf 475166) (lf 97318524510375))))) (node (node (node (node (lf 548871) (lf 96768768688294) (lf 127558852821158) (lf 786462)) (node (lf 96216999387271) (lf 35737953558569) (lf 843863) (lf 12885426234)) (node (lf 119307280507029) (lf 13490512009) (lf 3522863) (lf 933989)) (node (lf 1417385) (lf 16443482325) (lf 3449251) (lf 1417385))) (node (node (lf 9597689991) (lf 62126769446953) (lf 136904835670185) (lf 1335363)) (node (lf 114910844690577) (lf 68723839311931) (lf 1711436585663037532) (lf 12885729344)) (node (lf 10537361547) (lf 5436448843) (lf 3547567) (lf 16107143280)) (node (lf 127005875298439) (lf 53332287348821) (lf 9664315408) (lf 127005875298439))) (node (node (lf 1006739467) (lf 132503030800529) (lf 131957302001836) (lf 16643981347)) (node (lf 12013756563) (lf 106115489988768) (lf 3211529) (lf 14362001486)) (node (lf 1288046537603203086) (lf 1504246261309063238) (lf 3539279) (lf 1288046537603203086)) (node (lf 15637749897) (lf 136903761928345) (lf 10201186328) (lf 15637749897))) (node (node (lf 112709673787531) (lf 16443154611) (lf 7718330419) (lf 136351119769646)) (node (lf 118207768879239) (lf 56630151028807) (lf 3473695) (lf 14362230870)) (node (lf 88521223381137) (lf 132505178546321) (lf 3391851) (lf 88521223381137)) (node (lf 12685025453) (lf 63229100089443) (lf 117658213859356) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 1450033) (lf 62129454243913) (lf 868382)) (node (lf 95667109314694) (lf 35737953443865) (lf 2039929) (lf 786490)) (node (lf 972865490711134356) (lf 15638143177) (lf 3359035) (lf 1015909)) (node (lf 1876141) (lf 5973401623) (lf 3391869) (lf 1876141))) (node (node (lf 11208351879) (lf 132503030849709) (lf 59930564976683) (lf 14362632278)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 3162371) (lf 131954281152576)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 3260741) (lf 85837127663781805736280084)) (node (lf 8486322024707295297670) (lf 66526963769429) (lf 9664544784) (lf 8486322024707295297670))) (node (node (lf 9597722763) (lf 92487031301390908245950482) (lf 1657386792527921200) (lf 11677417518)) (node (lf 99516339658901) (lf 12953452704) (lf 3457297) (lf 15435874382)) (node (lf 18144022437905) (lf 1712209) (lf 3318163) (lf 18144022437905)) (node (lf 90067113590792198824411146) (lf 1728715) (lf 10201415704) (lf 90067113590792198824411146))) (node (node (lf 95118293082253) (lf 1098981675319574676) (lf 68727597867061) (lf 12214362166)) (node (lf 819738705199775878) (lf 117661167575174) (lf 3195173) (lf 15435874400)) (node (lf 88521156264080) (lf 131955422724240) (lf 3285391) (lf 88521156264080)) (node (lf 15906349229) (lf 958565) (lf 131951865233436) (lf 15906349229)))) (node (node (node (lf 89070240874630) (lf 62125695688745) (lf 136905372803303) (lf 1015838)) (node (lf 82209907429036952849072136) (lf 1414163272303001642) (lf 8121032761) (lf 16107044922)) (node (lf 1269787) (lf 1663051) (lf 3277117) (lf 136354877866086)) (node (lf 88859811120682653817520134) (lf 119311441649815) (lf 3383707) (lf 88859811120682653817520134))) (node (node (lf 13356032135) (lf 106114751783057) (lf 1630361895557480490) (lf 15435874339)) (node (lf 1812111379) (lf 106115557073053) (lf 3293443) (lf 639043)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 3342663) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 66526963769369) (lf 9664692240) (lf 7046832169))) (node (node (lf 11476787339) (lf 1482805) (lf 132506990739664) (lf 117659421818926)) (node (lf 1237015) (lf 630857) (lf 3277079) (lf 16643981390)) (node (lf 53328528793617) (lf 62127843434569) (lf 3490145) (lf 53328528793617)) (node (lf 4094009387) (lf 68725987057741) (lf 10201563160) (lf 4094009387))) (node (node (lf 1171471) (lf 3691307031) (lf 134705476960436) (lf 12214640694)) (node (lf 48929945346057) (lf 7047028807) (lf 3326245) (lf 16643981408)) (node (lf 352291) (lf 6241853525) (lf 3482023) (lf 352291)) (node (lf 1360113478899417102) (lf 2007269) (lf 1335326) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 35737416605713) (lf 136904835915945) (lf 475171)) (node (lf 114909770817679) (lf 1548349) (lf 16712106216) (lf 12885450816)) (node (lf 32437539397651) (lf 12175328511995280900106) (lf 3440961) (lf 16643981418)) (node (lf 127005875314855) (lf 972895731106496662) (lf 95667175669776) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 132504104607917) (lf 68727060930637) (lf 16107044899)) (node (lf 14161191059) (lf 1441187618913452064) (lf 3514795) (lf 868419)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3359055) (lf 8117414157133615890572)) (node (lf 11342766217) (lf 136903762043081) (lf 95667712540696) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 47830836387863) (lf 1745101) (lf 3490077) (lf 15369683030)) (node (lf 53330676293661) (lf 62128917192781) (lf 3211625) (lf 53330676293661)) (node (lf 11879686315) (lf 14832738461) (lf 100066027552796) (lf 11879686315))) (node (node (lf 43432789794827) (lf 12282380438) (lf 991287) (lf 131953610063926)) (node (lf 84628054144109948558278664) (lf 5973286921) (lf 3359023) (lf 868453)) (node (lf 1466531) (lf 16443416787) (lf 3252619) (lf 1466531)) (node (lf 97318524510351) (lf 6913024071) (lf 12885426206) (lf 97318524510351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768688270) (lf 127558852591782) (lf 827422)) (node (lf 79174434898054) (lf 35737953558553) (lf 843831) (lf 548922)) (node (lf 119307817394327) (lf 14564335817) (lf 3277107) (lf 1876082)) (node (lf 1482921) (lf 16443416725) (lf 3187075) (lf 1482921))) (node (node (lf 11208302727) (lf 62126769446929) (lf 8855486620552901755048) (lf 639011)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 1711436585663037500) (lf 15369502784)) (node (lf 1286173) (lf 6241755211) (lf 3178821) (lf 16643981426)) (node (lf 6715398561535624495238) (lf 53332287348809) (lf 117657408552976) (lf 6715398561535624495238))) (node (node (lf 1812062219) (lf 132504104607889) (lf 130307430383788) (lf 16644333688)) (node (lf 14161436819) (lf 12953551024) (lf 3293449) (lf 786510)) (node (lf 1318945) (lf 1504246261309063182) (lf 3178841) (lf 1318945)) (node (lf 1044931881915957384) (lf 977398781112287384) (lf 10201333784) (lf 1044931881915957384))) (node (node (lf 95118293049483) (lf 12685058197) (lf 2007157) (lf 11677958190)) (node (lf 118209782161559) (lf 98531217821732469624815622) (lf 3490079) (lf 136353804124246)) (node (lf 106113677893785) (lf 131955422757064) (lf 3506539) (lf 106113677893785)) (node (lf 11879686285) (lf 15302680738) (lf 10469769244) (lf 11879686285)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 62129454243881) (lf 16107044894)) (node (lf 1187857) (lf 66524816023577) (lf 8121131097) (lf 827450)) (node (lf 972861642219094152) (lf 14564270217) (lf 3391803) (lf 15435907174)) (node (lf 1876149) (lf 5839052823) (lf 3416479) (lf 1876149))) (node (node (lf 13355835527) (lf 106114751783081) (lf 1630362445917470794) (lf 786467)) (node (lf 7674638256168252850312) (lf 68723839311901) (lf 3187075) (lf 12885835840)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 3293509) (lf 85837127663781805736280076)) (node (lf 3825541159) (lf 53332287332377) (lf 131951059927056) (lf 3825541159))) (node (node (lf 11476770955) (lf 100617462112403) (lf 1657386792527724592) (lf 105564793733166)) (node (lf 117108525703317) (lf 581699) (lf 3522833) (lf 868430)) (node (lf 35736342749209) (lf 53331750412365) (lf 3375457) (lf 35736342749209)) (node (lf 96218878664843) (lf 120960373571738) (lf 131951596797976) (lf 96218878664843))) (node (node (lf 112710479126669) (lf 1499191) (lf 112434528969722038816768052) (lf 12214452278)) (node (lf 963853893275631750) (lf 126457260597382) (lf 3227941) (lf 868448)) (node (lf 105563922071704) (lf 14430150867) (lf 3375473) (lf 105563922071704)) (node (lf 15906218125) (lf 1876195) (lf 10469916700) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 35737416622097) (lf 132506789404873) (lf 11677319203)) (node (lf 88520417992845) (lf 1414163272303001626) (lf 8120901689) (lf 933946)) (node (lf 17044376608787) (lf 58829174317131) (lf 3350935) (lf 15436054630)) (node (lf 100617059377319) (lf 118211661586583) (lf 83572547584016) (lf 100617059377319))) (node (node (lf 9740205152083120300038) (lf 132504104607919) (lf 1941613) (lf 15436374118)) (node (lf 1812127763) (lf 103915929829532) (lf 3326211) (lf 14362001475)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3162443) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 103972048106303450790821912) (lf 85772107743256) (lf 7046897705))) (node (node (lf 13624270987) (lf 7852171315) (lf 132506990739632) (lf 11677728814)) (node (lf 17044108140563) (lf 11953940565911115726914) (lf 3424537) (lf 1015886)) (node (lf 53330676293663) (lf 62128917192783) (lf 3514795) (lf 53330676293663)) (node (lf 4094042157) (lf 68725987057693) (lf 10469228572) (lf 4094042157))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 991347) (lf 15369420854)) (node (lf 48932092846103) (lf 4899528713) (lf 3162407) (lf 1015904)) (node (lf 417827) (lf 5973385237) (lf 3506545) (lf 417827)) (node (lf 1360113478899384334) (lf 1892455) (lf 11677319198) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 128108608430249) (lf 1335354)) (node (lf 114910844559503) (lf 35738222026805) (lf 16712106200) (lf 12885540928)) (node (lf 32437673615379) (lf 13758980235) (lf 3473729) (lf 1015914)) (node (lf 100617059360903) (lf 118761685827734) (lf 100065222246416) (lf 100617059360903))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 68727060930605) (lf 16107462768)) (node (lf 10403111059) (lf 1441187618913386528) (lf 3547567) (lf 16107044931)) (node (lf 1288047087694594070) (lf 14832738445) (lf 3408207) (lf 1288047087694594070)) (node (lf 15637749927) (lf 119311441666201) (lf 100065759117336) (lf 15637749927))) (node (node (lf 1155085) (lf 4094074901) (lf 7852679267) (lf 11677810734)) (node (lf 84023517546404981246148614) (lf 1876181) (lf 3359007) (lf 126458199326806)) (node (lf 53328528744465) (lf 62128917192777) (lf 3309929) (lf 53328528744465)) (node (lf 12684992683) (lf 1585320401323098144) (lf 10469457948) (lf 12684992683))) (node (node (lf 43432789794823) (lf 12282282134) (lf 942183) (lf 12214747190)) (node (lf 84628054252200188107210772) (lf 14027399367) (lf 3408175) (lf 1876074)) (node (lf 1859747) (lf 14295916693) (lf 3277175) (lf 1859747)) (node (lf 97318524477583) (lf 6912794663) (lf 548894) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 96768768655502) (lf 127008761233574) (lf 1875998)) (node (lf 95667176464522) (lf 35737953542169) (lf 712759) (lf 639034)) (node (lf 119307280490633) (lf 15638077641) (lf 3326259) (lf 16643981413)) (node (lf 1876137) (lf 1761367) (lf 3219847) (lf 1876137))) (node (node (lf 13355786375) (lf 106114751783085) (lf 9150634525732254580904) (lf 1335374)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 1711436585662906428) (lf 126456722931776)) (node (lf 33537051025429) (lf 7315497035) (lf 3195205) (lf 1015922)) (node (lf 8486285992611741450374) (lf 66526963769431) (lf 9664462864) (lf 8486285992611741450374))) (node (node (lf 2885902347) (lf 8855234388183685070992) (lf 1974385) (lf 1335420)) (node (lf 1220629) (lf 12953551008) (lf 3326217) (lf 827470)) (node (lf 35736342749213) (lf 1504246261309030414) (lf 3211609) (lf 35736342749213)) (node (lf 1400875) (lf 1117012018828214424) (lf 15369175064) (lf 1400875))) (node (node (lf 112710479093899) (lf 16443220149) (lf 68727329415253) (lf 12214288438)) (node (lf 118209782145171) (lf 127008023060679) (lf 3522847) (lf 14362312790)) (node (lf 106113677893777) (lf 114912656949392) (lf 3539307) (lf 106113677893777)) (node (lf 15906250925) (lf 860261) (lf 126454307012636) (lf 15906250925)))) (node (node (node (lf 1335435) (lf 62125695688749) (lf 108807456308923179341512744) (lf 933918)) (node (lf 82209907356971112272592904) (lf 94300641405253634983526424) (lf 8121131065) (lf 15435874362)) (node (lf 972865490711134344) (lf 15638012041) (lf 3506491) (lf 131956831289446)) (node (lf 1026919682631073954) (lf 119311441748167) (lf 3506557) (lf 1026919682631073954))) (node (node (lf 11208417415) (lf 97318524493969) (lf 1630362445917470762) (lf 1335392)) (node (lf 7674638256168252833928) (lf 95509714816837451367415836) (lf 3195139) (lf 136352327729216)) (node (lf 103914386137229) (lf 14027432139) (lf 3342661) (lf 103914386137229)) (node (lf 7046766631) (lf 66526963769417) (lf 9664610320) (lf 7046766631))) (node (node (lf 13624254603) (lf 98968060313746) (lf 1657386792259289136) (lf 11677491246)) (node (lf 954862087250813074) (lf 614467) (lf 3162391) (lf 16107044942)) (node (lf 53328528793625) (lf 62127843434573) (lf 3408225) (lf 53328528793625)) (node (lf 95669055742114) (lf 1810525) (lf 10201481240) (lf 95669055742114))) (node (node (lf 112711552868493) (lf 3825655847) (lf 136905641074869) (lf 117659958689846)) (node (lf 963870385950048390) (lf 1646665) (lf 3260709) (lf 16107044960)) (node (lf 105563922038928) (lf 14430134419) (lf 3408241) (lf 105563922038928)) (node (lf 1433647) (lf 1908965) (lf 136349911810076) (lf 1433647)))) (node (node (node (lf 4764803079) (lf 62126769446959) (lf 132506789404841) (lf 11678277678)) (node (lf 97316511015053) (lf 1414163272302936090) (lf 13872496542763149099064) (lf 16643981370)) (node (lf 17044376608779) (lf 58829174300683) (lf 3375425) (lf 16107044970)) (node (lf 127005338443943) (lf 118761685926086) (lf 85771570872336) (lf 127005338443943))) (node (node (lf 9740205152083657170950) (lf 132503030849681) (lf 68727060930667) (lf 868387)) (node (lf 10134659219) (lf 1581121) (lf 3350935) (lf 786499)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3244363) (lf 8117414157133615939724)) (node (lf 7046766601) (lf 136903762043093) (lf 10200793112) (lf 7046766601))) (node (node (lf 11476885643) (lf 4094107701) (lf 132506990543024) (lf 11677769774)) (node (lf 17044108140551) (lf 1679561) (lf 3522841) (lf 14362083414)) (node (lf 53328528777241) (lf 53331750412305) (lf 3539297) (lf 53328528777241)) (node (lf 3288702989) (lf 68725718556701) (lf 10940022812) (lf 3288702989))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 991335) (lf 126456051843126)) (node (lf 48932092846089) (lf 5973352521) (lf 3211559) (lf 15435874405)) (node (lf 1368227) (lf 7852433429) (lf 3539313) (lf 1368227)) (node (lf 1360112928808026126) (lf 7047274567) (lf 12214255646) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 62125695672337) (lf 136905372803273) (lf 12885426211)) (node (lf 97316510998665) (lf 35738222026797) (lf 136905574121688) (lf 117660629778496)) (node (lf 32437673615371) (lf 13691871370) (lf 3506497) (lf 16107061360)) (node (lf 127005875364007) (lf 118211594469526) (lf 9664151568) (lf 127005875364007))) (node (node (lf 900812294652502150) (lf 106114751733905) (lf 110016824868412175078228012) (lf 933923)) (node (lf 12013723795) (lf 1441187618644951072) (lf 3383707) (lf 933955)) (node (lf 1288047087694594062) (lf 15906480269) (lf 3457359) (lf 1288047087694594062)) (node (lf 11879653513) (lf 136903762043033) (lf 10201022488) (lf 11879653513))) (node (node (lf 9887797121271134789642) (lf 12685058227) (lf 7852679219) (lf 131953073193006)) (node (lf 118207768879251) (lf 125358554317000) (lf 3408159) (lf 14362165334)) (node (lf 53330676293657) (lf 62128917192721) (lf 3342697) (lf 53330676293657)) (node (lf 11611234445) (lf 1585320401323032608) (lf 105563585773596) (lf 11611234445))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 942167) (lf 136351656640566)) (node (lf 84628054252200188107194376) (lf 14564270279) (lf 3457327) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3309943) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 128108608413863) (lf 639006) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae2d382190ca9 0x19321f4c3e9087d 0x168221fc219044a 0x10fe21f859b042e) (w 0xb7a396c3550685 0x164c26e472f860a 0x1722398c51709bb 0x164c28b47338766)) (q (w 0x1bbc1d985cc8e6b 0x12f429047378e42 0x1c4c39986ea8a43 0xafc25d851e8e67) (w 0x160c2c0473989ca 0x1cee18283c68b03 0x13ea1dec3bd05bd 0x5541f0473d8b26))) (q (q (w 0x1d0626e854c8e7f 0x164c28547438282 0x1cd639a84fa8a17 0x139a3a2c5930ad9) (w 0x67413e4747897a 0x1d2e39e856c8e93 0x138a3a6c217057d 0x17aa3a7c4ff0ae6)) (q (w 0x5741f047518542 0x38c1ce475386be 0x11e4243867e8eab 0x1b9423d866e8eaf) (w 0x11ec33b47578eae 0x1214389475988ee 0x7ca3acc7590cfe 0x5442d3475b8392)))) (q (q (q (w 0xcdc22a415182aa 0x9401f475d88b2 0xcc17381a68ebf 0x53c06c81408ec3) (w 0x1d960cf84028ec7 0x193433486a70826 0x12823b3c6af0d56 0x1cc40a04769877e)) (q (w 0x16342a74731857a 0x18ac009476b8b16 0x1dbe2aa85528edb 0x15cc29f47718a3e) (w 0x1dce12082ca8a7f 0xf7a2a0c5550a81 0x163428c47758e82 0x163428647778b16))) (q (q (w 0x4a3bdc4df0ef3 0x188400946478c8e 0x18be31780128c43 0x14ba30ec61d0025) (w 0x1df627982d5096e 0xaf21dcc3b90779 0x12e427f43bd8ee2 0x1dfe28e81f509ff)) (q (w 0x12fe25f84fb03e9 0x15da27dc2490529 0x4a3c0c44f097a 0x12f428146198c32) (w 0x1e160e682048f07 0x9fa3c3c2270591 0x16342c54789833e 0x12ee25d84e48b17))))) (q (q (q (q (w 0x13aa272c3bf0939 0x1e2e0bf85090b0e 0x63a3c6c227031d 0xb52315c6db0c56) (w 0x12dc27946db8a4a 0x96429784b782fe 0x8b43c6425985aa 0x1e3639e854c89e7)) (q (w 0xdbc1cc478f83ea 0x5dc0bd827e8f23 0x1abc23a86ac8f27 0x1a7c23f86ac8f2b) (w 0x1e6611a82c48f2f 0x14ea3bfc77f0579 0x1e762a6879b8b26 0x104c391479f868e))) (q (q (w 0x14fc27147a18e2a 0x104c36e47a3868e 0x5ec13c47a58dc2 0x1e8c0a047a782ee) (w 0x1ea612f82788f47 0x13ce3d3819f09e6 0x17c23d3c19f0411 0x1a523d5c2a30542)) (q (w 0x5023d6c5ed0542 0x1e2c14747398e72 0x185e30b80128f17 0x4a3c9c7930025) (w 0x98406846278c4e 0x1ebe1ed813281a3 0x1ec60fa874f0281 0x109a0d3c177034d)))) (q (q (q (w 0x1ece22b8455060e 0x1ed60ca822d040d 0x1ede241847d0dc5 0x1a3c30481190bcd) (w 0xfbc1f9849a8f73 0xc1418584588f77 0x1efe25c85708f7b 0x164c2b047c1889e)) (q (w 0xa9c0e482968ac3 0x1f0e3bb82ba8b27 0x11123e2c36d05bd 0x161425547c787e2) (w 0x5fc00284e90f93 0x7cc39a82bc8f97 0x9de12482768f9b 0x12ae25684ab0009))) (q (q (w 0x742256c58b0add 0x163427e47cf83b6 0xad4162450d8a1a 0x60c0c282410fa3) (w 0x1a5c0e486628fa7 0x12f625e85108fab 0x14ea288c50b0b11 0x12e428e453b8e8a)) (q (w 0x78c10244b98ae2 0x16342b1457183ba 0x1d163a581f28ac7 0xc6429285850a69) (w 0x8542d6431985aa 0x14d60f782170cbe 0x11323a5c4370951 0xa9c2ef47d7886e)))))) (q (q (q (q (q (w 0x1f6e198831e8fb3 0x12623eec1c90d05 0x128224cc40908ca 0x1e0428147df8812) (w 0x16e62dc80128a07 0xb5400287c90a49 0x1e0612f82c68a4b 0xb1a3bec77d02fd)) (q (w 0xbaa3e4c2cb03c6 0xef41ee47e185fe 0x1f8e1af83e0877b 0x1d522bac5550ae9) (w 0xcf405447558772 0x36c09e433d866a 0x111619d84448fcb 0xfa3f3c4370859))) (q (q (w 0x1162013c0270606 0x59416343038826 0x114c0f384448fd3 0x110416f47eb88b2) (w 0xf823f6c7bd08aa 0x1fc609f87ef8e82 0x4f23f9c07706ae 0x8c01f47f58232)) (q (w 0x154a3fbc0af0156 0x1e741a145538aea 0x1fbc09e457587c2 0x1fe61aa84488fdf) (w 0x1fee0cd84170805 0x69a3fec23f0595 0xbb41cd47ff8372 0x14be29782d49003)))) (q (q (q (w 0xe5a3bbc7770951 0xc41cc480385da 0x14ec2244805872e 0x20261d084a0900f) (w 0x4fa401c8051005 0xbc0d347418e82 0x9ea402c27904f6 0x106c250480b8182)) (q (w 0x106c0cd8402901b 0x14a629482d4901f 0x1004201803305d5 0x204e074827c9023) (w 0xb5240ac1bd0849 0x139c0a0452d8a5a 0xf82273c52301a6 0xedc401479f8f3e))) (q (q (w 0x206628884a6902f 0x4fa40dc41308a5 0x6ec3af481d80ee 0x34605c80d08ebf) (w 0x692127c17b049d 0x5dc0d541a582ee 0x11c61f984708357 0xf921f9c3f308e5)) (q (w 0x5e40e7417d82fa 0x7460bc81d0839f 0x9420d4c1770351 0xfbc212425182f6) (w 0x10961f7842887cb 0x109a214c3f10885 0x5e43e7442787de 0x11ce0bb87608887))))) (q (q (q (q (w 0xb92207c3e7081d 0xb3c18d42e5859a 0x10461f384108637 0x92a1f5c3eb08d9) (w 0x5cc0e5417582ea 0x64e0b881928397 0x12125c4b30009 0x12bc002446d896a)) (q (w 0x162588004895f 0x5fa258c4e902fd 0x13b40bf44b389d6 0x13a6277817e896b) (w 0xb520bfc4f102fd 0x14ac16a44eb8a4e 0x13b62be848885ab 0x1362244c57f0911))) (q (q (w 0x160c26a44d98b1a 0x132e2b984ca89ab 0x133226dc55509b5 0x148c26b44cd8a46) (w 0x133e2c284ce89af 0x12ba277c58509e9 0x161c25944af8b0e 0x13ae2c384ea8967)) (q (w 0x14a225ac57b0969 0x15ac00244f18af6 0x13a62b584e8800b 0x131216ac56b05a9) (w 0x152c12544c58a96 0x13d62a5852c8497 0x1322263c515098d 0x145428344c98a2a)))) (q (q (q (w 0x11b628a846c8a0f 0x4a0bbc1770025 0x5e400941818302 0x5ee0bd801282f3) (w 0x4a28ac6230025 0x17cc00945238c62 0x14a631a80128a4f 0x4a295c6410025)) (q (w 0x175c009452d8c7a 0x155632280128a97 0x63a009c6390025 0x3c0c7400b8016) (w 0x46008818e801f 0x1fca0bec3ed02f9 0x1444252418f82a6 0x15ae01281a687db))) (q (q (w 0x15ce007800b02f5 0x11322bdc33b08ad 0x64413e457d8972 0x11640f387c68aff) (w 0xaac25b41e788a6 0xa8c25c82bc8b07 0x161e3df844c8b0b 0xaf22c6c7770579)) (q (w 0x12b4252457d8afa 0x440058616895b 0x104c3f545d7801e 0x10d4105858c8be7) (w 0x1636209845308b2 0xe72311c1b904f1 0xac0bb463181a6 0x18e627a855c8c6b))))))) (q (q (q (q (q (q (w 0xb2c16381e3048d 0x190621b84488c7b 0x113a322c4650939 0x202a3b0c2bf0972) (w 0xb841cf4777818a 0x175e32c85d68f9f 0xaea00ec01d05c9 0x105420047eb82be)) (q (w 0xb9c20047f385ce 0x115c18384549017 0xd1400e8342903f 0x20861228458803b) (w 0xd0a411c0e50739 0xb22412c329064a 0x48c30b482782ce 0x20a6158800e8c2f))) (q (q (w 0x59c415c2450595 0x198c23a8660905b 0x20be00082e48cc7 0x20c619683250859) (w 0xf72419c4b70abd 0xf7241ac4a70ed6 0x175a41bc2bb0ee2 0xe40e245d784c6)) (q (w 0x20ee068810c9073 0x20f620383010805 0x4f241fc2e90739 0x10540f348418eea) (w 0xf6416f484385ae 0x119424d43d987b6 0x153c2c584a7108b 0x104c2c6834b07be)))) (q (q (q (w 0x18e631c84108b1b 0xcc4250838f0799 0x210c22981e71022 0x211e0be84130802) (w 0xa9c1ef876b0951 0xcc0d2476b87aa 0x197a0d2c4030802 0xd2c1aa85f38be6)) (q (w 0xf642ec48498cb2 0x10440e582ef0ed6 0x10bc2af84f9062e 0x117425b84b50fce) (w 0x12a40d981d508d2 0x10dc224844d0946 0x158430a86570cb2 0x162c2a887bf0a9a))) (q (q (w 0x72e1e783df0a9e 0xb7a0eac41f05bd 0x202a18bc3bb076e 0x3a441f44b58832) (w 0x100417f881089f3 0xf0c1e082de8c2b 0x1f9e23f86528783 0x128232dc47d0cb5)) (q (w 0xcd4397480b8826 0x107c250472f86fe 0xf6420c84a09097 0x213632c81490bb2) (w 0x3ce04980f30281 0x16ec105859b00ee 0xb1c3f482c502ce 0x129414d82a30c9a))))) (q (q (q (q (w 0x1d1c331849d08ca 0x15bc2c58577099a 0x213e15182ba8b37 0x113417c81b30c71) (w 0x1764325859b0892 0xf841ea83d107a6 0x122c327865707be 0x198c332835507ea)) (q (w 0xe741ff827c8367 0x16ec2cdc0e50942 0x1f7c2244657829e 0x195c0d985510f7e) (w 0x11fc32984810c92 0x198c405865f06aa 0x202c32f84370cc2 0x185a0d9c6630cca))) (q (q (w 0x211c2ec86178242 0xf841ee834b07aa 0xa8c15e46578cca 0x126c2eb827a908f) (w 0x1484423864d0476 0x192c10586570aae 0x1204324880f0eba 0xba41c985bb029e)) (q (w 0x18542008317077e 0x199433086590826 0x5f40d983a10cc6 0xefc3f345d78cba) (w 0x195e331814f0b76 0x15d418986170799 0x1004170838f05d2 0x11243b584090bb2)))) (q (q (q (w 0x11fc3df86530c96 0x10dc32b83e10aa2 0xe842eb865f06aa 0x19740be86610366) (w 0x198432a865b0cca 0x72c32f41b38bea 0xfd4424880b109a 0x197433086630916)) (q (w 0xe3e330865b0cca 0x16ec0a781cb0be5 0x212423f8653077e 0x1974331848b07ea) (w 0x196c32c872f0cca 0x19540d98661071e 0xffc1cd41b38bea 0x128424e827d06f6))) (q (q (w 0x126422441cb81ca 0x162c2a887bf0946 0x11bc24e438f8a9e 0x126613383f28737) (w 0x113a2ddc4210941 0x6141f945858b0a 0x1f0c25345d787ca 0x17ce0d1827c8bb3)) (q (w 0xb7a2fac3550c81 0x104c0d3461786f6 0x88425b464b8842 0x19562a9844c8443) (w 0x195e10e8223096d 0xb14204820b0895 0x154c1f046598936 0x154c227465b8892)))))) (q (q (q (q (q (w 0x197e1af87e30cbb 0x114a0d9c1b30ca1 0x1002328c2df0676 0x82c16246638826) (w 0x1d761c083f28ccb 0x19543f147c38936 0x56441a465586be 0x19741f047e787aa)) (q (w 0x1c619980709093 0x213601780c102ed 0x75c195837504b1 0x6c6096812b0362) (w 0xef20ebc1550bed 0x1f5a12cc2ad07aa 0x1fc33643758972 0x103e207849690a3))) (q (q (w 0x125e08e811f08d9 0x214e14482a90575 0x215610682110961 0x215e106821102fd) (w 0x19d4008800f0c31 0x14bc10d822090b3 0x88600588588437 0xe7a42cc083040d)) (q (w 0x110c104485b86de 0x1e741a24443840e 0x88633a822090bb 0x217e2fb814f0ce1) (w 0x882430c2b1058d 0x1fda431c2b30562 0x1fde05781c3061e 0x19b20d4c1bd0351)))) (q (q (q (w 0x5642ea486586aa 0x164c288874a82b3 0x175c24e4867854e 0x21341ce45d78942) (w 0x140c0fa484d872e 0x1f5c0e487448a07 0x21a605f817a8e8b 0xe7c1cc82ff05d9)) (q (w 0x1f2a436c36f10d7 0xdd4423486f83a6 0xc7c1e64375844a 0x21ce0cf827c90e3) (w 0x8260bc81770411 0x9ea43ac50d0525 0x9f40d38185049e 0x21e61ea886690ef))) (q (q (w 0x102423284ad0895 0x1c22256c4a1093a 0x1cd40f8487b8f76 0xc2c180839c8e6b) (w 0x21dc015827c90fb 0x21d643a81f690ff 0x2206015802d080d 0x9da441c4130805)) (q (w 0x1fc2cc42778322 0x1d42d1488580f2 0x113a442c8850bfe 0x1214387488786b2) (w 0xd5432d48898cf6 0xd5442e83e08cb7 0x17ec0a985a090bb 0x4642f0488b8d42))))) (q (q (q (q (w 0x17aa446c6870bfe 0x223e349860d0232 0xd12448c3d507b9 0x120c36b489386aa) (w 0x1a7403f85fa912b 0x16bc11986ac912f 0x3c005852a9133 0x89c005489b8e0a)) (q (w 0x89c44d489d845a 0x89c2b9489f845a 0x181c00748a1845a 0x2296303800a9147) (w 0x228e45288a30a4d 0x81410180510c69 0x181c00888a28c6b 0x116419b87c68c0f))) (q (q (w 0x20f417548a388aa 0xd5c1af86ce85d7 0x229e43e8426914b 0x182a13fc19d04fd) (w 0xbc10348a9886e 0xc2c40a48ab8052 0x1282456c49b093a 0xfcc1c082d9102a)) (q (w 0xb6c1b348af915a 0xb5c1b5436785b2 0xd541ef436986d2 0xbec00b803686d7) (w 0xd5c04983e1068e 0xbee2098454806f 0x22c630784810bed 0xb7a459c47d0c11)))) (q (q (q (w 0x11414b48b586c6 0x72439e850b03e6 0x22de0e4842e808b 0x1eca426c0331099) (w 0xb2a45cc18b03d6 0x31412748bb845a 0x9e245fc263117b 0x39c29348c184c6)) (q (w 0xe5c18088028a4f 0x173c1d486f09187 0x231e0298202918b 0x9f413c80bf049d) (w 0xacc15886069193 0x231e46382068c0f 0x64a465c4211145 0x156c27784eb0006))) (q (q (w 0xf9c0d784110ab2 0x16640b086028007 0x219433d415182a2 0x156e23782de82c3) (w 0x219611c823f0441 0x442466c1530ce1 0x119413548cf8196 0xa5425380c70492)) (q (w 0x13643bc858b0256 0xd541f048d1854e 0x233646685f691a7 0x1112038c04f00e1) (w 0xfbc40a444587e2 0x5460a8888a902b 0x9fa2b9c0110ae5 0x1eec456427f81d2)))))))) (q (q (q (q (q (q (q (w 0x9660ad82589117 0x1fb2456c1831195 0xedc0e547ed8316 0x21c00380888397) (w 0x1bd40a485f0810f 0x232e0ec877c8113 0x6a601983ff0351 0xf5446ac76f07b9)) (q (w 0x236616b87c691af 0x178c36b876b0dcd 0x93c00481a691b7 0xfbc1f8845491bb) (w 0x237e014827c87df 0x1d2a213c8d9084d 0x222a46cc54f0b16 0x3c0bb48e1833e))) (q (q (w 0x2386470827c91c7 0x1096201883d0849 0x33a419c8330821 0x5f4200483d870a) (w 0x239e133849a91cb 0x23a62d383590d89 0x23ae24d826304f5 0x3c104c0110411)) (q (w 0x2276113822d113a 0x2c00780110aa9 0xbac20347098e12 0x114c19f81e685d7) (w 0x114e187803e83cf 0xfca476c0e504f5 0xd6436848ef86f6 0x13a428948f18b5e)))) (q (q (q (w 0x144e46c836a89d3 0x81246cc0d708d9 0x195c29748f3846e 0x9fe13f852691eb) (w 0x1282293c02b11bd 0x1662182c307060a 0x109c45148df8432 0x23de073827a884f)) (q (w 0x128247cc19f04f1 0x23f621088fb8f86 0x1f0e20d87c31019 0x16e247fc4750c21) (w 0x2c2e3800f0022 0xe340a045b98b8e 0x3c0058012871b 0x5e22e3c6fd0022))) (q (q (w 0x189a0bcc0110016 0x1b24008800f0016 0x1bf612682788d93 0x692422c4091089) (w 0x71c10141a58826 0x240e24287109203 0x7ca426c0071099 0x2c294478d8f1a)) (q (w 0x1be637c800f0022 0x185244dc0111135 0x1fc3a149058726 0xd22484c36b120f) (w 0x51c301490b80fe 0x180c03f86c4828f 0x243e10b82bc921b 0x2446142814d0575))))) (q (q (q (q (w 0x120c33880e90dad 0x6bc2084913890a 0x1fc3d843f987f2 0xfac2838578922b) (w 0x1b8a12ac25502ea 0xf21f5c481090e 0x1aaa04cc3090132 0x22da21fc535087e)) (q (w 0x8cc1644507886e 0xb2611c82c88a6b 0x13d22bcc1550c01 0xa343f548b787a2) (w 0xaa615485828fd7 0x160e1e983d10a5d 0x64a45bc3d3116d 0x6e0f881f30036))) (q (q (w 0xd7422482f907c1 0xf441aa83188893 0x1d2c3eb844907a6 0x147c2c587bf0ede) (w 0x10dc15e85190a3a 0x112603f86c28633 0x6e25884ef0035 0x180248bc0d30279)) (q (w 0x14cc172491982a6 0x125446a491b88da 0x163e25385d90b1e 0x163c247848d106d) (w 0x123e08f84aa891b 0x228a2c7c4130935 0x221a2ecc2fb03c2 0xacc3154837844a)))) (q (q (q (w 0x247615887e891ab 0xad248fc1670595 0xac446a492184ce 0x50e3bd814291ab) (w 0x1492491c07d0955 0xddc058801905ee 0xf7c253832b0086 0x4ac09f813d07ba)) (q (w 0x12ec3b78589025a 0xa54287850b09b6 0x66153811907aa 0x1e62021c8d50589) (w 0xd6c47a40b184be 0x4b608c82948257 0x206a14ac82f0635 0x129439f84350696))) (q (q (w 0x163c25084650742 0xcae36e86e10f4a 0x228c25083810fd9 0x1b843d283778b1e) (w 0xcec16f43818dba 0x123a26dc4570f7a 0xfac337448f823a 0x19be10581f48a4b)) (q (w 0x7ca26dc37f09b5 0x22dc42b47bd8e9e 0x1b8c23a86e48fdb 0x13b616a84ec8dcb) (w 0x151e27585470769 0x10c2417c8450949 0x72421b80450632 0x85c15e85170ac2)))))) (q (q (q (q (q (w 0x11040ea40458546 0x22d20eac45708b2 0x7560ea831986c2 0x34c39e857f03e9) (w 0x15fe15e87310a2e 0xcaa422c1c90525 0x147c2c5876f08fa 0x1b5c10582bd0a32)) (q (w 0x1b9434486e70546 0x1edc1c0432b8dc6 0x1cc0e387a68703 0x34c12487310526) (w 0x1b740cf887304f2 0xaf428b850b08fa 0x1b8c34486e70546 0x22ac3b6450b8a4a))) (q (q (w 0x21cc46488c70dfa 0x82c3db86dd033e 0x180429286530a16 0x231c45588688a17) (w 0x194e0cf887304f2 0xe04300832b0d3d 0x11242bf432b8dca 0x149434486e70546)) (q (w 0x1a7c285832b042e 0x98c457432b8c02 0x15e419543819116 0x80a195c6d70d3e) (w 0x1f7a224c8c703a2 0xd8c22c450b8742 0x18542504363882a 0x10641e184a08af3)))) (q (q (q (w 0x15fe0ca88c88787 0x7243ad850d052d 0xb2c11f88d48a1b 0x201230ac32b058e) (w 0x1c9234fc413046a 0xf823b6c47908fe 0x1dc36948ab8e86 0x5043a781f6916b)) (q (w 0x1c4e23e87128e9f 0x1d1c3cd838d068d 0x1e8a46ac5570a9a 0x23541f0838b0712) (w 0xabe27482ae8713 0xbea274c32105bd 0x17b23d1c1eb03c6 0x11c0fb48d588fe))) (q (q (w 0x26c47948f58322 0x249e23f86f0924b 0x24a633b84130cf5 0x16b2495c30f0079) (w 0x229645285a306aa 0x24b636583570b51 0xf1220dc41b0809 0x127424d837f0616)) (q (w 0x214642885f6925f 0x36c498c07f0281 0x8bc0ca82069267 0x174423a85ce926b) (w 0x5e60078178926f 0x1f3244dc7051135 0x1f6a49cc21500f2 0x142c1f047db80b2))))) (q (q (q (q (w 0x147c3df876f089e 0x5dc13c450b8a3a 0x1baa49dc00b001e 0x154c3fc493d88fa) (w 0x19741b5455386d6 0x13ec13d465d86aa 0x197e204865e89f7 0xda49fc19b1191)) (q (w 0x11d42d840378986 0x250615485828987 0x12724a1c3d50bd9 0x15cc49d455b8ab6) (w 0x1f563ea871a9277 0x23d613e88f50495 0x9be13782711229 0x12fe28b8273097d))) (q (q (w 0x3724a2c4750da1 0x96c25244d189a2 0x1b963b686e484b7 0x251e36684370d9d) (w 0x1c424a4c77106d5 0x1b763db86dd08fe 0x14b23dbc8d50bc5 0x2356007800b0022)) (q (w 0x1a9a0ddc1bb0ad5 0x5242ef456b88fa 0x252e26786da8bbf 0x5e24a6c1eb08a9) (w 0x120429541db83b6 0x884005800f0022 0x120423e86768443 0x19dc481867c8cef)))) (q (q (q (w 0x253e03f81f69207 0x16aa4a8c119027d 0x165a4a9c59f0392 0x18324aac14902a6) (w 0x4642c948df91be 0x1a5c39485ef0c22 0x1a1c3ad86cc92af 0x226044861292b3)) (q (w 0x256e34981c90e2d 0x169c47480790e89 0x4449d40798d8a 0x39441d88ec8023) (w 0x6140c482468b4f 0x20ae0b4882a9077 0x5664aa81590b31 0x182c2f481491229))) (q (q (w 0x1fc2fc493b8d9a 0x1d14306495d8d0e 0x21d24afc5f90c26 0xf5448448758392) (w 0x258e23e870c92c3 0x168e36782190b45 0x165a4b2c1490fe9 0x223c10c859f0232)) (q (w 0x1b5400c85e092cf 0xb1a4b4c6b30d8e 0x34c4b2496b8c0e 0x5540a785c092db) (w 0x5540af85b692df 0x53c0a485b482bf 0x16dc0ab85d492e3 0x9140b5497192e2))))))) (q (q (q (q (q (q (w 0x23524b9c2c7058a 0xecc36948d58e02 0x11d430749758b86 0xb260b382c892ef) (w 0x1c224bcc3b30d2d 0xecc2ca497b8766 0xf7c4ba83570b62 0x1334079497d87ba)) (q (w 0xecc39440f38e8e 0x25e42df497f8ba6 0x170c44687e492f3 0x1f961ea85ee8b87) (w 0x26062f083d50da9 0x260e39183d50bd5 0x247a3f2c7e50e51 0xd407d4985847e))) (q (q (w 0x25d41aa873681f7 0x16da4bac3dd07be 0x1b520aec15302ba 0x11d444d4987928e) (w 0x262e3d488c89313 0x251e36a89470951 0x234413d84df122d 0xac436449178232)) (q (w 0x1b260b382c70f92 0x1b7438f84131041 0xd5c1aa86e50b5e 0xd2c1c3847f0da2) (w 0x1b2444247c987c2 0x17fc2e180db0282 0x11fc30745c381e2 0x155c3a385c31266)))) (q (q (q (w 0x21ec2b945c38f92 0x25c40a7896a8d93 0x170e07885c3028a 0x22aa3e4c18511f9) (w 0x1f4247ec885114a 0x23f411f87d1930a 0x60c0c2876d0f92 0xea42e180db029e)) (q (w 0x61449f86dc81b7 0xb1415985e29267 0x1b64344823b0032 0x18ac37386290d6a) (w 0xe7c019886a8c57 0x82c021496b84fa 0x10dc1aa874511b6 0x1b0c36f86e100fe))) (q (q (w 0x2232021c6e70d12 0x236e0a0813d00fe 0x1d41af82190e89 0x18560b38614931b) (w 0xb1c162823f02d5 0x263e0c18185056a 0x127424d83bb07c9 0xb140f281389323)) (q (w 0x7a416241e58566 0x168a0f4c2390152 0x221445281f5068e 0xb2615982c89327) (w 0x5ac3d882b30cc9 0x19960f7863d110a 0x253611d894d0589 0x263e11f891f131d))))) (q (q (q (q (w 0x1cdc38d898d0b61 0x1cde4bc897f0766 0x59c16382b111c5 0x1cc3a148e38592) (w 0x25e616d83c68e87 0x91c0b582b10589 0x15e24bfc1890c7a 0x12822bcc0430826)) (q (w 0x265620986630726 0x4c0e4807f0e9d 0x3a30ec61d0c4e 0x189e0f7897f0cca) (w 0x260444688670bc1 0x178634386d50d9e 0x17a2446c93b122a 0x1c74366871712c2))) (q (q (w 0xd2c08987ee9277 0xf724b0c341079a 0x25841e7833d0e86 0xe4418b831d00c6) (w 0xb14133849d0742 0xcf606981890852 0x256c0e485f50d31 0x138c3df84ff03ee)) (q (w 0x10242f0807f0282 0x82c49d833d11f6 0x187431388e3111a 0x23dc25a803f132a) (w 0x7bc40287bb0af2 0x9e4017817d0322 0x464433433d81a6 0x3c419e45e187aa)))) (q (q (q (w 0x1b7219ec0db029e 0x178c0b3897f0826 0x1ad436c86890032 0x189e0f786e70c52) (w 0x7cc1f0835712a5 0x13fc2a689590c53 0x22140a084e309ba 0xe4c2038991048a)) (q (w 0x82c1d0817d0c4e 0xb14163849d0936 0x9d4127825f04c6 0x3c419e8249017e) (w 0xcf606980db029e 0x189e399847d0e49 0x262438446b58766 0x1ad607886b48db3))) (q (q (w 0x11de23a84770e21 0x5ac399c2b31051 0x82c1f782c50596 0x1c6a3a1c8850f62) (w 0x250c393482992ae 0xecc23a83dd10cf 0x13743bc854d1052 0x1d0c41688db09be)) (q (w 0x3c437280e70c3a 0x64419e80d3029e 0x19944bd461d805e 0x3c40f7897f11fa) (w 0xd5438f4665829e 0x25d41f084751302 0x13743bc854d1052 0x1c123a1c8db09be)))))) (q (q (q (q (q (w 0x255a414c87b08ea 0x1d0c26f83b30ef2 0x238c3a1c93b11b6 0x10c07386651052) (w 0x34c06d814f01e2 0x18740178191067a 0x3c439b404384f2 0xf841aa89828c3b)) (q (w 0xc4c1e646659302 0xb841ca81230692 0x5ee05f840702f6 0xf3c0bd86b50c51) (w 0x14fc2a6895912fa 0x50427184dd09fe 0x3c4372888501d2 0x5f413a80d3029e))) (q (q (w 0x18a609183cc82f7 0x3c44b9824502f5 0x9d43d482c50416 0x1d0a0bdc0bf049e) (w 0x25fc0b3814f01e2 0x93c3d482c702f6 0xcf402180bf04ea 0x10e07881ef01a6)) (q (w 0xe7c497838307e5 0x30c05c80c503ca 0x23ec364824f07fe 0x122c31e897f02d6) (w 0x9f413d87bb0702 0x79647588fa82f7 0xcf636883570b5d 0xf8419e847d1259)))) (q (q (q (w 0x22140fa85010ede 0x127410582450742 0x93c12f8263058a 0x7bc209864b0012) (w 0x28c1a043838322 0x97c21482c5058e 0x93c3c980630312 0x3141e583c9062e)) (q (w 0x15e413d839f073a 0xe040bd81a307fe 0x9f40be81e50706 0x5ee0f787bb04f6) (w 0x1fcc0c0806705bd 0x79a2bcc18d0346 0x69c453884d0e76 0x1c41e6836d0af2))) (q (q (w 0x1b9408983cf0272 0x12ec3b7813f12fa 0x25cc10581f50a02 0x97c1268261058a) (w 0x64413d81ef0312 0x1c6442817d04fa 0xf1c4a682dd0ae5 0xe7c1cc87f307fe)) (q (w 0x18ac004836f034e 0x5ec0f78071049e 0x924078814f01b6 0x5f4021827d04f6) (w 0xe7c1ff845480e3 0x2406281eb034e 0x97c127862b056a 0x1c4122882d058a))))) (q (q (q (q (w 0x7bc13d827d0492 0x1c60a780db0086 0x1c1c39480190bdd 0x79e34b86c10c86) (w 0xb6c2b9836503d1 0x9c23983c705ba 0x314045839f0732 0x7a613d824f001a)) (q (w 0x1fc4ae817312d1 0xf720f8c1f503e2 0x7c4280876f0cca 0xb1c16281670416) (w 0x25fc13d824904be 0x1fc42e41f183de 0x264c06287ce85bb 0x9f44bf8191049e))) (q (q (w 0x1e0c3cd81ef04f6 0x22941f085570a9a 0x5ec03886e50c3a 0x3c40a780db0086) (w 0xecc47181e6878f 0x7a40c681f1049a 0x9f412481910346 0x1c40f786e504f6)) (q (w 0x53c06d804302f6 0x1c82038c3c701e2 0x1ca42d8871b131a 0x11dc0f3418d8d2e) (w 0x93c12f82c702ce 0x9f412481a70012 0xf1c0f7814f04f6 0x3c4021817b00e2)))) (q (q (q (w 0x1c92021c0db029e 0x11d439340718e26 0x5ee0e4894e81b7 0x24fa038c47700e1) (w 0xd2c22c41e9830a 0x50426e854d07c2 0x25ac49941f1829e 0x7c406988770eee)) (q (w 0x263c0f481ef110a 0x6f40cc80f10482 0x66602181851192 0x6640c388af00e1) (w 0x10c0c288c903d2 0x6f42508626830f 0x61c1d083b31192 0x3c4021818503d2))) (q (q (w 0x1fc1aa88aa8087 0x6664a286d2830f 0x24c20f8c4750e41 0x11f438743c78e8e) (w 0x1b2c23e86d088ab 0x11de03f887488e7 0x143a2b9c7c90b85 0x5f44ca457991ae)) (q (w 0x183c459841303ca 0x15ce02185730c02 0x10c2b989770c21 0x237c48f85d48ae7) (w 0x10dc3eb876b0416 0x184c2fc860b0c1a 0x10c2ff860d06aa 0xf842e1c5510f7e))))))))) (q (q (q (q (q (q (q (q (w 0x17fc2b9860d06aa 0x261430345738086 0x263c303461d858e 0x166402180f1058e) (w 0x15cc0a2897102ba 0x200a2b9c04301e2 0x107c2098805117e 0x257c30546078842)) (q (w 0x18341aa88df110a 0x170c1b546278bfe 0x128424e86070c1a 0xea430083b30c22) (w 0x17fc0f785730742 0x59c30e45c38086 0x182423e860e8c3b 0x175430e86268c57))) (q (q (w 0x181c30985c307aa 0xecc30884a1093a 0x15cc1d083a90c02 0x16622b9c04303de) (w 0x15cc4b8815d0c3a 0x1962021c04301e2 0x128c3a584650536 0x15442a787bf0b16)) (q (w 0x1d4286415d87ba 0x223c2f585ad054e 0x128e39186930e2e 0x46403a87410fc5) (w 0x15ce34885e90b56 0x19542cf85e10b2d 0x1e343f14599886e 0x1a642d981c900ea)))) (q (q (q (w 0x5a425185730b32 0x1fa416282c70416 0x247415988d48ae7 0x17ac2bc85928b57) (w 0x1a4c38b85ab111e 0xacc2e345798e46 0x1d1c4b645ab923a 0xf74124855704f6)) (q (w 0x16ac2f483d50032 0x1c7435d86370df6 0xacc00845ab8d22 0x21e42cb45ad923a) (w 0x166410c89670b3e 0x1d410c850c8b2f 0x1a642f885b30232 0xe4c3f0450d8b2e))) (q (q (w 0x16b42ca45978062 0x514163815312aa 0x1f8c10c878e8b33 0x92400c45c380ea) (w 0x1c6c2f085ee8b8f 0xad416145f18e42 0x128448281e48c0f 0x174230ec6630826)) (q (w 0x5f42e7861d08ea 0x99c08282c68c4f 0x163c25088fb03ca 0xacc36c46378826) (w 0x245a31ec91d0fd2 0x1f942f781e70492 0x196639486970e12 0x1c0c34a85c70bd9))))) (q (q (q (q (w 0x11d447686bf0c7e 0x36e06d85c78dca 0xb0611d82c10cb2 0x17bc0f3845f0fcd) (w 0x36c39487250b62 0xb0416286598536 0xb1a160c63d1056 0x18f441582c10cb2)) (q (w 0x20ac31b863d02b2 0xb060f480430c4e 0xb240b388610b71 0x26342f085950b6a) (w 0x16fc2e985cd0b96 0x1eec2d687e88593 0x9ec069888c8b6b 0xad43d4825f0322))) (q (q (w 0x16e6165820b0472 0x16ac2bc850d02d2 0xb242da85730536 0x15ce0f480430582) (w 0x82c25683bf0f6d 0x17ac2f484370536 0x52404482c70596 0xb242da8573028a)) (q (w 0x22602181e90582 0x23242d981910b85 0x82c41d84a30b8e 0x15e2251c18d03de) (w 0xb1414d85ab0a1a 0x10c164863d0946 0x5a42dc82c68947 0xb24044863d0946)))) (q (q (q (w 0x128e0f480430582 0x5242f784750bd9 0xb24044863d0946 0x2260f480430582) (w 0x36c476824903cd 0x10c49b40db8dca 0xb0604483a11016 0x20ac31e815901b5)) (q (w 0xe8440581e90582 0x99c16240db8112 0x78c49042c19076 0x78e0b482cb058e) (w 0x93c01e82610219 0x42c1be80d08947 0x34607288ed0732 0xdf6373898d0d11))) (q (q (w 0x12b63d286df0b4a 0x34c3d883890b45 0x12b40868885114a 0x68c0e58385007a) (w 0xb0446483f30322 0x1eec0f783f50b32 0xb242508419093a 0x36c04483a1101a)) (q (w 0xb242da81e30086 0xe84021880d093a 0x1652086c0db0112 0x174c2e685cb131a) (w 0xdf437041cb8b7e 0x1a5a0f1c6df0b4a 0x1a22160c7290be2 0x1b842f186e70bc2)))))) (q (q (q (q (q (w 0x34416083a70dbe 0xb9c06284a281a3 0x23b427c839d0732 0x72c1d381e301ca) (w 0x3160f483a1031a 0x5a406881e90c79 0x36c08680c5126e 0x22602180890742)) (q (w 0x5942da81c10595 0x2322062c91d11f6 0x69a068c7bb115e 0x36e13e80338066) (w 0x8fc303410d873a 0x23220c6c1850306 0x173a0e5c80511ba 0x22402185c908fa))) (q (q (w 0x1c344c685a8847f 0xb06387868f0e2a 0x9f4072848303c5 0xb1412081b90582) (w 0x78e0c28183056a 0x8fc04480c500e1 0x91c1c1827c818b 0x126c16282c7020a)) (q (w 0x98c0c4825f093a 0x7bc0f188050396 0x3140ac823f0112 0x72a0acc08900e2) (w 0x5a40c688050f02 0x7bc11f80c502b2 0xefc2cd40898112 0x31423f8600818b)))) (q (q (q (w 0x16dc30788ff0c1e 0x22431580890086 0x2ac184803e8087 0x70c2294089814a) (w 0x8e011809882b3 0xcaa04cc1ef087d 0x6143e1418d8c2a 0x8fe210869e83c7)) (q (w 0x20ca123c3ef0f65 0x52400c42c187ce 0x62e0c581d48033 0xe020eac7bb115d) (w 0x52c07942c98f76 0xc261f784da81e7 0xd120c5c23d0315 0x7840bc437d86ae))) (q (q (w 0x9ec45e896a8703 0xe1621b86ec8707 0x1bb21d3c9270dad 0x67c212407980f2) (w 0x91e213824687df 0x91a1f9c2b30f0d 0x8d43cc87d31172 0x91c0de8448884b)) (q (w 0x1dc36841bd9146 0x109e1708630848f 0x1036206840b0ef9 0x1bca0f3c1e70de5) (w 0x15fa21fc1b30086 0x89c1624449830a 0x11d437844538566 0x137a251c1b30086))))) (q (q (q (q (w 0x5f41f744ad91a2 0x1c40f484a309b7 0x4b6153812c8a1b 0x194a03cc0790d15) (w 0x10fa26dc4db045a 0x136e03884db0a1a 0x109421fc4a3087d 0x114c0de442589b6)) (q (w 0x136c21f8425046a 0x136c21f82350ca6 0x10963118804837b 0x1e42034c0690681) (w 0x39c436443f81ce 0x25bc0af85fa8947 0x2a4030816c82bf 0xa8c34a44db815a))) (q (q (w 0x15ce1aa869c8a1b 0x1d322bcc7350579 0x21242ab84930a42 0x1d32249c21707c2) (w 0x124424a844f0972 0x177c2fd4491842e 0x15fe03f86ce8973 0x17522cac1630261)) (q (w 0x12e625c815b02aa 0x166635381550c11 0x103212dc25b0575 0xaf4227829f053a) (w 0x137428b84e30f7e 0x168e0aa8610881b 0x1fb22d5c08111e5 0xdfc40145b390a6)))) (q (q (q (w 0x13ee28784fa8b6b 0x3a2dbc20b118d 0x16a2dcc89d0f0a 0x15c1e645bf83fa) (w 0x2f443845c38886 0x82c48045c7801a 0x100c0dc88ac8b97 0xb7a201c1a50826)) (q (w 0x2ec06745d38e02 0xb4014839c8bab 0xd5c3ba881c805b 0xcd619a857a8bbf) (w 0x15ee00480bf1001 0x17860a780d91211 0x1bba2f4c8a90c19 0x51c2f24385870a))) (q (q (w 0x81a0a3c4b90d42 0x1d4435544b9846e 0x6860d088588be3 0x1bd20cbc1970835) (w 0xde42da441b870a 0x1dc112873886f3 0x17ac0ad86ee8b6b 0x168e2d186f282b7)) (q (w 0x1c920ebc1d70ce1 0x19fa303c47b0902 0x1856303867d08ea 0x72a0f3c1e70c21) (w 0x202c24e880504c6 0x184603b81408397 0x113c22681d90581 0x210408c86948c47))))))) (q (q (q (q (q (q (w 0x173c06c86d106aa 0x5a437888b10bda 0x189e0a2826d02ce 0x7cc226842b0e31) (w 0x1d3425f87388857 0xb2c35644bf842e 0x882318c20b042e 0x554378463784ce)) (q (w 0x85c13784be8c7b 0xf1c2bb426f80fe 0x9ce281844f04e6 0x1fc2d788f10432) (w 0xd5437843c78da2 0x18c403f8272897f 0x1b441e38169097e 0x202c38f84a10812))) (q (q (w 0x9b448183eb077e 0x8e431b42738c0e 0x240c40682cb058e 0xfac1df849d04da) (w 0x9cc0a287050c0e 0x1bc21e3c26d1162 0x9cc1e385af02a6 0x18da139c26d1162)) (q (w 0x203416582c7044e 0xefc24e826d1206 0x177a113c60707d6 0x1c9c1ea86950232) (w 0x16bc37888b10bda 0x89c0a2816902ca 0x9b438282730366 0x184430742278da2)))) (q (q (q (w 0x1d842bb82710e8e 0x16bc4788225106e 0x51411386ad0da2 0xfac1df880b0e3e) (w 0x9ce303826d1206 0x129a1e3c3d50e4d 0x45449144bf855a 0x4f40a084b1022e)) (q (w 0x1c9a08ac2710502 0xdac2a7858b097e 0x58c2f686f1078e 0x89c35686d104e6) (w 0x1194405871f028a 0xefc2508409093a 0x9b4481860707d6 0x9ce3a3861084e3))) (q (q (w 0x452140c427068d 0x45614183d50eea 0x14fc2a684b3006d 0x138c26e82ab0996) (w 0x1dc11286110e62 0x14ac11488c6806f 0x2ec0d48221007a 0x43c085849f0386)) (q (w 0x20fc138870511de 0x9bc0d9839d05ce 0xefc1cc880b0e3e 0x1ab4303890307d6) (w 0x1b4413688b1044e 0x43e134849c8177 0xfac1df80bb0216 0x1c7a05dc2710c0e))))) (q (q (q (q (w 0x181c2c682bb1292 0x42e368826d1206 0x42c2d78283006d 0x4d409883cf00c2) (w 0x9c4078863f0e06 0x202c38f850d01a6 0x14ac36888b11206 0x1ab405d80e301be)) (q (w 0x181c1f583bf044e 0x184099403784da 0x106401e83d9026b 0x1c1401b8267093e) (w 0x2ec07180df0a56 0x94c0c2826d1206 0xefc13888cf0196 0x14ac091860707d6))) (q (q (w 0xfac05d80e301be 0x10f410e8586806f 0x42c1b581150aa2 0x18fc35f870307aa) (w 0x1c62085c6d106aa 0xdac2a7858b0e96 0x240c405871f0a1a 0xefc11386ad0da2)) (q (w 0x456136860707d6 0x294114822f0441 0x18404081330202 0x1dc11287308353) (w 0xf3c09181a90b5e 0x42c2f68037022a 0x1c7c13781b30a1a 0x37c071852b1016)))) (q (q (q (w 0x240c38280bb01a6 0x181c1f583bf0da2 0x22c413882270d5a 0xde39386f104da) (w 0x1ab401b863d1161 0x1c9a01bc26d044e 0xf7c39f83b11282 0x153422c89110696)) (q (w 0x104c10582110a2e 0x24c438f873909ba 0x1afc381826f00fe 0x9b448186070c7e) (w 0x53414280d90da2 0x2ee37880370b9e 0x116419b83171015 0x1c14209823705f6))) (q (q (w 0x2ec0d983eb0c0e 0x2ee13689031162 0x49c06fc1390bd9 0x244407e829b018e) (w 0x44c2ab852109ae 0x1cbc3f783e10672 0x181c38283a1062e 0x53414280d907d6)) (q (w 0x3e2063c0370b9e 0x195c23680350192 0xeb41d8852f098e 0x1d8c39f807b00fa) (w 0x147c26e84d50ede 0xa1406c85170a36 0x3261118355029a 0x38e1d683b10a5d)))))) (q (q (q (q (q (w 0x1f412e80b30f95 0x135c3b180fd00f6 0x1fbc1f085570e8e 0xaa4393410b81b2) (w 0x42c093c0e3022b 0x87411180c91222 0xa1431f86bf0e06 0xd5401b85cf029a)) (q (w 0x6a619086d10de2 0x10243b788090e7d 0x6a415f87610a3e 0x173c0a682850c0e) (w 0x1b443788355006e 0x5343ef87608353 0x454488422786aa 0x88c31f80c901c6))) (q (q (w 0x1c140d48317044e 0x173c14286f107d6 0x1afc30386d1006e 0xe3c1ef40c98e06) (w 0x8be15485830876 0x1efc00e83270ff1 0xd542a685510f36 0xcb4403801c84df)) (q (w 0x1044137836b064a 0x761aa85330abe 0xd54488822f0e4d 0x89c31f814d0446) (w 0x1c7c1f58705062e 0xdc2e782850de2 0x1c0c35f86070da2 0xd405980f8845f)))) (q (q (q (w 0x4f403d807d08da 0x146c26e84d50ec6 0x74263822f0a2e 0x121c31f83b10192) (w 0x89c111814d01b2 0xfac38281a9062e 0xdc2e782850de2 0x1214303847b0da2)) (q (w 0x244200ec71f0d7e 0xf8408585570a42 0x89c10e8223003a 0x1c7c1aa81a9062e) (w 0x1c0c382808d0176 0xfac303863f0d7e 0x173c0a682850da2 0x9b445886f1006e))) (q (q (w 0x1164063880a803b 0x1ce438f820b0826 0x16bc19e80770b6a 0xa140a686f1003a) (w 0x36436889030c0e 0xdc2e7826d1162 0xf841d0880a803b 0x240c30386d106ae)) (q (w 0x13742a686f104da 0x1b4403b814b0282 0x1ee01b85cf01b2 0x5f40d289250a69) (w 0xe6c11083810f46 0xbec1b082df062e 0x16bc122882106c6 0x1c1420987c900f6))))) (q (q (q (q (w 0x9b448183eb0c0e 0x74356836500f7 0x22205dc26d1162 0x1fc0d988990342) (w 0xa52044c5af00e6 0x13c427585370a62 0xdac1f083d10762 0x15342fa8347068a)) (q (w 0x138c26e87bf0a7e 0x189a063c14f0282 0x224064c1671286 0xc8419c86f1018e) (w 0xc1425084090176 0x121435f87030696 0x173c06c86d1090e 0x22c403d871f006e))) (q (q (w 0x240c303880d0b5e 0x1c9c00e86ad04da 0x2ee44c82ca8113 0x31e356807f0366) (w 0x1ab207cc7f70941 0xf542f040bb8176 0x42e03585ed0de2 0xe6c24e84990585)) (q (w 0x1c1407c810b0442 0x1c7c01b85cf0da2 0x240c303880d00f6 0xb1a07cc72704da) (w 0x8841cd849d0932 0x203438280f90472 0x3e613689030c0e 0x16bc07c80bb0365)))) (q (q (q (w 0x32437840bb8d5a 0x1c7c39380890176 0x22c400e86ad00f6 0x189a044c5af04da) (w 0x1d8c063816710ce 0xd541f085570e8e 0x2241d086f1029e 0xdc2e786d10b5e)) (q (w 0x74356807b0e3e 0x17a044c26d1162 0x5c049808f043e 0x132429882e50002) (w 0xec4192852f09d6 0xf841b58125075a 0x1afc38186f102d6 0x61ac808d0b9e))) (q (q (w 0x17b41f988610441 0x1bc4000836b078e 0x181c2428705032e 0x15342658903090e) (w 0xd1c170834509ba 0x52c0a084e30a7e 0x1dc01b85cf01b2 0x1ec38f808906b2)) (q (w 0x9b4458801d0d5a 0x86421540018da2 0x14fc1a280010cc2 0x50427187bf09fe) (w 0x22403b83590296 0x74356807b0e3e 0x9b445880d90da2 0x72a000c0370b9e)))))))) (q (q (q (q (q (q (q (w 0x194c0d940178b76 0x7201bc20b003b 0xda02fc20b0432 0x1e2a01bc2bd121e) (w 0xafc0ec81ad04ae 0x145c22581f5057a 0x138c26e87bf09fe 0x230424e407b842e)) (q (w 0x23e14081408113 0x1b4205dc4dd0f36 0xdec24e40c780fe 0xe6c2dc40c98732) (w 0x56429584db002e 0x32407280e901ce 0x19f4382831705be 0x1164210841f0002))) (q (q (w 0x1d7c13188ec802f 0x204a064c089093a 0x3241df81590ebe 0xcfc22080a91136) (w 0x115c000867d002e 0x5e22c8421083e 0x984028813902d9 0x1ea413c8181058a)) (q (w 0x23da06cc5270dfa 0x2040bb80f9849a 0x149c44d80d90c96 0xedc1df83090316) (w 0x116421080010cfa 0x23dc0bb4095812a 0x127432582630102 0x23bc40140d98112)))) (q (q (q (w 0x25401680d9093a 0x1164209841f002e 0x1ab204ac0010cfa 0x433e8043042e) (w 0x10fc29540d98de2 0x19f401680810217 0x42c33e41258002 0xc3c250410b8002)) (q (w 0x13444d80a90192 0x81c426810b039a 0x19f40928935040a 0x39c47540c98002) (w 0x1bc031889b0a56 0x6743af83e50152 0x18e49a8207033e 0x1e6c1a382e110b5))) (q (q (w 0xd5407383e10a9a 0x20404186d10a56 0xc5c1dd806300e6 0x6cc06483a1077e) (w 0x1c1404a871f01b2 0x51437880010cfa 0x20e074874880c7 0xf7c19681b70c71)) (q (w 0x1534226844f0126 0x138c26e87bf0996 0x91c1af81530282 0x1afc38185af00be) (w 0x19f4405871f0de2 0xbaa02fc6dd0002 0x21cc070809582fa 0x1b4403f81b3033e))))) (q (q (q (q (w 0x32636e80010cfa 0x16b2070c0891191 0x1ab42f687e90ffa 0x1c140a281550292) (w 0x42e000867d0de2 0x10c16584f30365 0x1c9a092c169058e 0x56634a814b908e)) (q (w 0x49435686530416 0x1c14000867d0de2 0x95c1ad862282d3 0x1ec3a681af0006) (w 0x5a433080d90f62 0x13743df8517006e 0x18fc381814109c6 0x1ab4085880b0e3e))) (q (q (w 0x433e86f1024a 0xe8402f80c90e0a 0xe9423c84830c1e 0xe2c37883a30752) (w 0x1db446283870dba 0xf7c196844c8007 0x17e1ad854d0ada 0x4fc00f80b501b9)) (q (w 0x31c03dc14103ea 0xb5402f84dd0e7a 0xed42a28549099e 0xc35f870301e2) (w 0x19f402186ad02aa 0x122c378860f0002 0x42e063860e8193 0x5fc0ec87df0895)))) (q (q (q (w 0x243c27a82870516 0x145c2b6805f0e9a 0x1ab431f86bf0e06 0x1bc4000867d0086) (w 0xfe41ad87c0824b 0xafc2ac86db0a3a 0x35c07a80470956 0x7d409f81f301aa)) (q (w 0x137439e810b0282 0x122c06485cf024a 0xe8431f86bf0e06 0x19f402186ad02aa) (w 0x326378860f0002 0x124407ac3550da1 0x1ab40aa80c90e4a 0x183c000867d0086))) (q (q (w 0xc8c4a540c98de2 0x1fc1a4807b0176 0x1cf43cd82e10da2 0x39428b839d09ba) (w 0xecc24a85cf057e 0xe8435f87030e4a 0x1ab40aa80030dc6 0x183c000867d0086)) (q (w 0x13a416a407b8de2 0xe6420f854906f6 0x3943b483b5093a 0x49624583a101e2) (w 0x128424e841f0c2d 0xe64382832102d3 0x65e03f834682db 0x452034c44100d1)))))) (q (q (q (q (q (w 0x1c0c15f82bd0516 0xfd406d41158c7e 0xe740b684f50912 0x1ec1d085bb0916) (w 0x1b8c0f780c90e3e 0x1afc000867d0006 0x5a446140db8e06 0x145c08a852f0642)) (q (w 0x1c14085814109ba 0x1ab40aa86bf0e06 0x19f4378860f0086 0x128440585cf0002) (w 0x4941d080db01a6 0x1b8c064871f00f6 0x1afc000867d0006 0x1a5203dc7050e06))) (q (q (w 0x212c17640c9908e 0xe7413e819f033a 0x19f400186e30742 0x5540a080d30002) (w 0x145c26e860f0de2 0x183c378815502b2 0x5aa06dc07b0366 0x6404d824911da)) (q (w 0x114c0f585ed08ae 0xb2c34a889b0ae2 0x1e6411a872704ce 0x1c0c06d86ad093a) (w 0xe84378863f0d7e 0x19f400186e30c1e 0x36e03d81b30002 0xecc2e780e504f9)))) (q (q (q (w 0x36c0388725033e 0x6cc00186e30de2 0x36e000867d00f6 0x1efc02f88cb0899) (w 0x138c26e82870516 0x5540a087390e62 0x9f443982c880bf 0x10c0d980e511da)) (q (w 0x42e000867d0de2 0x9f443982c904f5 0x19f437880430366 0x3d422741158002) (w 0x34c0a084e30f7e 0x42c2e7814f022a 0x128420484470de2 0x67c070410b8d5a))) (q (q (w 0x6cc08580e18dba 0x19f435686f10086 0x197c24d410b8002 0x23241638263028a) (w 0x9e4105889909e6 0x6cc382819f0ca6 0x19f435686f10086 0x9cc2ab41258002)) (q (w 0xb1444c87530da2 0x1ab402181b304ce 0x1bc40a780010cfa 0x49436e83bf0b9e) (w 0x34c307875d0742 0xeec1f2849b022a 0x111c1d081250dba 0x23bc46141258d5a))))) (q (q (q (q (w 0x194a0a7c4a1093a 0x10c0d9814f113e 0x19f408a80e70de2 0x91c08541158002) (w 0x99c162820b1132 0x10c0d9860f022a 0x1ab424e84470de2 0x6cc07080010cfa)) (q (w 0x19f435686f10086 0x112409240e18002 0x1ab402181b301c2 0x38637880010cfa) (w 0x433e81bd0d59 0x5a070c0e10217 0x23b418b816b06c2 0x99c15880b1093a))) (q (q (w 0x1c140ff81dd1136 0x262c32986dd0596 0x1c7c11a82c50f92 0x1bc402181b301c2) (w 0x433e86ad0216 0x5ac2d58176802f 0xac405888ed11ee 0x4560ce82350596)) (q (w 0x119424e83bf02d5 0xf7c2a7858b094e 0x115c1e3834b0136 0x226c22981eb0bda) (w 0x262c00b8205022a 0x1c9c14d86dd028a 0x1f2416286530596 0x38438f82350216)))) (q (q (q (w 0x19f435680430366 0x15ea00bc6f10002 0x2140c582d9076e 0x93c13d800d0eee) (w 0x65444d819d04f6 0x19f432986dd040a 0x20f409940e18002 0xf3c1e3849d0bda)) (q (w 0x5bc1f083df0742 0x16ac025854d067a 0x5040bb863509ba 0x38406980e501ce) (w 0xadc378860f02aa 0x67432986dd002e 0x433e820500e6 0xc9410d80da81c3))) (q (q (w 0xf841ef82e3075a 0x14fc2a6837d068e 0x5042e784e309ba 0x1afc38180d301ca) (w 0x1bc4000867d0c7e 0x183c36e8711002e 0x46409885ec81b7 0xe841df818f02de)) (q (w 0x98c1308695093a 0x1b4406d827b04be 0x183c2d78151067a 0x5dc31a85ab0096) (w 0x1b7400b82b70de2 0x1cc0ce81950ca6 0x94c000867d040a 0x1b7407080f901c2))))))) (q (q (q (q (q (w 0x12e000867d0ca6 0x4641ee876f09f5 0x4e42f687ad078e 0x12741d08317066a) (w 0x9d412f826304c2 0x1a54000867d0e0a 0x386378801702aa 0xc5c1c883350799)) (q (w 0xf1c06f410b8e0a 0xb7c1518835066a 0x99c134846f0e4e 0x128424e841f08ca) (w 0x194c36e87050216 0x55434a80010cfa 0x259206fc6f1002e 0x17b41e38119095a))) (q (q (w 0x1c9c16f83350272 0x107c133826908de 0x37c1d084a1093a 0x554070827b01a6) (w 0x15c02c86950c1e 0x1c1407c8177009a 0x194c36e80170de2 0x12c000867d033a)) (q (w 0x17b400c872681bf 0x183c2bd872f0272 0x1ddc06180b90492 0x115c34a817711ee) (w 0x77c0ee81cd103e 0x12c06f889b0702 0x1c0c3828195033a 0x1b74378863f0d7e)))) (q (q (q (w 0x66000867d0ca6 0x149c025c0e70a55 0x6410388c704fa 0x433e86530dba) (w 0x24c07b83e08033 0x8942da84cb0a9a 0xcf436884e309ba 0x1cc04081410b5e)) (q (w 0x20c2049c0170de2 0x103205cc82507f6 0xf7c05c80e30cae 0x13742b1853f0a9a) (w 0xd541d684df09c6 0xd0c1fb87f88173 0x15942b085410ada 0x14bc21c83150862))) (q (q (w 0x50409e807d092e 0xeb41d883550172 0x18fc35f87030da2 0x1c7c38880170de2) (w 0x1c9a05cc253038e 0x14140ba82930546 0x12f40a0807d000a 0x1fbc2ab811d0e8e)) (q (w 0x2e436883550e7e 0x1a5438c889b04a6 0x65410281c7039a 0x10431f86bf118e) (w 0x3a4073852b0126 0x1bc400b82b702be 0x1b7430780e50b9e 0x34c000867d0ca6))))) (q (q (q (q (w 0xd92049c0190e3e 0x98c44540b9865e 0x9f400c824f01bf 0x19f4329809304f6) (w 0xe0a00cc00d0002 0x640bb827b049a 0x1b74049827d033a 0x66000867d0ca6)) (q (w 0x101a025c0e90095 0x21a4018809382fa 0x12c36e819f04f2 0x252018c0010cfa) (w 0x433e86dd033e 0xe4c0444095800e 0x9e4127817d080e 0xc404a800d033e))) (q (q (w 0x3ea070c0010cfa 0x5fc12584c50166 0xa2c03e81d90816 0x1844226844f04ae) (w 0x1efc15e82bf0282 0x1544290874709ae 0x5543f7873f0aae 0x43c09c40b386aa)) (q (w 0x4a408985ed00c2 0x226c15e813d0536 0xf3c11485210e8e 0x113c32e85af0aee) (w 0x17c20481c100ee 0xe841d683b10942 0x1afc38183550166 0x55400c820b0c7e)))) (q (q (w 0x1b4437880170c1e 0x25407285cf0082 0x433e80d30062 0x36a018c0e10e22) (w 0xcf444d807704a6 0x8dc11582310b5e 0x1b4407080310e3e 0x5c30781550032)) (w 0x318de2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,933943),(1,7651139671),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026921332435419304),(9,80273610948714),(11,933952),(12,136901010251890),(13,411078048925814595148352666896638757109794),(14,127005875372078),(17,114910240563337),(19,109412682498185),(22,118761685377159),(24,136900942946418),(25,1035937327380496551),(27,96722588789153246367678496),(33,106115153797167),(34,20771479611373918284407259527203119136),(37,968374535333167218),(49,616559127001561919935912755249),(52,72845898136035275971076235),(56,2031846),(60,5313225305310621990959),(61,4206258515356934340655),(65,118209782341767),(67,11678122127),(68,1121515066753458342),(71,6775032974612055878588697816588302),(73,15503769766),(76,1080969473349263407),(88,1085473625216540847),(92,131955422748872),(93,1022603762376443580140264611854),(98,1121523315238166681),(99,62675317153807),(100,11806479219804059598880),(104,1121528264047124660),(108,62679746486319),(111,9187559539073910988967),(113,123314123386405014953541657),(121,1072082975572320985181528924174),(122,62679746879569),(134,69521204589655556948820118),(147,155185376633509358640940783052152776179737),(149,153824247165813226898073070772647151149090),(150,11585118260681968443421),(154,66496823744058005491163275),(161,1418650926796947470),(163,12886179873),(165,11806429653269720989728),(168,12886081569),(172,1441214557283811360),(173,1080949679992610849),(174,41376136183378177277250656983570907168),(175,105563317608481),(176,1080963972637270070),(187,91819019944070),(188,1026919682631098536),(189,91277847339953085844078623),(190,227),(191,14905419600110310195234),(192,99515601338502),(195,279803768576604364068803043350),(197,1121528812594897041),(198,117658281451606),(201,10847144912192706764806),(203,12322785372643577421855),(204,2031694),(211,1035923583082487942),(213,1035927981531652230),(216,212523165492200682788326650029407069528578917757329434),(217,1425454),(221,126455515504777),(222,16644579511),(231,11678351531),(232,11544125578),(234,1121528264047100071),(235,100059920646177),(237,1026919682966642856),(241,16711999657),(242,136904768413846),(243,1116978477548322848),(244,15503646889),(248,136355548913776),(260,564555066033151200969620537478),(287,75264524651099022461124785),(293,14942159955973048975366),(296,12215279762),(298,36272091640008663909163026),(300,4612122915974116933661),(301,940931148534630622182609690656),(315,100615380688935),(319,64986515114354246910296094),(320,100953275899579284265820174),(340,123617277192009961460531234),(343,2515266397298923014271456770277404),(352,297137347494716228791800496162),(356,1121528264047091879),(366,279803768576604378913216659487),(370,12027736550504451858438),(373,1040455773099180166),(381,1121528814205984944),(385,1121528813870252208),(395,1121521666105204940),(396,1085492868750647441),(397,1486246156249423882),(405,14362869846),(414,79172488405073),(435,14295900304),(436,16107839632),(437,12987016787981905813536),(442,309519165923712737481087778833),(443,1121528813937549488),(444,1035949424760234184),(448,1067478468093370536),(450,131949784834144),(452,29319661219454985995280398),(454,10551929462364255281166),(455,874060931337305936670510252112),(467,1753184),(476,1026940026482163865),(478,29319845722916825407553568),(480,1121521666105114777),(481,136904701452441),(492,125359158263965),(498,1080992019110232232),(500,13429788191944845393964),(502,1418702609883955260),(503,74962256293718160435437736),(513,9187564043226314096814),(519,62481017768964913116192491671568973864),(525,16107020384),(530,1035928531555983534),(532,16108069036),(543,118761685704851),(545,96218408665226),(546,15906611372),(548,12282355881),(553,106114617548957),(554,131956831314032),(566,15089733908562725388294),(568,16645005524),(569,1884238),(571,264943046905883796468719206431),(580,14905509706191610757174),(582,37783396411922745173442592),(583,117570471193471488694116358),(585,299615645240530850851462701088),(587,123615100291544634567647238),(593,1035946124077326470),(597,14351864145614343323654),(599,14499438098204019736582),(601,14499591230488700059682),(602,1121523315976626377),(603,15089887040847405711394),(604,1085463728604979342),(605,3514655),(606,3547451),(609,136349106462736),(614,3547409),(616,118477903405421912725274630),(618,3449113),(619,3547417),(620,3416349),(622,3383583),(626,136905573982361),(627,1950141653927059470),(629,14499591248083033849922),(630,19940732384038548716911702532657004598),(631,3186983),(634,14942313105852063088706),(636,1040450275608289415),(639,3481903),(643,109412398870107956040917039),(645,97025484011582788202790944),(646,68727127679037),(648,3121467),(649,309519165923789313519502458912),(650,80273610948675),(656,3547457),(657,80273610948709),(658,14362787926),(659,12282093703),(660,1035908187906162790),(662,1080944184179867760),(663,15052993570294320398402),(669,3023183),(671,3481935),(672,3514703),(675,2434136767347830231678982132613144),(677,702641815480746012),(681,34156139369260889183739936),(682,1116972981198831736),(685,9187505488183344824501),(688,3383659),(689,3416427),(693,126456723038272),(696,103915594293390),(697,864753257372328000),(698,29319698112943136233275424),(700,19647258394225192691089440),(702,34156139261156903793066016),(703,1080925486374445071),(704,3449209),(705,123315045737123898500644930),(706,309519165813032273038830600224),(709,3416445),(711,136905574195431),(713,94905289007684416478355482),(714,56825306493165181198278796),(715,14564253847),(716,1035933474257379361),(717,9187518998982964994201),(721,136347495440417),(723,65289927314005407328051336),(725,1085463728873414795),(729,29231426707906249435325580566021436396928479019040),(731,96218408640561),(732,68915892971990466314748043),(733,136905372663977),(735,500181277295937707954779816075),(737,66498668621138906093764750),(739,990907380433870995),(741,96218407903275),(745,1080980472493310064),(746,954879131560116373),(747,9187559539076260069576),(748,9187564043776405405867),(751,29319845682366284873023505),(756,131949784834078),(760,8855301932278463569979),(761,127005875159175),(762,111225787599529900205940815),(776,10551893412126692392977),(778,2031798),(780,819735405792378934),(782,1121528813870399671),(784,864771402066083904),(785,500915584819723041118006952914951292125218),(788,990907380299702411),(789,1884190),(791,80273610948704),(800,13577366650333239771216),(802,16711876725),(803,80273610948732),(805,9187564044322335940742),(808,72846340947973834312122568),(809,127005875372207),(810,34156139337730741036646417),(811,123616834470152191827386402),(813,34156139369260888915304480),(823,1360184397399375886),(827,15436529779),(878,1884374),(882,2031830),(892,1035926881885814886),(917,783705507583754289),(918,12322934001327489499206),(919,125359158403281),(920,19647258394216945615552526),(921,8412584596254762442891),(924,19647110820264355939139598),(926,3383599),(927,12986944725439260139551),(930,309519165923712734181814820878),(931,3547423),(933,14020088508102268911676),(935,14206428078128464511811598),(938,8412683683694915035271),(939,16644751542),(940,16644882614),(941,11142315338119512449038),(946,1044962122311065775),(947,559606930624056423382736355374),(948,136904768675993),(949,37782916796570231252451357),(951,3514721),(952,2892097),(953,132504104542368),(954,1292586425543950368),(955,14161469587),(956,3416379),(957,2580767),(959,19647258394225192422604814),(961,3547439),(964,1040432131183337622),(970,16644571200),(971,14362869824),(972,132504104698031),(973,3383631),(974,2892111),(975,29319698112943135964528654),(976,1121524408642306150),(979,1040432130981970062),(980,103916131229862),(981,85766269542459),(983,7563885732483294199948),(986,869295345141883022),(988,126454307012635),(989,2040037),(990,1292559484488859662),(991,3481969),(994,1026938926702100680),(995,15906472108),(998,19647258394225192691040270),(1000,7121253957153380966545),(1002,136351119769643),(1003,13577366650333239574576),(1004,7084252354570109820987),(1005,15906463915),(1006,864749956622573611),(1010,1116978477548707933),(1012,106115489833113),(1013,11806461196059701379097),(1016,29319698112917294823981070),(1017,1085494518957662409),(1018,10551803340134145040406),(1021,1085494518957400233),(1022,106114214789265),(1023,1035925232752582790),(1026,1035928531555958952),(1028,16712007769),(1029,136905372786904),(1030,136904701575337),(1031,1121523315976364201),(1032,1044962122311319752),(1034,1080992019110232231),(1035,9187514494833447813320),(1036,1418702609883824188),(1037,1121528814205984976),(1040,1085495067505336465),(1041,972895730301067417),(1043,869298093987963025),(1044,229),(1046,132504104444049),(1047,14020646961053199835196),(1050,37783211944482009621430304),(1052,8560081976655523029137),(1053,1080963428250927248),(1055,1040450275608019079),(1056,29319845686869884500394006),(1057,132506654998729),(1058,11585037196439035723823),(1059,11806479192865622065184),(1060,34155991763778153507848224),(1061,136905372664009),(1062,118761685573767),(1063,11806479192865622130720),(1064,100059182391311),(1066,117269494144196338226946082),(1067,122105197422654854925770786),(1071,100059182276633),(1072,106115020095645),(1073,7121294492848293650486),(1074,7121262966551994310710),(1076,98416425255046),(1077,1035946125889290374),(1079,16616688737389691836617105506075492358),(1081,127005875363990),(1085,1876088),(1086,128107534688406),(1087,8486326528305781686415),(1088,127008760782983),(1089,1121528813870399654),(1091,13577312602188029493265),(1092,131956831862896),(1093,1121530463741853863),(1095,131951865233435),(1096,12987070831177165439005),(1097,12322934001327489499150),(1098,14362140768),(1099,105557411618831),(1101,98967590600818),(1104,68915892971992665942253714),(1106,131951059804241),(1110,136905372336297),(1112,1490974),(1114,1116958680366063631),(1115,122408351372412926619615298),(1117,106114617516192),(1119,16443400371),(1120,134702456807590),(1121,1049465171511795922),(1123,96768768655499),(1124,12282396838),(1126,100059182276625),(1129,12987016787981637378080),(1132,1012654900665982928595003260938),(1136,9187577558970112794774),(1137,564558994783788007437322297478),(1138,15571148998),(1139,136904768463029),(1140,79172421288017),(1141,1121523862846480534),(1142,118209782366361),(1146,551307616480813550813920455142348834324486),(1147,118209782366355),(1148,127005875388591),(1149,16712007860),(1151,16643940382),(1153,1884342),(1155,13023757126250176700438),(1157,12322780866295170981919),(1158,6442835983),(1161,83022188437600),(1162,23878056036510077672480790),(1164,963823652342865937),(1165,2069018727022511956627962493747206),(1166,106115020071065),(1172,9187527987483609186358),(1173,1049431081818857606),(1176,10551893420373096783894),(1178,824254950418817166),(1180,23878683284360327426474001),(1182,15435980896),(1187,1711499805970776124),(1192,10551803340134145040398),(1197,131948911910955),(1198,3892699151),(1201,15435980906),(1212,1117012018358452376),(1217,1080949679992873053),(1219,16107020366),(1221,12685074598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e34a814b002d 0x1dbc04ac33d07c1 0x12741d0805f0a3e 0x8dc115889b04c6) (w 0x5c30781550416 0x9f40ca827b0de2 0x433e80310032 0x21cc06f827c80bf)) (q (w 0x433e803104f6 0x142c0ac40b380be 0x226c11485af06be 0x65402f871f0166) (w 0x183c0aa803104fa 0x5c37880190416 0xf9200cc0010cfa 0x354236403190fa))) (q (q (w 0x183c0af873880bf 0x433e80d301ca 0x2ce00b82b70de2 0x19f400c887300e1) (w 0x55430740db8002 0x1dc11b85ae81bf 0xa3439c83ef0da2 0x57c224817d0416)) (q (w 0x394463860f0b9e 0x67c06d80d30096 0x6403886e50e4a 0xadc37880010cfa) (w 0x1ef40a04019802e 0x36e460858e8097 0x183c00c80c70cc1 0x1c00680ec81c3)))) (q (q (q (w 0x5c06f86f081db 0x1b4448383e081ef 0x198437884590696 0x183c07b80d30032) (w 0xcfc19d813a81f3 0x3ee1e282df020a 0x10140c889150da1 0xc6440d80fb05fe)) (q (w 0x11bc13482590bda 0x163c405872704ce 0x82c11e82431136 0x1bc4382841301f2) (w 0x34c00c8661002e 0xc37286dd01ee 0x1b4207cc60f0dc6 0x3dc3078003030e))) (q (q (w 0x1bc400c866101a6 0x3e637180f90e3e 0x1bc41d883ad00f5 0x13b207dc0190cc2) (w 0xecc1d8810b875a 0xd141f083df064a 0x42e1d9810a821f 0x3f607e825d10ad)) (q (w 0x122414687eb0166 0x6433080170c7e 0x42c28b84e109aa 0x15340878351069a) (w 0x504271853f09ba 0x3dc070860f01a6 0x3942e783f50da2 0x1bc407c83870cfa))))) (q (q (q (q (w 0x45638186bf0002 0xf7408a88b70e4d 0x43c1a8834d0216 0x1afc38183f50da2) (w 0x3942e783870de2 0x14fc000867d01f2 0x50426e854d09c6 0x183c07b80d301c2)) (q (w 0xf741e887268217 0x3840a084dd0a9a 0x3dc378860f01a6 0x1cc40e9804a821f) (w 0xa1c145885702fe 0x2cc07e82ba8097 0x5c31f87030096 0x3942e780190cc2))) (q (q (w 0x1354000867d01f2 0x50426e851709c2 0x183c07b80d301c2 0x13d41a886d08097) (w 0xf74194810f0096 0x1bc435f870307c2 0x3840a084dd0a9a 0x12e30780f701a6)) (q (w 0x11943938583094d 0xa1c15c849d096e 0x162c31f86bf0e06 0x34c070814109be) (w 0x1bc41d883a101ee 0x3ec00b820d0422 0x3e407285cf0096 0x198430780010cfa)))) (q (q (q (w 0x2ce08580710032 0x3f6378834d0da1 0xf7c19283450da1 0x138c29f86f101fa) (w 0x3840a084dd0a9a 0x49c30780f701a6 0x3ec10880b30576 0x50426e85170096)) (q (w 0x3e407285cf01c2 0x19f431f86bf0e06 0x198400b86f10002 0x183c07b80d30032) (w 0x173c07d80948097 0x1bc4000867d01ca 0x13742a68017042a 0x12c2d780750282))) (q (q (w 0x3dc06980190cc2 0xc04a40b38c1e 0x153437880b30dc6 0x3dc03a814109ba) (w 0x34c307804b0b5e 0x21ba025c0190cc2 0x2d4023801f035a 0x50409f81f503e6)) (q (w 0x1d612b87470f06 0x1c0c15f82bd018e 0x198400b863f0d7e 0xf842ab85210032) (w 0xbd401a40958de2 0xa1c15d825d01fe 0x130442a84d301ba 0x8402484ab000a)))))) (q (q (q (q (q (w 0xd1409f80b5071a 0x1b4403f8931032e 0x1e6c04a82150422 0x1534290874709ae) (w 0x1afc38183e10aae 0x5c37880010c7e 0x1a52002c0190cc2 0xd2201ac017053a)) (q (w 0x160c1fe83dd0f3a 0x1240fb82af0326 0x123c1258047022e 0x24c405a878300fe) (w 0x25627784b70e8e 0x7c0fb82910d29 0xd442b8855012a 0x18fc35f87030576))) (q (q (w 0x141a8807f0002 0x5c10682110de2 0x19843a389310f06 0x123201ac6d10032) (w 0x1c0c39380958b06 0x2ce00b86f10d7e 0x2cc14780d711e9 0x215c25b84b30a12)) (q (w 0x19f431f86bf0e06 0x834108804b0002 0xae405a80190cc2 0x108408640b3802e) (w 0xc0c36e8769077e 0xa2414387250b9e 0x1d1c49880350166 0x5c000867d0f06)))) (q (q (q (w 0x198403f834b0096 0x1436883510032 0x1d5201ac20b0de2 0xa1c44d85cf00de) (w 0x1be00b870504a6 0x12c000827d0cf9 0x215424786948167 0x5401580a900de)) (q (w 0x2cc01981a7004a 0x198431f86bf0e06 0xc0c36e80170032 0x156a037c4210416) (w 0x1ac036889b062e 0x69c012802b0152 0x2cc36e80190e0a 0xaec09485ed004b))) (q (q (w 0x5c20f842100de 0x82c22c820b0606 0x1c942d987268057 0xd42ab83dd0056) (w 0x5c31f86bf0e06 0xcf41a580190cc2 0x1bc400286d106a2 0xa24235840e8057)) (q (w 0x160c45b84b70aba 0x1c439283f50e4e 0x1bc431f86bf0e06 0x19841068211088e) (w 0x9201ac0170032 0xc0c22d841f0842 0x7ac09b40258416 0x108444d806303da))))) (q (q (q (q (w 0x126c10583030dba 0x9421a84a508ca 0x12dc15485ed04a6 0x1afc38185831122) (w 0x198410682110c7e 0xf741e780170032 0xf7401a87270de2 0x147c2c585810ede)) (q (w 0x44c01585190a36 0x1b441a8833d0696 0x96a012c6f1000a 0x1c9c2c184b70552) (w 0x18fc35f8703086a 0x84422b80170de2 0x5c00c8661041a 0x153410586f107ba))) (q (q (w 0x137c26e858b0a2e 0x1fc1a58025027e 0x1b441a880190cc2 0x11b2012c6f1000a) (w 0x7cc05a801f008e 0x1cf4498813f03ea 0x322015c07f09ba 0x1c9c2c1802b0a2e)) (q (w 0x5c31f86bf0e06 0x1b441a880190cc2 0x1601286f1000a 0x155c2908075057d) (w 0x9400283dd077a 0x1afc38186d100fe 0x198400b86f10c7e 0x432002c60f0032)))) (q (q (q (w 0x19f403885bb0096 0xc37180190002 0x1ea012c0050742 0x202c39283af0756) (w 0xe8400c86610de2 0x1c1422087c4806b 0x252023c04b0732 0x226c12984b70a1a)) (q (w 0x1bc431f86bf0e06 0x11c22b4063802e 0xd4105839d05ce 0x1b8c01283a10096) (w 0x20e2023c0050006 0x1c9a035c19b082e 0xebc106821100c6 0x1c941d985cf00d6))) (q (q (w 0x8542d786f10606 0x82c00b80190cc2 0x19f40128005006a 0x150a012c0470002) (w 0x65c15f82bd00ea 0xe7405d82e10a2e 0x5c31f86bf0e06 0xc37183a10096)) (q (w 0x183c00c866100fe 0x12c1b68398806b 0xc6400186e30742 0xd2c01a82150b5e) (w 0x6433080050da2 0xe3828025002e 0x1a540e4884707d1 0x188c25b82d30ad2))))))) (q (q (q (q (q (q (w 0x95c0da81d90036 0x1efc15f82bd089a 0x155c2a885210f06 0x18fc381884907c2) (w 0x36400b86f10002 0x6433080030e3e 0x6e0da82c0800b 0x1c7c37880f50009)) (q (w 0x124a002c3f50006 0x5c378800501ea 0x6433080030e3e 0x1bc41aa8034800b) (w 0x1984001871f01b2 0x1636880050032 0x148415f80750579 0xc0440a827c804b))) (q (q (w 0xd61df839d0942 0x1fc012855707c1 0x1afc381860f01f6 0x198406c80170c7e) (w 0x1c7c37886d106aa 0x1b7403880350b9e 0x640258003000a 0x5c06f80010cfa)) (q (w 0x28409d40018de2 0x4cc08380ae8007 0x5e186803e800b 0xd1a00cc3550f3d) (w 0x14ec1a240358a76 0x12e0cf8406808f 0x2e007800b0411 0x18e38788730cf5)))) (q (q (q (w 0x1ae0af814d0d41 0x1be40882fd0801 0x1ed40ca88c70109 0x178c0a486d680eb) (w 0x1b5a03dc18d0c02 0x1ee03d85a51232 0x14ba042c3a1071d 0xb1204ac353069e)) (q (w 0x22043d340b39076 0x39c074852c8177 0x3263bd812c818f 0x36609681190285) (w 0xb3c168842d0d75 0x37e23e800081bb 0xf92070c43702b9 0x11c22640f58616))) (q (q (w 0x3de20e8310808f 0x1baa001c0a30005 0x1ac30140a381be 0x1f5a035c15f0b8a) (w 0x23a437740f9842e 0xc1c05c40fb914a 0x463dd80108173 0x1b0a07ec359068d)) (q (w 0x22fc365886b0906 0x9ec4708873033a 0x11ca07fc1bd04fa 0x24c1f24107833e) (w 0x98c2cb849b0616 0x1eec11688a10112 0x2fe0de8279017e 0x41c05f898b0589))))) (q (q (q (q (w 0x9fc30040bf81fe 0x41e4c582c681ff 0x1b12064c0c90fe9 0x2fc085c1b30086) (w 0x8d43298472817f 0x2ca05fc0bf0216 0x2ce158886102ce 0xe02085c3ff1029)) (q (w 0x24251410d87e2 0x4561df85a6821f 0x177a060c0c10b8d 0xb641bc411782a6) (w 0x1d61168074824b 0x6f2093c07f0c05 0xc0408540118022 0x6f40c281d48217))) (q (q (w 0x22fc1cf88948253 0x4a4402803304ea 0x10c37581bd1116 0x244c43440338366) (w 0x1bac019827904fa 0x2322019c1b30086 0x1fc06c85e50166 0x92434580d30c06)) (q (w 0x1bd405f827904fa 0xe9a059c1b30086 0x9d40f2810b073e 0x6f43bb81b30086) (w 0x36447b83a681b3 0xcc05981a30c5e 0x110a019c1b30086 0x23e443988690a4e)))) (q (q (q (w 0x3d424d40d9833e 0x34422482630112 0x6f413c803301b2 0x4a621b876a81eb) (w 0xb240bb88f70db9 0x3d40ce81bd01b2 0x3cc2bb40338066 0xb1410587d70caa)) (q (w 0x179c48e82b10b92 0x37c38a8129086e 0x28c45281bd01a2 0x1c3206cc0bf00ee) (w 0x1c3a06cc0d901be 0x36606c80f381be 0x18ac06c80df0b51 0xf7c04280e081b3))) (q (q (w 0x71c2df4085886e 0x10bc189808900ba 0x158402383a10122 0x19542bb856d099a) (w 0xac4162820b0fae 0x2141ea85dd0246 0x6f4068869507c6 0x10c0d980bf0066)) (q (w 0x1a4c34c84370d1e 0x167c2fc80770d22 0x2fc05188a501b2 0x222c13380d0808f) (w 0x11c0de8233058a 0x8040e682b480bb 0xb2c0b3805d0f52 0xcc1198081058a)))))) (q (q (q (q (q (w 0x3242f2405d808e 0x92406981670c06 0x1a2c13c827d020e 0x6140c187d0810b) (w 0x1bd404281a70ffe 0x11c02e81b30086 0x16e2023c033000e 0x1ffc0fe81b904ce)) (q (w 0x1c245887b1116 0x51416382cb020e 0x11e01981bd008e 0x24a02ec72b00f1) (w 0x194c45080890b2e 0x21ec13c827d0166 0xcc00681bd0916 0x1743774079808e))) (q (q (w 0x67c0d980430dea 0x95202ec04700f2 0x129408d83d708c2 0x164c42285070e96) (w 0xa9c3bc85630b16 0x13f409381f6810b 0xe1437681c9010a 0x1a2c02e88e30bca)) (q (w 0x6f4245887b04da 0x644019800d000e 0x1bd437780bf0336 0x1e40cf81b30086) (w 0x239c47d4033808e 0xcc13d802f0c96 0x1a2a017c1bd058a 0x924376860308ee)))) (q (q (q (w 0xa6c0f780bf005e 0xbe0c88043058a 0x8fc405859711c9 0xcc0de827b084a) (w 0x98c2c780a2808f 0x90400881ef008e 0x6f401780330476 0x36c051402f8086)) (q (w 0xbc0de80331192 0x194c051402f8086 0xbc0d98033046a 0x11e1ea81168087) (w 0x18042d285e30232 0x11c2f3405d8dce 0x1c543dc86090b52 0x120c02e8688808f))) (q (q (w 0xd9c0b58115008e 0x7ac22b809b0046 0x2fc0c184530ae2 0x8d432982cb0f32) (w 0x10c0de802f0366 0x22442a540238066 0x22442f140478c8e 0x153402388f70dce)) (q (w 0x51407f814109ba 0xbc0d982350596 0x149c03980430066 0x1f1a021c27b01a6) (w 0x10c1c383c505b6 0x5ac040809b08ae 0x107c24e83a1020a 0x2c4473826704f6))))) (q (q (q (q (w 0x8d41658799056a 0xcc0de802f0366 0x1d400840438046 0x149c021882d0562) (w 0xcc01781b30f32 0xd8405440118046 0x744076804d062e 0x1274082801702d6)) (q (w 0x2c4158826704f6 0x8143da819d02f2 0x21ec0118011040e 0x8d416587990916) (w 0x6f4019802f0366 0x8e2d186ae8023 0x1a62017c57f0c19 0xce3d585dd055a))) (q (q (w 0x113c2258355130d 0x2a40b180268087 0x1cbc32840278156 0x44292404786fe) (w 0x15cc355404d8656 0x1d61aa869280bb 0xf741f083510b05 0x21617b81b080f3)) (q (w 0x2462548511052d 0x11e20980471015 0xaec1ef808507b9 0x136428b854d057a) (w 0x21615084df09ba 0x24e17d83370605 0xa5a04dc771006d 0x70c49540a39032)))) (q (q (q (w 0x2c624080008157 0x145400980450c41 0x4e323852d0a46 0x7da059c53b110d) (w 0x1de427f829904ee 0x2fe09f84df09c6 0x38a002c1630009 0x104c2ec405f80be)) (q (w 0x19340fd86528193 0x165c04440d18022 0x19340be804b033e 0x76c13e87950022) (w 0x1a940f480d1040e 0x346008864d033e 0xbaa06cc0110f29 0x3f206dc19f01ce))) (q (q (w 0x20434e85a10166 0x122c3b380db0c42 0x10241fa826d01b2 0x2ec02582e10eca) (w 0x82c3d3807302fa 0x19340cf80d10406 0x4432688730022 0x1dc14086108167)) (q (w 0x34645a85b08177 0xe6206cc90b0d65 0x1dd430840db917e 0x17c434940e186ae) (w 0x3941df80da81db 0xa4a06dc4e511da 0x3d6231845d07da 0x1624149845f0949)))))))) (q (q (q (q (q (q (q (w 0x10bc2b38561097a 0x1a3c38a82a301ea 0x11f433b80110d4e 0xdc207ac435038e) (w 0x11143e383cd05b6 0x3f602b800d03c2 0xfba07ac0f512c5 0xe4c08684510112)) (q (w 0x12c0f4820704fa 0x14c0be819f0eca 0x322029c1e1039e 0x14c30a888303f2) (w 0x5f43ed842901fa 0x7440f081cf01ea 0x4aa029c00103c2 0xb5c4bc408986ba))) (q (q (w 0x117c09685f68193 0xf542ab8835097a 0x55c34082a71122 0x19c433385db0742) (w 0x16f41df861481eb 0x11fc29240f581ea 0xf6c18b40f581ea 0x19d407a847f009a)) (q (w 0x217c2de40fd8c2a 0x17dc0a4867081ff 0x23342ce41058bb6 0xee41e08756820f) (w 0x4360a286750222 0x219408ac1d70cd1 0x43408dc0cb022f 0x51405380ad00da)))) (q (q (q (w 0xb0c08a40a7820a 0x2b60828145025e 0x4360eb82cb0cd1 0x2192050c0a1028a) (w 0xc08a81278562 0x51433a81110e5e 0x284052811b020a 0xe0828145014e)) (q (w 0x514001809d0219 0x2bc0938594813b 0xb2a050c105028a 0x75c33480a1012e) (w 0xa404e8619017a 0xa600181450212 0x14409980fd0001 0x514088802900c2))) (q (q (w 0x2ba001c003020a 0xc04e8145015a 0x41400180cb022e 0x41443181148007) (w 0x412014c0030072 0xc01d867507b2 0x32c43282c28073 0xb0a01dc105028a)) (q (w 0xec01c813b013e 0xc01481d70cd2 0x3fc0838105028a 0x13743cd80ba8007) (w 0xe62c584a48053 0x100c30a403b8a32 0x149204bc17d0cf6 0x19d423f8615062e))))) (q (q (q (q (w 0x25e04b8676813b 0x16740f18863104d 0x3e410582190cd2 0x154433c87bf0fae) (w 0x25c336835511a6 0x3d400183a10cee 0x185434086490ce2 0x10242fa8928812f)) (q (w 0x167411b8092813f 0x19b41aa83570cf6 0x48409186188143 0x8d44238668814b) (w 0xc04986810416 0x19e2053c097013a 0x218c16240ad8fae 0x20ba057c0f503c6))) (q (q (w 0x15443df85f5086e 0xa8c33c854f0b16 0x2b410580af0cd2 0x19b42a887bf0d02) (w 0x155c29080a70cf6 0x27404b80a107c2 0x19dc33883a10006 0x1ac204bc6150cce)) (q (w 0x4d204ec0330fb2 0xcc34140a182c6 0x5943d74033813a 0x48c41483b900ce) (w 0x1c07580ef0206 0x6fc165409d8022 0x4400380eb02ca 0x2b64148732814f)))) (q (q (q (w 0x44128847104d5 0xf405582d90942 0x4c4032800f00c2 0x3ac0b280a7015a) (w 0x20a404e8011000e 0x1c07581650222 0x3aa01ec09d0022 0x19600880070fd2)) (q (w 0x440e087690eb1 0x7142118758814f 0x1c00881ab014e 0xb9c07b40a7815a) (w 0x29e1b480ad014e 0xb7c18e81cf00b5 0x20a41598087014e 0x2740b280ef1176))) (q (q (w 0x1c07580cd0202 0x19409780ad0022 0x19405687fd007a 0x4400380eb02ca) (w 0x5943b9403d8246 0x16c05687e880b7 0x4400380eb007a 0x16e41482de807b)) (q (w 0xc5a007c829001d 0x20a41ec40659052 0x27641483c0810f 0x2a053c8290631) (w 0x20a4023400b9052 0x14042a080d8808f 0x1a12055c2cf059a 0x1ae2055c0ab0eb6)))))) (q (q (q (q (q (w 0x2aa056c00108fa 0x4434d85fd042e 0xbea055c0b10cd6 0x220c21a81910cde) (w 0x1e0c2b186bd01ba 0x150c29e80ab0d82 0x1acc485807f08ea 0xb3c16686bb02fa)) (q (w 0x2ae05685fd0002 0x15b421985cb089d 0xd5429e879b0ac6 0x220c35e86b30e5a) (w 0xb3c16684750d82 0x10240cf86b705a2 0x19ac000817d0eca 0x2b4055864f0162))) (q (q (w 0x35446c40ab8d76 0x29c22b40ad8156 0xbcc024891a815f 0x643f880b50042) (w 0xd5403f82dd030e 0x11fc02640218156 0x7c4062867a8093 0xbc4a8404d8902)) (q (w 0x256c14b850f0976 0x17ac349860d0226 0x484355815b01da 0x2f413d402f8366) (w 0x19ea05ac8890186 0x31600880bb8162 0x31401787890175 0xbe05a80c3017a)))) (q (q (q (w 0x6cc4ad807f017d 0x1b8406386cf00c6 0x3433d800108fe 0x2d605883f50d26) (w 0x256c03f820b0f99 0x6cc04580fb0152 0x7a40318575002e 0xf341898333065e)) (q (w 0x1bbc36782e10546 0x1941cf8723010e 0x1aac1d083bb077e 0x441b7843f018e) (w 0x11fc0f8867b0dc2 0x2d444780010902 0xbc00680090d26 0x2630680f307ea))) (q (q (w 0x1b84008804d00d5 0x3cc240847f0cf6 0x92a004c0010012 0x2ac27540178156) (w 0x13605584ae805f 0x22da031c0ab092d 0x2ac2c1408b8156 0x1160558044816b)) (q (w 0x38a012c0ab0049 0x2ac01540bb8156 0x2f605585468057 0x22204ac0ab0129) (w 0x2ac03c40898156 0x216055808480f3 0x14b202fc0ab00bd 0x4443140ab8012))))) (q (q (q (q (w 0xf6006803c817f 0x2012061c15301c1 0x128424e88c3117e 0x21140d940c58b76) (w 0x3763ee86a881b3 0x38634181550bf1 0x6a071c4370aa5 0xafc469825705f2)) (q (w 0x6e28b854d057a 0x202a076c41306ed 0x1342032c09300ca 0xba42034093809a) (w 0x120400140ef8346 0x44058800281e7 0x3d623a80228007 0x1a2a07bc5990dd5))) (q (q (w 0x4841e640e181c2 0x36c07940fb86de 0x1ac00084750046 0x33405040238006) (w 0x1284085827c819b 0x4e2072c0e51046 0xfc06780a900a2 0x110a006c007001a)) (q (w 0xb6003884d005a 0xfba028c29f0579 0x5c40fb40cf83d2 0x12e406840f382e6) (w 0x16dc2aa40d180e6 0x34c07480e70e62 0x3460cf887301a2 0x6e1aa801b089d)))) (q (q (q (w 0xf7a050c0cb0141 0x1e2073c34d07a6 0xa1c25b80fd8176 0x215c3bf40ff81ce) (w 0x40614582870326 0x1dbc073805f00f1 0x13dc080884f0a3e 0x35c056804d002e)) (q (w 0x82c32940178546 0x17e23a8696809b 0x145c028856d0035 0x1463f986e48037) (w 0x117c06887d50145 0x1ca42f781e70232 0xcc03cc4750dca 0x1ca2051c3cf00be))) (q (q (w 0x1c6c2f783550252 0x11d40cc81f10de6 0x28e30a80a300be 0x35e369817b0e35) (w 0x6ca028c17d00a1 0x1ca417380450096 0x7c438386f30e36 0x17c0be84750dca)) (q (w 0x28c04380510c2a 0x1f94379405181ea 0x17c019847500f2 0x8dc040802680f3) (w 0x9e03087fb0096 0x24c407f801f0125 0x1e0c3a3884f01ae 0x2442c8811d0a42))))))) (q (q (q (q (q (q (w 0x83422b84350952 0x1fc3e6820b0422 0x10401381b30faa 0x10fc27c84c30aaa) (w 0xf7c1d0834b06ae 0x664372826d07ba 0xa8c321870708fe 0x7e0be84750e52)) (q (w 0x82c22f865301b1 0x12f42c58847094e 0x7c2ab854f0a42 0x11d439482a30e36) (w 0x9e1ca827c803f 0x145c2a680ff109d 0xd2c1a2879b0123 0x3342e8803f0152))) (q (q (w 0x154027831300b6 0x1c1c0918629063a 0xd84002404f8c86 0x48418f83330192) (w 0x162aa80fb087e 0x4743a380170281 0x2ec39f87f10aae 0x22c1a880a10ba2)) (q (w 0x3c1298857096e 0xf2c02d80a700d2 0x104091804f06da 0x84410680ef000a) (w 0x24e43e684c30416 0x3440d987d500fe 0x1ca4151801f07a6 0x66438386430de6)))) (q (q (q (w 0x9b41fa84750dca 0x1602f817d0ff6 0x3e3d380590885 0x16028800500f1) (w 0x1fcc20a806f1085 0x1630a817d000a 0x85c00d873d03e5 0x1bcc39087d500fe)) (q (w 0x6cc32186d30d2e 0x5f41fa80cf08ea 0x1fd2002c615000a 0xf54439808501a6) (w 0x8c372401f8232 0x1c40008795000a 0xee01d82ba800b 0x4fa01cc03909bd))) (q (q (w 0x3cc012404f810a 0x13422740518f06 0x1f40a0404d8812 0x16608f8063015a) (w 0x23a02fc0750d0d 0x15343cd85570e8e 0x140be861c80c7 0x134170803480d3)) (q (w 0x15da01ac7650096 0x6cc10b80f9004a 0x9630d868d006a 0x15c07183cf0799) (w 0x3c2218409004e 0x67c3b2804b0f4e 0x94039895d0366 0x1a1c348817d0d32))))) (q (q (q (q (w 0x124034805f0d26 0x82c07640258002 0x13c2f540358af2 0x26a02bc88f009b) (w 0xf3c043836b0066 0x1c2c02885768067 0x1fc10b8585089e 0xf34039800e80bf)) (q (w 0x82c09180870e62 0x7c46380d30bd6 0x1e84296827d0546 0xfd4004863b0dfe) (w 0xe62004c19f0832 0xd1c1d0854309ce 0x170a00cc3550032 0x6403987a7001e))) (q (q (w 0xb8401380090066 0x5f40cf80830096 0x15a004c0050832 0x1bfc31d83cf010e) (w 0x223c4c1804c801f 0x17ca00cc6ff0c76 0x3200fc0ab018e 0xd0421481eb0312)) (q (w 0x1541e6836d0ba6 0xfc03081230152 0x9c2034007800e 0x5e06a8016801b) (w 0xf3400681910e9e 0x36c2e680070172 0x6400f80410246 0x1f341058099001e)))) (q (q (q (w 0x1bfc3d0895b0546 0x203c1fa826d0c76 0x1fc002841902fa 0x9403480090366) (w 0x1c1aa805e800f 0x9420480090366 0x1374048400780d2 0x5c108820d1262)) (q (w 0x173415180410f9a 0x1bfc4ad8723003e 0x1fc1fa826d0c76 0x155c40488d28013) (w 0x85c02f83e700a2 0x1da403f800906aa 0x1c0be87650366 0x1240348025000a))) (q (q (w 0xf442348088800f 0x251c25286410086 0x1d942c587bf0812 0xdc0d985190a3a) (w 0x1b541518045086e 0x1b3c363817d0d9a 0x9403480070c4a 0x11f434740078002)) (q (w 0x179c3dc804e8013 0x2ba006c6f70c66 0x14a42d5823700a6 0x30c23e800f8b52) (w 0x4941e4886b01a6 0xdb440b4017879e 0x4cc13285d48033 0x48c03383cd026e)))))) (q (q (q (q (q (w 0xf542f3401f863a 0x5bc00f400d801a 0x64007805b011a 0xeec425401f8a52) (w 0x3c03b800c804b 0x1400c8715003e 0x20c06d801708fa 0x1c012810f0012)) (q (w 0x6ec054400f800a 0x31200bc87f04fa 0x3a40c086290722 0x22b400b86f90662) (w 0x29c036818b015e 0x1f3404385a90416 0x724151800d1272 0x43c23e89630e2a))) (q (q (w 0x1fc012801900b6 0x24002800f0366 0x3e00386dd000e 0x21c1b583bb00c5) (w 0x2a00bc355079e 0xe4401881cd11d6 0x175c49a8205079a 0x48c00c805b063a)) (q (w 0xa1c01d400b8102 0x39432b85c908d2 0x2c17783bb016a 0x82c00b85130017) (w 0x341ba857d0b52 0x1bdc38a82a3086e 0x258c22a83550c66 0x43c23e80830a52)))) (q (q (q (w 0xf3c105800a801b 0x4a4289857d0bce 0x16a438a82a3086e 0x14a44b1800d00ee) (w 0x43c00480050106 0xd5423e86330dee 0x2e007800708aa 0xdac08f83250635)) (q (w 0x4fc3ad88930a72 0x1cf43cd802b0aae 0x85c00d805109ba 0x18cc00581b300fe) (w 0x122c23e84550dee 0x1c0078009000a 0x1c23980070dba 0x5f43b240078002))) (q (q (w 0x82c03240098826 0x243437681c90f9a 0x1bd415180090366 0x26003868b000a) (w 0x190422586570129 0x1294204846708d2 0x1bb40be841b0eca 0x162c36286e90c5a)) (q (w 0xdc28e87bf0a32 0x1bbc34586f50546 0x1bb2005c0070012 0x6cc48682170eb6) (w 0xdc28b873d0016 0x2437786f50546 0x24f402480070d16 0x202a003c001000e))))) (q (q (q (q (w 0x142408009812e 0x1292005c0071206 0x17d42b7858b0c8a 0x10dc15184a10812) (w 0x25c340867b0cf2 0x1c005866d0cce 0x4005c481000a 0x104c410859c801b)) (q (w 0x19b41a5816106ae 0x4430a400f8022 0x8cc014859c802f 0xffc2fa88c70ada) (w 0x128434084091252 0x661fa80110cf2 0x128433c809f0d01 0x6cc0cb879b0ada))) (q (q (w 0xb841b786190032 0xfd441f839d0732 0x6600780110cda 0x5c04b80d30092) (w 0x6e05880110ce2 0x7e08c83d51081 0x3ec06083330271 0x21c01e8619016e)) (q (w 0x7c2ed80a5017e 0x5f40168681096a 0x25c406800f0cce 0x54075401f8022) (w 0xdbc29880f105ca 0xc941cb802f017a 0x65c1a282e105e2 0xf7c1f0853f06e6)))) (q (q (q (w 0x2144498806309c6 0xe1c00c801f0366 0x25c339866d07ea 0x19c400b800f0916) (w 0x12400d80b10022 0x19da001c0030002 0xe00080030022 0xe00180111161)) (q (w 0x1ea007c7650365 0x2c2fc40118046 0x5600186830d16 0x37200bc00301c2) (w 0x4c31740198006 0x17dc00586708027 0x2e05880030cd2 0x6e00180b30ad5))) (q (q (w 0x50423482a50071 0x39a00fc0ad096e 0x8e1d080bb00c6 0x8a010c0210cb5) (w 0x4c2e08041003e 0xe8421f859b09f2 0x1d14109820f0042 0x1e5c35386b1086e)) (q (w 0x6c44b838908fa 0x1a84354805d000a 0x1a8c35585fb0d3a 0x5400580030c3e) (w 0x11f400e86088027 0x17a4151857d0416 0x17fc1aa80150c26 0x4c003860d0c06))))))))) (q (q (q (w 0x184a00dc00b0006 0x180c305801b008a 0x4c00386050c1a 0x4001800b002a) (w 0x4e00181508017 0x4005847f0021 0xc00288fe8017 0x3433840058002)) (q (w 0x1e0588003000e 0x1c00180df0d4d 0x5f4007400d8c56 0x2c20980b10012) (w 0x16407380fc8013 0x140425d876f027e 0x64441819103ee 0x1e5c3b485c102fa))) (q (q (w 0x1a7435088970d62 0x104c001861f0d46 0x3400480170016 0x1e0008007000a) (w 0x72444181910069 0x184c151860b02fa 0x14006800b0012 0x1c00185fb0bf2)) (q (w 0x3da003c0070c1e 0x26001800708fa 0x239c065806d0275 0x202c47d8047013a) (w 0xc03581470786 0x242098007028a 0x4c00080050016 0xe)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h79 h92 h95 h97 h103 h109 h112 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1176 u95 95),(R (R Z2641 u119 119) u123 123),(R Z3970 u79 79)⟩,⟨Z329,Z1395,(R u63 (R u59 Z3031 59) 63),(R Z4049 u126 126)⟩,⟨Z593,(R u98 Z1828 98),Z3542,Z4146⟩,⟨(R u82 Z903 82),(R u98 Z2157 98),Z3860,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1199,Z2691,Z3988⟩,⟨Z395,Z1503,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4070 u112 112)⟩,⟨(R u109 Z651 109),Z1905,Z3619,Z4163⟩,⟨Z962,Z2223,Z3903,Z962⟩⟩,⟨⟨Z194,Z1226,Z2795,(R Z4012 u121 121)⟩,⟨(R u65 Z447 65),Z1646,Z3351,Z4099⟩,⟨(R (R Z749 u31 31) u47 47),Z1955,Z3686,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2265,Z3925,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),Z2921,(R Z4031 u121 121)⟩,⟨Z546,Z1746,Z3463,Z4120⟩,⟨Z797,Z2053,Z3801,Z797⟩,⟨(R u82 Z1109 82),(R (R Z2460 u47 47) u64 64),(R Z3949 u103 103),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2647,(R Z3975 u79 79)⟩,⟨(R (R Z351 u79 79) u103 103),Z1407,(R u59 Z3042 59),(R Z4054 u93 93)⟩,⟨(R Z612 u92 92),(R u98 Z1838 98),Z3582,Z4150⟩,⟨(R u82 Z910 82),(R u59 Z2178 59),Z3873,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1211,Z2699,Z3995⟩,⟨Z402,Z1513,(R (R Z3201 u61 61) u64 64),(R Z4074 u117 117)⟩,⟨Z681,(R u34 Z1916 34),Z3635,(R Z4167 u126 126)⟩,⟨Z967,Z2230,Z3912,Z967⟩⟩,⟨⟨(R u1 Z212 1),Z1235,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z462,(R (R Z1656 u95 95) u128 128),Z3380,(R Z4107 u103 103)⟩,⟨Z781,(R (R Z1984 u47 47) u55 55),Z3729,Z781⟩,⟨Z1038,(R u125 (R u109 Z2308 109) 125),Z3934,Z1038⟩⟩,⟨⟨Z283,(R u82 Z1334 82),Z2972,Z4035⟩,⟨Z558,Z1792,Z3488,(R Z4133 u112 112)⟩,⟨Z820,(R (R Z2061 u103 103) u112 112),Z3817,Z820⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2560 18) 34),(R Z3956 u117 117),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,Z2671,(R Z3979 u79 79)⟩,⟨Z377,Z1455,(R u59 Z3079 59),(R (R Z4060 u93 93) u117 117)⟩,⟨(R Z617 u92 92),Z1850,Z3596,(R Z4155 u121 121)⟩,⟨Z917,Z2200,Z3879,Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R (R Z2724 u55 55) u61 61),Z4003⟩,⟨(R u1 Z408 1),Z1538,Z3323,(R Z4078 u126 126)⟩,⟨Z718,(R u98 Z1937 98),Z3644,Z718⟩,⟨(R u18 Z981 18),Z2241,Z3916,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1287 u93 93) u121 121),Z2898,(R Z4022 u103 103)⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1669 1) 34),Z3424,(R (R Z4111 u103 103) u121 121)⟩,⟨Z785,Z2016,Z3761,Z785⟩,⟨(R (R Z1074 u93 93) u117 117),Z2341,Z3938,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u59 Z1351 59),(R (R Z3012 u121 121) u126 126),(R Z4041 u112 112)⟩,⟨Z565,(R u34 Z1801 34),Z3495,(R (R Z4138 u112 112) u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2114 u97 97) u121 121),Z3829,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),(R Z3960 u126 126),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1192,Z2681,Z3984⟩,⟨Z386,(R (R Z1473 u31 31) u61 61),(R (R Z3118 u123 123) u128 128),(R (R Z4064 u93 93) u126 126)⟩,⟨Z621,(R Z1874 u45 45),Z3615,(R (R Z4159 u117 117) u121 121)⟩,⟨Z951,(R (R Z2219 u111 111) u123 123),(R Z3897 u79 79),Z951⟩⟩,⟨⟨Z184,Z1222,Z2756,(R Z4008 u117 117)⟩,⟨(R u65 Z440 65),Z1617,Z3335,Z4091⟩,⟨Z722,(R u98 Z1944 98),Z3670,Z722⟩,⟨(R u82 Z997 82),Z2253,Z3921,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1302 18),(R (R Z2910 u119 119) u128 128),Z4027⟩,⟨Z518,(R u98 Z1736 98),Z3452,Z4116⟩,⟨Z792,Z2021,Z3793,Z792⟩,⟨(R u18 Z1094 18),(R u109 Z2362 109),Z3943,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 (R u59 Z3024 59) 63),(R Z4045 u117 117)⟩,⟨Z586,(R u34 Z1813 34),Z3521,Z4142⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3849,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1156,(R u59 Z2603 59),(R (R Z3965 u79 79) u93 93),Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1177 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨Z332,Z1399,(R u63 (R u59 Z3035 59) 63),(R Z4050 u93 93)⟩,⟨Z595,(R u98 Z1829 98),Z3543,(R Z4147 u121 121)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3861,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1200,Z2693,Z3991⟩,⟨Z399,Z1504,(R (R Z3198 u61 61) u64 64),Z4071⟩,⟨(R u109 Z653 109),(R u34 Z1906 34),Z3620,(R Z4164 u126 126)⟩,⟨Z963,Z2224,(R Z3906 u103 103),Z963⟩⟩,⟨⟨(R u1 Z195 1),Z1227,(R (R Z2801 u117 117) u126 126),Z4013⟩,⟨(R u65 Z449 65),(R (R Z1653 u92 92) u95 95),Z3352,(R Z4103 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3688,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),Z2269,(R Z3928 u103 103),(R u82 Z1012 82)⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R u59 Z2927 59),Z4032⟩,⟨Z547,Z1752,Z3464,(R Z4121 u121 121)⟩,⟨Z814,Z2056,Z3803,Z814⟩,⟨(R u82 Z1113 82),Z2499,Z3950,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2653,(R (R Z3976 u79 79) u117 117)⟩,⟨(R (R Z352 u79 79) u103 103),Z1411,Z3071,(R (R Z4056 u93 93) u112 112)⟩,⟨(R Z614 u92 92),(R u98 Z1839 98),Z3589,(R Z4151 u126 126)⟩,⟨(R u82 Z912 82),(R u59 Z2180 59),Z3874,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1212,Z2710,Z3996⟩,⟨Z403,Z1515,Z3317,Z4075⟩,⟨Z694,(R u34 Z1918 34),Z3637,Z694⟩,⟨Z969,Z2235,(R Z3913 u117 117),Z969⟩⟩,⟨⟨(R u65 Z221 65),Z1259,(R (R Z2881 u55 55) u64 64),(R Z4018 u93 93)⟩,⟨Z497,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3395,(R Z4108 u103 103)⟩,⟨Z782,Z2011,Z3756,Z782⟩,⟨Z1044,(R u125 (R u109 Z2319 109) 125),(R Z3935 u117 117),Z1044⟩⟩,⟨⟨Z287,(R Z1337 u92 92),Z2978,Z4036⟩,⟨(R Z559 u79 79),(R (R Z1794 u97 97) u103 103),Z3489,(R Z4135 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2062 u103 103) u112 112),Z3823,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2561 18) 34),Z3957,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1189,Z2678,(R (R Z3980 u79 79) u126 126)⟩,⟨Z378,(R (R Z1469 u31 31) u61 61),(R u59 Z3080 59),(R Z4061 u93 93)⟩,⟨Z618,Z1852,Z3602,Z4156⟩,⟨Z941,Z2205,Z3881,Z941⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R (R Z2726 u55 55) u61 61),Z4005⟩,⟨(R u1 Z411 1),Z1540,Z3325,(R Z4079 u103 103)⟩,⟨Z719,(R u98 Z1938 98),Z3651,Z719⟩,⟨(R u18 Z983 18),Z2242,(R Z3917 u126 126),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R (R Z2906 u119 119) u128 128),Z4023⟩,⟨Z512,(R u34 Z1719 34),Z3427,(R Z4112 u103 103)⟩,⟨Z786,Z2017,Z3762,Z786⟩,⟨(R u18 Z1081 18),Z2343,(R Z3939 u126 126),(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R u59 Z1361 59),(R (R Z3016 u121 121) u126 126),Z4042⟩,⟨Z574,(R u34 Z1802 34),Z3496,(R Z4139 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2128 34),Z3830,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),(R Z3962 u79 79),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1196,Z2682,(R Z3985 u93 93)⟩,⟨Z388,Z1500,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4065⟩,⟨Z624,(R Z1877 u45 45),Z3616,(R Z4160 u117 117)⟩,⟨Z952,(R Z2220 u123 123),Z3900,Z952⟩⟩,⟨⟨Z185,Z1223,Z2767,Z4009⟩,⟨(R u65 Z441 65),(R (R Z1629 u31 31) u64 64),Z3337,(R Z4093 u117 117)⟩,⟨Z723,(R u98 Z1948 98),Z3680,Z723⟩,⟨(R u82 Z999 82),Z2257,Z3922,(R u82 Z999 82)⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R Z2911 u128 128),Z4028⟩,⟨Z519,(R u98 Z1739 98),Z3456,Z4117⟩,⟨Z793,Z2025,Z3794,Z793⟩,⟨(R u82 Z1103 82),(R u109 Z2364 109),Z3944,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 (R u59 Z3025 59) 63),Z4046⟩,⟨Z587,(R u34 Z1814 34),Z3536,(R Z4143 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2151 98),Z3854,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1158,(R u59 Z2608 59),(R Z3966 u79 79),Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1179 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z3973 u79 79)⟩,⟨(R (R Z348 u79 79) u103 103),Z1400,(R u63 (R u59 Z3036 59) 63),(R Z4051 u93 93)⟩,⟨Z598,(R u98 Z1836 98),Z3559,(R Z4148 u121 121)⟩,⟨(R u82 Z907 82),(R u98 Z2163 98),Z3866,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2696,(R Z3993 u103 103)⟩,⟨Z400,Z1507,(R (R Z3199 u61 61) u64 64),Z4072⟩,⟨Z671,(R u34 Z1910 34),Z3632,(R Z4165 u121 121)⟩,⟨Z964,Z2228,Z3907,Z964⟩⟩,⟨⟨(R u1 Z205 1),Z1228,(R (R Z2804 u117 117) u126 126),Z4014⟩,⟨(R u65 Z452 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3357,(R (R Z4105 u103 103) u112 112)⟩,⟨Z777,(R (R Z1982 u47 47) u55 55),Z3725,Z777⟩,⟨(R Z1021 u92 92),(R Z2271 u112 112),(R Z3931 u112 112),(R Z1021 u92 92)⟩⟩,⟨⟨Z281,(R u82 Z1331 82),Z2965,(R Z4033 u126 126)⟩,⟨Z548,Z1770,Z3465,Z4122⟩,⟨Z815,(R (R Z2058 u103 103) u112 112),Z3808,Z815⟩,⟨(R u82 Z1114 82),(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z3952 u112 112),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,Z2654,(R Z3977 u79 79)⟩,⟨Z353,Z1413,(R u59 Z3074 59),(R Z4057 u93 93)⟩,⟨(R Z615 u92 92),(R u98 Z1840 98),Z3591,(R Z4153 u117 117)⟩,⟨(R u82 Z914 82),(R u59 Z2190 59),Z3875,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1213,(R (R Z2721 u55 55) u61 61),(R Z3999 u112 112)⟩,⟨Z404,Z1516,Z3318,(R Z4076 u121 121)⟩,⟨Z695,(R u34 Z1922 34),Z3639,Z695⟩,⟨(R u18 Z972 18),Z2236,Z3914,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1264,(R (R Z2883 u55 55) u64 64),Z4019⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),Z3399,(R (R Z4109 u103 103) u117 117)⟩,⟨Z783,Z2013,Z3758,Z783⟩,⟨Z1052,(R (R u109 Z2324 109) u111 111),Z3936,Z1052⟩⟩,⟨⟨Z288,Z1341,Z2989,(R Z4038 u103 103)⟩,⟨(R Z560 u79 79),(R (R Z1795 u97 97) u103 103),Z3491,(R (R Z4136 u112 112) u117 117)⟩,⟨(R (R Z826 u79 79) u112 112),(R u109 Z2091 109),Z3826,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2577 82) 98),(R Z3958 u121 121),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,Z1190,Z2679,Z3981⟩,⟨Z381,(R (R Z1470 u31 31) u61 61),(R u59 Z3081 59),(R (R Z4062 u93 93) u121 121)⟩,⟨Z619,Z1855,Z3613,(R Z4157 u126 126)⟩,⟨Z948,Z2211,Z3895,Z948⟩⟩,⟨⟨(R Z164 u2 2),Z1217,Z2753,Z4006⟩,⟨(R u1 Z417 1),(R (R Z1551 u93 93) u126 126),Z3327,Z4081⟩,⟨Z720,(R u98 Z1942 98),Z3661,Z720⟩,⟨(R u18 Z985 18),Z2247,Z3918,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R (R Z2907 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨Z513,(R u34 (R Z1729 u2 2) 34),Z3434,(R (R Z4113 u103 103) u126 126)⟩,⟨Z787,Z2019,Z3763,Z787⟩,⟨(R u18 Z1087 18),Z2345,(R Z3940 u79 79),(R u18 Z1087 18)⟩⟩,⟨⟨Z308,Z1381,(R u63 (R u59 Z3019 59) 63),Z4043⟩,⟨Z575,(R u34 Z1803 34),Z3498,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2132 34),Z3831,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2594,(R Z3963 u79 79),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,Z2683,(R Z3986 u93 93)⟩,⟨Z389,Z1501,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4067 u103 103)⟩,⟨Z630,(R u109 Z1887 109),Z3617,(R (R Z4161 u117 117) u126 126)⟩,⟨Z960,(R (R Z2221 u111 111) u123 123),Z3901,Z960⟩⟩,⟨⟨(R Z190 u66 66),Z1224,Z2768,Z4010⟩,⟨(R u65 Z443 65),(R (R Z1630 u31 31) u64 64),Z3339,Z4095⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1949 98),Z3682,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),Z2258,Z3923,(R u82 Z1000 82)⟩⟩,⟨⟨Z247,(R u18 Z1305 18),(R u59 Z2914 59),(R Z4029 u117 117)⟩,⟨Z536,(R u98 Z1742 98),Z3460,Z4118⟩,⟨Z795,Z2028,Z3799,Z795⟩,⟨(R u82 Z1107 82),(R (R Z2458 u47 47) u64 64),(R Z3945 u93 93),(R u82 Z1107 82)⟩⟩,⟨⟨Z318,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 (R u59 Z3029 59) 63),(R Z4047 u121 121)⟩,⟨Z588,(R u98 Z1826 98),Z3538,(R Z4144 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2152 98),Z3855,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1161,(R u59 Z2614 59),(R Z3967 u79 79),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z3974 u79 79)⟩,⟨(R (R Z350 u79 79) u103 103),Z1406,(R u63 (R u59 Z3037 59) 63),(R (R Z4053 u93 93) u103 103)⟩,⟨Z606,(R u98 Z1837 98),Z3561,Z4149⟩,⟨(R u82 Z909 82),Z2170,Z3868,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1210,Z2697,(R Z3994 u103 103)⟩,⟨Z401,Z1510,(R (R Z3200 u61 61) u64 64),Z4073⟩,⟨Z677,(R u34 Z1911 34),Z3633,(R (R Z4166 u121 121) u126 126)⟩,⟨Z966,Z2229,(R Z3909 u112 112),Z966⟩⟩,⟨⟨(R u1 Z211 1),Z1231,Z2859,(R Z4016 u126 126)⟩,⟨Z459,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3359,(R Z4106 u103 103)⟩,⟨Z780,(R (R Z1983 u47 47) u55 55),Z3726,Z780⟩,⟨Z1023,(R Z2275 u112 112),Z3933,Z1023⟩⟩,⟨⟨Z282,(R u82 Z1332 82),Z2971,(R Z4034 u93 93)⟩,⟨Z554,Z1780,Z3467,(R Z4123 u126 126)⟩,⟨Z817,(R (R Z2059 u103 103) u112 112),Z3809,Z817⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),Z3955,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1186,Z2670,(R (R Z3978 u79 79) u121 121)⟩,⟨Z375,Z1418,(R u59 Z3075 59),(R Z4059 u93 93)⟩,⟨(R Z616 u92 92),(R u98 Z1841 98),Z3595,Z4154⟩,⟨(R u82 (R Z916 u66 66) 82),Z2198,Z3878,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R (R Z2722 u55 55) u61 61),(R Z4000 u112 112)⟩,⟨Z405,Z1525,Z3319,Z4077⟩,⟨Z714,(R u98 Z1932 98),Z3641,Z714⟩,⟨(R u18 Z974 18),Z2240,(R Z3915 u121 121),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1286 u93 93) u121 121),(R (R Z2884 u55 55) u64 64),Z4020⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),Z3422,(R Z4110 u103 103)⟩,⟨Z784,Z2014,Z3759,Z784⟩,⟨(R (R Z1071 u93 93) u117 117),Z2329,(R Z3937 u121 121),(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z289,(R u59 Z1350 59),Z3007,Z4039⟩,⟨(R Z564 u79 79),Z1799,Z3493,(R Z4137 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u109 Z2103 109),Z3827,(R (R Z828 u79 79) u112 112)⟩,⟨Z1129,(R u98 (R u82 Z2583 82) 98),Z3959,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1191,Z2680,Z3982⟩,⟨Z382,(R (R Z1471 u31 31) u61 61),(R Z3097 u64 64),(R Z4063 u93 93)⟩,⟨Z620,Z1868,Z3614,(R Z4158 u117 117)⟩,⟨Z950,(R (R Z2217 u111 111) u123 123),Z3896,Z950⟩⟩,⟨⟨(R Z165 u2 2),Z1218,Z2755,(R Z4007 u117 117)⟩,⟨(R u65 Z434 65),Z1606,Z3328,(R Z4085 u112 112)⟩,⟨Z721,(R u98 Z1943 98),Z3665,Z721⟩,⟨(R u18 Z986 18),Z2252,(R Z3919 u79 79),(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),Z4026⟩,⟨Z517,(R u98 Z1735 98),Z3439,(R Z4115 u112 112)⟩,⟨Z790,Z2020,Z3764,Z790⟩,⟨(R u18 Z1088 18),Z2348,Z3942,(R u18 Z1088 18)⟩⟩,⟨⟨Z309,(R (R Z1388 u92 92) u95 95),(R u63 (R u59 Z3023 59) 63),Z4044⟩,⟨Z585,(R u34 Z1810 34),Z3500,Z4141⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3832,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2602 59),(R Z3964 u79 79),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1198,Z2690,Z3987⟩,⟨Z391,Z1502,(R (R Z3121 u92 92) u123 123),Z4068⟩,⟨Z632,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3618,(R Z4162 u121 121)⟩,⟨Z961,(R (R Z2222 u111 111) u123 123),(R Z3902 u93 93),Z961⟩⟩,⟨⟨(R Z191 u66 66),Z1225,Z2778,(R Z4011 u121 121)⟩,⟨(R u65 Z446 65),(R (R Z1631 u31 31) u64 64),Z3341,(R Z4097 u121 121)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1950 98),Z3684,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),Z2259,(R Z3924 u93 93),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1319 82),(R u59 Z2916 59),Z4030⟩,⟨Z542,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3462,(R Z4119 u117 117)⟩,⟨Z796,Z2031,Z3800,Z796⟩,⟨(R u82 Z1108 82),(R (R Z2459 u47 47) u64 64),Z3946,(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3030 59) 63),Z4048⟩,⟨Z591,(R u98 Z1827 98),Z3540,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3856,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2630,(R (R Z3969 u79 79) u103 103),Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
