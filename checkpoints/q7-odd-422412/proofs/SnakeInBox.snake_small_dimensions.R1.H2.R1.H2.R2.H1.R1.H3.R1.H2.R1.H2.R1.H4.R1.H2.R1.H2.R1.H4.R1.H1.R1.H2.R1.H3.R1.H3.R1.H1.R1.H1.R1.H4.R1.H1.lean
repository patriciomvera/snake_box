import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16913465464) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1071953480082866342) (lf 15101272265) (lf 3293509)) (node (lf 6420178585566483398790) (lf 106115288719541) (lf 1053967672365564066) (lf 95667712540696)) (node (lf 119309428072601) (lf 5973286921) (lf 1080995317913600174) (lf 15704809578)) (node (lf 352291) (lf 62128917192777) (lf 16980599003) (lf 14630469699))) (node (node (lf 10134560903) (lf 132504104607919) (lf 121510733439179) (lf 3408225)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 136905372803273) (lf 10604478494)) (node (lf 14765260957) (lf 129206509478091) (lf 1085498367650955440) (lf 11677777966)) (node (lf 1368103) (lf 123709085524113) (lf 139104597410012) (lf 2064579))) (node (node (lf 110512261243017) (lf 133603213615283) (lf 121510733455517) (lf 3457393)) (node (lf 30238650343447) (lf 106115221553312) (lf 130307900334251) (lf 2064540)) (node (lf 35736342749201) (lf 14027432139) (lf 139104664576181) (lf 131953610063926)) (node (lf 15637749897) (lf 133605361344659) (lf 3522833) (lf 136354072559706))) (node (node (lf 87420906365067) (lf 1499191) (lf 9298167940976408625308) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 1679561) (lf 139104127639757) (lf 136350046027806)) (node (lf 88521223381137) (lf 114912858267791) (lf 2039929) (lf 136351925076026)) (node (lf 15906218155) (lf 14564352151) (lf 3408175) (lf 16644874360)))) (node (node (node (lf 1597575) (lf 1450033) (lf 14564270233) (lf 3408207)) (node (lf 114910844559503) (lf 136902151184567) (lf 1876195) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 1657386792527724592) (lf 16241680498)) (node (lf 1859747) (lf 132505178595533) (lf 16846315707) (lf 1597541))) (node (node (lf 11208351879) (lf 132503030833297) (lf 120960977617098) (lf 3539297)) (node (lf 14161436819) (lf 12550815914) (lf 1080992018976014504) (lf 12483526714)) (node (lf 2080563215) (lf 129207314800843) (lf 134706483716307) (lf 136351119769646)) (node (lf 100617059360903) (lf 8265082710607389065360) (lf 3187075) (lf 13825261646))) (node (node (lf 900812294652559497) (lf 133603213598867) (lf 139103322218709) (lf 3252619)) (node (lf 100615985504407) (lf 614467) (lf 9224444023324234498218) (lf 102265185058846)) (node (lf 53328528744465) (lf 15906513101) (lf 139104664330421) (lf 105565599039546)) (node (lf 102816082665643) (lf 6241820693) (lf 3277083) (lf 128657893703776))) (node (node (lf 96216999387271) (lf 100617327796375) (lf 1585320401323098144) (lf 113259361976336)) (node (lf 48932092846089) (lf 1876173) (lf 139104396091565) (lf 12215148598)) (node (lf 123705863938193) (lf 936862535504150670) (lf 66527500640313) (lf 113262583201856)) (node (lf 1360113478899417126) (lf 118761350283414) (lf 3211577) (lf 16241279078)))) (node (node (node (lf 1335443) (lf 62126769446929) (lf 136903762026649) (lf 3342675)) (node (lf 936845489248256136) (lf 106115288703129) (lf 7047274567) (lf 123155503644696)) (node (lf 3959676947) (lf 15638143177) (lf 132507192074417) (lf 100067235512366)) (node (lf 1482915) (lf 114912858284177) (lf 9298289549712696230074) (lf 15705071722))) (node (node (lf 13356032135) (lf 132504104607889) (lf 1810525) (lf 3359083)) (node (lf 99516339658901) (lf 137451504287914) (lf 59930564976683) (lf 13825704014)) (node (lf 10738720918) (lf 8043708269824413548682) (lf 1126034063570518194) (lf 12214362166)) (node (lf 12416524455) (lf 12470512450370236071954) (lf 3326211) (lf 136353267253326))) (node (node (lf 111062084075659) (lf 8929061901273685835922) (lf 139103322218653) (lf 3219847)) (node (lf 12282175639) (lf 1728707) (lf 9224444022773874507946) (lf 113260301500446)) (node (lf 88521357631633) (lf 1504246261309063238) (lf 9298276040562678857908) (lf 119859250413626)) (node (lf 102816082649227) (lf 14295916693) (lf 3490079) (lf 16913268832))) (node (node (lf 113811198713999) (lf 101167352037526) (lf 123709890896033) (lf 128652524994576)) (node (lf 88520954929301) (lf 56630151028807) (lf 9298226494919463764140) (lf 1597475)) (node (lf 123708011454617) (lf 1712209) (lf 136904835801273) (lf 12885737536)) (node (lf 97318524510375) (lf 1777753) (lf 3440961) (lf 133056611369066)))) (node (node (node (lf 2617319431) (lf 106114751783081) (lf 136903761928345) (lf 3391835)) (node (lf 1204243) (lf 136902151184553) (lf 1908841) (lf 131951596797976)) (node (lf 155037179789330) (lf 1663051) (lf 132506789224625) (lf 113261375242286)) (node (lf 1482925) (lf 132506252353741) (lf 1139548161054703836) (lf 16241942642))) (node (node (lf 1188989885655097350) (lf 8855301943827363070096) (lf 123709890977997) (lf 3244397)) (node (lf 954862087519248530) (lf 1441187618644951072) (lf 1630361895557480490) (lf 1278054)) (node (lf 1318945) (lf 5436448843) (lf 139104933028083) (lf 123157516910646)) (node (lf 11879653513) (lf 133605361361107) (lf 3547567) (lf 14630568026))) (node (node (lf 43433863553039) (lf 12416622741) (lf 8265136760400524181660) (lf 10470162448)) (node (lf 100615985488007) (lf 11953940565911115726914) (lf 1639371844329701452) (lf 10604036126)) (node (lf 123705863954585) (lf 114912858300615) (lf 942183) (lf 12483084346)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3227941) (lf 16107044965))) (node (node (lf 96217938911367) (lf 66524816023607) (lf 123709823778976) (lf 16912613392)) (node (lf 119307817394327) (lf 927851487757353094) (lf 16175194287) (lf 14631067738)) (node (lf 8265006124671624773784) (lf 53331750412305) (lf 1121530463204868280) (lf 136352327729216)) (node (lf 96218744414351) (lf 12691900403601361141784) (lf 3547567) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 1071953480082866318) (lf 16711950553) (lf 3342661)) (node (lf 7600842263877932630150) (lf 136901614297269) (lf 1089996469384528034) (lf 100065759117336)) (node (lf 119309428007049) (lf 14027399367) (lf 1974385) (lf 16107044899)) (node (lf 1368227) (lf 53331750363153) (lf 16980598971) (lf 14631329882))) (node (node (lf 11208302727) (lf 132503030849681) (lf 138003542139091) (lf 3473761)) (node (lf 14161191059) (lf 9150449853405299277976) (lf 136905372803241) (lf 1335452)) (node (lf 14765236372) (lf 113813212455051) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 56628540203047) (lf 132505178546321) (lf 2056431) (lf 119860592590926))) (node (node (lf 900803498022609030) (lf 102816619585683) (lf 139103053766861) (lf 3482023)) (node (lf 10256632912558071889926) (lf 106115221553312) (lf 130307900137643) (lf 10940039198)) (node (lf 53328528793617) (lf 14832738507) (lf 139104933028053) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 8929206032956583854226) (lf 3162391) (lf 16913219674))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 1843297) (lf 102264245534736)) (node (lf 1253401) (lf 1745097) (lf 139104127639725) (lf 16912728094)) (node (lf 106113677893785) (lf 131405532717255) (lf 8121032793) (lf 16912957498)) (node (lf 15906250925) (lf 14564253847) (lf 3457327) (lf 2064613)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 16711884953) (lf 3457359)) (node (lf 114910844559497) (lf 101717107875993) (lf 1908965) (lf 13087473688)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 1657386792259289136) (lf 16644333688)) (node (lf 19596607522) (lf 114912858316945) (lf 16846250203) (lf 1876163))) (node (node (lf 13355835527) (lf 106114751733905) (lf 137453719216338) (lf 3178857)) (node (lf 945853788350218387) (lf 137451504287914) (lf 1117020815994978472) (lf 12886179904)) (node (lf 1288047087694561294) (lf 120410416439435) (lf 134706483585203) (lf 16912859182)) (node (lf 783718705347707014) (lf 8855378520966094717072) (lf 3252619) (lf 128656685744206))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 123709890928797) (lf 3342711)) (node (lf 10671562903) (lf 680003) (lf 8781713157805590528170) (lf 105563719991326)) (node (lf 53330676293657) (lf 15906611405) (lf 9298276040563618513076) (lf 12482797626)) (node (lf 96218878664843) (lf 14564368595) (lf 3359007) (lf 131956428636256))) (node (node (lf 113809185431687) (lf 101167352135846) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 84628054144109948558278664) (lf 1876181) (lf 132507057627309) (lf 12482723875)) (node (lf 123708011454621) (lf 1071971074416656526) (lf 136905641238745) (lf 119859653066816)) (node (lf 1360113478899417102) (lf 14497235094) (lf 3244349) (lf 16643981414)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 136904298930377) (lf 3178841)) (node (lf 936845490254913678) (lf 136902151184565) (lf 7047274535) (lf 15369175064)) (node (lf 6107160595) (lf 14564270217) (lf 132507057856721) (lf 102266258800686)) (node (lf 1417385) (lf 132506252353743) (lf 139105067245805) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 53332555817045) (lf 3391851)) (node (lf 117108525703317) (lf 137451504287914) (lf 1630362445917470794) (lf 14631010394)) (node (lf 10738720910) (lf 8634004080183119200394) (lf 1126034063570387122) (lf 13087719478)) (node (lf 11342766217) (lf 14698586323) (lf 3350935) (lf 16913121358))) (node (node (lf 1171471) (lf 12416622771) (lf 139103053717661) (lf 3416479)) (node (lf 100615985488019) (lf 1859779) (lf 1941613) (lf 119857371365406)) (node (lf 106113677910173) (lf 1504246261309063182) (lf 991347) (lf 123157785346106)) (node (lf 129205167055019) (lf 14832836821) (lf 3522847) (lf 835685))) (node (node (lf 96217938911371) (lf 100617260679318) (lf 123709622460577) (lf 131951059927056)) (node (lf 101715094462613) (lf 13893181639) (lf 9298240007367613317292) (lf 1335363)) (node (lf 123708011454609) (lf 53331750412365) (lf 136905574121688) (lf 128655746220096)) (node (lf 97318524510351) (lf 53332287332377) (lf 3473729) (lf 136355146301546)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 9150593986187708924056) (lf 3473755)) (node (lf 172051) (lf 136902151184537) (lf 66528037642343) (lf 133051108442136)) (node (lf 10738704532) (lf 58829979639883) (lf 1085498367919587536) (lf 119858445107246)) (node (lf 1876141) (lf 123709085556881) (lf 139105000128748) (lf 16643981379))) (node (node (lf 84122371432583) (lf 102816619602099) (lf 139103322218715) (lf 3342701)) (node (lf 1237015) (lf 12953518256) (lf 131407546245347) (lf 16107405424)) (node (lf 18144022437905) (lf 6241755211) (lf 136905641320661) (lf 12214640694)) (node (lf 15637815465) (lf 16309248211) (lf 3293449) (lf 128657491050586))) (node (node (lf 25840603750407) (lf 16443187381) (lf 9298167940976811344028) (lf 86871082516496)) (node (lf 10671546503) (lf 1646787) (lf 139104396091627) (lf 128653464518686)) (node (lf 106113677910161) (lf 131405666967755) (lf 942135) (lf 128655343566906)) (node (lf 8633859947400709554314) (lf 14832803989) (lf 3309861) (lf 16108003440))) (node (node (lf 113810124955783) (lf 66524279136281) (lf 123709555343520) (lf 10470227992)) (node (lf 119307280507017) (lf 1646665) (lf 16040943823) (lf 15033720928)) (node (lf 8265006124671624741008) (lf 62127843434513) (lf 136904768684216) (lf 16913006656)) (node (lf 131403384971407) (lf 15101272277) (lf 3178821) (lf 16913399920))))) (node (node (node (node (lf 1204359) (lf 1071953480082833550) (lf 15101272217) (lf 3342667)) (node (lf 7600842271574514024582) (lf 106115288719529) (lf 860261) (lf 102264782405656)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 1657386792527921232) (lf 16107462768)) (node (lf 1400995) (lf 62128917192721) (lf 16846315755) (lf 15033172035))) (node (node (lf 13355786375) (lf 106114751766673) (lf 138003407855819) (lf 3490145)) (node (lf 12013723795) (lf 1531963) (lf 136904835670185) (lf 11678220334)) (node (lf 120957017759892) (lf 129207314784459) (lf 1990771) (lf 131953073193006)) (node (lf 100617059377319) (lf 132506252353681) (lf 2048238) (lf 123159127523406))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 121510733389981) (lf 3506545)) (node (lf 100615582834835) (lf 1597507) (lf 131407411962059) (lf 95668115193886)) (node (lf 53330676293663) (lf 15906480331) (lf 139104933028021) (lf 136351656640566)) (node (lf 1400875) (lf 1744981) (lf 3424537) (lf 15369764960))) (node (node (lf 113809185431691) (lf 101717107957911) (lf 1585320401323098192) (lf 105562780467216)) (node (lf 48929945346057) (lf 1876169) (lf 130307900154029) (lf 11678277678)) (node (lf 123705863938201) (lf 113813078204559) (lf 8121032761) (lf 12885450816)) (node (lf 129754184655018) (lf 14161600663) (lf 3506479) (lf 15704342630)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 136904298930389) (lf 3490127)) (node (lf 792721505079378056) (lf 136901614297257) (lf 1941733) (lf 113259898847256)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 132507192107217) (lf 2064419)) (node (lf 1384611) (lf 123709085573321) (lf 16846250171) (lf 835651))) (node (node (lf 11208417415) (lf 132504104607913) (lf 137453719216330) (lf 3309929)) (node (lf 1220629) (lf 16778748082) (lf 9150666052578913616040) (lf 1278019)) (node (lf 88521357582479) (lf 129206509461643) (lf 133605898215603) (lf 102266795671606)) (node (lf 819747502366670982) (lf 8855446076609772716176) (lf 3260675) (lf 131955220676686))) (node (node (lf 13624270987) (lf 8929043885775664726162) (lf 139103322218701) (lf 3449251)) (node (lf 100615582834823) (lf 1630403) (lf 9224444023324234301610) (lf 10603749406)) (node (lf 53330676293649) (lf 1062970472298815690) (lf 9150688575524852891828) (lf 13087752250)) (node (lf 102815948431499) (lf 14832804051) (lf 3440927) (lf 133055940280416))) (node (node (lf 96217938927759) (lf 101167352135830) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 84628054252200188107210772) (lf 1026937276964864194) (lf 139104127393965) (lf 12483584058)) (node (lf 106113677861009) (lf 1071971074416623758) (lf 136905641238713) (lf 123158187999296)) (node (lf 1360113478899384334) (lf 14497136790) (lf 3350935) (lf 2064486)))) (node (node (node (lf 873787397950750854) (lf 97318524526737) (lf 123709622395033) (lf 3277145)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 6913024039) (lf 10201382936)) (node (lf 6107389983) (lf 15638012041) (lf 132507057856689) (lf 105564793733166)) (node (lf 1482921) (lf 123709085573265) (lf 139105067245789) (lf 16107724912))) (node (node (lf 1122313) (lf 8855301943827497320616) (lf 53332555817037) (lf 3457387)) (node (lf 954848893111279762) (lf 2588730) (lf 1630362445917470762) (lf 15033663584)) (node (lf 87971601760398) (lf 8634058123378647646346) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 15637749927) (lf 16309199059) (lf 3482023) (lf 123159932829786))) (node (node (lf 25840603766799) (lf 12148170901) (lf 139103053652125) (lf 3383707)) (node (lf 10671546515) (lf 630857) (lf 62129722712141) (lf 123155906297886)) (node (lf 123705863954589) (lf 1504246261309030414) (lf 991335) (lf 12483076154)) (node (lf 129204361715851) (lf 16443449557) (lf 3178789) (lf 1876070))) (node (node (lf 113810124955787) (lf 1515577) (lf 123709823844560) (lf 133050571571216)) (node (lf 119307280507029) (lf 13490512007) (lf 16175194347) (lf 1597603)) (node (lf 7084274890716363292816) (lf 53331750412361) (lf 136905574121656) (lf 131954281152576)) (node (lf 97318524477583) (lf 53332287234073) (lf 3506497) (lf 16913350762)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 1794139) (lf 3318163)) (node (lf 188435) (lf 136901614182553) (lf 62129454243913) (lf 136349643374616)) (node (lf 120957017759892) (lf 12175328519691929477186) (lf 1085498367919587504) (lf 123156980039726)) (node (lf 1876149) (lf 132505178579089) (lf 139105000128732) (lf 16644595832))) (node (node (lf 92919001391241) (lf 100617462112403) (lf 123709890977949) (lf 3285391)) (node (lf 17044108140563) (lf 12953518240) (lf 131407546245291) (lf 16241623154)) (node (lf 35736342749209) (lf 6241787981) (lf 136905641320629) (lf 15369420854)) (node (lf 12416524425) (lf 14698569875) (lf 3457297) (lf 131956025983066))) (node (node (lf 43432789794823) (lf 16443154581) (lf 9298167940976811278492) (lf 10939924496)) (node (lf 12282224791) (lf 1679555) (lf 132507057873101) (lf 131951999451166)) (node (lf 123705863954577) (lf 114912858300559) (lf 843831) (lf 131953878499386)) (node (lf 8633913991695749628042) (lf 16443416725) (lf 3326245) (lf 16241279077))) (node (node (lf 113811198697607) (lf 66524816023577) (lf 1013430876934635680) (lf 86871619387416)) (node (lf 119307817394325) (lf 5436416009) (lf 16040943791) (lf 835619)) (node (lf 8265006124671490523280) (lf 62128917192781) (lf 16980599027) (lf 13825065027)) (node (lf 131403384938639) (lf 16711885013) (lf 3227973) (lf 136355683172466))))) (node (node (node (node (lf 1335431) (lf 1071952929991475342) (lf 16711885001) (lf 3359055)) (node (lf 82209907429036952849072136) (lf 106115288719513) (lf 893029) (lf 105563317338136)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 1657386792527921200) (lf 16241279011)) (node (lf 1466531) (lf 123709085573325) (lf 16846315739) (lf 15033983072))) (node (node (lf 10134610055) (lf 132504104607917) (lf 1126020867820241098) (lf 3514795)) (node (lf 14161207443) (lf 483371) (lf 1117024664621449384) (lf 12215091254)) (node (lf 1302559) (lf 120410282221707) (lf 138005152948403) (lf 133052584837166)) (node (lf 100616656707719) (lf 8855446076609906966728) (lf 3162371) (lf 15369617486))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 139103053766813) (lf 3539313)) (node (lf 10268893331) (lf 581699) (lf 9224444023324234498250) (lf 100066161770526)) (node (lf 35736342700049) (lf 14832771277) (lf 136905641074869) (lf 16912924726)) (node (lf 58827831894059) (lf 5704933397) (lf 3522841) (lf 15033221216))) (node (node (lf 87420906365063) (lf 101717107859607) (lf 12986944727638820388896) (lf 13087408144)) (node (lf 48932092846103) (lf 1745101) (lf 139104396091597) (lf 12214255651)) (node (lf 106113677893777) (lf 1071971074416656582) (lf 8120901689) (lf 13087801408)) (node (lf 1433647) (lf 14497235142) (lf 3522863) (lf 16107044966)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 123709622493337) (lf 3539279)) (node (lf 936836693155233928) (lf 136901614297241) (lf 2007269) (lf 119856968712216)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 132507192107185) (lf 2064547)) (node (lf 1417379) (lf 132505178595529) (lf 16846119099) (lf 1597542))) (node (node (lf 13355901063) (lf 132503030800529) (lf 137453652033738) (lf 3342697)) (node (lf 86321931657363) (lf 16778748074) (lf 1925227) (lf 1597596)) (node (lf 87971601760398) (lf 129207314768011) (lf 1126034063570518226) (lf 105565330604086)) (node (lf 11879653543) (lf 1728595) (lf 3293443) (lf 133054732320846))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 123709890863261) (lf 3187075)) (node (lf 10268893319) (lf 1663171) (lf 9224435015574619766954) (lf 13087522846)) (node (lf 88521357631641) (lf 1695823) (lf 9298262528114529304756) (lf 113262180548666)) (node (lf 129205167038635) (lf 16443416787) (lf 3473695) (lf 136354475212896))) (node (node (lf 113810124972175) (lf 828762948696850582) (lf 123709890961569) (lf 9664512016)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 123705863905425) (lf 1071970524325265550) (lf 136905641107641) (lf 15369502784)) (node (lf 1360112928808026126) (lf 14094483606) (lf 3375425) (lf 131957099724906)))) (node (node (node (lf 1543577607) (lf 132503030849709) (lf 136904298930329) (lf 3359067)) (node (lf 936845490254913672) (lf 106115288604825) (lf 6912794663) (lf 128653061865496)) (node (lf 6107389971) (lf 8560262142083443769480) (lf 132507057660081) (lf 13087653934)) (node (lf 1876137) (lf 132505178595473) (lf 139104664527069) (lf 16241279043))) (node (node (lf 1188989885118226438) (lf 8855234388183685070992) (lf 123709890978005) (lf 3506539)) (node (lf 954862087250813074) (lf 1581121) (lf 1630362445917274154) (lf 1876124)) (node (lf 10671538318) (lf 1679437) (lf 1126033512673722546) (lf 119858981978166)) (node (lf 12416589993) (lf 14295916691) (lf 3514795) (lf 15369715802))) (node (node (lf 43432789811215) (lf 16443154611) (lf 9298167940976811344076) (lf 83572547584016)) (node (lf 12282159251) (lf 696397) (lf 1639370194860933196) (lf 15369224222)) (node (lf 106113677910169) (lf 1504245711217672206) (lf 991287) (lf 15369453626)) (node (lf 129205167022219) (lf 14564368533) (lf 3195173) (lf 15705350250))) (node (node (lf 113811198697611) (lf 35737953558553) (lf 123709823844512) (lf 136349106503696)) (node (lf 101715631349911) (lf 13893165191) (lf 16175194319) (lf 13825761358)) (node (lf 8264866511433774596240) (lf 62128917192783) (lf 136905573990584) (lf 133053792796736)) (node (lf 131403519221927) (lf 66526963769369) (lf 3522881) (lf 133057014022256)))) (node (node (node (lf 4764917767) (lf 106114751783057) (lf 1558296054712647754) (lf 3375457)) (node (lf 10134659219) (lf 7084382990303170461848) (lf 13282196222757368004680) (lf 16912678936)) (node (lf 120957017759892) (lf 120410416455883) (lf 1085498367919390896) (lf 15369355310)) (node (lf 1026919682631073954) (lf 132506252353737) (lf 139105000063196) (lf 2064451))) (node (node (lf 110511187435657) (lf 133602945179827) (lf 139103053766869) (lf 3375473)) (node (lf 17044108140551) (lf 12953452704) (lf 130307900334283) (lf 16644276344)) (node (lf 53328528793625) (lf 7315628109) (lf 139104664576213) (lf 12214648886)) (node (lf 15637881001) (lf 16309182611) (lf 3490065) (lf 133055537627226))) (node (node (lf 43433863667727) (lf 1098979476296319124) (lf 9298154428528259072156) (lf 95667175669776)) (node (lf 12282159239) (lf 1745091) (lf 132507057873069) (lf 133051511095326)) (node (lf 123708011454623) (lf 131405666967751) (lf 1684412238985478198) (lf 133053390143546)) (node (lf 11879686315) (lf 14564352199) (lf 3359023) (lf 16242221170))) (node (node (lf 113811198828687) (lf 1405189058262908952) (lf 63229100089443) (lf 10939990040)) (node (lf 119309428007061) (lf 7047159881) (lf 16040714415) (lf 1335398)) (node (lf 319523) (lf 53331750395921) (lf 16980599019) (lf 13826023502)) (node (lf 792729753094504590) (lf 14564368537) (lf 3260741) (lf 16913416306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c72401c3bb07cd 0x1c52402c66d041e 0x1992403c20f0422 0x201e403865f041a) (w 0xbb2404c37706a1 0xc0c1b5480b8616 0x19542e5480d86de 0x203e08a87588b97)) (q (w 0x1a52408c7b90db2 0xfdc34c481387ee 0x1d8240ac7f90f96 0x12c0404817822a) (w 0x206e1c5836a9033 0xae42fbc5b90bed 0x1fac40987c6903b 0xae42db85f49027))) (q (q (w 0xc2c20d481f8ba2 0x208e20482ec9043 0x11b22efc6550bbd 0x203c3dc4825828a) (w 0x209e2e5861e901f 0xe1433748298256 0xe1432d482b8fce 0x18742ed482d8dba)) (q (w 0x20be16c818b0c02 0xdb2418c1d30555 0xd044054833804e 0xe44176483586da) (w 0x176c0c548378716 0x20e605781248bb7 0x174a41dc32305d9 0x192431c45d38b72)))) (q (q (q (w 0x135e16c84d70bfa 0x16fe32286270b7d 0x17642d585eb0569 0x74c10342b58316) (w 0x176612282aa8b57 0x4ca2f5c20d0571 0x92415645fd8272 0x178c32185ce8c73)) (q (w 0x20f608a86d48c93 0x45436c483f8f6a 0x210e08a86e09083 0x21161c2814908d9) (w 0xdba423c0cf07d9 0x155c39f4835906a 0x15743f548498aaa 0x7aa425c8490e8a))) (q (q (w 0x504336484d838e 0x15a4285484f828a 0x187c31f82b908da 0x92400a45698bde) (w 0x37409b4249830e 0x214e12d855090a3 0x168c29083490a39 0x215e011804690ab)) (q (w 0x2166181830b07d9 0xc0c17c838905d9 0x2176129824a90b7 0x1dac3b6843b0ef5) (w 0x218626d851a90bf 0x14ca431c40b0af5 0xa440cf48658a72 0x21a620a847a90cf))))) (q (q (q (q (w 0xab2435c39308f5 0x32c09a486d8b06 0x21c6065813090df 0x52439c07f0265) (w 0x1c3c3d0872b00e6 0x32c204810690eb 0x21e6313862490ef 0x190c305487b8bea)) (q (w 0x21f611682c08c17 0x183243fc39f08f5 0x22062f2860d8c4e 0x185a441c1ed06aa) (w 0x221630f86178caa 0x1be63c186f90029 0x221e38787a10029 0x1bbe3b386ef0029))) (q (q (w 0x1bee37d87870029 0x1bb63a686ed0029 0x1134224838d05d9 0x11e2444c47708f6) (w 0x103c176844d070e 0xbb2445c889082a 0x219a446c44d0892 0xc7c2164867852e)) (q (w 0x208a447c5810886 0x16d42f1482387fe 0x22462f981ed0bc7 0x224e246848f0b35) (w 0x109a44ac38705d9 0x166244bc2cf05a2 0x191a44cc48d091e 0x5244dc50b0b72)))) (q (q (q (w 0x179a374c7330dd2 0x22760f685b98b72 0xbb244fc213057d 0x16dc2e848a18886) (w 0x174620585768b6f 0x80a451c0750265 0x17ec16c48a580fe 0x6140c382aa8bf7)) (q (w 0x229c4498866914f 0x1c3c0cf48678b06 0xa5c433870f8fc6 0x16cc2ee48678522) (w 0x72415745b38316 0x229e03981328bbb 0xaaa454c5390aed 0x187a455c2bb03be))) (q (q (w 0x22be0f688ad8bbe 0x1bba458c3bd07d5 0x61c13948b380ea 0x1cc09b48b58306) (w 0x22ce4598768916f 0x22e616682d107dd 0x1de245dc07f026d 0x1f3a45ec72f0aae)) (q (w 0xaea45fc7390aae 0x14e429848c18442 0x23162c085a49187 0x181a463c43b0855) (w 0x232630f86078caa 0x1fea30cc6530c31 0x15ca465c72b0442 0x182c2e748cd8a72)))))) (q (q (q (q (q (w 0x234611382be919f 0xdb41b3804d0101 0x23561a1805091a7 0xaba40fc81f0255) (w 0x1c5c00a48d783a2 0x22d400a46e58dca 0x1bdc00a48b59172 0x95405c46f78efe)) (q (w 0x1224247852e91b3 0x23760e8820291b7 0x192409548df80ee 0x115409148e183da) (w 0x23961db83ea91c7 0x60c0d543ff87fe 0x147418684aa91cf 0x149c12748e98a3e))) (q (q (w 0x8ec155452784ae 0x122c247857491d7 0x23be121826c91db 0x23c618583110a41) (w 0xdbc18583410759 0x16d432048f386da 0x12341a484f291eb 0x18c632a863091ef)) (q (w 0x19560c981990541 0xae247cc20b0571 0x12c04648919122 0x23f60a7813091f7) (w 0x68c3dc48ff8196 0xb4421749018e6e 0x12342784903859e 0x241e12982ac920b)))) (q (q (q (w 0x42ea864f0b4d 0x169c00049098316 0x54c09945a78b52 0x242e017836c8b53) (w 0x1a722f0c6530bc1 0xaea13cc27704f2 0x71c3944653845a 0xe3c176490d8ec2)) (q (w 0x244605482ac921f 0x120e0c484890905 0xdba489c07b0269 0x13426849158652) (w 0x111c35849178096 0x246e26d84c89233 0x16d632085b50be5 0x2282320c0c90261))) (q (q (w 0x247621388a1887e 0x80a48fc4470855 0x134c2cd4921835e 0x249614282ba9247) (w 0x1d622f0c5e10c65 0xf642cf4633855e 0x24a60af8130924f 0x1b92495c39308e9)) (q (w 0x1672496c07b00fe 0x82c339492f8a86 0x79c10689318e4a 0x24c640389309267) (w 0x1de249ac4990ae5 0xfec176427b84f6 0x24de1f783eb05e6 0x24e620082f307d9))))) (q (q (q (q (w 0xf3423a835907d9 0x24e449b82ed0796 0x161c1dd842e9277 0x24fe2c782ae927b) (w 0xfba4a0c43905d9 0xbb24a1c02d0062 0x21641f5894587a6 0xc41b44947868e)) (q (w 0xbcc1b349498052 0x1da403d88b29297 0x253621c842c9167 0x12aa4a7c31f05d9) (w 0x254628d851f0376 0x254e1ea831305d9 0x25561fd840105d9 0x11e24abc2f707dd))) (q (q (w 0x104c176495982aa 0x25760c982a292b7 0xbb24afc1c70e91 0x96c2a74961879a) (w 0x25024b1c5730af6 0xeec2154437886e 0x259e129829e92cb 0x15cc2bb81bf0951)) (q (w 0x25ae11b82be92d3 0xd9a44ac38d1129 0x179a4b6c4f70726 0x6c447345e79136) (w 0x9cc4b7c26d1137 0x25ce069813092e3 0x19fe345867f0029 0x25d623d835f07cd)))) (q (q (q (w 0x25ae0ca819912d5 0x12024bbc0610265 0x63400a497989fa 0xaf40db82a0831b) (w 0xe7c176497b857e 0x15cc247896292fb 0x2606122827292ff 0x9aa4c1c0db0261)) (q (w 0x6ae0ca82810356 0xaf24c2c5a3055d 0xc2c23b49878512 0xf542cc498988f2) (w 0x1840ae81329317 0x263e2d182ac931b 0x1172240c4890901 0x11b222dc45b05ce))) (q (q (w 0x1d4097445d870a 0x189e31386449323 0xfaa4c9c2450559 0xc9421649958776) (w 0x208c42349978886 0x26661ec852e908f 0xaba1dcc3b90856 0xca41b3499b83ae)) (q (w 0x10ec2ce499d89f6 0x12942038572933f 0x15cc0df85769343 0xfbc18283ea837f) (w 0x26962ce872a9347 0x11a24d3c3470121 0xd0c2154827904e 0x91429b49a9885e))))))) (q (q (q (q (q (q (w 0xe6c23c49ab8b12 0x100c1f549ad82e6 0x11dc0b483aa935f 0x26c617382e308ea) (w 0x1192278c34b09e1 0x26ce1bb83531192 0x26d60128309008d 0x58c15e49b7837a)) (q (w 0x105420782ec9373 0x256e206895a9377 0x13c24bec39912f9 0x26f6290851b03c6) (w 0x107c31a86430c35 0x169225cc31b0972 0x15f42cc46358b12 0x13fc4908206937f))) (q (q (w 0xdb401488d29243 0xc8427084c69383 0x189631386249387 0xd42313c53f0e55) (w 0x271e23689c59192 0x17624e4c3770a09 0x239a2ecc58503ae 0x130415949cb835e)) (q (w 0x18863108468939b 0x273e0d3828b04e1 0x1692301c60305b1 0x274e2c289d189f6) (w 0x15ca4eac075026d 0x12ec2d245138a26 0x275e2c286270a5e 0x27661f3802f07d5)))) (q (q (q (w 0x276e1b5802b06cd 0x27764ec82f907cd 0x25a24efc3770a11 0x100c23a49e18806) (w 0x9b401688e693c7 0x138439549e584d6 0x1c5c4eb82ed13cf 0xd2423a49d78e3e)) (q (w 0xf344d249e98696 0x1c7c4f382ed079e 0x26964eb85850e2e 0x9b24ebc1b704e1) (w 0x14e439549e7814e 0x27b629c859a93d7 0x11aa4dfc539137d 0x6d425449ef8c3e))) (q (q (w 0x27ce05b811c93e3 0xf9c1f780d10835 0x180630082d893eb 0x14bc29b82570aa1) (w 0x250e4a1827093ef 0x27724fcc88d0b3d 0x232423549fb8806 0x155439049fd86a6)) (q (w 0x280627a895093ff 0x166621885990e55 0x1caa501c44d0e55 0x161438b871f13f2) (w 0xbbc1aa49a5934a 0x281613b82b893f3 0x15da4a6c3251299 0xb4c2414a078512))))) (q (q (q (q (w 0x215e0d988568907 0x120246cc0a111b1 0x61c12744818312 0x1536247854c849f) (w 0x9322a7c48f0a9d 0xb441e1424d830e 0x7660c281d88787 0xcc20edc18503b5)) (q (w 0x60c0d64331859e 0x9460c38250835b 0x152a17cc2cd05f1 0x61c125454b891e) (w 0x214e24788528497 0x7722a8c48f0aa1 0xb3c19a41dd830a 0x13be24684ee866b))) (q (q (w 0x129a199c2cf0665 0x122c25444a78916 0x12b624584ac8953 0x12aa279c48d09e5) (w 0x61c42e44ab8916 0x149e0c3852690bb 0x24b2498c2b71261 0x123c4a9492d80ea)) (q (w 0x25e60c4897892a7 0x127a18ec2c90639 0x121c26c449f890a 0xec616583b089b3) (w 0x237a1ffc0c707fd 0x15fc4cb48df89fe 0x267e2c0899e932f 0x216a4e7c0cd139d)))) (q (q (q (w 0x161c1dc485b859a 0x251e45c89468773 0x26c20d5c1910355 0x22e449b49b18896) (w 0x24ee45c893a926f 0x2504c57d0b39 0x16c400045af8b5e 0x62d680008b63)) (q (w 0x62a2d6c5d50315 0x17fc16c418b8bae 0x157e325855e85b3 0x16f22e2c64d0b89) (w 0x17e42e045bd8c86 0x171e2fc85c68b83 0x62a2e1c64f0b85 0x18f4000418b8ca2))) (q (q (w 0xb6631e82d88003 0x16ba2ddc61d0b75 0x187430045af8c3a 0x16c62f685b08bab) (w 0x520c1c1830029 0x62400a41918322 0x6160c280148313 0x520c3c1870029)) (q (w 0x1bcc00a418f831e 0x17b636180148baf 0x522fcc6ff0029 0x1c1400a45ff8e12) (w 0x187635180148c03 0x5231ec70b0029 0x197400a46438e02 0x1e003819e802b)))))) (q (q (q (q (q (w 0x67a006c00d033d 0x1bd40cf40118022 0x192e1698480833f 0x622326c48912f1) (w 0xb142eb418985a6 0x67e3c5819e8baf 0x17e22f6c6cf0bd9 0x1e642ff45f98f1e)) (q (w 0x18063ca86008bff 0x18f230ec6af0c39 0x1e44321463d8f3a 0x5633380148c87) (w 0x2172327c34308e9 0x15f4395465184ca 0x269438b84810a5e 0x1c5c38f82ed0c4e))) (q (q (w 0xf34504872a8c4f 0x1c7c1768627079e 0x8c47346278e2e 0x1a8e01482728cbb) (w 0x1b0e0068007030d 0x4da379ca0308e9 0x27fc39446f5925a 0x25a41cc86f28dff)) (q (w 0x1bfc20186270e3e 0x189e1a5851e8733 0x1bfa379c4e70b3d 0x9ca1ccc39913d6) (w 0x29c4b847019136 0x139c4a84705800a 0x1c2e1e689988e13 0x1e2e29883cf0a6d)))) (q (q (q (w 0xcd244dc0530265 0x24b61b68367009a 0x11e24bcc8f50a11 0x2666227839b02d2) (w 0x1b924d2c04b03b5 0x1b960068011000e 0x16724f5c3490b3d 0x34c1364a038a72)) (q (w 0x6bc1354a0b848e 0xeec1a08426941b 0x10e621c858713c6 0x1c7c14982990dc9) (w 0x28463058356941f 0x18b2509c0bb07d9 0x19c09a462d8baa 0x285e18c842c942b))) (q (q (w 0x1682437c15910dd 0x16d42854a198a26 0x2a43824a1b8572 0x287614389b88e0b) (w 0xfba07ac0f50239 0x10c42ce4a1f8056 0x288e218859e9443 0x166a372c71f0dc9)) (q (w 0x32c1f54a2589ce 0x114c22a82ec944f 0x28ae0e0810c9453 0x262a31dc5b30c75) (w 0xebc1f3498b87a6 0xf0a516c41f05de 0x28be1f683e7014e 0x197c518c231057d))))) (q (q (q (q (w 0x4e40a581490e2a 0x28ce06883ec8cbf 0x28d628f830d0a39 0x169251bc0cb07d9) (w 0xed42974a398afa 0x14c251dc57d0a7e 0x16042cf4a3d8a82 0x29061a28332947f)) (q (w 0x135a430c4f510c1 0x111c35244d7867e 0x18be2d9862e9487 0x10aa522c5810b39) (w 0x290c2154a479142 0x290e2c383bb0e56 0x42a524c4470241 0x8ec1564a4b91b2))) (q (q (w 0x293e02782ae949b 0x2946185831110c1 0xaba529c97d08f1 0xfec23b4a55839e) (w 0xc0c5174a5794a6 0x11443524a5985c6 0x296e122826a8d4b 0x434087809f0171)) (q (w 0x111422082ec813f 0x297617a83ec8883 0xaea52fc5590e41 0x94c1274a618512) (w 0x11b2531c27304e2 0x3740984a6587e2 0xfb402989f894cf 0x128417649f9826e)))) (q (q (q (w 0x101c1fe82ec94d3 0x106420882ec94d7 0x106627a85a48823 0x202a536c3d912c5) (w 0x258a405c3d3068e 0x15da537c2e30942 0x138c2cf4a718a9e 0x167c27082ec94e7)) (q (w 0x29de14d857a94eb 0x15d253cc4ed0b3d 0x258a53dc5450506 0x253253ec2e3061a) (w 0x90c139494d8b16 0x2a06141857694ff 0x15fc5394a838a8e 0x2a1e2a18572950b))) (q (q (w 0x432544c28d0af5 0x77c1194a8b807a 0x12a40ca854e8467 0xac62c182b0951b) (w 0x1c9a547c81d0c1d 0x16342d24a5f94be 0x2a4e09c81209523 0x166a540c53d1501)) (q (w 0x1c5c53584e189c2 0x2a5629c85850e3e 0x1b9454bc4e30b35 0x2a540df85851502) (w 0x1c842ae87110a72 0x2a5637f8a5f0e56 0x13ac54cc2290a45 0x186432f86209537)))))))) (q (q (q (q (q (q (q (w 0xfc42d2841f0a02 0x1692310c3af0afa 0x1664273865f8a02 0x1c5c240852f0c42) (w 0x15f4391831b069e 0x1c5c535840b0d02 0x297c37f85390e3e 0x166638e8a950e56)) (q (w 0x188c47a89230a09 0x1a0438a814b08d6 0x1c82282c28f0512 0xddc28287110aba) (w 0x15cc24c85770afa 0x141637f8a5f0a72 0x120451d8a2505d9 0x1c5c28287250942))) (q (q (w 0x14e42b9857d0e3e 0x288437f8a5f0e56 0x166439585390afa 0x2a5438e86ff14be) (w 0xd2c1a284268a0b 0x188622189be8b33 0x297c2828a430e35 0xeec2cc8a6a8a0b)) (q (w 0xd1c17646818b0e 0x29ac34086208e2b 0x1a062be89ec8c43 0x279238ec4e90b35) (w 0x1a9423a471f848a 0x104c29c8573061a 0x141437f8a5f0732 0x54409943998e56)))) (q (q (q (w 0x6ec254450580de 0x1bfe2bf85a48d4b 0x274438c472389f6 0x7840ec47258732) (w 0x27462a385769247 0x20ce17b883307d9 0x2886171854312d1 0x239a512c3cf05d9)) (q (w 0x150c1764a438946 0x2a762a2859a952b 0x1422497c92f05d9 0x11042164a9f8c4a) (w 0x2a8e2bf8a749543 0x2a9617182f3145d 0xb02553c04b06d5 0xb8c22c4aa982ee))) (q (q (w 0x1bd606e86f49557 0x1c92556c1670579 0x1bd436247258afa 0x1c441228713022a) (w 0xeec1df871b0aba 0x1c84240852f0a62 0x14e41cc87190e2e 0x1ca439587250afa)) (q (w 0x223c176439994be 0x1b161a189448903 0xaf415f822510cd 0xe664ff83988deb) (w 0xfaa388c30706cd 0x1c661df871381ae 0x1c6e1da853b0a5d 0xd9a390c3211035))))) (q (q (q (q (w 0xe2448747258642 0x219e1c7894a9037 0xbb2487c3bf07d5 0x252e26d8a511316) (w 0x11b24b0c34312c1 0xd9421449ff8c4a 0xf2c1e1436587de 0x28662a18a1894bf)) (q (w 0x13ba557c34905d9 0x15f45014ab185ce 0x13bc0f082ae9407 0x2ad6312850a9567) (w 0x47a55bc38508ba 0x208c51b4ab98166 0xbcc1df83e6946f 0x2af612482ac9577))) (q (q (w 0x2afe1dd82f307cd 0x2a8a560c5830b49 0x29444964aa3911a 0x15da528c2e1060a) (w 0x15142d04ac38a8a 0x1b942a28574958b 0x283e113822d141e 0x11ec23c84131119)) (q (w 0x2b1e2a0859c8827 0x146a306c60d0c6d 0x294231bc2ed0696 0xe1c4ad4a5189ee) (w 0x2b2e0f1859a9593 0x153a566c25b0b35 0x2b462ba8acf87aa 0x2a7e1c28a9f08b9)))) (q (q (q (w 0x60a569c4990a15 0x4da56ac02d014e 0xbdc1f64ad781b6 0x2b6e0e281ea95b3) (w 0x1d1256ec1550261 0x32c3414adf84fa 0x20d2570c74507ee 0x255c17b83ed0796)) (q (w 0x2b8e05f83f8906b 0xbb2572c1130b5d 0x11d4573c44f0896 0x26dc0e0857a95d3) (w 0x9041594aeb936a 0x4400686e895db 0x14ba577c0070e7a 0xaba578c3d50796))) (q (q (w 0x1dc1b74af383a6 0x24840d6820695eb 0x2bde08a8736835b 0xca449e4af98e5a) (w 0x25061e9894095f7 0x4ca57ec221057d 0xd0419a4aff82aa 0x11a4442841e9603)) (q (w 0x23264648352910b 0xb02577c73d15dd 0x2c161158b03852e 0xafa583c2910579) (w 0x6e44da4b09844a 0x14c24dac08f0126 0xfb2120c2410a7a 0x2bba585c1350056)))))) (q (q (q (q (q (w 0x122586c291052e 0x2472024c103037a 0x1ac1b441038b02 0x1ac1b6491d85ee) (w 0x16045234b0f85ee 0x2c462c38536948f 0x25a2536ca6d0ae5 0x1692546c963151a)) (q (w 0x2b541f64b1389ee 0x9c0c34b1587ce 0x85c4744b17814a 0x163c21748e98326) (w 0x179e2f381ec9633 0x4da58dc59d0fa1 0x9a41594b1d81aa 0x2c8652f83ec963f))) (q (q (w 0x61a591c0db0df5 0x163c2d24b25814a 0x10b41e68714964f 0x95c1254715885e) (w 0xdb2594c5370a5e 0x3540984b019602 0x2cb618282f89657 0xef4597c3ef07d6)) (q (w 0x2cce1dd85369663 0xeec29782570a6d 0x2cd41258536966b 0x1e456b4b378776) (w 0x2cee27c82029673 0x81a59ec5870b49 0xfb259fc1850306 0x2d0617b89570796)))) (q (q (q (w 0x248e2688923098d 0x19fa2f0c5e1096d 0xc0c38a4b4381aa 0x2cda5a2c36f06d6) (w 0x93c1364b378b0e 0x298c47381950362 0x2d2659083ee968f 0x16742cd834b08b1)) (q (w 0x2d3610786629697 0x1f82548c4fb1521 0xd1c1d64b4f91da 0x2d4e246859a96a3) (w 0xaea5aac1530d71 0xc1c1f64b57844e 0x13d44914b598622 0xfac0158b2c96b7))) (q (q (w 0xa45314b2d87de 0x12c1574b5d968e 0x2d8605483ea96bf 0xfaa5b1c2b30dd9) (w 0x5f25b2c3b707a6 0x111c2164b6791c6 0x54c35a4b698b02 0x9ac06c8b2496d7)) (q (w 0x192c2984b6d84e2 0x2dc60d187c696df 0x239c5b9c1af0575 0x11ec225889496eb) (w 0x225423d4b7788ee 0x2dee250851a96f3 0x13845bec2d114d5 0x14e45a985390a5e))))) (q (q (q (q (w 0x122c54b86c289c3 0x15dc0df857304a6 0x14bc16880a909c2 0x1342270c5390a62) (w 0x196a5a9c4c9068a 0x19a25bfc05900be 0x2dfe5bf86d100aa 0x1ce25c0c37b0a15)) (q (w 0x23242364b7196e2 0x19925c2c3771707 0x2e1e3b686cb0286 0x1fb25c4c55d0e69) (w 0x13845c5c7470aba 0x1d042ae87e6971b 0x2e460db8574971f 0xd4a5c9c2af10b9))) (q (q (w 0xc342bc4b9586ee 0x17c3654b978616 0x87c3bb4b998ed2 0x160c2cf4b9b8cea) (w 0x3400385fe973b 0x84c0034b9f8fbe 0x84c5cf4ba18432 0x84c3614ba38432)) (q (w 0x1c3764ba58432 0x8025d3c757001a 0x3400381850306 0x445d34ba9833e) (w 0xaa42c4824c974f 0x445d44bab855e 0x1c00685ec9753 0x77c1574bad8dae)))) (q (q (q (w 0x1b5c0088bac975f 0x166c1ec854c975b 0x2ece2c185dc9763 0x214a5dac583055d) (w 0x1bba5dbc5310f16 0x13e41004bb980f2 0x1cc03c81909777 0x2ee60398bb8977b)) (q (w 0x138c2bf8bb114e5 0x26a403f833294e7 0x249c2a64bb1885e 0x2efe0fc82a8924f) (w 0x23a627484f911d1 0x152a5e0c58f0859 0xe143d6454b924e 0x100c15147ad86f2))) (q (q (w 0xfdc347492782fa 0x2d642554bc38f82 0xcc2038048978b 0x15bc297404987da) (w 0x54c3534bc787d6 0x2f2e276859a9793 0x4921a8c31b06a1 0x96408d4bcd889e)) (q (w 0x2f461df8b2e979f 0x9ca5e9c2530551 0xcca5dfc243177e 0x2c72199c42f1352) (w 0x2ce40c283bd1762 0x74c0e8858f1206 0xbbc508861a83a7 0x37445a461b883e))))))) (q (q (q (q (q (q (w 0x2c760d482729423 0x22d25d8c3b705d9 0x2f5606e806100ce 0x4da5ebc58d14a9) (w 0x20c09b4bd98056 0x2f6606d8bd897b7 0x4ca31cc5890c71 0x16245a44bdd96be)) (q (w 0x2f7e27a864a9693 0x2c5e0998b170559 0x2f8615480a51755 0x24f258bcbdd162d) (w 0xd2c2774bdd809a 0x2c6058811a97c7 0x117a2d5c4fd0b55 0xb025f2c2e105c6))) (q (q (w 0x2f8c2ce4be78532 0x2a7a5f4c59b17c7 0xbb25f5c3f70292 0x11625f6c39b0742) (w 0x28a41a3888d1142 0x16142414bef87b2 0x27c25f8c4cd0996 0x2fce2ba85770622)) (q (w 0xf5417189f10af5 0xe25facbf30a9e 0x176a00cc3010032 0x6604380190b76) (w 0x1b8a01cc37708d5 0x2fde36b86cf111a 0x155436f89ed0dc1 0x128429149ed8ab2)))) (q (q (q (w 0x27b64f686d897f3 0x2fbe2cd8bef0b3d 0x2a725fdca290d41 0x156c3634a9d8b06) (w 0x15ec29c828d0dbe 0x1b625fec4a3037e 0xa345ffc6c70aba 0x15d42cb89ec9803)) (q (w 0x11d24f6c4a31802 0x150c0df4c0392fa 0xa0c2ae86c6980b 0x2eb42a285770db2) (w 0x139c5354bfd97fa 0x1b3c36b85a1180f 0x1b3c2508bfb0ad6 0x301a5fdcbfd0dae))) (q (q (w 0x166a604c6cf0dae 0x1514604851b0b46 0x302636786d71016 0x27b460085950ae9) (w 0x2fec5fe8c09175a 0x14842c98b9093db 0x164e2ce85a30a36 0x1b7c5c8c5590db1)) (q (w 0x164e2c985391803 0x164c28b89bf1801 0x145c603851c8a2f 0x2fba28bc6d70d9e) (w 0xc2c28b85a30a1a 0x1b5c3678bad0b26 0x14364f68bfb17fa 0x27b42868c071589))))) (q (q (q (q (w 0x143636b86cf17fa 0x207228bc3a305d9 0x1417c45938412 0x138240ec3c3145e) (w 0xefc29b44e18b0a 0x2b1627b852093db 0x230a5fdca290b41 0xa2413548c38afa)) (q (w 0x300627b84a897fb 0x12b2603c0311629 0xa0415e44ad861a 0x302e144857a9813) (w 0x1e406c81a90065 0x86414282c080f3 0x303e054824e981b 0x2cea608c2570a56))) (q (q (w 0x2cee18684a90a32 0x304e17182e70755 0x9b260ac25704d5 0xc540484c179822) (w 0xf9c18389dc9833 0x307610982ba9837 0x93a60fc04b0401 0x3086138826b014a)) (q (w 0x112611c4fd0dfd 0x307c1024c25861e 0xb844dd887e983f 0xa641498bac984f) (w 0x2e362c28b8c9853 0x30ae1f383070af5 0x2372477c0d311dd 0x74459248dd80e6)))) (q (q (q (w 0x1b52616c2ad055e 0x213e427865b029a 0x30be116822715dd 0x2252618c54705d9) (w 0x11ea619c47907f6 0x111c3534c3592aa 0x25062008940986f 0x2b52326c2d30c99)) (q (w 0x12342784ad585a2 0x27c624589f089e3 0x2e1a586c2871619 0x58c583484f909e) (w 0x2c160b68b04970f 0x2582362c2cf0d89 0x161c599496185a2 0x30e62c6899a9667))) (q (q (w 0x1c9254dc39d1535 0x13d437f472589f6 0x1b0e00886c28dff 0x23a2120c5890481) (w 0x37c58e48e98336 0x29661858a58963b 0x2942537c2e514dd 0x6645394a518616)) (q (w 0x30ae2038c2a94e7 0x27da423c009108d 0x16244c949f791b6 0x28861758a209877) (w 0x6b24a5c57f1295 0x240c38a41ad89fe 0x2fce4768bf28e2b 0x20d25fdc19b17f5)))))) (q (q (q (q (q (w 0x40449348358012 0x13240278330924f 0x13dc43344c7898e 0x2cd62c38b3490cf) (w 0x2a92361c19f0d85 0x13fc5974c3d880e 0x2d262c78b48987f 0x13ba507c221141d)) (q (w 0x1d5c5d34c4183c2 0x1e2c2a88530974f 0x287e0138a1e9887 0xaea622c1a914c5) (w 0x31265d48c478502 0x312e3d983790cf1 0x1b92626c48d098d 0x239a372c2850502))) (q (q (w 0x1472627c24f000a 0xfb2628c48b091a 0x34c09b4c5385f2 0x340cf818298ab) (w 0x31665f9827098af 0xaf262dc07310a1 0x18bc24f4c5d82a6 0x1b9637282bc8c5f)) (q (w 0x60a62fc3dd016d 0x4ca630cb6d0352 0xdec3d24c6382be 0x1dc2f64c658cda) (w 0x1f44854c6780fa 0x95c1364c6989fe 0x2d4c2794c6b8aea 0x4459f4b538992)))) (q (q (q (w 0x8640cf8ba1001a 0x4431e4c6d8426 0x31be3f08007001a 0x192a638c0dd1171) (w 0x14d4639c5330b0a 0x31de0a986be98eb 0x2bca51ec57d1479 0x160c3a34af38b1a)) (q (w 0x31ee18a804698f3 0x298263ec3fd140d 0x8b44924c7f844e 0x3206068826c924b) (w 0x167a641c5890555 0x152c38e4c8589d2 0x113c4aa4c8789d2 0x1c7c0d78a5a9913))) (q (q (w 0x16fe2df80868e3f 0x1c00680110311 0x8ec3614c8b8912 0x323e0088182991b) (w 0x153a648c19f001a 0xdec3d74c93879e 0x7c415d4c958cea 0x86415d48eb91d6)) (q (w 0xf645464c978532 0x12a418687109933 0x326e27f85a48e23 0x14ba64ec03106d9) (w 0xeec4ec4c9f8776 0x328e64682ac9943 0x142a652c22b044a 0x88c1014ca791ea))))) (q (q (q (q (w 0x8ec1544ca989f2 0x133e24184ce9957 0x32b6112822b1919 0x9c2641c2451905) (w 0xb41364caf805e 0x9b2658c24514b6 0x32ce01681a7191a 0x166a65ac2430551)) (q (w 0x152e2a58cb78b06 0xfbc45c83051289 0x2f8c65b494587d6 0x2ac42a64be38b06) (w 0x2ac65f185830a96 0x15da2ccc59909dd 0x9c25f1c54307a6 0x15ea65cc029004e))) (q (q (w 0x153a65dc30d0616 0x134265ec2450476 0x78c2a54cbf89fa 0x35c1364cc19562) (w 0x331611d8ab09987 0x128c568cad11815 0x332606f8270998f 0x332e2ba8acf0af5)) (q (w 0x2b3c2a783cf13b1 0x333e21d869e999b 0x1692668c0db1685 0x4433f4cd38b0a) (w 0x1a4c0038693001a 0x34003864299ab 0x612321c7d70022 0x1bda66bc011000e)))) (q (q (q (w 0x1e9c008800d000e 0x145628a857499b3 0x16418d88c908cd 0xd9c37d86f706f2) (w 0x1be428c83f108de 0x10c42ba85770f22 0x166c2d0857f0b02 0xb3c38b80150a2a)) (q (w 0x24166800f0026 0x157435c47178272 0x23262ac873e8f23 0x1e463c88cdb8e86) (w 0x2d266ec23d04d5 0x337205ac25f01fa 0x97e00280111486 0x2db413880cd02ed))) (q (q (w 0x337608a86b2819b 0x1d7c66fc5590eb1 0xb409b850d19ba 0x89c1188cb9019a) (w 0x1a043c8825f0c3a 0x15d42508a290b02 0x89c38b8561169e 0x15dc23786530462)) (q (w 0xaec15e85a10b36 0x5da066c8c1196e 0x97e5a380f901ba 0x3412f82510169) (w 0x28a406680030016 0x15d42bb84a108de 0x1a042d08be3169e 0xaf438b8561196e))))))))) (q (q (q (q (q (q (q (q (w 0x194c15d8231044e 0x178442640b59182 0x145405a40cd838e 0x15fc48d40b58576) (w 0x156c1358c2e84a3 0x2e7c113819f0306 0x1b0c008800d000e 0x2d424785390a8a)) (q (w 0x2d615d82270ca6 0x1bb431485b91099 0x1641bc82b108ce 0x33640c280150df6) (w 0x4400680070c86 0x15141f886c3033e 0x15ec218846f0272 0x2d3c15e8575141e))) (q (q (w 0x144427b850f0b3e 0x89c05a85a309ea 0x194c15d82090462 0x14e42ba40b58ac2) (w 0xa242ad8aee84bf 0x3400880070bfe 0x322c24686c31186 0x2d414c829309d2)) (q (w 0x94627a82508533 0x2bba233c55d0bf1 0x13e41cc446f8aba 0x156c2ae87e88a1f) (w 0x1efa2f0ccdb0a2b 0x1e463af8717822a 0x1a0405a82890bc1 0x157434a42998532)))) (q (q (q (w 0x283e2ac86b89237 0x3400880070c39 0x4400386fa95df 0x54c4214be3801a) (w 0x154c34d4c2f8d7e 0xc0048c0699b7 0x338608a86a0980f 0x1adc4464ce38d52)) (q (w 0x4fc3364ce588a2 0x1f145f14ce78276 0x22b645681ea97c7 0x3400880070bf1) (w 0x4c30e4ce98faa 0x2234675c009001e 0x2e7e0088b9e99db 0x154677c1a311c1))) (q (q (w 0x198c3ac86c90182 0x22041a940c18d0a 0x317435a488183d6 0x1b6e08a86da99e3) (w 0x2b12679c1150dbd 0x25142154cf5872e 0x200a67bc3bb1352 0x200a67cc3070622)) (q (w 0x20a267dc3030616 0xafa67ec03900be 0xf544294cff82b6 0x340e01381309a03) (w 0x207a24fc493093d 0x15ca682c20b00aa 0x1dd2683c48f0916 0x8d2684c933100e))))) (q (q (q (q (w 0x4f436c4235836e 0xb7c4fb4d0b8d2a 0x3182686c2d305a2 0x21a246ec8dd11de) (w 0x6644ae486982b2 0x257658b813091df 0x2c5e032832b06d5 0x1332687c4170aed)) (q (w 0x2fb2688c4dd0642 0x344e23d84770896 0x49268ac2111701 0xa4c2bb4d1784b2) (w 0xe1c4dd4d198a7a 0x11ac2698a229377 0x17d447a88790a12 0x2bc08d4d1b8be6))) (q (q (w 0x347e44a84749a3b 0x11da690c1e10b3d 0x2fb2691ca53081a 0x349623b8479081e) (w 0xdaa2cbc5970ae5 0x2c0a5a8c80d16a2 0x4e45834b0382ae 0x349e2718680960f)) (q (w 0xbb2694c9171689 0x23c628f88f10696 0x16b4088c1110b4d 0x34b614982bc9a57) (w 0x11e423d844f12b5 0x34c62a1881a9a5f 0x23c2699c0a90495 0x223423b48f187a6)))) (q (q (q (w 0x34de32481ea9a6b 0x133225cc3af0971 0x29a269cc1df03c6 0x29a628f852109d6) (w 0x29a428bc39d0a2d 0x2fcc12b8bf49a77 0x97c18886a49a7b 0xc4451446a59152)) (q (w 0x97e454825f1406 0x151425483110aed 0x12642bd4d3f94f6 0x28f611f8a3c9a83) (w 0x220226cc63b09b1 0x694610463b8636 0x35164ad84769a87 0x34926a3c49303d9))) (q (q (w 0x20a42364d2582de 0x35260e48c8c9053 0x1926095864903dd 0x24826a5c37f0c05) (w 0xcdc176492180ee 0x14b62968b8c9a9b 0x2e3617684a50af5 0x19ca022c3150089)) (q (w 0x19a63d6866906ee 0x1eb63d483790cdd 0xe5c251822f0a41 0x72410a82029a9f) (w 0x354e00781da9aa3 0x2b7e13c8adf0d05 0x9e613c827b0d0d 0x81213dc05f0255)))))) (q (q (q (q (q (w 0x335a6aac21b034a 0x32da66bc19f001a 0x15da6abc48f091a 0x42a6acc545052a) (w 0x42a6adc03d053a 0x1bcc1764d5d8172 0x8bc3614d5f9452 0x2a7c3fb4d618452)) (q (w 0x15642fc4d638cea 0x2e7e3ef8b9e9acb 0x130e02784c31481 0x17fa4efc20d13bd) (w 0x60c1354a418ab2 0x277c31280389acf 0xddc55a80388c4b 0xf761ee88d89ad3))) (q (q (w 0x28d428f83470751 0x28d6218812291b3 0xe46b5c87b0bd5 0x20042ab87469adb) (w 0x1a9c2ab86be9adf 0x1f0c08a87629ae3 0x35d608a86629ae7 0x1f0a6bbccdd0d51)) (q (w 0x4543654d79822a 0x4543354d7b8ed6 0x35fe02f86b09afb 0xad26c0c20b0cb1) (w 0x9c2375c7550dd6 0x7b415c81a104ea 0x35ee6bd87488eab 0x1a0427084e31915)))) (q (q (q (w 0x361615282b49b07 0x21b26c3cc8d13c9 0x32344364d89848a 0xf761ee810e9b17) (w 0x1bb2618cc310aed 0x4726c6c6f9022a 0x150c2bb4d8f9452 0x359e0c38d669b23)) (q (w 0x1fca6c9c1150f81 0xa2c545490d921a 0x1b9c39d8d849517 0x1f6438182b48dcf) (w 0x32f42bb4d85854a 0x36560a68658997b 0x17fa6cbc0c50bd9 0x4c2fc4d998aa6))) (q (q (w 0x18fc5694d9b801e 0x36762aa86d895a7 0x111c2cf4d9f8dc2 0x1c00886009b43) (w 0xfc0474da3801a 0x19760d9865c9b4b 0x14bc29880a910b9 0x3c1678b5a9b4f)) (q (w 0x134c3124da985a6 0x28845c646258862 0x36ae29e8574971b 0x2fa26d6c1150e91) (w 0x167a6d7c1990a8a 0x77c66b4db188b2 0x23262ad88c89b67 0x1f346dac5590f8d))))) (q (q (q (q (w 0x36e608a86e29b6f 0x1a9a6ddc55b0e8d 0x156c39c4dbd8ab6 0x1b6e36d875a9b7f) (w 0x22a23adc1150da1 0x71c3384dc18816 0x50c32c46718cc6 0x5b60b682be9b87)) (q (w 0x1eae3a7884d0f55 0x1fbe3ae81c70fdd 0x32026e2c1df1769 0x8da525c0d11496) (w 0x1a826e3c1950332 0x17c3644dc39b86 0x2d343ae4dc98e9e 0x372e2ac87e4969b))) (q (q (w 0x1aa46e6ccdd0d41 0xb3c197818c9b9f 0x1b6e36d87ba9ba3 0x1d4a3ddcd930ec1) (w 0x35e43714dd3907e 0x2fa26eac7631af3 0x1b022a0c1990a82 0x4fc3434dd79372)) (q (w 0x52c33e4dd9828a 0x45433e4ddb828a 0x377e34786851bbb 0x1be248dc91b0d05) (w 0x3786008800d000e 0x1a846f1c13f0cf5 0x368e3ed8da29bcb 0x379e34683f70f61)))) (q (q (q (w 0x198a6f4c1671611 0x4543de4deb9afa 0x1edc6f04ded8eba 0x1d826f7c1151bc3) (w 0x377c08a8df187ee 0x4543d14ddf9786 0x37d62ac87709be7 0x1de26fbcdad0ed5)) (q (w 0x2b0a6fcc7710aaa 0x89467f4ac38506 0x323466b82b099ff 0x19ec0a486588563) (w 0x37c66f886849bf7 0x11b26fec0550255 0x8c46d14dff9896 0x59c5f34e01844a))) (q (q (w 0x296c5684e038456 0xa140ca81af0376 0xde01b80ea9c0b 0x3ae0a181490cf9) (w 0x3ac32d813f0cad 0x381e0a9898681d7 0x1fd243ec28510f9 0x1adc5774e09838e)) (q (w 0x1ec42aa87a895df 0x4841ed80b69c17 0x2d3c3614e0d8236 0x28c60b38a309c1f) (w 0x38465bf86691051 0x5da709c6c31185 0xaec11281e31b42 0x6646434e15857a))))))) (q (q (q (q (q (q (w 0x26160ef8984990f 0x160c14c8c871945 0x32b44f24ca39aae 0x160c70a8d869c2f) (w 0x16642cf4e199aae 0x8ac6088177088e 0x64c15e82bb17d2 0x123c5ab86c28b33)) (q (w 0x192c4f2823f193e 0x250a70dc5870832 0xb3c197818f01be 0xeec46d86c3085e) (w 0x250e4f2823f048e 0x9c41f78031165d 0x79c2808b3c9c3b 0x35fe6bf812a9c3f))) (q (q (w 0x3886299826519ed 0x388442983d90855 0x387a429c3bb11b6 0x79c70d85871286) (w 0x250c14488529287 0x374449e48538b0e 0xeec70e80df01ae 0x214c4928e1f050a)) (q (w 0x24f4167894e90a7 0xeec46d8c2b0e36 0xd8c21349438b0e 0x161c578870b1006) (w 0xa244a1470b8776 0x2cf4325870b13ee 0x214c57d83bb0b0e 0x214e2c284188e17)))) (q (q (q (w 0x250e2ba84070951 0x37b24a7c289140e 0x16e40f68deb041e 0x2dfc334846d0c52) (w 0x2bee2aa87d493ef 0x37fa70dc6c318de 0x37526ffc5cb0c3e 0x30442ba470b8e16)) (q (w 0x9c470e81b51c3f 0x1546f54e2184da 0x15543fc4e238256 0x3896236845d1056) (w 0x7ac3de820f0cd5 0x71c2dc8129022a 0x1d642aa87608253 0x38a62aa87ec9c4f))) (q (q (w 0xc4c1f64e2b9002 0x1b02716c047136e 0x4943604e2f8246 0x38c666e8e26824b) (w 0x1afa092c0b70249 0x106a719c6b90aaa 0x30ec3854e3585ce 0xa240f389e48e17)) (q (w 0x38e620c894e9c6f 0x234c5bf8dff0255 0x168c4a782310a32 0x79c06f83e31c72) (w 0xfc414485750176 0x10c44134dff940e 0x11b41bc8670904f 0x178c30f87ab03d6))))) (q (q (q (q (w 0x2dfc09585cf0b96 0x8c428c851111a6 0x37fc06f83e3129e 0x281c2ba820907e2) (w 0x294127825714c2 0x4fc0f382891c6e 0x1fa20f5c0bb0e16 0x2f0a338c5530aaa)) (q (w 0x37fe6f887ab822a 0x38de40085530ffd 0x28d20f5c1eb0e16 0x2b60768469015a) (w 0x389441585550ced 0x28d62e5861f08da 0x38961448c6b15a1 0x38ee3d783790ce9))) (q (q (w 0x11b471d85590f59 0x2dfc0f685e510f2 0x146428883f11382 0x298450382090462) (w 0x14018824f04ae 0x34f40d081e71486 0x23b413682711c4a 0x1d6c3d142318512)) (q (w 0x38da3adc74f0a23 0x4fc38581eb0462 0x8c61bb86b083d7 0x1d8a3d6c05f1709) (w 0x15643f549c19c12 0x2d1a704c6710ffa 0x32765318b5d193a 0x1c145318031168d)))) (q (q (q (w 0x38f61f583ed1c4b 0x38da71fc92503d5 0x308471f819717ea 0x7ac142870b032a) (w 0x2d1c38283ea83d7 0x18a4104889c9c6f 0x31fc6c3489d8576 0x79c704828911da)) (q (w 0x20a26c3c1eb0e16 0x38fe02f882986ee 0x315a720ccad0575 0x22ae720826b1156) (w 0x2dfc334889d08d9 0xb8c1888a70913b 0x279411d8ad10952 0x361c0f38e090512))) (q (q (w 0x331a538c1eb0e16 0x1f9a62bc285032a 0x361e3fb8cc78ab2 0x39063d485590f5d) (w 0x29c47048e0514c1 0x167a0f5c70b03d6 0x17c274812b104e 0x1c2e14c87b118de)) (q (w 0x27945ab8afb0d85 0x4543dc482783ce 0x2ccc2aa880e94e3 0x2ec385882704ca) (w 0x28e427b8bdf147a 0x21645f7470b8afa 0x209e27482270a46 0x1f843ce8c6f178a)))))) (q (q (q (q (q (w 0x1c4b84e058532 0x15f44138e438d86 0x2f1445c8bdf147a 0x1c2c4498a390532) (w 0x264c492857d03ce 0x1c647470b8afa 0x3822413c00d033e 0x4fc0f5870b0532)) (q (w 0x2f164928ca28e17 0x28f45ab865318dd 0x194e14c8a3917be 0x10c424a84b91785) (w 0x167c3248b330a6e 0x381427480bb04ca 0x17c329828518de 0x2f7c4098de7147a))) (q (q (w 0x118c51c857d09ee 0xa640f3890d0fe6 0x12e614c8e090dfe 0x12e42c189931789) (w 0x4fc071870b07ee 0xf8429744b983d6 0x11b411886ba8c93 0x35fc118c5cb0c3e)) (q (w 0x194e05d8e11155a 0x4ac02f8df31b91 0x38542cc86c28e17 0x15f41dd8b3311b6) (w 0x2b2c5f4459993a6 0x28d651a8e229597 0x15f429c86491151 0x2d5e2aa86b88c93)))) (q (q (q (w 0x192451a8aad1c65 0x274c3258a3d0b32 0x194e05d84630ca6 0xeec59984c5085d) (w 0x2f0e25d859e898b 0xf841f2831714e9 0x2f0c29b878b05a2 0xd421883711132)) (q (w 0x187c077846908da 0x1c2c2e685cb0b8a 0x4fc0f38501098a 0xd625380bb0afa) (w 0x3463785550bf1 0x13146f48e32898b 0x123c06f8b33146a 0x192c29b85310e0a))) (q (q (w 0xa14132803513a6 0x194c13a82810512 0x4fc07181e70176 0x7ac51c857d0972) (w 0x390c57d8e0e806b 0x304454b8b7304da 0x12e40f385011c3a 0x9c40f58a390afa)) (q (w 0x131601a826d047e 0xfac1f783050835 0xeec51d85390ca7 0x1e2e325857d193e) (w 0x252253ac53917e5 0x106c41082e1066a 0x2f0e00182f7162a 0x22e451d8a7516ea))))) (q (q (q (q (w 0x13144e9864b0f16 0x38c23181e704e2 0x131601a81eb0972 0x2dd61dd88db19ed) (w 0x37a46d84c8f8afa 0xb841728e4309c6 0xc44fb8b150836 0x9cc4b881a10006)) (q (w 0x323c45c857d08c6 0x27de0f38a390a02 0x27dc70d8c11152d 0xd42be80e3076a) (w 0x79c28082850502 0x131414481eb1472 0x106a4fbc13f0972 0x390c18284e31316))) (q (q (w 0x27dc46d83eb07de 0x38c23181e70a02 0x7ac2be8a390972 0xa141448281006a) (w 0x2f0c4b8498b898a 0x389a4fbc8b904e6 0x11a436d86290252 0x16746f48431146a)) (q (w 0x30445a5813f17d2 0x28ec32983bb13ee 0xa244c589d30c96 0x118c0f38035098a) (w 0x7ac2be84b901c6 0xaec104850a806b 0x23d430583550922 0x17c1bb812b0b9e)))) (q (q (q (w 0x22a440a87eb1bce 0x4a605d83f108c6 0x31bc67e84e31445 0xa2414288151bce) (w 0x79c28081290502 0x2ec2be8a3908c6 0x9ac5b989e48253 0x37c42cc87aa898b)) (q (w 0x28f41f884631152 0x1eaa2ccc9d30c96 0xa241328df11666 0x4a44e9864b0b32) (w 0x38741dd8dde8253 0x377a2ccc3f11152 0x16662cc8289191e 0x118c454878b1bfd))) (q (q (w 0x1b6e2cc89d307e2 0x27dc1768c111795 0xfac51d82f30776 0x1f843ce8c6f07da) (w 0x28f436d8289050a 0x4a42cc89d30c96 0x15f401a83f107ee 0x4fc071846303ce)) (q (w 0x8c201ac4b903d6 0x4a6708870b155a 0x2a46088c7d0785 0x38e412b824e8463) (w 0xf84605459993ca 0x37446108427036a 0x11a42188599032a 0x2ab46bf85cb0c3e)))))))) (q (q (q (q (q (q (q (w 0x37c06b8e110252 0x109e2bf81e70176 0x388470e87050b31 0x109e0f3857f084e) (w 0x2ec13682311c39 0x109c28088c50252 0x3822094ce0903ce 0x4a609482318512)) (q (w 0x239c4f28005049d 0x15dc2a28c21036a 0x382414484279816 0x4fc0f3812907e2) (w 0x4a601a84b903d6 0x27944a78545049d 0x1b6e0d78a608b33 0x35c2cc81951842))) (q (q (w 0x255c36d88e68b33 0x9b41388bf31822 0x8c470481e70b32 0x12e40f580350252) (w 0x4a60f58d89006b 0x152c118c1e11769 0x2ebc64645999562 0x32b40d0889c8e17)) (q (w 0x22aa3c5c26d04e2 0x35c1158cad0356 0x1e2c05d8e1101be 0x160c0f3828914c2) (w 0x8ac70b41ab9aae 0xaec3c580bb1c22 0xac23c5cd5703ce 0x29cc3c58281050a)))) (q (q (q (w 0x355c0f38ac10a02 0x2f5c64641ab8356 0x298460581bb13ca 0x3232158cd570512) (w 0xaec1368271035e 0xac4704478b9aae 0x6ac1f88ac10a02 0xd425c813f03ce)) (q (w 0x27920d5c12903d6 0xa246ab85830e16 0x156433742b194c2 0x1c2e6c38d63153e) (w 0x355c5148d531769 0x2e74269870a8f57 0x5dc60584070f56 0xac40c9822b0376))) (q (q (w 0x8244c38a9108c6 0x2a44526859914c2 0x30f2158c1e70b06 0x302c0dd84a91c32) (w 0x79c231828914c2 0x12e409482b107e2 0x6ac01a80e3027e 0x2a44526859903d6)) (q (w 0xd42c181290356 0x1b8c01ac1eb0972 0x2d43528a608253 0x156436f40b58512) (w 0x4a401a86d9016a 0x1a7c01ac0351b3e 0x4a609c8986816b 0x15422e820f115d))))) (q (q (q (q (w 0x7ae0f182368357 0x2d2158c1630585 0x45434740b59bae 0x12e66e38a608587) (w 0x181c0f6849706a9 0x125e323863f0b72 0x30822ccc20f1702 0x239a385c8ed17ea)) (q (w 0x6cc52547ab8062 0x3441f58271076a 0x27946278c208367 0x2d4143869e902b) (w 0x155434a40b5806a 0xd414c889d8d3a 0x97c44e48ab816a 0x287401a868b0d26))) (q (q (w 0x2b4c60548af816a 0x6ac0f683f10bbe 0xe1402a8c210342 0x6ac2a9869c8357) (w 0x195c6e388af0d36 0xaec55681390412 0x1a6433e81e7057a 0x6ae01a8a1d1156)) (q (w 0x28740d582891139 0xd433d41ab806a 0xa1c6e048ab8356 0x2d445581ab0d7e) (w 0x15540d586b8915f 0x83c55b41ab915e 0x38242058426915f 0x2d445581ab050e)))) (q (q (q (w 0x261415d41ab83ce 0x22ae38f82ba884f 0x22ac5e28dc5046d 0x1a52455c2bb046f) (w 0x296c4a7c69b0ab2 0xd40f388ab035e 0x22ae0d580b50576 0x2d415d81e7046d)) (q (w 0x12f45da42378356 0x3e4605854b1982 0xaf42c18ac10f16 0x296c0dd8193032a) (w 0x8dc11688ab035e 0x329405a81ab0576 0x6ac6ab85830576 0x362466d4237816a))) (q (q (w 0x2d40d582890d3a 0xd601a8237050e 0xaf460580f90f15 0x317401a40b5850e) (w 0xcac6b340f98d82 0x2d7409b41ab859e 0x22ae0298850846f 0x26165ea80dd0269)) (q (w 0x25cc14382811c19 0x1b0407c803502a6 0x262e03a885081f3 0x1fca4fbc58716e9) (w 0xc3c0234a1d8aaa 0x1ec2046c08d0126 0x31ea511c67700b2 0x1fc6334a358382)))))) (q (q (q (q (q (w 0x296e2c38c9e9497 0x3342539c1e71a11 0x8ac7004a9f8196 0x2a5e2bf8a96955b) (w 0x3442390c4fb0e41 0x13dc6a74ab789f6 0x2dce0a8897695a7 0x309a5bac28318d5)) (q (w 0xa6462b4baf85b6 0x28262248a089787 0x18ba53ec2e514f9 0x160c2a54485890a) (w 0x135e24384d68a97 0x1362317c1411a09 0x240c5504487890e 0x29a60cd8a6889b3))) (q (q (w 0x2b42550c19b1a75 0x23b45fa4ad18512 0x2f2e4768d3c978b 0x245200cc1810031) (w 0xb945d7491589f6 0x2f5e2c38cf6975f 0x29f2504c53f1411 0xa044754a7d8616)) (q (w 0x23ae62888f08503 0xd4a478c2291541 0x18430e4aa186f2 0x287c0158b2097eb) (w 0x309e0f08cd69643 0x10b2627cdc7188d 0x12ec3254c578356 0x31ae0ef81da98cf)))) (q (q (q (w 0x38ca63dcb2d026d 0x387263ec03502a6 0x1e2a607c26d181e 0x3745608427884e) (w 0x1e2c36d88148f17 0x313c06e828904e2 0x9c453a815b0532 0x79c63e82890532)) (q (w 0x299c01a80dd01f2 0x1b6e3e8815b806a 0x1b023c5c1670d69 0xb442974c4f82d6) (w 0x323e63f8e0e98fb 0xcc264fcb730df5 0x132626784c909f6 0x1962489c0d91225))) (q (q (w 0x294a651c67b0276 0x2b42207c477081e 0x61a529c1950376 0x15643f64ad18486) (w 0x1ad2660c7ff194b 0x2bf43724cd19b86 0x2bf627e85a48dcb 0xe62669c4fd19a5)) (q (w 0x4ec33b4cdb9182 0x192c5268c4299ef 0x1f9c107866e949b 0xb3416f89f499fb) (w 0x34160f882a893eb 0x1caa509c2ef1425 0x7cc1b546db8db6 0x350a0f9c4fd17e2))))) (q (q (q (q (w 0x34461428d09832a 0x38ac69dcd891c11 0x13e44748c489a7b 0xdba474c9250442) (w 0xb3400782cf0102 0x15543e74c498012 0x28344f24d438f8e 0x350c0b58e32941b)) (q (w 0x22326a7c39902b6 0xb44132819b1272 0x14bc2988be90b3a 0xeec4634d538afa) (w 0x13b41a648c78afa 0x24dc44a888d06c6 0x1b0c45c893907de 0xd8e24782650a56))) (q (q (w 0x367a6abc55514e1 0x14c26b1c8c71c62 0x166c645848d0d86 0x11e26bfc57d152e) (w 0x222444a8401111a 0x123c1b1853705a2 0x354c51d857d1472 0x140415e82851a86)) (q (w 0x28e41cc815b0c96 0x38ac6a78c091c12 0x328e65186a086c7 0x2fb26a9cd4f0579) (w 0x11e454281eb033e 0x350c6b184510b3e 0xafc6bf848f0a7e 0xd8c604857d02b6)))) (q (q (q (w 0x353c6a9828514ce 0x38ac69e83991c12 0x2ec5eb87b8833f 0x19bc02b812b022a) (w 0x2d546cf86b902ce 0xddc23686290ba6 0x28e427f87d50f52 0x38ac0cf81391c12)) (q (w 0x1f02142cd3d1c4e 0x4ac08a80bb17ae 0x1afc0b3867700ae 0x18a42e98c770dc2) (w 0x1f843d8837708da 0x28e427f82850aaa 0x38ac0cf81391c12 0x59e6a18d3d1c4e))) (q (q (w 0x1fe4142c5550fcd 0x31ba0b3c16706c7 0x303429fcce90aaa 0x59c44fcc09113e) (w 0x16045f44167833e 0x6cc60e86c296ab 0x204c14381631902 0x1b0a0d9c3f10faa)) (q (w 0x33e41848ba50386 0x9a417c82cd183a 0x200c46d83eb04ca 0x15f41dd8b331942) (w 0x1f02143c719147a 0xa1c7138555185e 0x28e451e84ff0366 0x308c3258d3d1c12))))))) (q (q (q (q (q (q (w 0x59c1f88e2b033e 0x373a0b3c19f113e 0x57c0b58e09118e 0x227c0b38e2b1a7a) (w 0x234429f4167833e 0x59c6a7887d1812 0x13e462888e8833f 0x38ac0b3819f0442)) (q (w 0x67e1218cc282cf 0x6ce16d82d113e9 0x330a143c32f1279 0x6145a94309848e) (w 0x14cc1ea86528a7f 0xefc38c824701ae 0x227e06b88b08ca7 0x22c66ec8ddb0d95))) (q (q (w 0x2932463c1490cc9 0x23a612285890bb2 0x27d6122896f1301 0x25c251ec15112e5) (w 0x1b8a526c24301ae 0x34445a4b53828a 0x2d4e5a9877a97d3 0x303613980a914c5)) (q (w 0x29fa300cb730c01 0xe441b4496f92de 0x10b41f288a1185f 0x31be032832b085e) (w 0x31de5da81cd1b15 0x61c61c81cd1561 0xab4121823b048a 0x59c3b38583055e)))) (q (q (q (w 0x27d47044cf99c52 0x1b6413e862e9a9f 0x354e2aa86950cde 0x4aa637c00f18dd) (w 0xddc02f85690b96 0x2b435c4569841a 0x17c42fa85c510f2 0x155434a827d0bd6)) (q (w 0x33e41cc8d4f0176 0x160c5af8136815b 0x120617984808be3 0x118c05685551025) (w 0x22c4345895c815b 0x59c05681390296 0x2b667c8e290b06 0xab40eb81cd1989))) (q (q (w 0x38a46c48583055e 0x9142a98798998b 0x160c15782ad030a 0x90c6cc40c5818a) (w 0x3144fa8583055a 0xab41218184818b 0x33140624cf9855e 0x365a056c0ad1c52)) (q (w 0x2b46c240c58192 0x1da45cc8828815b 0x4543b5858118de 0x126c1fb88af0cca) (w 0x1dc43a486870d96 0x2042414c0bb0ede 0x15a43d44b998aaa 0x15543ea86d918de))))) (q (q (q (q (w 0x20a45cc85811aa6 0xe64714816701ba 0x15a606880bb015a 0x22cc332849b0b31) (w 0x17aa414c0530ee2 0x9f46b548b38bee 0x1554409869508da 0x53c5ab481388c6)) (q (w 0x19a41cc88291026 0x4c409b806100ea 0x2d1a414c00b02ce 0x27fc2854b578afa) (w 0x18a42b288b293ff 0x22ce106846d13fe 0x159c28585b50bd5 0x2e622b1c20d0ac6))) (q (q (w 0x159e05685691052 0x1ae22dac5550ee1 0x1eb43d44b99888e 0x2e6421683190656) (w 0x1ea41bb85628f5b 0xfac1f683b30902 0x1f5436c87ad07e2 0x2d5c2b385b50aaa)) (q (w 0x38a40b385691052 0x2c00780ad0732 0x19044bb86568acf 0x5340a2814b1b3a) (w 0x1a1a2b4c1390b6a 0x15a42b347ad918e 0x59c2da456782ce 0x2bc0b081048ad3)))) (q (q (q (w 0xca427d8922820b 0x53c41588129053 0x1d644208973147a 0x3822409c6b90f72) (w 0x16045cc842b0782 0x2e6421548139026 0x155440985f896af 0x15a42b380ad1c52)) (q (w 0x31409840ad8732 0x3672062c67f0bda 0x5140a580c512e6 0x159c2b480ad0272) (w 0x31662d80ad850a 0x2d5a142c58311ad 0x355c2b3c57d0776 0x19c471385551b3e))) (q (q (w 0x2b471480c5050a 0x31627f836e815b 0xa1615c85650a15 0x19fa2b2c0d714fd) (w 0x3fc055456997d2 0xefc38c83090ca6 0x35c338857d048e 0x38a42aa85f908c6)) (q (w 0x38c15140ad815a 0x15a46b3818d0322 0x1a820d9c1b30ad3 0x33e2409c6ab028a) (w 0x15fc65f4b578b06 0x1bbc0a285ec97d3 0x34ee69d8800998b 0x220e24884931105)))))) (q (q (q (q (q (w 0x1d41c287b10b32 0x2dcc428867700a6 0x210c0b38779041a 0x1afc3f587290ec2) (w 0x2b43fc8d3b0f82 0xddc02f88808b33 0x3743d8890d0dc2 0x2f5c18c832b065e)) (q (w 0x1f847048599127a 0x34ec3fc8729041a 0x166605681670ef2 0x382406b824712e1) (w 0x166605685990c7a 0x7440568bb51001 0x2d5c40047618b32 0x1d8605687610f3a))) (q (q (w 0x1eea3fcc3f5105d 0x166462d86e10ec2 0x111c35f4761815a 0x2cd452d83b90aa2) (w 0x24f4215832f0c96 0x38243b083bb0b0e 0xf04588432f815a 0x3fc15143b9848e)) (q (w 0x9cc05581a504b2 0x91c1df83090e32 0x18f470480ff81ae 0x2b40b38599065e) (w 0xcbe6c488e8815b 0x14dc29a857d1a01 0x19060a786408b33 0xf0c17183cb18a5)))) (q (q (q (w 0x1eee0278aa68ec3 0x1ee2421c0631951 0x90c4b748e98aaa 0x2a9e27b836e92df) (w 0x1fb23b0c761165d 0x5ec08f4b118dfe 0x1c2638482ec96af 0x2202629c1151b3d)) (q (w 0x14c33783790416 0x1b6435c885116e6 0x13dc3d4831b022a 0x59c3b880ad1472) (w 0x15543f287ed038e 0x382469e83991c4e 0x13e451c8e289953 0x32a670480ad1952))) (q (q (w 0x2b465485551621 0x91c38285369623 0x1c142cc87189953 0x38240d98309048e) (w 0x2c4423181670c96 0x61c1288c429a03 0x16140c481850322 0x13741c489509887)) (q (w 0x2cbc46d88230812 0xefc38c80d70ca6 0x38242c28da91886 0x2b42318d0109ea) (w 0x6ca46dcb111a7a 0x2c4446d8e0901fe 0x3fe474846302ce 0x6ce3bd86ff0ee5))))) (q (q (q (q (w 0x21b246dc8d719f1 0xecc40d4951830e 0x279a588c2d106d6 0x1dc58849e78152) (w 0x310e3828b469623 0x159a462c4f91189 0x3fc7048e290aaa 0x159e40d836681ff)) (q (w 0x330a2c9c5930c51 0x52c32b4d018b32 0x4e408d4d3b829a 0x1c245ac88609a7b) (w 0x160448f470989ea 0x247e6ca86aa90c3 0x1ec451183790c75 0x1bfc27b87f3121a))) (q (q (w 0x382419788011472 0x1f0405686770416 0x3fc3bc87290c7a 0x2dcc35f432f82ce) (w 0xcbe07f863d065e 0xcba394ca391001 0xcbe07f863d18b6 0x382412387011415)) (q (w 0x3822197c32f01a6 0x2b419784f90e52 0x12c428432f81fe 0x3745eb4701927e) (w 0x3fc19787e11c12 0x13dc1cb8b16865f 0x1f0461d88168e53 0x382407f832f0dc2)))) (q (q (q (w 0x73c27284ce865f 0x2d041e1895689cb 0x1459047b1800a 0x13ce2798bf08fe7) (w 0x278240bc04d06d9 0xed449b490d8a76 0x27b2505c387112a 0x274c32549ed848e)) (q (w 0x4c5d88936962f 0xb3c1b349379272 0xb341f34b21859a 0x3241514bb185a2) (w 0x60c0c38d6704e6 0xeaa6a7c191031a 0x8a40484d5394fa 0x122c246851a9aaf))) (q (q (w 0x123606b8b308917 0x2252598c30705f1 0x1e741764d638766 0x35ae20184010fc2) (w 0xda26bfc4031761 0xbcc44644218842 0x326664c89689b0b 0x59407b88a917c9)) (q (w 0x285606d8a149b13 0x162c1fd88991545 0x19640a3867a9547 0x36560a386589b17) (w 0x365e3f18ae70d81 0x1a62487c0d5121d 0x14fa34cc673028e 0xbd41f4453f831e)))))))))) (q (q (q (q (q (q (w 0x14fe0c4853e9b33 0x14c26cec1470029 0x36a62bb81bf12ce 0x2fba6d8c42107cd) (w 0x217415e4dc18692 0xf341ec85349b87 0x37260af84769b8b 0x27826e7c9551111)) (q (w 0x37462018d0707b2 0x2c2a6ebc33506dd 0xc0c1f34b0b81b6 0xb440098b289bbf) (w 0xe344974de785a6 0xa8415e4df1870e 0x37ce05180b68543 0x6740cb819b0e1d))) (q (q (w 0x37fe03d81368e1f 0x41c08682590171 0x131e26d84c69c03 0x18ea702c0a90565) (w 0x1ecc3e189c100b2 0x1cba31dc7f50cf2 0x36c30e427984f2 0xac4434e1181aa)) (q (w 0xfac1f68137077e 0x221a708c57d1c22 0x4c470ac0d501b6 0x38462be8e1102aa) (w 0x220270bc57d0d81 0x82470cc31b038e 0x1edc3d387d70eae 0x1e9e1b8897d18a2)))) (q (q (q (w 0x18ec10482bf14e5 0xdc41cc87a70732 0x4cc23d88a700a6 0x263470b81550896) (w 0x16142be85a31c22 0x9c1f647a78b12 0x15f46bc47b78056 0x19660a086588faf)) (q (w 0x15f43b187a70fad 0x15743b847a78b12 0x1edc17c4e118e5e 0x385e06e885107da) (w 0x181c30b8a2d06a1 0x4e42354a2d8636 0x1dec0a6846a9c37 0x18ec4654e218fa2))) (q (q (w 0x234427888d90412 0x28b430f8e1b1c42 0x168c21886791896 0x1ecc3fa87d10a06) (w 0x243c44344f18f86 0x13c40a88b731616 0x1e9c22d85890b0a 0x339c36a44f18afa)) (q (w 0x1f5a075c0eb0d22 0x5143b544f189e2 0x232e51689ee8faf 0x19a23ebc7d70da5) (w 0x18ea300c3770c02 0x4cc33c8875041e 0x243c585888716e6 0x36e42c485850afa))))) (q (q (q (q (w 0x1fec1bb88cb0272 0x1f443fa87b30f86 0x116c2c2843109e2 0x15f43b1857d0f4e) (w 0x226c1a944f18b12 0x365a3d3c31b0c0e 0x1f44278857d0802 0x4f433d48758afa)) (q (w 0x2e1c2b8841a91b3 0x15f43d949ef98ba 0x246c0a58e10945b 0xa9c24384b69617) (w 0xfc4234861f0c62 0x1a7a243c70d0fea 0x121c09c814b10e2 0x1fd43e1877b0636))) (q (q (w 0x16142188503145a 0xf4c2318457066e 0x12de2be887509e2 0x19e43a382111409) (w 0x53c0a888510d3e 0x187c2fb87a70272 0x26cc23280530c52 0x1fec3bd831b06ee)) (q (w 0x12dc3d987f50f86 0x116c1f885850862 0x15f443a84f108c6 0x220225bc57d1af2) (w 0x71c00a837900b2 0x1c008800d0636 0x27bc66c8de10c86 0x6ec10482210732)))) (q (q (q (w 0x28c44de88eb11a2 0xba417085850b46 0x54c1e98457068e 0x190e2be846308b6) (w 0x1802440c29318b9 0x4c4099806701aa 0x368a300c7a70cd2 0x37a45c38aad1606)) (q (w 0x22047018da28f4f 0x19a46f487a70836 0x1f0a3d3c46306ee 0x119430f87f50c02) (w 0x54c32187b30f4e 0x116c1f885850862 0x21d4231845705c2 0x12dc27883d30afa))) (q (q (w 0x15f42c48dd4896f 0x15f43b144b7896e 0x1d9a25bc589096e 0x1e8425b44f1827a) (w 0x13e42d244b78afa 0x190e2448c4c8c03 0x1e9e17082e308ad 0x34ec34881470cd9)) (q (w 0x26f61168be690eb 0x312c33c820b0c75 0x1f5c3da463b854a 0x189e1a386268faf) (w 0x280207cc0f90dc9 0x189a372c3470696 0x1cda4f7c3431a72 0x128c54447378aba)))))) (q (q (q (q (q (w 0x28165f28e169403 0x92a516c3a108f5 0xc0c23d4a31877e 0x28141f68ae702aa) (w 0x2e243d44a0581ba 0x2c0e0528650955b 0x32025c4c2110cdd 0x341c4b44be5851e)) (q (w 0x14c41498a3092d3 0x28c650385770a5e 0x1982625c05f0731 0x15743a34c4d8aba) (w 0x1f8c3f68a051903 0x1fb470b8c80940b 0x36e2673c7a71b72 0x1f0c67387c3140a))) (q (q (w 0x2c2c4f68984940b 0x2612585c13910ea 0x59c45f4ce792e6 0x3e42378ce8917f) (w 0xe6207cc9bd11a2 0xaf201ac03519a6 0x1cdc3dc425384a6 0x281464486c088df)) (q (w 0x299c6b747378fc6 0x1f0c08a86e3029e 0xf4c3d3845b0836 0x121a0a7c737140a) (w 0x1ecc3fa831b0a06 0x102c34f814b0f86 0xf1c1d844878862 0x2ec308827701da)))) (q (q (q (w 0x21441f785b10e8e 0x202402982ef0036 0xebc24387fb1366 0x45408b841f0dc6) (w 0x1c3429287f50636 0x171c3e187b30f3e 0x187c30b86070c52 0x102c34f814b08d2)) (q (w 0x142a00dc43107e2 0xe64029820d1a8e 0xddc6ea8afd10a2 0x18a42dc84190ff6) (w 0x52c234862311ea 0xa943d9855d0e8e 0xfc4218840b0d3e 0x1dec0a7801b0fda))) (q (q (w 0x1f441e98457066e 0x6e25b8737140a 0x3e43fd889b1365 0xc6c21881531102) (w 0x36e43d987c30fea 0x320207cc3f10f86 0x3e43f68afd0db6 0x116c3e8801b029e)) (q (w 0x6e25b8a050e6e 0x243c1f580dd1651 0x45e50e87e481f3 0xe840a7c16f08f5) (w 0xbd617a88468763 0xc6c1f680530c35 0x212c08b80dd10a2 0x23a43e043c78862))))) (q (q (q (w 0xebc70583c708b7 0x22ca07cc64b01f2 0xa9407c43c78ac6 0x204c35a40f9896e) (w 0x2ca40528536890f 0x3e4629456387d6 0x5146a140f988b6 0x41a308cd9f1bf2)) (q (w 0x350a30dc0af018e 0x38cc00d870d88a2 0x1e9e1708aaa8e6f 0x1224247824b0a61) (w 0x92e70b8a29033a 0x216438487b70159 0xb9422980dd10a2 0x12dc487824b1096))) (w 0x38cc39b80f9054a 0xf98036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,370243832365260899336543630073174924861454),(13,76171292748756839090896955),(26,8966176071850428448865),(27,46528334626506628352309383695607922694),(28,12987016787981905813536),(34,1049431081818857606),(36,616553988218233288327626342535),(60,7305734908138730094727),(70,53198934889711963091353734),(79,534854176828936409132123234440),(86,1117024661265236065),(88,99516541018265),(90,626472924070831977511016300697),(96,3772919421276118947909212031016992),(98,932356186829086862),(102,32644945066125572801159182),(117,1008893188151312417),(122,8117544761522809675927),(124,5030639287365902246967700790435899),(127,1116993321895403617),(129,76472970792326687528386754),(130,55616380669045303061651592),(136,14351864159359312584710),(139,16644915306),(146,76170444157976157996908690),(148,136902151168033),(167,1013428677374058641),(173,106115153797167),(179,16644579511),(182,106114684493969),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,26374602786),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,102816686727315),(213,66196326490279354777616518),(214,7637771797866612899974),(217,132504036917312),(223,136905573990569),(233,986391134476787871),(236,837765199746654346),(237,1053937981860438154),(238,1053944579064422538),(245,8855504605810728960144),(249,71335294263840300300902575),(280,139104127246509),(281,7084346957107501006992),(282,8855301948225745174700),(283,73146875099734885014880402),(288,1121529913046163637),(292,8965991420966902775942),(294,1089971177462849682),(295,1089973376486105234),(296,1139543212648317098),(297,106115020251296),(303,76473745663674069454094493),(316,9150449851754151936057),(317,10551893420373096783894),(320,75564985011400523086422183),(322,911220587444230069240163860512),(323,133606435152011),(332,139104932995265),(336,74960522079073560222236824),(344,869295894964707481),(346,6711361570),(353,981868285610156056),(364,14794739153262386675778),(378,1026932878716641415),(380,113263121064070),(388,133603012305043),(398,1486246157188956235),(407,1117012566637330529),(408,981897982156300426),(409,9224425999578198294666),(410,1053962173263995018),(424,12322906976431257542726),(433,16644964464),(434,8117553796213210529935),(460,1425454),(472,1013428676904296593),(476,1094498968963309715),(481,1089990970819895442),(483,36574175444396339576037408),(494,606655908033303576105819775112),(511,14295441555),(519,72846193360509894789431449),(520,9187505488733100589209),(521,76473745596118426715701408),(524,16779190507),(528,66801232157986431163744398),(531,76473376503590073235071126),(539,8412728729038447247554),(540,1121529912979316941),(544,8412710713539151020189),(557,16644784218),(558,12987016787981636993041),(563,80273610948663),(567,14631223386),(576,76472970792327787375550658),(577,1982691),(578,540489686490611746),(579,1008911880251736097),(581,132507124932816),(582,986401580373926022),(587,111527207249060129654824974),(591,1621361843598065703),(595,136355549880488),(596,131957033337000),(597,136355079848104),(598,1117024664621293736),(603,1130537111965614286),(604,75264487577461392254812304),(609,130305953980587),(610,869295895434641582),(611,5132068672590077647826769537515724),(612,5071201635227226074951005039313034),(615,9224462037722743783594),(619,4021867640762111950914),(620,9224398977979897151645),(624,1139547611231772898),(626,75566793008504624773554349),(631,1080994218401956012),(632,878307482668359705),(633,623994324130717173461563048106),(642,113810125070481),(646,9335174030106943537182),(647,16175194158),(648,981897979068268603),(649,9187577559523492823249),(650,1982519),(651,8892357580805304238225),(659,1130538209128112274),(662,9187573052623585460403),(671,5111786262684194522481567974113414),(672,9335178534810646560949),(677,9335169527061367185588),(678,1117027414004367540),(679,1135041812513849524),(680,1135043461982617780),(687,1837534626316075062),(689,75566829861466423397138614),(690,102816619479187),(691,596759038434490537482842063042),(692,74960559017599351705911430),(713,1589867979603378208),(715,9335174027911947329752),(716,74962366951659658565591218),(723,1751936541212688390),(724,106113543676046),(725,1058448728514674830),(726,26039058466),(727,1823994135250616326),(728,1842008533760098310),(729,27448344610),(730,12885893184),(731,3514655),(732,3547439),(733,3318025),(734,3481873),(735,111526358554691710335696904),(736,3547409),(737,3186967),(738,3449113),(739,3547417),(741,3383583),(744,136905573728409),(745,3547423),(746,14942313105852063088706),(747,80273610948675),(748,1094503914618151051),(749,27112800290),(750,137451504263341),(751,3383599),(752,1982646),(753,3481903),(755,34155991687194967395319822),(757,11806425149669892284448),(758,711649014735487006),(760,1139513520733470859),(763,3547457),(764,80273610948710),(765,14315123807345938333762),(766,10671472673),(767,1089951383434608754),(768,16779190447),(769,15052993570294320398402),(771,3383631),(773,3481935),(774,2974031),(776,1117015865776390177),(779,3383643),(780,3416411),(781,7969714102104837218440),(782,85771705991302),(784,76473745663674071132086466),(786,586850375942205011821372760096),(787,1085498366912733360),(790,13318999627365622546498),(791,2398328957001978265617),(792,3383659),(793,137450362814522),(794,16309403835),(795,4888650044064862661540323073261762),(796,16308986003),(797,5111746641952664380930695488823343),(798,1116972981198831736),(800,100615985537177),(801,75566645434565230310572236),(804,9335174031210079256727),(805,1917155),(806,16040878255),(807,1013428677374484683),(808,837771247530205330),(809,75567014405472750392246419),(810,1116994424628682904),(812,702640711069343775),(814,11678310537),(815,1126031863943119022),(820,1080977169931051089),(824,1982585),(831,684627416971264024),(832,139104933011692),(844,8855121781696299016225),(849,824256598411174023),(850,9335174031211018780849),(865,1026919683100868776),(866,1026942225639629000),(877,1135030264353185966),(882,74962293205221808426033352),(883,12550848566),(884,819735405792378934),(885,1523770),(886,837749804301860922),(887,864771402066083904),(889,1139548160853246157),(890,869297543158374545),(891,927821796849270862),(892,981864992377716826),(893,1008886590141939808),(895,16980517099),(896,986391135013560459),(898,116010759078035),(901,623997044361407767068206882996),(902,1139547059998924896),(903,2064613),(904,8855509140198896779432),(905,118761350160531),(906,9224398977980366930120),(907,1089990964241981471),(908,133605159788691),(909,1126036812349587669),(910,1139548161054744749),(911,8965959894120512495790),(912,1058459725644046478),(913,16980467919),(914,1058460275534569670),(916,1085487920612253835),(923,614091709883532983633435164731),(938,6491118844266153468700924303376398),(941,981897980947972174),(944,8929206029653954936966),(965,1008912430208786528),(968,1089990969074270239),(979,1008927827197239452),(981,109413085282471),(982,7084234350619175419937),(984,1089990970483851399),(987,14496686215),(989,1071971074416402571),(1003,8265123235304366096417),(1015,8855491099955487432747),(1017,1089990966658588807),(1020,247617327592100499012182097945),(1025,133605361385670),(1026,8264925050529462878257),(1027,864786795631353905),(1028,12322934001327489499206),(1029,1026942225639678146),(1030,1071970524325290126),(1031,119859250511903),(1032,119859250970726),(1034,73146875104243433854058664),(1035,8781587041621317828747),(1036,6420237140058287759494),(1037,8892357580805304344770),(1038,73148055839995284340457672),(1039,19647110820264355939139598),(1040,9150593986187708997784),(1041,1026940025743884441),(1042,12986944725439260139551),(1043,1026919682631073959),(1044,619041052373507220360624717962),(1045,1080943082252017745),(1046,8855148803293056737310),(1047,3689727158896883679266),(1048,1126029112009703599),(1049,1071975472530317447),(1050,8781677113610308010119),(1051,8412670175645416308881),(1052,990879889489076371),(1053,68916594069877852527411339),(1054,1008893184392781883),(1055,1008926173902405691),(1056,86868264443963),(1057,1085463728873414795),(1058,12987016787981636935697),(1060,1491065),(1061,2031798),(1062,11142315338119512449038),(1063,1008911880251637793),(1064,12282224782),(1065,16309428459),(1066,1130536013192077488),(1067,109962371203209),(1068,14027399318),(1069,8892357580805304279174),(1070,837771247731761298),(1071,995401077208334400),(1072,139102919475357),(1073,136904768422041),(1074,9335178538109382574258),(1075,132505044336841),(1076,1013424278857834649),(1077,1085491219751624864),(1078,16980074674),(1079,123705729687694),(1080,10738720921),(1081,113811198836895),(1082,1008889889078911009),(1083,7416311780993062305928),(1084,3514721),(1085,2892097),(1086,1085473625350676640),(1087,1085491219751575712),(1088,1121502422235340957),(1089,31738103154494604124217358),(1090,29319845736440270149992480),(1091,138548264124550),(1092,76472970819351584162988192),(1093,76472970819346635487969433),(1094,9335079445721964413122),(1095,139102919450829),(1096,19647110820272602746191886),(1097,16980590821),(1098,8412728724089973891266),(1099,137453719216323),(1100,139105000005852),(1102,16644243480),(1103,120411020255379),(1104,9335079443522806939842),(1105,113810192195723),(1106,8781582520977380950175),(1107,96218006151307),(1108,1139547611231617208),(1109,12282224655),(1110,1589797059895312398),(1111,34155991763778151293124625),(1112,864778000075071521),(1114,824241204979908742),(1115,96217938968715),(1116,1597590),(1117,113811198828694),(1118,136352328237120),(1119,136354475810912),(1120,132504104665263),(1121,1139547611231699122),(1122,139104395944111),(1123,7084198295981418356761),(1124,1491059),(1125,534822439316041701585364574240),(1126,1139547611231748312),(1127,2744607),(1128,132504104575136),(1129,589322330480304826479157575814),(1130,995408229000396939),(1131,137451504263307),(1132,702645109115854879),(1133,9224245837999105237126),(1134,589318098502003366882891391135),(1135,932347939015483531),(1136,14508844000472858901004302),(1137,139101979517076),(1138,118761551216787),(1139,95668787273862),(1141,72846562277375322143342768),(1142,16711983288),(1143,1116998273120706712),(1144,75264524673627466696597649),(1145,594283158208368342341235376270),(1146,3481969),(1147,1135039063399211180),(1148,11806208971939372072977),(1149,6494024117452704669832),(1150,87421711753366),(1151,10671595673),(1152,981884780365078567),(1153,16779010243),(1154,1135037413930401964),(1155,137451504345269),(1156,450396248902615046),(1157,8781587041617827709063),(1158,75264598469619758963269832),(1159,133605159592083),(1160,137453114974355),(1161,932345738918355079),(1162,1058466322848465038),(1163,9224444022773874024587),(1164,1139532216458133582),(1165,12215058456),(1166,936862535503716487),(1167,864776900026572833),(1168,932341341543014539),(1169,619041959399944847107890200714),(1170,132504104657065),(1171,537324012315302589081849135248),(1172,123708011438230),(1173,1085491220020134095),(1174,71939720325196013834436806),(1175,626473226929633823804744073410),(1176,1080959577744744497),(1177,1080943079768596527),(1178,136905573990505),(1179,8412728721340858810515),(1180,123708951306390),(1181,8412728721340859244694),(1182,16309248202),(1183,14698373290),(1184,8412728729038447386818),(1185,9187577558972394569896),(1186,1026942225169875094),(1187,1026942225169916054),(1188,936862535503896711),(1189,76473450479740094625972418),(1190,129207717552333),(1191,16241590296),(1192,9334926302438879215750),(1193,1103501219409182857),(1194,1026944424662892738),(1195,115462613680263),(1196,1013430876397363357),(1197,9187505493132019597506),(1198,1126006572021186719),(1199,7084387452663326171179),(1200,1026942225236975816),(1201,76171514204269013838266580),(1202,137455262728411),(1203,7084382990303103352984),(1204,1121530463741739208),(1205,8855306449626147848336),(1206,1085491219147604166),(1207,6899906537966760255622),(1208,824256600021844102),(1209,100616052662419),(1210,8818557095910674391200),(1211,87971601719435),(1212,1914091971287842864),(1213,9150454355355659141272),(1214,8892357587952331268290),(1215,9298280542513307254996),(1216,1094477526070509718),(1217,10738720903),(1218,824246703410528401),(1219,136902151168160),(1220,123709823721632),(1221,113811735699595),(1222,123705729622155),(1223,16040550578),(1224,932333094467453067),(1225,137455262458039),(1226,133605361385622),(1227,139103993290957),(1228,123708816728209),(1229,137454725587083),(1230,1058466322915647686),(1231,139104597319899),(1232,136905573867689),(1233,14094508182),(1234,1053937981860438159),(1235,8154384215269987958920),(1236,137453652033741),(1237,1094498968359362743),(1238,1013430876196315281),(1239,136904298872982),(1240,8855450584058294812829),(1242,7674741838960152158350),(1243,109413823348873),(1244,106115221397657),(1245,68917073730263064254103705),(1247,1139547611231781084),(1248,1135035761440448555),(1249,76473782534648069174714573),(1250,1589814654229102662),(1251,29319698112943136233275424),(1252,13577312604388730871887),(1253,97318457368710),(1254,9224439519174314123442),(1255,100616656593031),(1256,1121515068766748853),(1257,16309379279),(1258,113810125013131),(1259,824256049930616982),(1260,14497235079),(1261,1071971074416656519),(1262,972892982059008194),(1263,111225344855148633803726895),(1264,9187577558973133103304),(1265,136904298954960),(1266,828762948696916136),(1267,116010826260627),(1268,130307229155533),(1269,1139548159443869901),(1270,1126033512673501331),(1271,75566756128543770186195117),(1272,131957033336999),(1273,66498742309027761852973202),(1274,8965959893570152480902),(1275,16309248150),(1276,12323397906178733899855),(1277,9187491974086062047426),(1278,29319845686895725909377038),(1279,34155991763778153507848224),(1280,1121528812863414441),(1281,139104933011676),(1283,1121530462130938039),(1284,139104530211029),(1285,73450656270311162935525526),(1286,828762948696940718),(1287,1278067),(1288,824246152782233734),(1289,14496096279),(1290,87971601719431),(1291,137453719216203),(1292,76473745654662473629475025),(1293,34155991687204313848217632),(1295,14094033031),(1296,1139547611030290645),(1297,9150512881256066572303),(1298,9039931532844889342146),(1299,118761349963929),(1300,9335079443521531822237),(1301,70427898814747242860322966),(1302,1013428676904353937),(1303,1089990971088339142),(1304,619045284278066755054710825146),(1305,118760544854169),(1306,128103306305670),(1307,8412634140800210690201),(1308,16980533486),(1309,139104530219221),(1310,824246153520504977),(1311,139104060408027),(1312,1089951383434608743),(1313,9187564044322335940742),(1314,139104597278939),(1315,9335079442422691332290),(1316,139102919065757),(1317,932341339932188702),(1318,842273747310370950),(1319,137452578103435),(1320,9335137988668561154249),(1321,76171514204247570341306537),(1322,137454725587117),(1323,8892357587952868016288),(1324,133055538405577),(1325,134156727894235),(1326,118760745910407),(1327,1089990971155439762),(1328,136902151168176),(1329,8929061901822569136274),(1330,1585386372356243488),(1331,12282232991),(1332,616566986126356214876518875309),(1333,1121521666105114818),(1334,76171514204269013838307544),(1335,9298280542513911234761),(1336,119853613015071),(1337,1080969473349263407),(1338,9335174031211018780839),(1339,1121523865061171353),(1340,1139548159443837101),(1341,1139547610493149365),(1342,1135044011537080521),(1343,842273746773524627),(1344,1121529912375042229),(1345,1121515068766740661),(1346,139103993299117),(1347,1139547610493419733),(1348,1121523865061089449),(1349,65288746528717261354746001),(1350,623997044361407790160098787528),(1351,1508741613055508512),(1352,15772278971),(1353,14765236257),(1354,76473745672681269380055234),(1355,139104597401773),(1356,8892393620597372199057),(1357,1085495067303846033),(1358,1139547610761617589),(1359,87421308977176),(1360,12322861933837510909966),(1361,626468692572330524061378085058),(1362,1089990971088298185),(1363,1085481323207377038),(1364,554655475059841308543908249744),(1366,13825917006),(1367,8744783628215627874498),(1368,626472622208523650349191823532),(1369,9224453031073177764027),(1370,1589832797848731696),(1371,9224457533571481575594),(1372,990909026748571801),(1373,1094493470600011923),(1374,9224466518229405220998),(1375,1094495120471482569),(1376,16980492475),(1377,1139547609419407541),(1378,1085495067505451184),(1379,1139548160987463861),(1380,75264044999737504878420162),(1381,9335178535360402374833),(1382,1139548160517415093),(1383,1135041812513890484),(1384,7158178974346951868550),(1385,1121528812259319953),(1386,116009685147786),(1387,10671472775),(1388,118761148563591),(1389,1360181098931675150),(1390,123705729720470),(1391,1116992773347090489),(1392,74960116147105199498666038),(1393,851739018086828855079337123847),(1394,14942272563556993196038),(1395,8412728729037172129949),(1396,68917073725758914401157277),(1397,1121515067826962569),(1398,1126033510056239274),(1399,98967590600860),(1400,1126033512673779925),(1401,15772115119),(1402,8781582535272575656075),(1403,981884778284761119),(1404,981886985562406943),(1405,1876089),(1406,16779141295),(1407,123705729720462),(1408,589330188904001239532652576906),(1409,102266997989527),(1410,106114214731921),(1411,106115020038177),(1412,106114483224721),(1413,41543304053428913071313173518624497697),(1414,869296444452053046),(1415,1071971074416189575),(1416,4888650042855604755493621670994059),(1417,16779190479),(1418,972886384183664778),(1419,16309313743),(1420,120410617757883),(1421,1126034062295400544),(1422,100617260753031),(1423,9224214310601817907351),(1424,130855844044995),(1425,8264857500385557954656),(1426,873796744135131270),(1427,15973703867),(1428,75566829861463123251609746),(1429,10738720915),(1430,115462546571407),(1431,115462546571398),(1432,128106930692230),(1433,133605831172274),(1434,133605831172277),(1435,8966135553747634798738),(1436,11745353863),(1437,8597124086889448800398),(1438,16309403867),(1439,71938244391981243870298246),(1440,117111881121927),(1441,5866749245605387747352),(1442,619041959141658907628417859726),(1443,73146875099734884410867846),(1444,1130512370671730834),(1445,76473782561663619088154780),(1446,8855274904080005603375),(1447,15369437304),(1448,594283158208386356740013293710),(1449,1135012669817626657),(1450,9335151511563212120236),(1451,554663635604190547126873391248),(1452,15638012054),(1453,619042866094309558079771230346),(1454,73146875099734884410867855),(1455,137451504001163),(1456,118759269515411),(1457,75564431532496774283444282),(1458,121510330286227),(1459,626465367288330688202999496848),(1460,139102919409821),(1461,1008912430208901216),(1462,7158165463547197513866),(1463,1126034063570583730),(1464,1008906378531954727),(1465,87421711687819),(1466,1121523862846480534),(1467,68917073725758364242411677),(1468,68917073725761113894174880),(1469,9187564047075276095689),(1470,1121521666105172172),(1471,927828394320977935),(1472,13577312602188029493265),(1473,29319698112943136232964110),(1474,34155733468823776722681870),(1475,106115020071065),(1476,648580475593957425),(1477,2064566),(1478,5132066196407398601700599095820457),(1479,16107618416),(1480,10604142622),(1481,9224205302853411356818),(1482,12322934001327489499150),(1483,1121530461661241528),(1484,139103053766758),(1485,8929021365024385925136),(1486,139104060407995),(1487,1089970077414260850),(1488,8412584591307564245127),(1489,73147133340642768407642226),(1490,564559297937638673671957897362),(1491,837768498281513018),(1492,71939498793112749145948328),(1493,842273197957398674),(1494,810742502202261534),(1495,1085491218744606873),(1496,1769667),(1497,139100771705005),(1498,16980074666),(1499,76171551124784806201073842),(1500,7084337941660231131200),(1501,1085464278964977830),(1502,7158151948349799022735),(1503,6899906538516516069519),(1504,120960977551547),(1505,9187568552321285021865),(1506,76171514204273408931692711),(1507,75567051298961999135187094),(1508,869294794446463030),(1509,76171514204273408931684519),(1510,1013422626838913172),(1511,101716973584541),(1512,1094487969216225414),(1513,102816753819818),(1514,824246152782291087),(1515,133605965389974),(1516,13355966599),(1517,62266099893245867210129542),(1518,133605360787595),(1519,16175194339),(1520,842273197957398679),(1521,1008905284121591904),(1522,136901480038553),(1523,1121502421899878560),(1524,9335110971467836547242),(1525,36574175493945280184918033),(1526,8412728724089973784721),(1527,76473782525637020488368322),(1528,1071986469458493610),(1529,1121530463741477031),(1530,5866767257255587995782),(1531,1013431425616298014),(1532,9187564045973885362352),(1533,76473561164692741804105885),(1534,1121502422369714342),(1535,12215107614),(1536,1076488417939357864),(1537,72846193360509896266252482),(1538,1139547609419653289),(1539,14496882823),(1540,106115154485408),(1541,1121523865061171383),(1542,8929174493463661822102),(1543,73147612983014131448053910),(1544,134704335896755),(1545,1080981022584717456),(1546,1103483076057931942),(1547,9039854957905986379926),(1548,8597119597583875055758),(1549,1049457474527674562),(1550,106115221545133),(1551,1071953480082833547),(1552,8929061902373466046630),(1553,16980467887),(1554,941344690761965702),(1555,1067478468093370536),(1556,9187347845151808798750),(1557,136903292166328),(1558,9224245837998568169606),(1559,7637861884154690543758),(1560,616563056305749694893415399605),(1561,68917073743778261182726304),(1562,8412728721890614984864),(1563,1139532216457936950),(1564,15772115083),(1565,16308986039),(1566,1121529362753642697),(1567,1076475771407745158),(1568,1080994218401956011),(1569,73147797450454318183530630),(1570,73146875099735434166681735),(1571,106115154485424),(1572,8781582531422674206864),(1573,95662813470735),(1574,100065222647824),(1575,138553566175393),(1576,132507124932784),(1577,136350045790267),(1578,100615985455246),(1579,619036518643375192629172125830),(1580,9187577558970179969174),(1581,100617059295371),(1582,106115221414045),(1583,1103480874954039442),(1584,58639691477383589835980938),(1585,123708011438222),(1586,8265069165717538734161),(1587,16040960227),(1588,936862533691826311),(1589,1053939631262097546),(1590,71939498851661743459262606),(1591,626473226154830033161913770123),(1592,13087727775),(1593,1099011914976608434),(1594,134156727763122),(1595,9335079424828693086347),(1596,138001260134454),(1597,115462546645142),(1598,1126034063570518211),(1599,1121528811319910573),(1601,133603213631658),(1602,1139548160853246125),(1603,9335178537559559905453),(1604,8412728729038312980637),(1605,124806650757288),(1606,8412557571359201657000),(1607,5050916736745661511338049611825272),(1608,8412526040113757872262),(1609,1135041812513841332),(1610,8929151952371149840465),(1611,136902151102633),(1612,623997044361407790160434364616),(1613,16778911919),(1614,4908932446414184493383467316461714),(1615,67705712670180088998838368),(1616,133605361385607),(1617,711654513233231905),(1618,2064499),(1619,1914091971019407408),(1620,9224466535821323124883),(1621,102816619602090),(1622,68915893003520062491336849),(1623,896317493198766215),(1624,1094477526137757831),(1625,68915671629080378624761991),(1626,102816619511955),(1627,139104597409979),(1628,101167351849095),(1629,136903225057464),(1630,623997043402050974995499638963),(1631,9224430507025579237546),(1632,2064626),(1633,101167352135827),(1634,58034269170230913495998497),(1635,16107069552),(1636,101167352037511),(1637,9298280542513306992820),(1638,1135041812513587335),(1639,1013431426891317272),(1640,1008893188419747873),(1641,16309379247),(1642,810742502202212376),(1643,1026919682631098536),(1644,927840490828922958),(1645,132504104665134),(1646,119857236893727),(1647,12483190842),(1648,86871888322619),(1649,102265185861723),(1650,1139534415615557826),(1651,100616052662417),(1652,98967590600806),(1653,1597596),(1654,9335079445721964413084),(1655,255032272593907155633241767950),(1656,1008912431752405088),(1657,1089957978893410363),(1658,1085495067438088337),(1659,9150233644879191466009),(1660,9224245837999104934022),(1661,133605361328329),(1662,1080943082251624495),(1663,106114483216529),(1664,614091710067995922969189040275),(1665,87971601703047),(1666,842270998732857511),(1667,16711983320),(1668,8929061902373466005673),(1669,711652310853885985),(1670,1135044561695826115),(1671,1121530462734844057),(1672,8929093428670369226921),(1673,68917073725751215135105169),(1674,13577312602188029632529),(1675,990893634995093661),(1676,1121529912375124149),(1677,794833979003185758724889640992),(1678,87971467567251),(1679,68917073743777711762563266),(1680,1139548159443574955),(1681,75264524628598618993475744),(1682,8412728728487013326993),(1683,1139547611231772845),(1684,41543202663665025700566356593236000907),(1685,3689646084755191750662),(1686,136902151151776),(1687,75264044999732556069077149),(1688,626472924550663518751311913154),(1689,950361788171845811),(1690,76472970819351583693226144),(1691,1292559484488859662),(1692,9224444022772263690413),(1694,10537304097),(1695,76473745650139080577949864),(1696,136903694680169),(1697,16644833376),(1698,75264044999739153810210976),(1700,68915671624574580175495336),(1701,1010189298781407367250458460177),(1702,1026937276696379469),(1703,614076899472173896322188918918),(1704,8781492448434943303822),(1705,623997044361407779714067169424),(1706,8781474434036165386382),(1707,8892267487367984693384),(1708,1139547609419391129),(1709,75263602025642968384438417),(1710,4381525416582647045594305558364296),(1711,626473226634485914227076251805),(1712,8892357563211104788625),(1713,68917073739271363154796738),(1714,80273610948723),(1715,7158165463545855164550),(1716,34155991763780352463994912),(1717,1013429227398725752),(1718,279803768724178326555694850080),(1720,16644489372),(1721,138553096355871),(1722,837748701635272720),(1723,119859250954271),(1725,981890284366577728),(1726,981863887563644944),(1727,16711950531),(1728,702640711069474863),(1729,9335174031210683203752),(1730,76472970819354332942098626),(1731,16242311280),(1732,41377150551479012773752150068397547671),(1733,702645114417717281),(1734,8043618165941666365471),(1735,76472970706749495696400532),(1736,1139547609419653304),(1737,1117012562408857631),(1738,702640711069343769),(1740,972892981723054215),(1741,13087326310),(1742,44131105699797613446176793),(1743,16644292638),(1744,1139548160517693597),(1746,7674750846159474008206),(1747,75566866831521260429058230),(1748,5071218968805922857408191012454552),(1749,1121529913448792245),(1750,864793389143949343),(1751,9335178538109181444277),(1752,66801232180504429300596878),(1753,1026919682966642856),(1754,15033327712),(1755,16242180192),(1757,16912924787),(1758,12215091315),(1759,123157517066336),(1760,76473782489597777840505026),(1761,7121280982050149761170),(1762,1094498969097773234),(1763,1080963428250927248),(1764,1013430876934512799),(1765,15704416362),(1766,119857371906107),(1767,76472970819346636159336608),(1768,9187559536327816552648),(1769,1008926175781961824),(1770,138553096355998),(1771,589330188904001240082408390794),(1772,864774697848676383),(1773,711652310518341665),(1774,711652310115639320),(1775,118761350373577),(1777,702645111263338527),(1778,711654513232846881),(1779,1126033510593151158),(1780,106114483200145),(1781,981886983012081680),(1782,1080983769819512863),(1783,8043591158639565955103),(1784,5132068675007560307135258283335874),(1785,954879131560116373),(1786,12885844032),(1787,981890284365807647),(1788,16644571200),(1789,702645114417979425),(1790,10551749296938616537105),(1791,113810125013127),(1792,534854175943384603354314457224),(1793,1121502421430018193),(1794,1126015917870104723),(1795,1121502422369558685),(1796,2031858),(1797,16644685902),(1798,810735904394248338),(1799,6789212565475876470904),(1800,12886392896),(1801,626472924476817994559859818664),(1802,138549136646282),(1803,972890782632960159),(1804,264946674421302480245042307086),(1806,945869183794995350),(1807,9187523499831867146419),(1809,708167595791243854139286085654),(1810,73147797509002763210965142),(1811,16644522042),(1813,2064632),(1814,6826051995582883504262),(1815,16913236116),(1817,2031772),(1818,9150593986187239162008),(1819,73147981917895055279046790),(1821,8929151952371149709393),(1822,8929197011461798740118),(1823,279803768576604364068803043350),(1824,16242032718),(1825,68915524037108442636550294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2972125cafb0fc1 0x3fc6c9445381be 0x367c1258a2908a6 0x6c71980f91096) (w 0x362c35540f98e6e 0x1c260a28d9e8913 0x362429882651b51 0xc345ac864b0826)) (q (w 0x15cc68388a9111a 0x28ec5a547e18a72 0x3e43f085390c96 0x19423f1c4b70036) (w 0x192c60d8531077e 0x12dc3f18a2916b2 0x15cc68388a9054a 0x194600d80f90a72))) (q (q (w 0xa7c51c84bb1599 0x373425dc0dd09c2 0xc345ac84131b12 0x6fc2b98d07111a) (w 0x14e45a588a90a72 0x1eb43b64413879a 0x28dc25d47ad90ea 0x1f8e61183988977)) (q (w 0x1b2c36e88139ada 0x144613a81150a22 0x1e8c3b588130f79 0x144613a883f0a22) (w 0x20fc45882951b05 0xc1c5ac84bb0a22 0x114422a8a290942 0x10c43288c1b0826)))) (q (q (q (w 0x6fc68388a9096e 0x6c07c85390ae6 0x12ee4468b4a8827 0x28b2288c1671095) (w 0x2a5c325465182e6 0x6fc51882931916 0x104c07c85391152 0x3e600d82a5096e)) (q (w 0x2212209c4011119 0xc6c1d781310272 0x338408b8c7b1c16 0x10c435a8d7101a2) (w 0xf4c3d3841b07e2 0x6c07c88930826 0x1e9c37247a3896e 0x1b943d186b28dcb))) (q (q (w 0x12dc449841308b2 0x116600d80f907a6 0x2212359c01b0e1a 0x208c18d83af1616) (w 0x92c6fc8e0b165a 0x214451c8bdf022e 0x11541f8843101ba 0x1acc4258c5308a2)) (q (w 0x116407c801b096e 0x13d4321894a8d67 0x190c359845a8c87 0x6c25b845908aa) (w 0xa9c456445981f2 0x2f54539866908ca 0xa9e218885100a6 0xa9c03cc0790731))))) (q (q (q (q (w 0x194c05681151b3e 0x106c18983051096 0x208a153c3d307e2 0x12dc39b82a70496) (w 0x1154228845901f2 0x144422d801b1c66 0xf4c25b8b4a8497 0x92c29c80f90806)) (q (w 0x224c51442a78036 0x101c00d84b7054e 0x2f9a00dc0f90496 0x35fc22b40f98456) (w 0x92e16e82df1a1a 0x379c63881150d9d 0x12dc152801b0f06 0x18744c68d948037))) (q (q (w 0x19c6c542a78cf6 0x2cac15380db026a 0x1aac46c86a0854f 0xc1600d86a885bf) (w 0x1bba22cc55d0e5d 0x2dcc0998b2b00ce 0x1446202847a88cb 0x2e2a321c1d10309)) (q (w 0x12dc00d87631326 0xf341e989dc8ca7 0x91425b82ac8d67 0x1c36626866e8dcb) (w 0x1cde3ac855d0e59 0x1e0e3f381a30e81 0x1baa3d1c4f513dd 0x57423d46eb8036)))) (q (q (q (w 0x84440f48138742 0x514370484780ae 0x51436348858f9e 0x25ac4bd489b8e72) (w 0x1f8620187e0915b 0x2d2a459c1b70d49 0x14e425b88e98d66 0x25ae3d386531096)) (q (w 0x25aa4d9cc8b1c25 0x194c42584b70fc2 0x14b44e686808fc3 0x12dc20185731836) (w 0x1f8427085390dd6 0x146a296c6531096 0x23a23f0c4f50946 0x14e425b852d0f4e))) (q (q (w 0x2ed2296c6531096 0x22a40df8293184e 0x32dc449834b14d6 0x14e437584b70a5a) (w 0x2aca296c6531096 0x224c53585730942 0x2bb464548e98a72 0x23a427084e30982)) (q (w 0x28a429c84551342 0x212c29686811126 0x130632984b70dd6 0x1302296c01b1c4d) (w 0x230a296c52d0dca 0x15cc5ac864b04ca 0x11545148a6b1152 0x14b429c84c1060a)))))) (q (q (q (q (q (w 0xc1600d87570ca6 0x29ac4d08a81174d 0x14e422a8d271452 0x6c18286a90eae) (w 0xc16329852d0982 0xc12296c3e104d9 0xc1625b84c11326 0x4c4d585570dd1)) (q (w 0xb4c1688009001e 0x92c29785390f3a 0xc1416982d10e9a 0x1a8200dc4b70036) (w 0x1acc40e424b8cb2 0x1ff2182c01b13ba 0x1d1225bc5570ab6 0x12de25b87430aa6))) (q (q (w 0x9cc58e80d70309 0x194e22886bc8983 0x274232cc4370609 0xb4c63e46a98526) (w 0x14e427382ed0dcb 0x1bae2be8899137e 0x14d23a2c23f1c1d 0x304396452d8a5a)) (q (w 0x1d5e0188cae8183 0x137e26f8d390a3d 0x14ca3fec13b0cc9 0x14ec1e6857712ce) (w 0x23a61108a609133 0x25ae1448c17140d 0x1fca4c9c0570255 0x7240f247f3804e)))) (q (q (q (w 0x26f62e989929343 0x29624e6ca1306a9 0x11ec44689d18876 0x27be3cc87df08ee) (w 0x1af2502c5430ffd 0xfcc3fc4a138246 0x11b250ec7070ff3 0x194c4f14a2d90f6)) (q (w 0x25f42388a189463 0x1e643ef89ef1462 0x35724f7c7ff0806 0x12a41e781950382) (w 0x24e41f58d0f10c6 0x204068828f0016 0x28c620187b702ea 0x2d9461e844d1519))) (q (q (w 0x278c44f80d7126e 0x1f7c03283950bfe 0x1edc4f785150e86 0x6ec5304a378806) (w 0x2a5e60584a914bb 0x153c555c43b13c5 0x2a5c171838d187a 0x100c5188a070972)) (q (w 0x2a342ca89e28a9f 0x30f4173838713c2 0x17fc44f80d7126e 0x28dc2a78c9b00ee) (w 0x27bc28a87430fbe 0x1c422a7c4030f6e 0xd640ba8c0b14ba 0xfac1f380d106be))))) (q (q (q (q (w 0xe3444a89e1079e 0x14543a187990fbe 0x32620bac40313de 0xd663cc87df111a) (w 0xd641798db11879 0x5d249bc40313c6 0x27bc2a78937072a 0x153e51087fe82eb)) (q (w 0x100c3cc87df112a 0x10f461e493793de 0x1e643ef89e315d2 0x5d60ba89370806) (w 0x11ec1c68dd11129 0x1f7c201817508ee 0x264a0bac9ef0f32 0x35c5b049378176))) (q (q (w 0x307c10085ff0982 0x130628a87430f32 0x28c61418c150aed 0x6842e9893704e1) (w 0x17c5c085e70c8e 0x278c21185a4926f 0x12a4518830d03ee 0x27bc5308c971746)) (q (w 0xa244f383c31816 0x1d0c2018a07079e 0x325449b44238a2a 0x4e40b982090cea) (w 0x27bc3fb898714c2 0x126414487af0dbe 0x302c60d84230e4e 0x1e640ba85150e86)))) (q (q (q (w 0x160c61044238806 0xbb42a2834917de 0x1f7c65d8a8d13e2 0x15dc28a87430f32) (w 0x10ec3ff49378af6 0x278c1ac8307145e 0x15ec60d83cf126e 0x5d44f787990aee)) (q (w 0x267c3ff4a378806 0x28dc2b68307145e 0x27bc201835905c6 0x267c3298a6c933f) (w 0x211a329c4030fbe 0xe8442c86750176 0x12443038354933f 0x84415c8a1b0bde))) (q (q (w 0xf3c5f6867500ae 0xdc44cf89fb13c2 0x1a6c09e865313c6 0x1ddc51b8275051e) (w 0x5d43d787e90846 0x1d0c3cc87df0dbe 0x5d64f787f70a2a 0x27841e788951c2d)) (q (w 0x27bc3cc87df10b2 0x14543a180dd07d6 0x2a3a211c40302ea 0x15ec10889f904ea) (w 0x1ddc33a8c950f5e 0x57c0ae893916b2 0x278c23d83590272 0x1fdc20180dd0846))))))) (q (q (q (q (q (q (w 0x5d428a874313de 0xd660ae8ce682eb 0xdb20bac1751c11 0x2734095442380ca) (w 0x11ea329c5cb0c0e 0x29ac618499f91d6 0xa3c4db809093df 0xfb41e78577136f)) (q (w 0x28de28a874307d6 0x37c52eca350121 0x29ac1768a3701a2 0x14543a187990fbe) (w 0x2f92547c5210942 0x28c42bb885704ae 0x215c6644a978506 0xa0c54b840b146a))) (q (q (w 0x2a3c2758091173e 0x128428f85150e86 0x5e2275c5210946 0x298412a8a8f8246) (w 0x2ace138826b01ba 0x60c576c23d1985 0x2e7c5598a4300c6 0x23ac2b888f11972)) (q (w 0x1d0c3cc83fd0816 0x148425181750a2a 0x18c66181829567 0x28c42bb8a4304ae) (w 0x2c944f24afb8506 0x27741f5807100ca 0x2c2e3db85771926 0x2a3a5b2c0d711c9)))) (q (q (q (w 0x1acc60d83d1051e 0x2d945ea85ff00ca 0x29a42748a611616 0x2acc3db8afb173e) (w 0x148425084a309d6 0x14543a187990a3e 0x8343bb46b382ea 0x1f3428a874302b6)) (q (w 0x16540914ab382ea 0x28c2b989630d7a 0x2d9417c83eb16b2 0x13042ff8b1501ae) (w 0x1f7c3db807100c6 0x130628a87430f32 0x35c1f589b713cd 0x1d0c3cc85ff162a))) (q (q (w 0xc542bd49638a2a 0x2441418a97062b 0x301c4b181cb173e 0x13046aa8203040a) (w 0x13062d285150e86 0x258e10288570121 0xc6c26984cb0fe1 0x1efc24189c903f2)) (q (w 0x2a41de849104e6 0xbbc2d883ef0abe 0x23d40958355017e 0x187c31185d30c0e) (w 0x35c23683190c52 0x17fc1bb8b850132 0x18c03486df0f5e 0x258c029806d00e2))))) (q (q (q (q (w 0xfc420584070d36 0x1fdc55983990982 0x1d0c38387970d66 0x4e40ba87cd0a2a) (w 0x12343df44918ac2 0x1a45c285ff0636 0x14543a1805300c6 0x1a63d781750f9a)) (q (w 0xa34265ce2d0121 0x157e06b8b2f13ce 0x7fc14681d11a11 0x17fc0488857008e) (w 0x157e28a87430abe 0x298c0ff828d1a91 0x37c0d48b1d04e2 0x1a42af86b3800a))) (q (q (w 0x1f7c1f8840b080e 0x1a609c85150e86 0x7fc04882671c59 0xa0c1478b9f0396) (w 0x1f7c28a87430d66 0x15ec60c84a88abf 0x7440ff48578abe 0x215c14681a51a12)) (q (w 0x132a42bc5150e86 0xfac4f3828d051e 0x1acc42b85ff01ae 0x132e28a87430fbe) (w 0x35c1f580a904e5 0x1edc03181fd0bfe 0x361c3f880690996 0x1d0c27c84fd09fe)))) (q (q (q (w 0x348415740698a2a 0x1ace50282ec8997 0x18fc235833f0a11 0x30a4b1c37d0c3e) (w 0x4ac0f6801d013a 0x15e46ad84a8936f 0xbcc17683cf07a2 0x15402f86750f5e)) (q (w 0x258c2e585df136e 0x18542e182d9066e 0xfe41f583ed0c26 0x1f7c071828f01a2) (w 0xfc43cb87dd0f32 0x1d0c0ad8777028a 0x5d43e686df0a2a 0x13624dbc5610a06))) (q (q (w 0x272617b82f30356 0x15ea54bc0df15b1 0x25a256cc27113e2 0xa3457dcc771926) (w 0x25c42ff823b15b2 0x1d0c54b81e712de 0xbcc1f587df0a2a 0x1b7c02f87af07da)) (q (w 0xcdc08885fa95b3 0x1d7c4b483cf05da 0xfac1f682f315b2 0x1e5c3ee87990fbe) (w 0x17c3d7805b0e0e 0x16046374ad98dbe 0x454585c7bf0ffe 0x1ebc02a86750fbe)))))) (q (q (q (q (q (w 0x125425a4b1580be 0x7a43f884d50fd2 0x1efa24ac1c503ae 0x11ac21a82af0b1e) (w 0x1f341be864510f2 0x1c8c3f844b582ea 0x12d428484d50ffe 0x5d43e6837d092a)) (q (w 0x13641f28c2e892b 0x1efc2c7832b1632 0x17ec2d381130d7a 0x17fc58a875f092a) (w 0x177c3188ad901ae 0x1c1c3cb87dd0fbe 0x1f340ad8777028a 0x16c029850302ea))) (q (q (w 0x1ebc54b80550cea 0x14543a186df00be 0x12564b1882e8227 0x1f3438387970fba) (w 0xdf465344b582ea 0x18ac2fd85f3093e 0x2fc07385a70572 0x44c09581ed017a)) (q (w 0x1a6c25a85cb0bbe 0x1e5c3ee8561136e 0x1ddc0a283f10e0e 0x1b7c28a874302b6) (w 0x44e70481750f9a 0x18541e78d4d05b1 0xfe42bb83eb0942 0x38c14780d110c6)))) (q (q (q (w 0x289225ac56107e2 0x13562bd85770942 0x10d420f833908d5 0x17c1b986528673) (w 0xecc17682f30f5e 0x185c43c83390f7e 0x9d415c85ef0bea 0x1e643ef833709aa)) (q (w 0x1d0c0ad8777028a 0xfb40ba87cd0a2a 0xd5226cc3eb075e 0x1f742d9462b80be) (w 0x2fec35e46318e0e 0x194e31886028c8b 0x38241f886df09b2 0x1f743cb81130fee))) (q (q (w 0x13dc1cb84ea89b3 0x14c02f82290f5e 0x18bc40f8b9f0cea 0x1ddc0a282750506) (w 0x1f3428a874302b6 0x2e7a4dbc0bb02ea 0x151c1cb80651aae 0xcdc26a82ed1836)) (q (w 0x1e643ef86310c06 0x1d0c50087970fba 0x15ec25085770a2a 0x21c3188d4a944b) (w 0x4ac07485cf0b7a 0x289433a80550c5e 0x17fc4db857b146a 0x136405d80df01ae))))) (q (q (q (q (w 0x1b7c0ad8777028a 0x1a6c1f88a010f9a 0x44c3fb8e09096a 0x1e5c28a874302ea) (w 0x44e3ef87990fba 0x12d63cb87dd0ca5 0x128425a83370d65 0xae413a857b0aee)) (q (w 0x12d61f887990fbe 0x17ec30a8ae30b4d 0x163c3df833905b2 0x1f3438387970fba) (w 0xfac1d786df02ea 0x17fa19cc3f10176 0x13e43ef8a971622 0x136628a8743113e))) (q (q (w 0x13640d48a6f05f1 0x4543df88c5084a 0xfb419c875f181a 0x1d0c1f885a507d6) (w 0x2ec2b084f90a2a 0x1f340a2812b013a 0x185c43c86df02ea 0x12d42f785f50b96)) (q (w 0x1b7c0ba87cd028a 0x1dda19cc1130732 0x14543a1833911d2 0xce670481130732) (w 0x1d7a212c385010d 0xcfc2fd81111342 0x1f74235850909a6 0x5d43e687070f2e)))) (q (q (q (w 0x35443af433f842a 0x17ec27f80710222 0xcfc1bb837d0f5e 0x16f443c84250cea) (w 0x17d405f80e511ea 0x207c5cf869b0be6 0x9d4141828f0572 0x1d0c38387970fba)) (q (w 0x5d43e681450a2a 0xbcc254857a81cb 0x1ebc27f807106da 0x1f343fb837106ee) (w 0x172c24a407182ea 0x286a19fc1450256 0x1f7419f80e71a82 0x5141f887070f2e))) (q (q (w 0x382407281750f9a 0x44c1cc83390fee 0x1c433a40e78dbe 0x5d43e680e7070a) (w 0x1fdc70480e507e2 0x1b7c08983990672 0xbb41e7857880e3 0xfac1f682f30952)) (q (w 0x30c00f83550f5e 0x172c303812b013a 0xb6419b837d12c6 0x34430986150b86) (w 0x394038869b07f2 0x1f743cc87df028a 0x1f3428a87430f2e 0x1fdc36f83f102ea)))))))) (q (q (q (q (q (q (q (w 0xe6419c8e090ac2 0x30745cf40718226 0x2f94072c2570187 0x5d43e6815b0732) (w 0x39e28a87430512 0x56c1cc80e504d9 0x1d0c14481750f9a 0x13fc26040e58a2a)) (q (w 0xddc33a8b9b0f5e 0x23d42858371070a 0x39405d812b0b9e 0xe64073869b027e) (w 0x281c0ba87cd02b6 0x1d0c3bb8c0b0932 0x26f431440e78a2a 0x7d447988450f5e))) (q (q (w 0x2ff410f8b9b03ee 0x56c1cc825714c2 0x140c28a87430eee 0x1a6c0ba87cd027e) (w 0x1b7c06183f10816 0x39405d80dd07c6 0xe6420384a90aea 0x140c0ba87cd02b6)) (q (w 0x14543a187770512 0x35c5d182ba8187 0x5d43e6815b0732 0xb6628a87430512) (w 0xe6413881a501c9 0xa240ba87cd02b6 0xb64072c5150e86 0xb6628a8743140e)))) (q (q (q (w 0x39c02b836d0f5d 0x8245cd81f703ea 0x27c45308937060e 0xb640ca8a310d52) (w 0xe6407280dd0dbe 0x140c0ba87cd02b6 0x1ddc6058a070512 0x30a072c5150e86)) (q (w 0x56c1cc80e5192e 0x1f3428a87430eee 0x59c3bb40c382ea 0x30c072c5150e86) (w 0x88453080e48187 0x56c1cc80c30fee 0x1f3428a87430eee 0x37460740c382ea))) (q (q (w 0x29a2072c07f11ba 0xfac1f783fd06c2 0x1d82073c9e71c3a 0x93c46f86010b1e) (w 0x6a413680e70306 0x13e410181a5173e 0x39e3cc85150e86 0x15dc35e8c5f0239)) (q (w 0x11b423583f10862 0x1dc30f8e3b02f6 0x4ac0c185cb1086 0x39c05d80d101ae) (w 0x1f3407286df028a 0x1e6406182b702ea 0x13e410180530352 0x20ba072c5150e86))))) (q (q (q (q (w 0x11ac17883f30676 0x187c550835508da 0x1a6c2e785cb0c16 0x1f7405d80d10256) (w 0x14543a187070f2e 0x1b7c3f481750f9a 0x5ec08d86bc81cf 0x95c12a85770816)) (q (w 0x38ec3d780e704da 0x210c03b8675109e 0x5d43e68183177a 0x6a43cc80c3056e) (w 0x1d0c27c820300a6 0x39457680e50a2a 0x284a072c5150e86 0x9542bb8a6b0c4e))) (q (q (w 0x7de3cc87df04ae 0xf8431384290e2d 0x13e43cc87df14d6 0x15143ff42d98ebe) (w 0x7dc13682d90aee 0x74402788510dbe 0x13e43cc8aed0306 0x7e428a87430352)) (q (w 0x202c50941f781ca 0x330c4f380a107d6 0x72c28f818301ae 0x3940fb8b9f184e) (w 0x1d0c3ef81a50352 0x39627c87990a2a 0x32e40fbc0d70bfd 0x3941028c1f04e2)))) (q (q (q (w 0x39628a874309f2 0x187c04380e908d9 0x172c10888470b7a 0x19d471d87af0b9e) (w 0x14c03180770256 0x3a606181750f9a 0x30c108805700e1 0x15145aa40718dbe)) (q (w 0x2e7c08a87bf0ffe 0x7440ea81cb0ebe 0x3a460f81a50406 0x22c406f80d70bfe) (w 0x5d43e680c3056e 0x37436f80d10d36 0x1fdc05d85150e86 0xd041d341f981ca))) (q (q (w 0x2340348cbb0e2a 0xa9408a8d090f7e 0x35c2ff80e90fbe 0x19d42d1869b01be) (w 0x209431485d31326 0x1ebc07287f706ee 0x2ec36f81f909fe 0x30c15b80d11162)) (q (w 0x1f3428a874301ba 0x2c7c0ff406982ea 0x1a43af82d983a2 0x37c06b85ff01d2) (w 0x1a6c06182b71162 0x1d0c06e86df01a2 0x7e42d180bb0a2a 0x3943fb81750f9a)))))) (q (q (q (q (q (w 0x19d465d885680d3 0xb6468480710952 0xfc41fa83f30af6 0x168c27f87af00d2) (w 0x22c42ff80e903f2 0x37c06b86df0d36 0x1f3405d80dd01a2 0x1d0c06182b702ea)) (q (w 0x1a607287f70a2a 0x93c038c25717e5 0x7e663b8bca81d3 0x1d0c3ef8c770ffd) (w 0x39400580e90a2a 0x1a413881a504da 0x1af2072c5150e86 0xfac53580e991c6))) (q (q (w 0x60c4f380a10fbe 0x1e6413681a901ca 0x14543a1806904e2 0x7d442840698ffe) (w 0x37428a874304e2 0x39603485150e86 0x31412b83e30aed 0x81c0e8804f049e)) (q (w 0x1dc00584ff04d6 0x29ac2a782ec85b3 0x1440d58323187a 0x2c00187990fbe) (w 0x7c428a874300ee 0x30f44f742f180d2 0x1e643ef81ab0646 0x2c00185150e86)))) (q (q (q (w 0x2cec1f1857a8673 0x2e7c19c836b018a 0x69403b84ff042e 0x14543a182d903e2) (w 0x1d0c16c82f100d2 0x37c0fb42d98a2a 0x14543a182d903ef 0x16ec04d803685b3)) (q (w 0x17424e85db0b5e 0x23d409589930a16 0x18a431185d30b8e 0xde1bb8145104a) (w 0x1af4091825d0aed 0x19d42188215173e 0x12640dd80571ad2 0xfcc1fa857b067e))) (q (q (w 0x1e5c3ee803707e2 0x51403482090e0e 0x5d43e680c30dbe 0xb64068869b0f5e) (w 0x14543a180e50176 0x15c07340378fd2 0x1fdc11186751c76 0x1a416c87af006e)) (q (w 0x30c07286df028a 0x1ffa01bc1750f9a 0x1e643ef86bd1b1e 0x12842bb840b02f6) (w 0x2e7c5ba825704aa 0x39415b8223042e 0x69413681750186 0x1d0c01b806904e2))))) (q (q (q (q (w 0x1c4138405d8a2a 0x14543a1803704da 0x7e4127407180ba 0x1c413687df0016) (w 0xdc02e8271034a 0x28a202ec5150e86 0x1ffc205810b062a 0x1af408d812302f6)) (q (w 0x85402e81830142 0x6940d48071173e 0x39401b827104da 0x5d43cc87df00d2) (w 0x14543a180c3056e 0x1f7c53583ea806f 0x9941318c0d0f32 0x3a428a8743006e))) (q (q (w 0xdc141824f0142 0x9ca02ec5150e86 0x1a628a874303ee 0x15c41f68b6510b5) (w 0x85c274851f0a3a 0x2d64254407189f2 0x22ec4718ce08137 0x1e643ef82f905da)) (q (w 0xdc13381a90ebe 0x2872072c5150e86 0xc6c46589c7086a 0x39417987af06ee) (w 0x28841f582ef0146 0x52c3cb87dd07da 0x5d43e6828f0d36 0x308c3f887f70186)))) (q (q (q (w 0x1c42d285810f7e 0x1f7c1418b9f0352 0x1d0c01b828d04ce 0x15bc32240718a2a) (w 0x2e7c3cc8071080e 0x1d0c01b828d0506 0x29ac03840e58a2a 0xa0c5cf80e509da)) (q (w 0x14543a18037051a 0x33ca038c7df0f32 0x7f424687bf10a2 0x6a40c1807109fe) (w 0x1d0c3cc805d00d2 0xae202ec75f0a2a 0x2ecc02e40699a36 0xdc1468283173e))) (q (q (w 0xe9a02ec5150e86 0x7941a4826710b2 0x19d4031855f03fe 0xddc03482090422) (w 0x52c13a84f90fee 0x5d43e6828f0d36 0x2e7c02e81cb0186 0x1d0c01b828d0506)) (q (w 0x1af2034c7af0a2a 0x5d4031817b1c1a 0xa3c14180c3056e 0x2c28a8743006e) (w 0x1fdc71d8d1a80c7 0x82410b82150572 0xa341418b9f04ea 0xdc147869b0296))))))) (q (q (q (q (q (q (w 0x5d43e685150e86 0x1cc03140718186 0x2e7c0e5820300c7 0x1d0c01b828d0506) (w 0x17403880690a2a 0x28841e140699936 0x21e423683f107d6 0x1fdc33a85f5070a)) (q (w 0x85c10a82670572 0x9d410182070412 0x52c1468283173e 0x1d0c01b828f0d36) (w 0x30c0ba87cd0a2a 0x1a403185810b46 0x2e7c02e81cb0016 0x1d0c01b828d0506))) (q (q (w 0x11b201bc7ff0a2a 0xdc704405d90f2 0x18e69b812a806f 0x32434d406980aa) (w 0x1d0c0a2814b0dbe 0x30c0ba87cd0a2a 0x1d0c06e86de80e3 0xfcc08940738a2a)) (q (w 0x1c9c0ba87cd07ea 0x2b9458540c9806e 0x176c38387970fbe 0x16c0fb87070fba) (w 0xdc393805f0f5e 0x39603985150e86 0x39e3ee87070bb5 0xc9c71f84d50fed)))) (q (q (q (w 0x31bc21683e10f5e 0x1ffc2c0886104ea 0xf243df86bd01da 0x1c9c3cc87df0866) (w 0x34434d81f7006e 0x17342e285150e86 0x187c23484311c12 0x2ec072812b0b96)) (q (w 0x1c40ba87cd00e6 0xbb4502857681d3 0xdac211832307c6 0x1fdc032827509ee) (w 0xbf41c087af01de 0x39c2ea82fb06ea 0x11a41b8833d01d2 0x1f743cc87df08da))) (q (q (w 0x7dc0ba87cd0f2e 0x14543a180d10d36 0x172c30f85cd0b8a 0x1c405d80e50256) (w 0x2b12073ce0900e6 0xdcc3d7806514ba 0x3a60ba87cd06e2 0x1efc1a987290f5d)) (q (w 0x3a423584350676 0x37c0fb81750f9a 0x172c30f85cf0c16 0x1c405d80e50256) (w 0x32455987f70412 0x1d0c068869b01ce 0x1c9c03981270a2a 0x1a6c07387f9006e))))) (q (q (q (q (w 0x1c1c3cb87dd01a2 0x5d43e685150e86 0x10cc24087be81cb 0x180c3ff88d3078a) (w 0xdc471d838309ee 0x1a6c064846d08d2 0x1e643ef80df01a2 0x1f3428a87430f2e)) (q (w 0x1c1c2d9812702ea 0x187c3ee80c30416 0x19d402a812b0b96 0x2ec01b872701ca) (w 0x62073c07300e2 0x1f7422e83850192 0x1a409381750f9a 0x16f4061820b11c2))) (q (q (w 0x4ac2e5861f0b9e 0x1c9c072867500aa 0x1cc03880bb006e 0xdfc089846c8033) (w 0x1fdc07382d505ae 0x4ac2e5861f0032 0x39433a820b00aa 0x2ec0388073024e)) (q (w 0x1c9c06181750f9a 0x5c4844019806e 0x1540958087013a 0x27400e8908802f) (w 0x174c2dc812b03da 0x2f4338827e80e3 0x16b40c585a70bd2 0x145438387970fba)))) (q (q (q (w 0x163c4e4836c80e7 0x1d7c04c87bf0d7a 0x176c08885a715ca 0x1ebc27b83970b5a) (w 0x1c4029805b00be 0xae413a80170cea 0x1c1c3cb87dd0fbe 0x1c9c06185150e86)) (q (w 0x17042e985f7006e 0x5d43e6846d0c52 0x17fc03284ea802f 0x8247048b0f149a) (w 0x82c33a839709ee 0x1d0c06180370e4e 0x104451b40878a2a 0x2541a282ed146a))) (q (q (w 0x124467a851f05e6 0x3824587836b06da 0x82400c87990fbe 0x82c33a839709ee) (w 0x26606180370e4e 0xef444f88eb06c9 0x4542ff87bf09ee 0x1d7c04c806b00ca)) (q (w 0x1d0c3cc8397010e 0x19d410480190a2a 0x30c01b87270416 0x27400f89088133) (w 0x2643d7827b0c56 0x187c2e98607002e 0x1e5c3ee846d0c52 0x1c9c0ba87cd0e0e)))))) (q (q (q (q (q (w 0x1eac1384017806e 0x14541388742803f 0xa404840e58032 0x8e01b88e70046) (w 0xbe4012802b0121 0x8c072857107da 0x82400c84a10946 0x29ac1578e3c8047)) (q (w 0x1f7c6138e431536 0x1d0c5ba80370f32 0x2b3a072c0190a2a 0x28042ba8a6b09ce) (w 0x168c5ba80e5051a 0x1f7c01185210a46 0x6428a87430f32 0x38ec1b88e090412))) (q (q (w 0x8e0ba87cd002e 0x139c0728a6b1401 0x1f7c29085230b46 0x39628a87430f32) (w 0x2e7c5358a8305d9 0x1e643ef84e909ce 0x128c25085150e86 0x3342c08a1681cf)) (q (w 0x180c21982b50f7e 0x10c40ba87cd0b66 0x1e5c38380370e4e 0xdc393805f0fba) (w 0x180c2198118819b 0x600085b10b92 0x134c26d80cd0fe1 0x27400e85b0819b)))) (q (q (q (w 0x172c2ef827b03da 0x3343ff401d80be 0x5c3d7837306ea 0x27601181750f9a) (w 0x9b46b0823d0a4d 0x16842d185830a3e 0xae413a87ff0b3e 0x30c28a87430fbe)) (q (w 0x1efa066c4310032 0x180c21987ff147e 0x27406685ef003a 0x1c1c3cb87dd0862) (w 0xdc3938e3b06e2 0x5c3d7837306ea 0x27601181750f9a 0x27423480710c51))) (q (q (w 0x1f743d7805f0046 0x5d43e687070f2e 0x1efa011c0370e4e 0x444572875f164e) (w 0x1c402d85ad0bb6 0x1f7423486290132 0x5d43e687070f2e 0x8c27b80370e4e)) (q (w 0x160c4198e368133 0x146c2cf85a10ad6 0x29ac2bd409d89ee 0x1f7c04e80e709ce) (w 0xdc28a87430f32 0x2e7a066ce090032 0x274141828d09d2 0xdc28a8743019a))))) (q (q (q (q (w 0x10c43ff8e090032 0x264011801706e2 0x21c71240178dbe 0x9c4147869b0192) (w 0xfac7048a0111ce 0x14543a18a9707da 0x5c1f88019006e 0x29bc25080e48047)) (q (w 0x2bac04887b705f2 0xfb43d58271051e 0x1d0c7048a010032 0x82c33a82090a2a) (w 0x8c06180370e4e 0xfb2043c01707e2 0x32434d828f003e 0x1d0c7048a01010e))) (q (q (w 0xfc400c80370a2a 0x1c4307401f802e 0x1f741f682ef0c56 0xfc400c87070f2e) (w 0x1b7c01b872700be 0xa0c3228b9e810f 0x1e642a185770a26 0x1ffc28a87431402)) (q (w 0x19d41d185171c12 0x7c1b880870416 0x5c1f880230f5e 0x1c9c06187990fbe) (w 0x31dc67c4017806e 0xfac712858317b2 0x1f7c7048a0107da 0x1d0c00c80370f32)))) (q (q (q (w 0xfc43ff801f8a2a 0x7c00b4087802e 0x1d42ff401f8ffe 0x14543a1896f10a2) (w 0x2cba04cc019006e 0x23e204ec0050e0a 0x38ec13a80cd945a 0x1f345ea8cb90cea)) (q (w 0xdc39380c302ea 0x21c28a8743002e 0x2d1c2f885fe810f 0x14543a18019006e) (w 0x13dc043813681cb 0x39400c85830b4a 0xdc11b80170ffe 0x5c28a87430032))) (q (q (w 0x128c2b88814802f 0x13dc40d823d0a36 0x144b7809d12e2 0x29ac3ff84e7002e) (w 0x1e643ef8e0907fa 0x14543a18019006e 0x5440984017803e 0x9c40da809a803f)) (q (w 0x26471240878af6 0x21c147869b0192 0xfc454b83ed07d6 0x2acc00c85150e86) (w 0xdc39380170fee 0x2bec2ff40999c12 0xfac3ef8e250e0a 0xbcc0438283051a))))))))) (q (q (q (q (q (q (q (q (w 0x647048a9707da 0x5c01b85150e86 0x1e5c3ee8d2a81cb 0x1c1c3ee82b50e0e) (w 0x16e01b872700b6 0x14c02d88510dbd 0x1d5202dc5150e86 0x2142073c5f70b72)) (q (w 0x18a422e867500de 0x64559805b01ce 0x1d0c06180370e4e 0x5c3fb80990a2a) (w 0x1ca074c1750f9a 0x9c40d088e1017e 0x1b7c34d82b904ea 0x5c3fb8ab301d2))) (q (q (w 0x30c01b87270032 0x1ce02d85150e86 0x213405f80bd0001 0x17bc2e585df0256) (w 0x1f7439087f100e6 0xcdc34d87070f2e 0x1e643ef80e514d6 0x11b41c084691c12)) (q (w 0x39c314845d0cea 0x1c9c00c8ab300b6 0x14543a180c3006e 0x1f3400b87f70132) (w 0x607486df02ea 0x1c144b783650f21 0x4032806b0bfe 0x10c433a80e90dbe)))) (q (q (q (w 0x39c314846908ba 0x1f3428a874300b6 0x2acc00c80c302ea 0xdc39380170fee) (w 0xa3c04340018132 0x1d0c000805b8816 0x382400b80190a2a 0x12c41f984d68003)) (q (w 0x7a440489df08da 0x177c30388f510f2 0x17cc2fa849d0926 0x17ac6b68a1b0bde) (w 0xfb4177808704ea 0x1c9c55980c30f2e 0x43d783770fd2 0x16c34d87f70f9a))) (q (q (w 0xdc00c80171c12 0x1ce28a874302ea 0x1c4043c62908d9 0x1f7436f80c900be) (w 0x1c9c55987070f2e 0x1f3400087af06ee 0x382402d869b0fee 0x5d401b8019002e)) (q (w 0x39a04cc5150e86 0xfc423686291156 0x1ebc1bb809900e6 0x5c3fb8ab30002) (w 0x5d43e685150e86 0x6401b87270186 0x1a6c32086bc8003 0x40a2814b0dbe))))) (q (q (q (q (w 0x1d0c0ba87cd0186 0x202c08740018a2a 0x202c04b4017823a 0x302c0b34037820e) (w 0x266032808e80e7 0xf5c12a80fd016d 0x2c15681230242 0x3260ab81308187)) (q (w 0x1dea072c6a312e1 0x312074c24310da 0x168c46d40ed9602 0x3f62c6883081df) (w 0x1bba085c9110665 0xcc2087c0db01aa 0x6dc56241118686 0x10fc2ce41138946))) (q (q (w 0x14ba08cc5810a86 0x228452241578afa 0x62e56f827882eb 0x6d6228816908ed) (w 0x72e0ae88131a69 0x796228815508ed 0x34d20fbcc1b0ae5 0x110c2cf41f990fe)) (q (w 0x80e2cb852283fb 0x34c005800517b5 0x8de2ac8ce88447 0x13a40898545173e) (w 0x233428d857b0ae6 0x15645cf411389ee 0x322c3618ce91186 0x13dc24584e904ab)))) (q (q (q (w 0x95212ec1130946 0x13dc08984a30916 0xa7c1e68a2684ab 0xbb42a185770b42) (w 0x1d41b5832310a2 0x97434085e084f3 0x9bc507801884ff 0x28a42ca82af049e)) (q (w 0x15b41768323069a 0x8a00cc6810a86 0x2fec1478ca3141e 0x8a413f80190aee) (w 0x77c34082171396 0x9540c782790a3e 0x44c25084a304ba 0x1c4a00cc4f70916))) (q (q (w 0x85c00c85e10e0a 0x97428f82550d02 0x6627b883309ee 0x15142bb82830bc1) (w 0x28a425d40238032 0x8c2be8a031132 0x35642bb828302ea 0x128425180190a8a)) (q (w 0x6627b848b0226 0x17e4011c55d0dd1 0x13dc59080188227 0x77e50786bc8033) (w 0x8a657784e90d02 0xe3c40d8a291431 0x2ec41148d0704ab 0x301440d42298032)))))) (q (q (q (q (q (w 0x641148bb1032e 0x35dc2898a9c8453 0x143412a81750a8a 0x8a40cc819d0a8a) (w 0x5d600c8bb1071e 0x1782114c48f1a61 0x4d212acb130afa 0x2ea41338bfb02fa)) (q (w 0x375a09ac07f040a 0x13dc52180310006 0x1406c8a6284bb 0x9fe5b28a1084f3) (w 0x345fd817d0265 0x280412e827904fe 0x15dc14782830ae6 0x25cc5fd817c84bb))) (q (q (w 0x3740728b5d0d86 0x13dc40d813504ba 0xe241c78393072e 0x15f42c0857f0b06) (w 0x14642898a011a0e 0x15dc14782830ae6 0x3965d882551626 0x5d40728bb10451)) (q (w 0x2fec35840198032 0x13a43bf85730942 0x3965008ac319b2 0x390209ac56d13c9) (w 0x2ab400c80e50a72 0x2b9c09040198032 0x8a6194842e81cb 0x2bfa12acdb3055d)))) (q (q (q (w 0x261c0b3425d9a06 0x9562c1825484f3 0x9fe5d78ae7081d 0x36aa05cc3db0171) (w 0xe14235429f8526 0xb5e20a83b085ab 0x11b216ccd25111a 0x126468a42f186ee)) (q (w 0xc566f8847485fb 0x1a9a13fc16504fd 0xd0c1b3432788a2 0xcde2008aa28663) (w 0xce64f184030cb1 0x178219ecdd90ed9 0x252c00c433f8776 0xd562ac8000869b))) (q (q (w 0x6541b9c3110951 0x32fa1bac70b0aea 0x2d5a0eac32d03aa 0xca4694437d816e) (w 0x42e005810a86ff 0x11e21c0c9b1074d 0xd5a1c1c45102ca 0x154470438f80be)) (q (w 0xec60a08dfc874f 0x307a1e2c80b11d5 0x91466581bb01de 0x9c13482650476) (w 0xc4465e40ef801e 0x91466584a905c6 0xf5e13283c98476 0x2eec10b88ed0d85))))) (q (q (q (q (w 0x99411d80ef07ae 0x366a077c1d104d2 0x90c0c382451482 0x1f1c09f869487af) (w 0x32b416043db8db2 0x1b5409e833c87f3 0xfe419ec8b10d22 0xf5a1fcc13901d6)) (q (w 0x5a46a243d781be 0xf22207cae71332 0x2b2451044118376 0x160c53c4425912a) (w 0x64c63b4429889a 0xf5c371850d0867 0x10ca221c26511da 0x8bc337443391da))) (q (q (w 0x20941b883790a46 0x390413d85cb0c3e 0x16943e384e709ee 0x3442018a6b1a16) (w 0xa6405d83550ee2 0x8be50083f10946 0x10c273839d0a45 0x70c18980fb12a6)) (q (w 0x87411783988087 0x128c50085750086 0x8ec12284330d86 0xf5c007800304d2) (w 0x160c221826511da 0x10e06e82451982 0x23ca07dca4f06d1 0x30b20e1c36d08e6)))) (q (q (q (w 0xc13482070b46 0x8761eb81d1001e 0x874077858311b5 0x8761eb800f0006) (w 0xe62117c3cf0785 0x10440ff421d843a 0x8ec1228ccb01de 0x744021826904ca)) (q (w 0x31dc1eb40ef87ae 0x27a0ffc26511da 0x105c2a1857b0382 0xe7609c82df1a1e) (w 0x7fc1ce84510241 0x4e415e80dd0476 0x3c07241ff84ca 0x343c20b83dc81cb))) (q (q (w 0x12940e080e505be 0x332c1e4813911da 0xf5c11d824503fe 0x4e415e804301ba) (w 0x3441fc40e584ca 0x99447680dd01ca 0x30e22a80c281cb 0xf5c2c18c390cbd)) (q (w 0x3304021821d03ce 0x8bc2bb41ff848a 0x10346c8421d94be 0xf762018576873b) (w 0x9ee13d88cf071d 0xe3e3348c650f95 0x91466584110575 0xfe611d82650086))))))) (q (q (q (q (q (q (w 0x5da208c8ed18ed 0x302c05a8a6b0186 0x3c20881930376 0xaf415d858311da) (w 0x223421d8c3c816b 0x32b405a8403062a 0x9141fc85830576 0x7fc06e83d7001e)) (q (w 0x31da05ac26511da 0x11d444680c3894a 0x100c1ce857b112a 0x30a0bbc8ed001e) (w 0x1a433740c391da 0xabc0e283550db2 0x6ec0e089a714e6 0xe640618c0105da))) (q (q (w 0x23b400785a509fe 0x15dc2a1857b0b06 0xe760018c568187 0x2440bd81210d71) (w 0x30041af83550376 0xc51a8aa5145e 0x150c061839d01a2 0x39405d85770af6)) (q (w 0x10c05a81770b4a 0x3740ff824504ca 0x10e2c1824307ae 0xc8c1f18dc106d1) (w 0x3c0218a6b05c2 0xf5c0ff858311da 0xf5c2c18b5f04ca 0x10c1228cc08087)))) (q (q (q (w 0x236001808c8087 0x2d614684a31995 0xa3405a8bcb04e1 0x10c11d82450d86) (w 0x30e1098a60816b 0x3960d788b31841 0x19b440280eb074d 0x241c66b4177824e)) (q (w 0x14b454041b18362 0x6ee141823f0a7a 0x70a0ffc95b0af5 0x30f454641c387c6) (w 0x59c0fa821f0386 0x9c03b86e8848b 0xe7627f8ac086bf 0x9b460e81a51919))) (q (q (w 0x307470743d784e2 0x9b462c81a504ae 0x59c144856104e2 0xfe6061816687c7) (w 0x2fcc66c85450f65 0xfe40b38289034a 0x28c412b894287f3 0x23b410c8ba50823)) (q (w 0x2ff4052877f0512 0xa241fc82bb02ce 0x59a1fcc3e302ce 0x6ac388443394c2) (w 0x330c0e18073048a 0x7d43858547130e 0x23b4016826917e6 0x87c27f81670512))))) (q (q (q (q (w 0x95c1ba40738432 0x1cc5fe8c211462 0x29ea039c1670512 0xa246108a3106e6) (w 0x151463641ab82ce 0x1cc0d58bf303ea 0x13fc0b3828911da 0x14f463640738432)) (q (w 0x1d145fe8bf303ea 0x10cc10c821300e6 0x15841f183f909fe 0x1ce0b3828911da) (w 0x6ae1b7834106d9 0x70e0b382891419 0x59c14482bb04d2 0x9e40b9878a8427))) (q (q (w 0x238436a417382b6 0x2b2a10cc7cb100a 0x1b52122c57d0a72 0x1f240e3806916d6) (w 0x4e40ad87530cda 0x1b8a12bca610412 0xaee4e0867900d2 0xaea1a0c52707b9)) (q (w 0x274c122825702be 0x29841048dc71842 0x5cc0b380bb0512 0x5ce09c83990426) (w 0x2940b382890681 0x59c0b989868427 0x100c4b583ea82e7 0xd060b9825782ce)))) (q (q (q (w 0xd040b3828919e1 0x36da1b9c39902b6 0x1b5408a87b517ae 0x5cc1a0875306e6) (w 0x56c0b3828911da 0x5ac35841738732 0x5cc0ad87a50683 0x59c4c380730732)) (q (w 0x307469f8cd880e7 0xc444f841738512 0x8fc68c829f17fa 0xa242b08c8e853f) (w 0x84c6db437382ce 0x2ff41388373047e 0x2c4c0b3815b0512 0x146464e421380e6))) (q (q (w 0x9a411e823f16ea 0x29841448a0d09ee 0x29841138826847b 0x59c11e828911da) (w 0x249403983990426 0x8f61a0821380e6 0x21f44688c0919b1 0x8f61098073047a)) (q (w 0x84c11e815b0f49 0x1cc0b388e90732 0x59c64b817280e7 0x36da0b9c073073a) (w 0x56c1448a610e3e 0x5cc1cc807302ce 0x1c7c52983c882e7 0x84e1448a61098a)))))) (q (q (q (q (q (w 0x311a11ec1730db5 0x6940d48c911a0a 0x8f460e80b504d6 0x5cc0b3828911da) (w 0x30ac546417380e6 0x163c65a8403043a 0xa7c2a2854703e2 0x6a46488c470502)) (q (w 0x10c13581a517e6 0xa244768c1d07ae 0x84c0b9807302ce 0x5ce03981671582) (w 0x2ff40f8c04304e1 0xa245e542138512 0x5cc1448043084e 0xab403981670426))) (q (q (w 0x30ec03981730b46 0x13dc3d9417380e6 0x1cc31a81730532 0x311c4608a0c847b) (w 0x32cc11e8bc31922 0xa641098c7f016a 0x5cc039828911da 0xb444d5407382ce)) (q (w 0x4d20b9c1850312 0xc7c1b44135894a 0x7c60f8826a847b 0xb8c140c3b3148d) (w 0xbb453584528683 0x69c14681f086e7 0xdd627b8566834f 0x1aaa1cec42311a5)))) (q (q (q (w 0xfec6b543c98496 0x55e29c815687af 0x229200cc2990031 0x162c11443e389fe) (w 0xfe60028a4c8453 0x1392213c4ff15e9 0x1424644438b1a 0x1176228895888ab)) (q (w 0x25ba12ec15f04b9 0xb8417a4473800a 0x10362068a8685eb 0x2b2246c4f509bd) (w 0x31441e2448f89f2 0x2360c9808c878b 0x27721a0c2eb0681 0x341c53644919762))) (q (q (w 0x12765d88c1a892b 0x2432254c89317dd 0xb3424044b185c6 0xa9e09c82a6859b) (w 0x3b2240c57f098d 0xb4426a40ed89fe 0x42e2c7810a896b 0xd321bfc4fb06fd)) (q (w 0xc1ce434d8532 0x105e20b8d88873b 0x2af2182cbb10609 0xb8c1c044bb8b12) (w 0x13066838c988703 0xbd207fc56101fd 0xbac25842e585ca 0xbd62c5882885d7))))) (q (q (q (q (w 0x1202258c141108d 0x2945b0448189ea 0xdfe007837e898b 0x272263c2831a7d) (w 0xb9c1c0409d81ae 0x16e068805a8703 0xe6226ac20b00d1 0x17ac1f1c20907c6)) (q (w 0x20dc58744d78572 0x12c3db818e89b3 0x2abc1b544db934a 0x5ac23b44df901a) (w 0x59c14480e489cb 0x209c13540e5832a 0xa242b08b4f1c1e 0xc1c4f844e782ce))) (q (q (w 0x139c60e8814860f 0x9e6627827889d7 0x1a9407284c709d5 0x952072c1670512) (w 0x7c45f981af0a8a 0x15845a7843301ca 0x59c13c80e58512 0x396072816684ab)) (q (w 0x9e607282550db5 0xa243858d110821 0x84c5fe827901ca 0x2e84530421382ce) (w 0xa7c1448561169e 0x221c0b382790426 0xa245fe8271014a 0x139a109c0e502ce)))) (q (q (q (w 0x6940b3829f0186 0x221a061c2790426 0x3940618bcb1986 0x84c0d481670512) (w 0x30445f940c384f2 0x1b0470381668427 0x9543e8427981ca 0x1114554441181ca)) (q (w 0x10ac5d280d105da 0x2ccc38d8b2f1856 0xd3c14f85870776 0xa242b08b4f00e6) (w 0x3c001825502ce 0xa7e32580c30016 0x56c39582791982 0x2bf2275c0e50822))) (q (q (w 0x56c39584eb0b16 0x3302275c0e50822 0x25ac59744f581ca 0x264c17880bb07e2) (w 0x183c30385d30c3e 0x140e0b38073069e 0x2e543fa831b0f85 0x13ac27a80350a06)) (q (w 0x104413c80c30006 0x13ae039805701ca 0xd414f44f59bda 0x13ac3f384f506aa) (w 0x10440ad872b04f2 0x1b8c072867901ca 0x27d201ac27901ca 0x2dfc5e282190176)))))))) (q (q (q (q (q (w 0xd3c39584b902b6 0xc072825500e6 0xd40f881a10186 0x139a10cc1670512) (w 0x74460e81a51956 0xd40f880c30432 0xaa210cc1670512 0x39445b81d101de)) (q (w 0x1402077c0c302ce 0x12e45e286350bb2 0xd40f8821901de 0x59c1448073069e) (w 0x10ca01ac0c301ca 0x95436d8035043e 0xd60b3812901ca 0x59c01a82990fa1))) (q (q (w 0xd41448cdb02b6 0x8840e1407382ce 0x100c51840c3806a 0x89c273816704d2) (w 0x30c01a8073045a 0x39405a825681cb 0x15845a782270186 0x1cc0b382890532)) (q (w 0xd60b38a61006a 0x14ca039c20b1c31 0xed41f540b59606 0x35c0c740c381ba) (w 0x379435a40e581be 0x4a629c87ec81df 0x56e34e85570d05 0x121a0b3c1af13ad)))) (q (q (q (w 0x1de20d7c1390242 0xf542a841c3910a 0x11bc08a87368433 0x12cc3068352843f) (w 0x1b74108865a8443 0x31c08242118d96 0x5860b0861a820b 0xafa113c8230c35)) (q (w 0x31c05542558272 0x47e08f8d768157 0x95e5d88d8507cd 0x18da13ccb8719a1) (w 0x1ad2144c3d31016 0x28a45a5429f923e 0xf4e26e87e086a7 0xf5633e827d0dc1))) (q (q (w 0xbcc40d881710cd 0xe84207441189ee 0xe941c043a19a5e 0x30d44aa839517da) (w 0x15bc29a43819332 0x340438c82470612 0x1c6412383bf0c96 0x103e22886e28613)) (q (w 0x19ba219caf30731 0x20744fd44b38aba 0xb9c2a6838705c2 0x15f42d085810332) (w 0x12e60f1859f08ea 0x64c1868a950959 0x296417644ad8336 0x103470444e78336))))) (q (q (q (q (w 0x12e425684e7081b 0x11d42be85810b42 0x1032256c1e30b3e 0x66c2568c030a32) (w 0x78c2cf84750afa 0x15643c7440d9762 0x1a0422881de895b 0x41a0efc40d03c6)) (q (w 0x4212cc10d04b2 0x1adc676440d836e 0x338c3a844b988a2 0x14e40df44e799ba) (w 0x13ae5018778837f 0x1a3a27ac03512f5 0x96c27a45039bba 0x504335450d8b3a))) (q (q (w 0x6fc4d945138ed6 0x19cc0a080708a33 0x1c0c3ec879314e6 0x256c18a451b8eea) (w 0x132e2c184ca862b 0x15bc00488e703e1 0x14760cd819312b6 0x10ec239822f04ad)) (q (w 0x326c28e819b0996 0x664118854b0b36 0x263a12bc4290b06 0x152c2d282570086) (w 0x8c62c181990462 0x73c241899b0991 0x10ec214858309c6 0x177428042578996)))) (w 0x8c412b85830b4a 0x463 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,4624906907208693519405783526310024),(12,1139547611097399374),(13,133605495619790),(14,8377647825138995449960361045000223),(15,87421711728785),(17,819735405792378983),(26,1581239),(27,37887480772766443279360020708420886664),(28,12987016787981905813536),(33,1121499123834839191),(34,1049431081818857606),(36,616553988218233288327626342535),(45,136905305284761),(46,1932097572362125344),(49,14508844018487257410486286),(52,14508844018487257410486289),(56,8782530966338077492384473463119886),(57,2170443156859309945195031657848846),(60,7305734899341093560366),(67,1945608371244236832),(70,53199119357152700186869899),(76,7674777867756701311112),(77,131957033074838),(78,113261980008595),(79,534854176828936409132123234440),(85,945853788551544979),(86,1117024661265236065),(88,99516541018265),(90,75566866831512464336035991),(92,995394484165582994),(96,3772978844211688910800747525169184),(97,1094493471002517663),(98,932356186829086862),(100,106113543643286),(102,240186966941167111731060932625),(114,873798944634888330),(115,1072111387911702669827462397966),(116,864793945074458688),(117,1008893188151312417),(118,70730204160225930346872970),(119,1008893188419813409),(122,8117544761522809675927),(124,1121502421430042769),(125,75565538503802973659971723),(126,129205167079599),(127,100614307520609),(129,76472970792326687528386754),(130,6789108968389117878408),(133,1053962723153895571),(135,864778549764112448),(136,995415378242396298),(137,100065357152390),(139,16644915306),(140,139104932815061),(143,8117549279416289493023),(146,76170444157976157996908690),(148,136905641320550),(154,75264672225056010184048814),(167,1013428677374058641),(171,1139547611231699154),(173,136351656902680),(176,7969700589106529181832),(179,100617193595030),(182,106114684493969),(185,73449143448125039587704966),(186,76473745654660274002067614),(187,37221913397625977273618626792856477718),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,1116998272919207993),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,102816686727315),(211,1121499123834757255),(213,1071970524526592142),(214,7637771797866612899974),(215,1008927275696242721),(216,75566276283486781662650535),(217,132504036917312),(218,1139534415279661201),(221,1121529913046130869),(223,1139547611231617193),(225,9150593972440189042721),(229,76472970819351583290286225),(233,986391134476787871),(234,9224430507025914781835),(236,837765199746654346),(237,1053937981860438154),(238,1053944579064422538),(239,9335174021313803460781),(242,1139534415279677597),(245,8855504605810728960144),(248,1121499123901980838),(249,71335294263840300300902575),(251,9187577545777785454786),(252,76473450448213247899746464),(254,1139548160517693645),(255,75264192587205291147804856),(257,626472924403049029917168238768),(264,8855301933380122583070),(265,75264487658527835016290471),(268,1135043461982658740),(270,9187568539678109270162),(271,119859251167263),(272,32644945174223510810738702),(273,7600882812768327196816),(275,564562320288991114303527608456),(276,129207314825423),(279,1103514964244193426),(280,76473487395744588901048493),(281,7084346957107501006992),(282,8855301948225745174700),(283,98967590600819),(286,8080610766820489085070),(288,1121529913046163637),(290,9335174031211019190449),(292,8965991420966902775942),(293,711654512695713825),(294,1089971177462849682),(295,1089973376486105234),(296,1139543212648317098),(297,106115020251296),(298,12953452577),(300,7969808679346279465096),(302,1013416029702037639),(303,76473745663674069454094493),(316,67706967156870089911959585),(317,23879015370789649801011222),(319,8892357587951122882713),(320,9335079442422892658882),(322,911220587444230069240163860512),(323,133606435152011),(324,596759038582136555364144447682),(332,139104932995265),(335,1008911880117420065),(336,74960522079073560222236824),(339,8301750991282158182433),(344,869295894964707481),(346,6711361570),(349,5111746632279486936555646731157526),(353,981868285610156056),(358,9335079442422825607367),(362,12987016787981905428497),(363,123708548259985),(364,9335079445720152088721),(367,864778000343957537),(370,13490135175),(373,1121529913985999061),(376,12987016787981637378080),(378,71032730817082911062605962),(380,113263121064070),(382,13577853039091116417041),(386,995415378913509576),(387,131957033328807),(388,133606367748243),(394,5132068675007560307135258149093570),(398,1486246157188956235),(403,1139534415615410230),(407,1117012566637330529),(408,8781645588966497951942),(409,9224425999578198294666),(410,1053962173263995018),(411,76473229073770815925461186),(412,75264044999732556874711234),(414,1008911880251703329),(415,14698569910),(416,139102919499970),(422,626472924403062544563535626318),(424,12322906976431257542726),(425,42041906573282533606309253508442423490),(426,1982567),(428,123707340349585),(431,62568626568112847784632374),(433,16644964464),(434,8117553796213210529935),(441,75264044941183561890193543),(442,72846193301955953345216706),(446,37222846537035059546682126439174783120),(447,75566534722573941461344395),(448,8412728714191080497297),(449,1139534414742790297),(455,1080987069696835665),(460,1425454),(462,71938761044959085263569035),(464,75264044999724857205956753),(467,14508844000472858901004305),(472,10551830369978246414353),(476,1094498968963309715),(481,1089990970819895442),(482,8892402621749917139120),(483,36574175444396339576037408),(484,864778000343892001),(489,9187564045424129581225),(490,9150296712868308394014),(491,123709622419576),(493,1008893188150968353),(494,136905574064312),(497,932338592024764462),(508,102816619544723),(511,14295441555),(518,8412548562510545256595),(519,1013431422797717534),(520,72846193301955953278075019),(521,9335079445721964552386),(523,5050921698178590426475167734767767),(524,16779190507),(528,66801232157986431163744398),(529,8781587041620981850251),(530,626472924366137529569793138882),(531,932356186829086859),(532,1139534414541709485),(537,15772114990),(539,8412728729038447247554),(540,1121529912979316941),(544,8412710713539151020189),(545,8929282590301354418349),(553,118760746180743),(554,120410349166739),(556,105565330923584),(557,16644784218),(558,1139534414742806685),(562,7084270387666558787648),(563,80273610948663),(567,14631223386),(576,76473450479738995181469900),(577,1982691),(578,540489686490611746),(579,1008911880251736097),(580,864776900563828769),(581,132507124932816),(582,9224457533571548659885),(583,9150661521487938240609),(584,118761350349000),(586,9298280542513307295960),(587,111527207249060129654824974),(590,128107601871054),(591,1621361843598065703),(595,136355549880488),(596,9335178530960275210434),(597,136355079848104),(598,1597555),(600,34155069282441684479819793),(601,9664126992),(602,75264524628593670587252920),(603,16644980918),(604,139103322218696),(605,1094481374629412998),(608,76171514204273411415015624),(609,130305953980587),(610,14496981139),(611,9335174029557926109352),(613,139102986395821),(615,9224462037722743783594),(618,19646778751849431402987537),(619,792344193326417552523999510560),(620,71939498937244980926881927),(621,70730130314689645944914063),(623,589331095967323352176153608334),(624,1139547611231772898),(626,1013430876934512797),(627,981886983952629791),(629,9335146996965649088576),(631,1080994218401956012),(632,878307482668359705),(633,623994324130717173461563048106),(634,1116998822540869784),(641,981871590386393112),(642,113810125070481),(646,626473226892704292015623635096),(647,16175194158),(648,123709018079385),(649,8043645186436696907807),(650,1982519),(651,8892357580805304238225),(652,76473745663674070930456748),(653,1072128616654514500039738646542),(654,5050926649938599930985587766837421),(671,5111786262684194522481567974113414),(672,9335178534810646560949),(689,75566829861466423397138614),(690,102816619479187),(692,74960559017599351705911430),(713,1589867979603378208),(716,74962366951659658565591218),(724,106113543676046),(725,1058448728514674830),(730,12885893184),(731,3514655),(732,3547439),(735,111526358554691710335696904),(741,3383583),(744,136905573728409),(747,80273610948675),(750,137451504263341),(751,3383599),(752,1982646),(753,3481903),(755,34155991687194967395319822),(757,11806425149669892284448),(758,711649014735487006),(763,3547457),(764,80273610948710),(766,10671472673),(768,16779190447),(771,3383631),(776,1117015865776390177),(779,3383643),(780,3416411),(781,7969714102104837218440),(782,85771705991302),(784,76473745663674071132086466),(786,586850375942205011821372760096),(790,13318999627365622546498),(791,2398328957001978265617),(793,137450362814522),(796,16308986003),(797,5111746641952664380930695488823343),(798,1116972981198831736),(801,7158178969948368552070),(804,9335174031210079256727),(805,1917155),(806,16040878255),(807,1013428677374484683),(808,1013428676904624273),(810,1116994424628682904),(814,11678310537),(831,684627416971264024),(832,139104933011692),(844,8855121781696299016225),(866,1026942225639629000),(882,137455330025667),(883,12550848566),(884,819735405792378934),(885,76473745663681218024734920),(886,837749804301860922),(887,864771402066083904),(889,1139548160853246157),(890,869297543158374545),(891,927821796849270862),(892,981864992377716826),(893,1008886590141939808),(895,16980517099),(896,986391135013560459),(900,1116979575516569633),(902,12214992912),(903,2064613),(908,133605159788691),(910,1139548161054744749),(913,16980467919),(914,1058460275534569670),(923,12483739706),(939,109413756493959),(941,981897980947972174),(944,8929206029653954936966),(961,1080963973643624487),(977,9224457533572421099693),(979,1008927827197239452),(981,109413085282471),(982,1008911879848984609),(984,1089990970483851399),(987,14496686215),(989,1071971074416402571),(1003,8265123235304366096417),(1009,16980467758),(1015,8855491099955487432747),(1017,133055537864839),(1022,7084198277837396107289),(1025,133605361385670),(1027,864786795631353905),(1029,1026942225639678146),(1031,119859250511903),(1032,119859250970726),(1036,6420237140058287759494),(1037,8892357580805304344770),(1039,19647110820264355939139598),(1040,9150593986187708997784),(1041,1026940025743884441),(1045,1080943082252017745),(1046,8855148803293056737310),(1049,1071975472530317447),(1050,8781677113610308010119),(1051,8412670175645416308881),(1052,990879889489076371),(1053,68916594069877852527411339),(1054,1008893184392781883),(1055,1008926173902405691),(1056,86868264443963),(1058,12987016787981636935697),(1060,1491065),(1061,2031798),(1062,11142315338119512449038),(1063,1008911880251637793),(1064,12282224782),(1065,16309428459),(1066,1130536013192077488),(1068,14027399318),(1069,8892357580805304279174),(1070,837771247731761298),(1071,995401077208334400),(1072,139102919475357),(1073,136904768422041),(1074,9335178538109382574258),(1076,1013424278857834649),(1077,1085491219751624864),(1079,123705729687694),(1080,10738720921),(1081,113811198836895),(1082,1008889889078911009),(1083,7416311780993062305928),(1084,3514721),(1085,2892097),(1088,1121502422235340957),(1089,31738103154494604124217358),(1091,138548264124550),(1092,76472970819351584162988192),(1093,76472970819346635487969433),(1094,9335079445721964413122),(1095,139102919450829),(1096,19647110820272602746191886),(1097,16980590821),(1098,8412728724089973891266),(1099,137453719216323),(1101,8264961087019841667105),(1102,16644243480),(1103,120411020255379),(1104,9335079443522806939842),(1105,113810192195723),(1107,96218006151307),(1108,1139547611231617208),(1109,12282224655),(1110,614090802155988457352766619792),(1111,34155991763778151293124625),(1114,824241204979908742),(1115,96217938968715),(1116,1597590),(1117,113811198828694),(1118,136352328237120),(1119,136354475810912),(1121,1139547611231699122),(1123,7084198295981418356761),(1124,1491059),(1126,1139547611231748312),(1129,589322330480304826479157575814),(1130,995408229000396939),(1131,137451504263307),(1132,702645109115854879),(1133,9224245837999105237126),(1136,14508844000472858901004302),(1138,118761551216787),(1139,95668787273862),(1142,16711983288),(1143,1116998273120706712),(1144,75264524673627466696597649),(1145,594283158208368342341235376270),(1146,3481969),(1147,1135039063399211180),(1148,11806208971939372072977),(1149,6494024117452704669832),(1150,87421711753366),(1151,10671595673),(1152,981884780365078567),(1153,16779010243),(1154,1135037413930401964),(1155,137451504345269),(1156,450396248902615046),(1157,8781587041617827709063),(1159,133605159592083),(1160,137453114974355),(1161,932345738918355079),(1162,1058466322848465038),(1163,9224444022773874024587),(1164,1139532216458133582),(1165,12215058456),(1166,936862535503716487),(1168,932341341543014539),(1169,619041959399944847107890200714),(1171,537324012315302589081849135248),(1172,123708011438230),(1173,1085491220020134095),(1174,71939720325196013834436806),(1175,626473226929633823804744073410),(1176,1080959577744744497),(1177,1080943079768596527),(1178,136905573990505),(1180,123708951306390),(1181,8412728721340859244694),(1182,16309248202),(1183,14698373290),(1184,8412728729038447386818),(1186,1026942225169875094),(1187,1026942225169916054),(1188,936862535503896711),(1190,129207717552333),(1191,16241590296),(1192,9334926302438879215750),(1194,1026944424662892738),(1195,115462613680263),(1197,9187505493132019597506),(1198,1126006572021186719),(1199,7084387452663326171179),(1200,1026942225236975816),(1201,15200626076826045120544),(1202,137455262728411),(1203,7084382990303103352984),(1204,1121530463741739208),(1206,1085491219147604166),(1208,824256600021844102),(1209,100616052662419),(1210,8818557095910674391200),(1211,87971601719435),(1212,1914091971287842864),(1214,8892357587952331268290),(1215,9298280542513307254996),(1216,1094477526070509718),(1217,10738720903),(1218,824246703410528401),(1220,123709823721632),(1221,113811735699595),(1222,123705729622155),(1224,932333094467453067),(1225,10551893412126692392977),(1226,133605361385622),(1227,139103993290957),(1230,1058466322915647686),(1231,596759038323850605986449850528),(1233,14094508182),(1234,1053937981860438159),(1236,137453652033741),(1238,1013430876196315281),(1239,136904298872982),(1240,8855450584058294812829),(1241,76473745663674068514472104),(1242,7674741838960152158350),(1244,106115221397657),(1245,68917073730263064254103705),(1247,1139547611231781084),(1249,76473782534648069174714573),(1250,1589814654229102662),(1251,29319698112943136233275424),(1254,12323397862743259406350),(1255,100616656593031),(1256,9335142496116747673801),(1257,16309379279),(1258,113810125013131),(1260,14497235079),(1261,1071971074416656519),(1264,9187577558973133103304),(1265,136904298954960),(1266,828762948696916136),(1267,116010826260627),(1268,130307229155533),(1269,1139548159443869901),(1270,1126033512673501331),(1272,131957033336999),(1273,66498742309027761852973202),(1275,16309248150),(1276,12323397906178733899855),(1278,29319845686895725909377038),(1279,34155991763778153507848224),(1280,1121528812863414441),(1281,139104933011676),(1284,139104530211029),(1285,73450656270311162935525526),(1287,1278067),(1288,824246152782233734),(1290,87971601719431),(1293,34155991687204313848217632),(1295,14094033031),(1296,1139547611030290645),(1297,9150512881256066572303),(1299,118761349963929),(1300,9335079443521531822237),(1301,70427898814747242860322966),(1303,1089990971088339142),(1305,118760544854169),(1308,16980533486),(1309,139104530219221),(1310,824246153520504977),(1313,9187564044322335940742),(1316,139102919065757),(1317,932341339932188702),(1320,9335137988668561154249),(1322,137454725587117),(1323,8892357587952868016288),(1324,133055538405577),(1325,134156727894235),(1327,1089990971155439762),(1329,8929061901822569136274),(1330,1585386372356243488),(1331,12282232991),(1332,616566986126356214876518875309),(1333,1121521666105114818),(1335,9298280542513911234761),(1336,119853613015071),(1337,1080969473349263407),(1338,9335174031211018780839),(1339,1121523865061171353),(1342,1135044011537080521),(1343,842273746773524627),(1346,139103993299117),(1348,1121523865061089449),(1349,65288746528717261354746001),(1351,67707963330591315731873940),(1352,15772278971),(1353,14765236257),(1355,118761148833927),(1356,8892393620597372199057),(1359,87421308977176),(1362,1089990971088298185),(1363,1085481323207377038),(1365,1139547610023682256),(1368,626472622208523650349191823532),(1370,1589832797848731696),(1371,9224457533571481575594),(1372,990909026748571801),(1373,1094493470600011923),(1375,1094495120471482569),(1376,16980492475),(1377,1139547609419407541),(1379,1139548160987463861),(1382,1139548160517415093),(1384,7158178974346951868550),(1385,1121528812259319953),(1386,116009685147786),(1387,10671472775),(1389,1360181098931675150),(1390,123705729720470),(1392,74960116147105199498666038),(1395,8412728729037172129949),(1396,68917073725758914401157277),(1398,101167352160403),(1399,98967590600860),(1400,1126033512673779925),(1403,981884778284761119),(1404,981886985562406943),(1407,123705729720462),(1409,102266997989527),(1410,106114214731921),(1411,106115020038177),(1412,106114483224721),(1414,869296444452053046),(1415,1071971074416189575),(1417,16779190479),(1419,16309313743),(1420,120410617757883),(1421,1126034062295400544),(1422,100617260753031),(1424,130855844044995),(1425,8264857500385557954656),(1426,873796744135131270),(1428,75566829861463123251609746),(1429,10738720915),(1430,115462546571407),(1431,115462546571398),(1432,128106930692230),(1433,133605831172274),(1434,133605831172277),(1435,8966135553747634798738),(1436,11745353863),(1437,8597124086889448800398),(1438,16309403867),(1439,71938244391981243870298246),(1440,117111881121927),(1441,5866749245605387747352),(1442,619041959141658907628417859726),(1443,73146875099734884410867846),(1444,1130512370671730834),(1445,76473782561663619088154780),(1446,8855274904080005603375),(1448,594283158208386356740013293710),(1449,1135012669817626657),(1452,15638012054),(1453,619042866094309558079771230346),(1454,73146875099734884410867855),(1455,137451504001163),(1457,75564431532496774283444282),(1458,118761551487123),(1459,626465367288330688202999496848),(1460,139102919409821),(1462,7158165463547197513866),(1463,1126034063570583730),(1464,1008906378531954727),(1465,87421711687819),(1467,68917073725758364242411677),(1468,68917073725761113894174880),(1469,9187564047075276095689),(1470,1121521666105172172),(1471,927828394320977935),(1473,29319698112943136232964110),(1476,648580475593957425),(1477,2064566),(1478,5132066196407398601700599095820457),(1479,16107618416),(1480,10604142622),(1481,9224205302853411356818),(1482,12322934001327489499150),(1483,1121530461661241528),(1484,139103053766758),(1486,139104060407995),(1491,837768498281513018),(1493,842273197957398674),(1494,810742502202261534),(1496,1769667),(1498,16980074666),(1499,76171551124784806201073842),(1500,7084337941660231131200),(1501,1085464278964977830),(1503,6899906538516516069519),(1504,120960977551547),(1507,75567051298961999135187094),(1508,869294794446463030),(1509,76171514204273408931684519),(1510,1013422626838913172),(1511,101716973584541),(1512,1094487969216225414),(1513,102816753819818),(1514,824246152782291087),(1515,133605965389974),(1516,13355966599),(1517,62266099893245867210129542),(1518,133605360787595),(1519,16175194339),(1520,842273197957398679),(1521,1008905284121591904),(1522,136901480038553),(1524,9335110971467836547242),(1525,36574175493945280184918033),(1526,8412728724089973784721),(1528,1071986469458493610),(1530,5866767257255587995782),(1531,1013431425616298014),(1532,9187564045973885362352),(1535,12215107614),(1537,72846193360509896266252482),(1542,8929174493463661822102),(1544,134704335896755),(1545,1080981022584717456),(1553,16980467887),(1554,941344690761965702),(1556,9187347845151808798750),(1557,136903292166328),(1561,68917073743778261182726304),(1562,8412728721890614984864),(1563,1139532216457936950),(1564,15772115083),(1565,16308986039),(1566,1121529362753642697),(1567,1076475771407745158),(1568,1080994218401956011),(1569,73147797450454318183530630),(1570,73146875099735434166681735),(1572,8781582531422674206864),(1573,95662813470735),(1576,132507124932784),(1578,100615985455246),(1581,100617059295371),(1582,106115221414045),(1584,58639691477383589835980938),(1585,123708011438222),(1587,16040960227),(1588,936862533691826311),(1589,1053939631262097546),(1592,13087727775),(1593,1099011914976608434),(1594,134156727763122),(1595,9335079424828693086347),(1596,138001260134454),(1597,115462546645142),(1601,133603213631658),(1602,1139548160853246125),(1603,9335178537559559905453),(1604,8412728729038312980637),(1605,124806650757288),(1606,8412557571359201657000),(1613,16778911919),(1615,67705712670180088998838368),(1616,133605361385607),(1617,711654513233231905),(1618,2064499),(1620,9224466535821323124883),(1624,1094477526137757831),(1625,68915671629080378624761991),(1626,102816619511955),(1627,139104597409979),(1628,101167351849095),(1629,136903225057464),(1634,58034269170230913495998497),(1635,16107069552),(1636,101167352037511),(1637,9298280542513306992820),(1638,1135041812513587335),(1639,1013431426891317272),(1640,1008893188419747873),(1641,16309379247),(1642,810742502202212376),(1643,1026919682631098536),(1647,12483190842),(1650,1139534415615557826),(1651,100616052662417),(1652,98967590600806),(1653,1597596),(1655,255032272593907155633241767950),(1659,9150233644879191466009),(1661,133605361328329),(1662,1080943082251624495),(1663,106114483216529),(1668,8929061902373466005673),(1673,68917073725751215135105169),(1675,990893634995093661),(1678,87971467567251),(1679,68917073743777711762563266),(1681,75264524628598618993475744),(1686,136902151151776),(1687,75264044999732556069077149),(1689,950361788171845811),(1694,10537304097),(1697,16644833376),(1703,614076899472173896322188918918),(1705,623997044361407779714067169424),(1707,8892267487367984693384),(1711,626473226634485914227076251805),(1713,68917073739271363154796738),(1714,80273610948723),(1715,7158165463545855164550),(1721,138553096355871),(1722,837748701635272720),(1723,119859250954271),(1725,981890284366577728),(1726,981863887563644944),(1728,702640711069474863),(1733,702645114417717281),(1734,8043618165941666365471),(1740,972892981723054215),(1742,44131105699797613446176793),(1743,16644292638),(1744,1139548160517693597),(1746,7674750846159474008206),(1747,75566866831521260429058230),(1750,864793389143949343),(1751,9335178538109181444277),(1753,1026919682966642856),(1754,15033327712),(1757,16912924787),(1758,12215091315),(1759,123157517066336),(1761,7121280982050149761170),(1762,1094498969097773234),(1764,1013430876934512799),(1765,15704416362),(1766,119857371906107),(1767,76472970819346636159336608),(1769,1008926175781961824),(1770,138553096355998),(1773,711652310518341665),(1775,118761350373577),(1777,702645111263338527),(1778,711654513232846881),(1779,1126033510593151158),(1780,106114483200145),(1781,981886983012081680),(1782,1080983769819512863),(1783,8043591158639565955103),(1785,954879131560116373),(1786,12885844032),(1787,981890284365807647),(1788,16644571200),(1789,702645114417979425),(1791,113810125013127),(1792,534854175943384603354314457224),(1793,1121502421430018193),(1794,1126015917870104723),(1796,2031858),(1797,16644685902),(1798,810735904394248338),(1800,12886392896),(1802,138549136646282),(1803,972890782632960159),(1804,264946674421302480245042307086),(1806,945869183794995350),(1807,9187523499831867146419),(1809,708167595791243854139286085654),(1811,16644522042),(1813,2064632),(1815,16913236116),(1817,2031772),(1818,9150593986187239162008),(1824,16242032718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1124446897d17f1 0x180428e81df1762 0x8c464384e90e3a 0x10a42c1819b0996) (w 0x24f400d41df9876 0x95e0028bd08463 0x142a214c52514dd 0xc0617f83010b7e)) (q (w 0x15da239c4930909 0x52c35544c99b4e 0x2e4a265c67b0d6a 0x17840ab88c30152) (w 0x78463385a30caa 0x217c19b847483c3 0x1db420e87670ef6 0x14762ad872e866f))) (q (q (w 0x6c62c681cf0361 0x1d9c02580e90309 0x1074292851d0fe6 0x1c043b040e9826e) (w 0xa465a86ef13aa 0x147642880dd1876 0x31dc14685530ef1 0x1dbc3f986ef0ef6)) (q (w 0x29fc138893f0eee 0x37461d88510a3a 0x1dbc52a8c8c8a3b 0x134c6d045278b1a) (w 0xcdc2318beb02fa 0x1dd453982ed10b2 0x1dec0d989970682 0xa3414587790d0e)))) (q (q (q (w 0x4c43b3876f0a4e 0x9c4139858d095e 0x2f543328bb90732 0x6ce42880dd14fe) (w 0x9ce3b580e9055d 0x37461d87770366 0x9cc3bb41b38b1a 0x1c042c680dd1876)) (q (w 0x90c0d882b284e7 0xa413986ef033e 0x21443b7858d0366 0xdcc22281228363) (w 0x249c1e588ef016e 0x136c50f8cb90202 0x8ec0c98bd50dde 0x74c15689a50486))) (q (q (w 0x12c074876b0b1e 0x4c43bb81b10a3a 0x1dbc06e88511876 0x43c5eb40e98ece) (w 0x13aa0c9cbdd0ede 0x64c00d877b0b6a 0x26046d6419380f6 0x1b2c3b8855d0e5e)) (q (w 0xa4013876b0326 0x64c1dd8a1e8327 0x3f612480fc8327 0x134377845508b1) (w 0xeec0c9893d0452 0x30ec70841938ee2 0x64c3b581150e92 0x10ec3f641938d96))))) (q (q (q (q (w 0x1160e080448363 0x37fa0d9c0dd1179 0x74e36581c181b2 0xd409c89130679) (w 0x9ce2258ab88487 0x1dac01a811503a5 0x15403841d38e92 0x31ac04843378416)) (q (w 0x11664a482708797 0x21aa017c369005e 0xc4625384ab0622 0x1e3437e87d3066d) (w 0x144c36943378cde 0xbc01384588957 0x116613a81f0805f 0x1d4a257c34313b5))) (q (q (w 0xd1c25744db907a 0x13ae4578678895f 0x2a5a289c0051889 0x9c485451d8806) (w 0x26fc0dd81248a4f 0x1c941a28a5f0c96 0x258403d817b063e 0x276c535840b080e)) (q (w 0x255c5a08835161e 0x122c54b80df05ee 0x147401a8009000a 0x9d42c9412589ee) (w 0x23b4628824308da 0x29ac205876f0f8a 0xd40048a9707e2 0xe241b884f70a3a)))) (q (q (q (w 0x70436c4125824a 0x20ac2368629066e 0xfc454b4337824a 0x124c4ff4337866e) (w 0x18a42dc851b03da 0x29d4138448b88da 0xd424580550cf2 0x1a82245c3f106aa)) (q (w 0x146e36b86e304be 0x14b613689f11c3d 0x122c28d852f96da 0x18a42fb82b904ea) (w 0x24c4004800308da 0x101c1f881e7024a 0x30ec06f8957152e 0x14ba245c33706aa))) (q (q (w 0x146e09280090006 0x98c2d184fb16dd 0x146c02488f30ade 0x30ec092851d00f6) (w 0x101c06f895705ee 0x10c408f4049952e 0x2dc2fa887908d2 0x1413a82830572)) (q (w 0xfc45a081251262 0xd454b840b02f6 0x255c1dd80490a3a 0x1fea08fcc3b01be) (w 0x12641a289bf09d6 0x23b42ba8a6b12c2 0x101c1f8826f1822 0x20b408f802f0a5a)))))) (q (q (q (q (q (w 0x101c24583710092 0x30ec54b80df12ae 0x79c092800906aa 0x20dc11e402f866e) (w 0x1ec41aa87d514d6 0x2a5c06f82f71682 0x47e017806b0012 0x17211eca030fd9)) (q (w 0x17ac48e85f506e2 0xc17487db066a 0x25845018e2e80bb 0x274c02e8837123a) (w 0xfc420383bb016e 0x2a5c06f89571682 0x9d41478283023e 0xbc0928009000a))) (q (q (w 0x9c4109826c805f 0x17609280df12ae 0x7f208fc02f11d9 0x2f2c5a48a6b09da) (w 0x2a5c06f87b11966 0x32c40f889e50eae 0x4940048005034e 0x79c017811f00ba)) (q (w 0xcc045836c805f 0x2a5c06f82f711e6 0x13fc03e81a9040a 0x1f42019c1250a3a) (w 0xc7c1a28a5f137e 0x1441b891d0d8a 0x101c06f8b4112ae 0xbc3e28a9714d6)))) (q (q (q (w 0x2428e80330732 0x30ec02484da80bb 0xbc0028a5f0f6a 0x2a5c01983990a3a) (w 0x12602e80df12ae 0x12402ec3bb06a9 0xcc1cc802f0f8e 0xbe06f89570a3a)) (q (w 0xd5461d83bb03a5 0x37c4ab80350ee2 0x102c54b402f805e 0xbe28e802f0486) (w 0x1332019c0df12ad 0x12627d832d0f76 0x12d41e7832306e9 0x1f600788ed07ce))) (q (q (w 0x1b02045c7ab07d9 0x92c46c848705b2 0x1a8435786b7056e 0x21ec178411f8d56) (w 0x26ec23b41258bd6 0x2cf400041d388f2 0x84e030812e83fb 0x322121c2611095)) (q (w 0x278c1c740c98196 0x127c0f6424b86e2 0x142a0f6c20f0a16 0x98e10781ed05fe) (w 0x14842fc81e30819 0x192c5ef828716f6 0x15cc12d8ca10ac6 0x11042508c2b080e))))) (q (q (q (q (w 0xeec2c3878f0faa 0x96e201847a83c7 0x157415281e30d71 0x156c00082611096) (w 0x158c5ef85a483c7 0x161c1dd81e31016 0x1f54152855b0002 0x78e130855d0f1e)) (q (w 0x14ec2bb8b0318e9 0x9b640589471036 0x1fb205ac0b50aed 0x78c00d834f0032) (w 0x156c000884b0aba 0x55c3f6426f84c2 0x15742ad80010c96 0x76215bc2611096))) (q (q (w 0x2adc3d181f30092 0xf141a582b70b0a 0x9bc2038a6b0d8a 0x1e3c3ea82a504da) (w 0x6c27b884b0aba 0x156c000826103c6 0x12bc535883284db 0xade2c28ab684df)) (q (w 0x25841b580751081 0x206c13785f90822 0x13dc13683bf076a 0x40f1846f0036) (w 0x15743c787d50ab6 0x7620f1c2611096 0x1374246851f03e6 0x13dc2c282b70642)))) (q (q (q (w 0x8f400041d98712 0x98442581e30ab6 0x29412b41e38aba 0x12420f9cb290a6e) (w 0x25f41cf826d876a 0xff4136426f8806 0x377c248426d85c6 0xba631087ec856f)) (q (w 0x212c2ae878f0faa 0xbde130855b0002 0x8c401c83191389 0x17e448780c707b6) (w 0x25941778431050e 0xbdc4ca88031942 0x1ea40f983770c96 0x161c0f18b8f054a))) (q (q (w 0x156c00082610776 0x192a0f1c55d0f8e 0xeec2c385630452 0x212c15281e305d2) (w 0x4130878f0faa 0x2d20f1c55d0ab6 0x78c20189af0252 0x156c00085870776)) (q (w 0x1574130884b054a 0x6c2ae823c816b 0x156c000884b016a 0xd4c501412984c2) (w 0x1e3c3ea840707fa 0x14e42be80b50aba 0x984425855b0002 0x2c5c26440b588c6))))))) (q (q (q (q (q (q (w 0x4a415280b503c7 0x156c00085390afa 0x78a05ac2611096 0x14e405a87c70806) (w 0xa942ad80010afa 0x4a4130855d1096 0x25ca05ac55d0fda 0x54c595412982aa)) (q (w 0x7ce55a846a83c7 0xbd211ec1690701 0x1c72174c58b06fe 0x148c28f856d0b46) (w 0xfdc06642f589d2 0x11e2066c14b04fa 0x10c44fe42f7933e 0xcde217842b0632))) (q (q (w 0x16aa1a2c4c30b3d 0x74a016c02d004e 0x160c30041d382e2 0x3a601a80e88697) (w 0x22721a9c13b1325 0xed415b43558806 0xe0649584751806 0xe7e55d84110cfd)) (q (w 0x37121e2c2e30821 0xf661ec83cd18e6 0x6c27b8833073d 0x223421d844908e2) (w 0x1a4c34f81f90702 0x19ea1c0c3550d16 0x1a7c601839f88a2 0xf6e1aa868b0d26)))) (q (q (q (w 0x4542698b9d0d09 0x1a5c23f831b0442 0x120c000868f0902 0x1a541b882e70702) (w 0xe9432b867d00ae 0x1124495868d08ea 0xa041aa869f07b6 0xf6c171868b0d26)) (q (w 0x79433d42218d3e 0xd5434f82210503 0x1edc1fc88b48443 0xd54140869e8703) (w 0xe9667d84368503 0xa0634282810a05 0x161c55f84370855 0x1a2c34982810776))) (q (q (w 0x1a7a140c94f06aa 0xf6e44e894f1406 0xa041ed8ccf0035 0xe7c34f4281929e) (w 0xe7c501815a873f 0x27a425e8c4082b7 0x56c5608c830b3e 0xd5414085830442)) (q (w 0xfe433f415b873e 0xeac6118c3908a6 0x2fb42cf89e909de 0x88434586931a3e) (w 0xe7c1aa84750b06 0x2ac21edc28103be 0x167439183150a92 0x88434586931826))))) (q (q (q (q (w 0xe7c1aa84750b06 0xb9c14081df02b6 0x6d433d422187b6 0x1a0a110c3550442) (w 0x1a7c0ad82210a2a 0x8861d2801a82b7 0xa0602b89cd1325 0xd1c6a989d10755)) (q (w 0x2854595867e862b 0x4e41cfcb7306ab 0x21d4348867b1bb6 0xf6e2708000874b) (w 0x2206ca490d3d 0x4e420644119666 0x37ec4bb8354881b 0x1a4409c840d1bca))) (q (q (w 0x37a46968cd486ab 0xd54161440d9c06 0x103448384f48587 0x4e46f180eb057a) (w 0x10362c181270d22 0x1b8433b81430f9d 0x11a601a88ac886f 0x11c6225897d1a5d)) (q (w 0x7e60fc841314ad 0x33ba209c5890001 0x1543fd87ed041e 0x1206482852288ff) (w 0x2245cc1107d5 0x10ec44b448d9472 0x9161228000893f 0x1a6107813b00d1)))) (q (q (q (w 0x482257c57d0a81 0x100c24844c3887a 0x136e16882db0993 0x2060cb4d0181) (w 0x29ac5c644e190ca 0x95c00044eb91da 0x13b61d2868684af 0x52281c1490cfd)) (q (w 0x195a28ac6ef029a 0x19f209ec65b027a 0x4f609e81470282 0x7562c581d505d1) (w 0x93a1ddc3bb0001 0x161c000424f8a4a 0x8fe11f80008a37 0x228ec5310001))) (q (q (w 0x92400045218b0a 0x148e29480008493 0xf0a126c5250499 0x15f400043c38a4a) (w 0x14b629c80008a53 0x21dac3b50001 0xefc00043c18782 0x14ae2958000877f)) (q (w 0x2297c5250b21 0x24f40004247848e 0x120e29284828a63 0x2299c52512fd) (w 0x28240004535937e 0x10e621c80008a6f 0x229cc525145d 0x1a04000453b9476)))))) (q (q (q (q (q (w 0x150640180008a7b 0x29f22a1c6210001 0x149452c45458a4a 0x152638c80008a8f) (w 0x22a5c5251549 0x149461e454d95e2 0x15464e980008a9f 0x2d1a2afcb370001)) (q (w 0x2cd400045638a4a 0x15ae2928a628acf 0x2d72120c2410001 0x149424a456d8a4a) (w 0x15be5e38000892b 0x22bec6390001 0x230c0004585976e 0x162652d80008b0f))) (q (q (w 0x22c8c5251999 0x2f5c000459399f6 0x133e29284ce8b2b 0x22cbca030001) (w 0x97c00045a19152 0x169e2928e0884bf 0x22d5c5251c81 0x334c00045ad90a6)) (q (w 0x16c64fb80008b5f 0x22d9c5251a11 0xbac00045b59952 0x16ee4f6800085d7) (w 0x21dcc3b90001 0x149462145998b32 0x16fe29287f28b7b 0x22e0c5251819)))) (q (q (q (w 0x14943b045c39416 0x105e20b80008b8b 0x12da221c5250885 0x6c00044b78a4a) (w 0x171e61d80008037 0x13022e4cde70001 0x12ec00044c18a4a 0x55e0ab80008977)) (q (w 0x22e6c6e50001 0x192400045d3919a 0x176637580008bab 0x8722edc5251995) (w 0x5cc000421d8a4a 0x17862928a5e82e7 0x8ba061c0c30001 0x6ec000422f8a4a))) (q (q (w 0x17a64d980008377 0x228cc5190001 0x8c400045f192ca 0x17ce56380008463) (w 0x20dfc1bf0001 0xc240004287850e 0x9be13780008613 0x2289c5250a25)) (q (w 0x265400040fd81fa 0x7660ec80008bf7 0x2136c26d0001 0xf6400041938326) (w 0x886110800087b3 0x218ac5250629 0x169c2464001895e 0x344205848a895f))))) (q (q (q (q (w 0x122e14785d117ca 0x95a292c14b118d 0x1fc06987c70ab2 0x54c453407f98aa) (w 0x180e1dd83328bff 0x7ee0fd8e05187d 0x15742ad857d0bf1 0x2844374460b9672)) (q (w 0x2ce40fd85a48c1b 0x2efc63c80d5026e 0x182c30680d5026e 0x182e46b81fb9672) (w 0x156c0fd8c5b18f2 0x320fdc60b0826 0x60a10ac21b042a 0x60e59c88b9116e))) (q (q (w 0x200210dc5591021 0x654263460b8aa6 0x1ee42ac8528898f 0x52c1d246138b02) (w 0x185650a8c9e874b 0x26c2310c377138d 0x7e617381f91b9e 0x12da313c2e11c69)) (q (w 0x554261462b8806 0x18d661b87468c63 0x3802193c3270e71 0xc3c43b83e90146) (w 0x79444684490606 0x1ba2051c0cb1016 0x1a9c50a81e316e6 0x524363872f0cc2)))) (q (q (q (w 0xc9c09c813f0296 0x21c436341498d06 0x1ce40a481390286 0x1ba2193c6a708a2) (w 0x10240b0821305ca 0x1ccc514803f0196 0x37a458641618e7a 0x58444d872f057a)) (q (w 0x1a9c22883270cc2 0x1a9c54981390292 0x344a0b0c7470293 0x30cc272421382d2) (w 0xe3461a432782d6 0x5ac1938ae7089e 0xc9e28d842a82d7 0x1d1a1f4c4b70035))) (q (q (w 0x14d43a3440983ca 0x34bc4ad880b0692 0x1cf439981551096 0x18ac20446378812) (w 0x181c14044098c6e 0x10f400d42818b96 0x1cb42f88af68c57 0x14a422884090d8e)) (q (w 0x2e72204c7471192 0x10221c1c3830692 0x14a42cf44098dce 0x12841d18a988c6f) (w 0x3c66287868747 0x156c0a446398012 0x89e00982268293 0xa4614882970019)))))))) (q (q (q (q (q (q (q (w 0xa5e37d81430029 0x2ffa0a4c0350291 0x2fb461a4641806a 0x112422686b70d5e) (w 0x49c09c8ca301de 0x11440a4833c8c8b 0xf9a322c1270c8a 0xc4e04789b50626)) (q (w 0x13b43b684650a49 0x14962288139067a 0x78c62e8bcf1c19 0x191432081e38272) (w 0x191606a8b228c83 0x21d42ad8ce702c1 0x1144320833d0a4a 0x190635585258272))) (q (q (w 0x362c35b89550395 0x1abc265844d0c82 0x14960a4852505be 0xa7a320c1391655) (w 0xa741f446498292 0x27c16d88890516 0x65c25c84150082 0x1124292813915de)) (q (w 0x28a020c6490876 0x12e4434813905b6 0x14943248041033a 0xb6c05188688083) (w 0x4e4020819b0972 0xf22020c6490a4a 0x12e2020c0410292 0x106020852505ae)))) (q (q (q (w 0x157c20880a50b29 0x28e20486a6813f 0x18d4052c3bb064d 0x34b467f8aee8293) (w 0x1bec0a686ee832f 0x14a4449419b802a 0xa2e2028a26833b 0x1c3c0ce85590fa9)) (q (w 0xa7606f8512833b 0x19416bccc50df5 0x4743504327909e 0xfa61e183d1079a) (w 0x165c24c843103e5 0x1b7441686e30ba6 0x1741f483b506ea 0xf841f280d102f6))) (q (q (w 0x82c2f6804d05a2 0x196c0a684630732 0x1b8436c80350d96 0x9c0538a4b01fe) (w 0x134c283405d833a 0x11d42078dcc83e7 0x22542e383bb0d92 0x15640ce82d107c2)) (q (w 0xf741ea43e98db2 0x24d437043d584ea 0x8441ea85531436 0x11d41b88395027a) (w 0xf3c1e6892b0dba 0xd436583e9076a 0xed2108c3e101a2 0x20ec1ba43d59722))))) (q (q (q (q (w 0x161a1e2c19d078a 0x192c37185a104ca 0xcb41e183e9815a 0xf1410886d50656) (w 0xf8454b85ed07aa 0x105616883e5014e 0x1b6427d855907d1 0x84436a805d06de)) (q (w 0x105416883d5078a 0x29c1f08a970bda 0x20dc1b4405d87ca 0x105402e821180ca) (w 0x2a5c1f285ed07aa 0x67405382d107c2 0x167405687d080bb 0x168c1e783cd12d2))) (q (q (w 0xdbc1ca88370722 0x2a5c1688aa706d2 0x17a444343d5833a 0x15642aa863d07d3) (w 0x63407281910bf2 0x29c16883d500ca 0xf560ce83e1152e 0x13ec5f8849303e5)) (q (w 0x14220f9c2bb0fda 0x2fc41b384d306e2 0x389c426811709f6 0x238413a81f30b42) (w 0x79c49985eb1032 0x17bc2e785e311ea 0x7ce029812b0b96 0x63407282390401)))) (q (q (q (w 0x13fc03b8ad5030a 0x2a5c01a80a705a2 0x4f40f940e587c2 0x2a5c01a80bb1bee) (w 0xdd42e3839901a2 0x16843fd41f3833a 0x1a6440f836304ea 0x34405d81f30eea)) (q (w 0xd41cc8a7300a6 0xf841dd819d06ea 0xdd402e83d501ca 0x372a0f9c19d05a2) (w 0x15643ac81d5038e 0x207c22c819d0906 0x6842ac85a70ee2 0x75601a88e100c6))) (q (q (w 0x67409c8b79109d 0x29cc0f9853903aa 0xdd407283990102 0x2a5c01a82d10176) (w 0x14c02e83d507c2 0xf7435f41d5833a 0x17440f82750246 0x156401a87710176)) (q (w 0xf441e783cd0aa6 0x7ce0ea83b500a6 0x207c13a84b50b4d 0x5ec1d6811d0d56) (w 0xed4068803503e6 0xb8c17383d1079a 0x2ec1f083d503aa 0x7ce0ce805300ba)))))) (q (q (q (q (q (w 0xd9c2d384f712d1 0xed417183e103e6 0xf220f9c1d5079e 0x1aaa11cc139023a) (w 0x25b40bd811d1b02 0xe6411c81f314e6 0xf540688035084e 0x7560ea83cd07a2)) (q (w 0x9d40f9c209103d 0x4f40728d671776 0x2b540c286ef0102 0xb4405d805303aa) (w 0xf8454b8035014e 0x39602e83d501a2 0x546b382750c5d 0x1420eac0350dde))) (q (q (w 0x2a5c0ea84d5038a 0x304211cc13d05a2 0x15ec4f8826b03e2 0x9f433b85771976) (w 0x8e613a82390cae 0x171c1dd85cb1c45 0xae433785590bde 0x2ec09e82390c5e)) (q (w 0x3441f0805d014e 0x171a11cc03514e6 0x71c3a4827d8ab2 0x19943b8877300d2) (w 0xe6411c87750d0e 0xda41b780c509f6 0x2ec1ea80e5154e 0x1a6068805d006a)))) (q (q (q (w 0x1dc4062c27d1bed 0x71c08b40e5806a 0xabc60885771c4e 0xe9c13a81a104d6) (w 0x37aa0e3c62f09aa 0x39409e81c7055e 0x29cc0ea832b009e 0x13fc27d84f70732)) (q (w 0x39601a82d10b46 0x19bc195827d1bd5 0x7c42d341c7802a 0x21343ac41d58b8e) (w 0x11ca11ccdcb0ab2 0xbec3f7850b050a 0x8e41da82ed1036 0x6740c0837105a2))) (q (q (w 0xcb41948d8c8473 0xe9c0d081d50472 0x23d4317827509aa 0x173c2e585ef0bc6) (w 0x71c10580550762 0x1dc419580c4838f 0x31601a81c70dde 0x213c09e87fd02b5)) (q (w 0xdb401a80c5038f 0x34403480e50356 0x29c02e83e1152e 0x115c1be40c58176) (w 0x97c1da81ff0376 0xb446bb85591c4e 0x4543ac819d006a 0x15642c384ae8473))))) (q (q (q (q (w 0xaa411c87b90f86 0xdb44908b3b0356 0x81c13482670c96 0x2cfc195832d009e) (w 0xf8454b80e505a2 0x3440628399014e 0x31605d805d00d2 0x359c13a81f30401)) (q (w 0x2b540c286ef0102 0x71c0628053009a 0x29c16880bb01ca 0xf8454b805d006a) (w 0x3632062c06901a2 0x17e42ac85c70776 0xf8454b805d014e 0x6ae2c38d7281cb))) (q (q (w 0x6ac2a5822f12d1 0x192c2d182b309ee 0x2b342a585848357 0x2440de82a3008e) (w 0x24647784ef046a 0x2420e3c47b0679 0x13dc1ad864b0356 0x2a5c01a85a309fe)) (q (w 0xcb4195832300ca 0xf3c4b485a68123 0x20dc1cb8391076a 0x29c168809106da) (w 0x99406883e100ba 0x1a407280c500ca 0x1a4072804f033a 0x15640ea880e8123)))) (q (q (q (w 0xcbc6da40e5876a 0x2a5c07289f10af2 0xe441da83cf07c2 0xdb41ca8837072e) (w 0x194048805d05a2 0x674034832b018a 0xcbc23a8b1a81cb 0x14e4117821d079a)) (q (w 0xcbc6a141ab952e 0x15ec295813483ab 0x84c6bb41358aee 0xed4176813503aa) (w 0x2a5c16881ab0b8e 0x168c27f835b033a 0x29c191832b01ca 0x31403483e100ba))) (q (q (w 0x2a5c0488d670122 0x17605382d107c2 0x842034c42108e9 0xf9402e4091833a) (w 0x1d1c23f867880bb 0xf3408e40c58dc6 0x4d610783a681cb 0x221c12885e9094d)) (q (w 0x644176803f062e 0x6140c68189031e 0x1364211872501c2 0x17405382d1106e) (w 0xed427d83e507c2 0x50c09a41ab833a 0x1b4c33587bd1202 0x173c4bc8782826b))))))) (q (q (q (q (q (q (w 0x12ca0eac12b11c2 0x14c0ea81610286 0x68c24d85e68287 0x1b1c36c86dd0dc2) (w 0x212a0a1c0530286 0x207c37141a380ba 0x174c4278a730326 0x2e5c18682750536)) (q (w 0x1334291834905da 0x20641968917078a 0x13ec1cc808111a6 0x14c1688521076a) (w 0x63c1f44193833a 0x68c0c98077031a 0xf8405382d10176 0x67406781ab07ca))) (q (q (w 0xa441588b4a83e7 0x50c36a4201833a 0x8044278a7303aa 0x64c1b888f709a6) (w 0x133429181eb0732 0xf1403b804b06ce 0x6640c8832d122e 0x2ec02981f3032a)) (q (w 0x14841da84fb014e 0xf841f280cf0356 0x2d8a0a1c2d100ba 0x61459286f9022a) (w 0x50c1b7832d0bda 0xf9405382d1019e 0x4d20a1c52109f6 0x3ac0608dd3022a)))) (q (q (q (w 0x3061ed8ac11b3e 0x4d63e58b7102ed 0xe6407580bb0189 0x148c25f859a818b) (w 0x2ec1cc80c50182 0x206c1b781ab0a42 0xb441da83e5004e 0x1740a180e11066)) (q (w 0x67427d83e1014e 0x31627d848c8183 0x384060802d1baa 0xb6053805d0286) (w 0x2322060c2970bd9 0xb6016814380ba 0x5de364813f0d09 0x6742c5848306fd))) (q (q (w 0x6140c484d08327 0xca42c580270326 0x13ec01683bb122a 0xb61f280a705a2) (w 0x2ffa0c9c1430775 0x165c5c541ab80ba 0x1b020f5c84b03ab 0x48c0f9c84b0b2e)) (q (w 0x7ca100c05d0286 0x50c10080f10242 0x29c02e800301c2 0xc342e9884a81e3) (w 0x3ec1a382ed08ae 0x67420982d1076a 0xf84078841316be 0x1741f281430326))))) (q (q (q (q (w 0x1740c981ab043e 0xc8c6d282ec81e3 0x26e207dc0650122 0x3ea079c11b01e6) (w 0x1cda07dc19d106e 0x33c07541f3816a 0x10c40ea4201852e 0x13dc40d8526841f)) (q (w 0xfcc3164211833a 0x258c422830103da 0x1f4c3c68cfd1056 0x18b20f6c61f0f8e) (w 0x98c39d8731086a 0x157416a83f507e6 0x7b409a8845070a 0x178c30f8211171e))) (q (q (w 0x4ac2e785cb11ea 0x2124237870d00aa 0x33c07683991236 0x2ec1008113004e) (w 0xf9402e80a705a2 0x3c40d5802d0326 0xaca09ac143076a 0x15744b48af90a56)) (q (w 0x45431941ed9096 0xcd417081ed0f72 0x247463483cb0b46 0x8401384d90422) (w 0xb40c983e100ba 0x4d441b80f10356 0x6740a183b505a2 0x45425d86ec8043)))) (q (q (q (w 0x64c05380210df2 0x50c16880f10356 0x9c233835e8043 0xdb2016c05d014e) (w 0x13fc01680ed1ac6 0x67401083e505a2 0xecc44a8068805b 0xcd2034c19d05a2)) (q (w 0xed2076c3690c9e 0x4d644a80f19192 0x674168806901da 0x2041ca814e81db) (w 0xb4076802701c2 0xf941f0805d014e 0x3f4376402d8042 0xf3408a80810786))) (q (q (w 0x1be461a847502de 0xf941f0899d0e4a 0x9c2f6805d01c2 0xb440538021005a) (w 0x2fa427940ed833a 0xe4c1c3835d0102 0x63c0c480ed072a 0x29c1688027030a)) (q (w 0x20601684fb0042 0x13ec040813506d9 0xf9402e82d1005a 0x2252016c19d0042) (w 0x5c40e9847b079a 0x139a040c19d05a2 0x105c2958bf7055a 0xf342e881930786)))))) (q (q (q (q (q (w 0x11d42d1816501ee 0x3841f2839d08f6 0x29c02e802d0006 0x3b60d183e10042) (w 0xf3410e80f708ed 0x3b444a83b3076a 0x841f082d10346 0x174016800301c2)) (q (w 0x12da076c19d014e 0xf3c23b80f70ba2 0xe3444a8961076a 0x13fc03b842706da) (w 0xb400180e101da 0x1741f083e50042 0x860ce80a705a2 0xb60ce82d10269))) (q (q (w 0x161c0df89670ba9 0xf0c1a1845f1096 0xf341b480690c96 0x11d40af8155025a) (w 0x32c1f083e508f6 0x1760168021014e 0xf9423d812d06d9 0xb402e84fb07c2)) (q (w 0xb601080dd0042 0x8202ec5970fa1 0x10c402e406981ba 0x185c20f855b0486) (w 0x1761d784d70bde 0x1f2c1e28dbf0769 0xcac02787b500ba 0x1a4413b83e50c8a)))) (q (q (q (w 0x8416887390eda 0x17618c8069005a 0x3b61b6804d08cd 0x206c1e883cd1c5d) (w 0xf841f2801901da 0x29c168834f01b6 0x67412184f70042 0x2b8400c874681db)) (q (w 0xf8a07bc87908da 0x3dc2fa82b911f2 0xdb41b883970cc2 0xf943748075009e) (w 0x29c1a780db07c2 0x3b427b80690042 0x9dc33f40ed80ba 0xf942bb807d0dd2))) (q (q (w 0x9d40c580db07c2 0x1a401080a701da 0x6cc00c877a80fb 0x1f4010834f07c2) (w 0x1a4053811280fb 0x3de01080ed81b6 0x10c426985351715 0x185c47a841f0a12)) (q (w 0x2324425861f0c46 0x3f4107846a81fb 0x212c3868807070a 0x1e9c0ea40fd9192) (w 0x3f4464884b16e6 0x23241da82ed035a 0xc8c027846f171e 0x36c07b80750656))))) (q (q (q (q (w 0xb401083af05a2 0x1f402e831900d2 0x1a419f404f833a 0x1f60f986e880bb) (w 0xbb40a987a703d5 0x44c03a83230266 0xb405382d10a72 0xf941f080db00d2)) (q (w 0x674010804f00ba 0x84065806901e2 0x14640f08cb6805b 0x67429685a10482) (w 0x2e2c2d0858710ba 0x13ec325884b0196 0x1a4053807506de 0x8401683e507c2))) (q (q (w 0x2322016c02101da 0x228a016c02d00d2 0x8407b802d0272 0xb60b180f28043) (w 0x382027c0750b51 0xb601a8003005a 0x2f8202ec3c30035 0x23540904069806a)) (q (w 0x3b60ce823c814f 0x63a078c4a310c5 0x172079c0cf1762 0xbb207bc2e7088a) (w 0x67442d40fd833a 0x4b60ce888a8227 0x24ea09ac19d1045 0x6744504143833a)))) (q (q (q (w 0x54e0ce8894829f 0x25f20b1c19d12a9 0x6744f0416f833a 0x62e0ce895a82e3) (w 0x32008c19d0021 0x674003400d833a 0x64e0ce8a6a800f 0x295a0d1c19d125d)) (q (w 0x6742a141ab833a 0x6ce0ce880a835b 0x2ba20e9c19d0881 0x67451441d5833a) (w 0x7ae0ce8b4483c3 0x2fb2081c19d0205 0x67460141ed833a 0x83e0ce881a8403))) (q (q (w 0x32ca108c19d16f9 0x6744a24213833a 0x8be0ce825e843f 0x335a11ac19d1a5d) (w 0x67463b4239833a 0x9060ce85c2847b 0x3222128c19d0599 0x6746e7425f833a)) (q (w 0x99e0ce8ae684c7 0xda134c19d0a2d 0x67400b4037833a 0x72e0ce81ca802f) (w 0x30d2135c19d04fd 0x67416c4277833a 0x9fe0ce8db284fb 0x20da142c19d0671))))))))) (q (q (q (q (q (q (q (q (w 0x6741a64291833a 0xace0ce84248563 0xdca15dc19d09bd 0x6746af42cd833a) (w 0xa260ce828885ab 0xe820ffc19d03fd 0x67413742d9833a 0xba60ce82e884df)) (q (w 0x882176c19d1a45 0x6742384221833a 0x8560ce821485f7 0x5aa0fcc19d03f1) (w 0x6745bb416b833a 0x89e0ce82268603 0x250204fc19d013d 0x84c0f8419d833a))) (q (q (w 0x842109c1990506 0x4543c042118646 0xc5e08a86cc861b 0x1ab2194c55d0f19) (w 0xf04114432f888e 0xca42e387308453 0xce629a879e866b 0x68a19fc5970f35)) (q (w 0xcbc21541a3887e 0xcbe1dd851b0f3e 0x6a1a1c0dd0b61 0x15543cd85971626) (w 0x1e7c3c6832f0a52 0xa445a88338869b 0xb141b582bb02a6 0xc5a15dc77d069a)))) (q (q (q (w 0x1d2c197878100ea 0xc5a19cc77d066a 0xca439883fd0186 0xcbc3c083350e96) (w 0xefc270879e8187 0xbc19c85d7048e 0x1df429083290e62 0x175c0c98548862f)) (q (w 0xc5c15d832d0642 0x1cc401782c509f6 0x30e061877d0652 0x45415dc8510d99) (w 0x30c18485d70672 0xcbc3c083350e96 0x1df41948731005e 0x1e6c2aa878c8187))) (q (q (w 0xcbc18640c38186 0x1cc415d83350e96 0x55453342bb8652 0x45436686ad058b) (w 0xcd43a5832f0f02 0xcfa186c3290e62 0x1a241d2862107ee 0xc343c2879f11fe)) (q (w 0x45421886cd0d5a 0xd5c3048619083e 0x1d2c06182bb00a6 0x1e041a68793066a) (w 0xb2c16482c7065e 0xca439880350eca 0x30c2ac878c8187 0x84c0d382388187))))) (q (q (q (q (w 0x11e413583aa8473 0x262413e812d0706 0x14842d2412d88a2 0xaee0f689e284d7) (w 0x37e4163c01b0b2d 0x1dec6fa841d069e 0xb2e0d380068593 0x36c033c067026d)) (q (w 0x17b459f8c4a861b 0x4f218bc0530dee 0xca619e82df01da 0x1b2a196c15119cd) (w 0x4f434386650276 0x1b3c278868a827b 0xcd60098638865f 0x2c0028a3d17b5))) (q (q (w 0x26b40b1433981a6 0x1f440768678867f 0x1b8c360813f0276 0x84c165413b8f42) (w 0x10442dd81868597 0x15642ae851b0292 0xd5e2cb87fa869b 0x59430d81bd0211)) (q (w 0x87a0b2c0af080a 0x154418441bd818e 0xd6e6638b8f043f 0x1d0466380d304ad) (w 0x15f205ac35b016a 0xd6e05a875d0ab6 0x22445398a3d0d75 0x159407482750342)))) (q (q (q (w 0xd6c3a08035033e 0x4dc1cc813900a6 0x1d7406a81fb1656 0x113423c40b5816a) (w 0x14a427040e984ee 0x2ae1df80aa833f 0x1c21adc0c31211 0x30c00e40718186)) (q (w 0x30e06d8928803b 0x7ca1aec581093d 0xd7413e41f384c2 0xb6005802c86bb) (w 0x370a1afc4630749 0x136c1424369806a 0xbb617d82ec850b 0xaca17dc0351a9d))) (q (q (w 0xe4c13742b38726 0xdae0058e0c84df 0x198a1b6c32b0a61 0x32941b6436f870a) (w 0x10bc010856286e7 0xcac00580030b46 0x21641b3437586da 0x1dc27f81ea86cf)) (q (w 0xfb40c985a680ef 0x223c1a0802104a2 0xdb4195800f1632 0xdd41b341eb86e6) (w 0xd04010814f04a2 0xcac007842f085a 0x1dc0f583730b02 0xcac00783730b02)))))) (q (q (q (q (q (w 0x1dc464853080ef 0x156c0b040778656 0x946464809e83d7 0xe2426e804903b1) (w 0x125c441850a8093 0x34c10f825683b3 0x174c0df809a8657 0x7a44af8772837f)) (q (w 0x17dc2dc82750572 0x126424986290aea 0x520f4c9ff08da 0x51436443418a06) (w 0xddc19b41458e92 0x2ec420280e086cf 0x5cc011436d9172 0x17e42ac85f90047))) (q (q (w 0xdce25c878682e7 0x1e840ab859f091e 0xdd616885a305b6 0x15543ce8157110d) (w 0x35941ba85c886fb 0x62427e84f91882 0x5cc2d1818505ba 0x167c056837286eb)) (q (w 0x6242e487a102ae 0x12f42ac82d105b6 0x5cc1ba81dd16b6 0x61416781890b46) (w 0x248c0ee41738bf2 0x148420981dc86e7 0x774011837283bb 0x61416781891aca)))) (q (q (q (w 0x1e72011c1730bf2 0xb4416d85550992 0x35941be41738bf2 0x6142fc82d10312) (w 0xbc417f848483bb 0x9d42f542db8c3e 0xb6e16d850a85e3 0x149462e8d1709e9)) (q (w 0x90c0b042ff8272 0x37a46144373806a 0xdd66f282bd01d6 0x4e41b980f9032d) (w 0xdac1a040f983c6 0x65a0f1c5bf032f 0x37ec4408b2b1306 0xdd41b9813901f2))) (q (q (w 0x118c09c813f06e6 0x19f423182c281f3 0x103434f413f81f2 0x3e433e813f02ee) (w 0xbfc34f413f88c6 0x5dc44081e282ef 0x17f4595846306aa 0x3e433d8139073e)) (q (w 0x1edc0cb4177827e 0x4e41cf85fd1656 0x3e409f867b1102 0x13c03d8340832f) (w 0x65c1fe89f2809f 0xd540bb801b1102 0x2cac2fe804f08c6 0x4fc09c867b073e))))) (q (q (q (q (w 0x14a4286407b81f2 0x6c03d869f18ba 0xe7c2fe8177009e 0xd5409f867b1656) (w 0x13e09c846301f2 0x185203dc15b0d21 0x2f3c1b540f99656 0x4e462e81310c8a)) (q (w 0x4fe02786b5009e 0x100c2cc80890581 0x6c6e4847907c2 0x28540c4855b00de) (w 0x27a044c0d506d2 0x624044809f8ab6 0x584494813301aa 0x4e450a813f006a))) (q (q (w 0x8c5da88868113 0x22450a8b2b03ce 0x8e09f898d0272 0x3724044c4030485) (w 0x4cc03a804d0462 0x4e401a8161027e 0x5de12f812080eb 0xd40b0855b00e9)) (q (w 0xa24116831080eb 0x6ac17b84010806 0x65e1c9886b09ee 0x78e1c382630d81) (w 0x4e40f180e90d81 0x30c04140e9827e 0x79c09f80e918c6 0x1abc03ac0750046)))) (q (q (q (w 0x3a617f87a08187 0x100c07485990579 0xda416982d11762 0x3a609f81391656) (w 0x18ac0b7831508d1 0x5dc272847b0896 0x4e406180e902d6 0x30e01181e7027e)) (q (w 0xd4074c55702c1 0x12c5e9836a83c7 0x9740b582bd0106 0x4fc09c807515fe) (w 0x8e061802303ce 0x1d616e83d71761 0x8e09f81e30046 0xd40b0855700e9))) (q (q (w 0x64427a40c3827e 0x17fc59584031672 0x79459c888683c7 0x78e59585ff03c6) (w 0x78c11085250d81 0x11ec01183990186 0x21cc09f8dc90272 0x22401183990272)) (q (w 0x8e09f803502c2 0x2400980e11171 0x1f42044c03501da 0x22fc3c38293045e) (w 0x8940448be30ab6 0xd40b082550456 0x1942044c023009e 0xcfc23b40c38802))))))) (q (q (q (q (q (q (w 0x384672813a81c3 0x3bc06181390d5e 0x8c027807b0112 0x1ec228813a8113) (w 0x2240758ca3009e 0x33dc37040c38046 0x30c23b84030aae 0x1ec011808901d6)) (q (w 0xd40b08139009e 0x99c2a3862a8047 0x10f423d816b009f 0x11443d0840508ee) (w 0x1b0203dc40508ee 0x1ec20284770082 0xda2020c1390046 0x31c1ec85a50826))) (q (q (w 0x9040a9808112ea 0x101423d84770442 0x8c03d8ceb0082 0xb40c640418272) (w 0x2c14011407b819e 0x2260b680228103 0x1bd204bc1b3012d 0x582061c0230272)) (q (w 0x37bc6458035013e 0x30c0588ba7175a 0x89404081390046 0x4e458440818112) (w 0x2040118b0515de 0x9e4040c023160e 0x1b3a044c0230082 0x240078013052e)))) (q (q (q (w 0x20469e8cd0813f 0x3406040c38082 0x1ec51540c1800e 0x1ee2058a770536) (w 0x4341f680250089 0x9401680f2804b 0xa6c53b807b0182 0x22404f81390816)) (q (w 0x334401180c3015e 0x10da012c0410102 0x20401a81610aae 0x8c06480250082) (w 0x9609c89828047 0xfba016c0f70241 0x1f1a020c3ed0bc2 0x1163b8866f029a))) (q (q (w 0x23a03dc1390261 0x20609c803b0f6e 0x4e4040847b109d 0x4e40e380250046) (w 0x287a040c0250046 0x23c002806b005a 0x2409a81390076 0x204202884f090e)) (q (w 0x1d4a016c023004a 0x5dc16f406b828a 0x4e4040802d067a 0xb601280090046) (w 0xf24202826708ed 0x8c09c813d109e 0xb418780250012 0x22607682de8103))))) (q (q (q (q (w 0x8c040803b067a 0x4ea01dc0250012 0x56c0f683fb03f2 0x8c09c82df027a) (w 0x20601680250012 0x81410381b704fd 0x99c02e8d98813f 0x2cc0a98477087a)) (q (w 0x41c0168009000a 0x4e40408405019e 0x2e423b40c18076 0x101412c81070182) (w 0x1409c8081019e 0x8c0d740818076 0x3f407b80250102 0xa4400282e513b2))) (q (q (w 0x4e406781070166 0x213c243833d0076 0x2401180250102 0x6cc0d7403b805a) (w 0x9401d802d0012 0x1f42012c0230102 0x4e4524802d96a6 0x2a4a01dc023090e)) (q (w 0x1b02040c03b087a 0x20416f83c906ba 0x187201dc03b0046 0x20609c8b2b004a) (w 0x20443889771b15 0x130c01186ab0272 0x2a7c47e40818272 0x1bec377814b09da)))) (q (q (q (w 0x4e459580250046 0x1eb205cc03b0102 0x2e447f813912ee 0x2e601d80810046) (w 0xa7c0658bf5025d 0x9401180b90996 0xec04081391656 0x132c065807a8077)) (q (w 0x4e407c40818046 0xd7c08740b98102 0x2e403d80230196 0x11a03dc08116e6) (w 0x24e04780930372 0x2e645c89a301f9 0x116011855d0089 0x1bec022897302c1))) (q (q (w 0x1eb40658991004a 0x1452022c1390046 0x4e44c880451656 0x8c3d680cb004a) (w 0x94320819a808b 0x2c2e240c18046 0x94022801b0182 0x48401187ad0196)) (q (w 0x20409c807b0076 0xc040278476808b 0x51c5a1404f82c6 0x1d9c33388b90516) (w 0x9401182d1001e 0x21641e680fc80f7 0x13c24480cb0516 0x1ec0b184770046)))))) (q (q (q (q (q (w 0x4e413b404f8272 0x113c0bb847c8103 0x8c24440c18272 0x4e4067c8710187) (w 0x384060808081c3 0x206070845d0f42 0x4e4090844f009d 0xec09c80cf0102)) (q (w 0x4e423d404f808a 0x187422e88868103 0x24a060c0250c82 0x35447240cf8802) (w 0x940f681cb110e 0x261407440e19762 0x3840b183d70026 0x11409c80c10736))) (q (q (w 0x2dcc36040c1809e 0x3c1cd81630396 0x386022804f0182 0x9428880cf08f5) (w 0x304070813900c2 0x4ea022c045009e 0x8c16f815b036a 0xe6c0078163008a)) (q (w 0x7b409c8272809f 0x8c08f800f009e 0x8c08f404f808a 0x2d942b44061808a) (w 0x4e40f6816305b2 0x3061cd80250046 0x30419784051761 0x4c1b640c18046)))) (q (q (q (w 0x184060802501da 0x3092027c045009e 0x4e4063861b02ca 0x1bba060c405004a) (w 0x33e2f680150282 0xec25581411ae9 0x3860118045009e 0x4e4070840f08ed)) (q (w 0x13c09e83c9080a 0xec6bd8023008a 0xf0a027c023008a 0x38617383471072) (w 0x3a6181802505f1 0x38431b80230059 0x6cc243813907de 0x8c19e81350692))) (q (q (w 0x121c01d813901ea 0x13c19e81b301d2 0xf9a070c023008a 0x6ba072c13901ca) (w 0xcd407083e700ba 0x3a40118045009e 0x2cc07240eb8076 0xcd4070848701d6)) (q (w 0x114027833d01d2 0x31c1f640e58046 0xcf407480e101ca 0x8c022804f066a) (w 0x1b2c01d8df6809f 0xb2070c0450046 0x20f401187091442 0xe5c148813501c2))))) (q (q (q (q (w 0x1ac3eb83350716 0xec011833d109e 0x2ae2035c04f008a 0x33c007815304ce) (w 0xe3409e83c90182 0x4e4027806b072a 0x13e02280250046 0x4e409e8511109d)) (q (w 0x13c040406b8046 0xb60f0802c8103 0x1842070c3bf07d5 0x20601180450102) (w 0x20420280230c21 0xcbc0444081808a 0x8c0358081067a 0xb2035c04f008a))) (q (q (w 0xcf409c8099007e 0xb619a884f090e 0xb416b80c701c1 0xcf420580250036) (w 0x206011813904b6 0x42447882950021 0x102c06380af07fe 0x22401682d68113)) (q (w 0x78426084f715a6 0x213c24380250a9e 0x96c19e840b066a 0xb604080230272) (w 0x89c2e280d103d5 0xb418282e1007e 0x213c24380250102 0x4e412d833d0816)))) (q (q (q (w 0x121c01d81210046 0x11409c804f04b6 0x15aa016c06b0046 0x28cc147857b060e) (w 0x3b409e403b81a2 0x13e197804585be 0xfc2c9804d011d 0x26a40de81d305ae)) (q (w 0x4e41dd80a50a62 0x213c243833d004a 0xb42098023066a 0x92405780aa807f) (w 0xcf4016802505ae 0x1ae0118335090e 0xc9c040c01b035d 0x2c01f802500a2))) (q (q (w 0x202044c02300d6 0x6dc00b80b30522 0x3401e88fb011e 0xfc19a81cd0096) (w 0x121c035884f0162 0x4e40168023067a 0x26617980fc8103 0x29c00d80b301f6)) (q (w 0x22402681210236 0x4e401f806b0102 0xcd44278487067a 0x154c0e1403f8046) (w 0x3441e183eb0816 0x46c0598bab127e 0x66468e82d7039a 0xcf401680250272)))))))) (q (q (q (q (q (q (q (w 0x1ae01f8023090e 0x3445458167012d 0xb405881211756 0x2a2a040c03d0272) (w 0x204427408981a2 0x2c4006800b066a 0x4e4011833d090e 0x2240f5408180d6)) (q (w 0x213c19e81390616 0x6ba01fc03f0046 0x2cc01f80fd068e 0x23ec04781b7002e) (w 0x3401e80810096 0x121c19e81390162 0x1ac0118335109e 0x4140db8036802f))) (q (q (w 0x2c408e8011007a 0x5c16b80c7015e 0x121c19e80250272 0x1ac0118335109e) (w 0xffc0f6847a802f 0x221c2028bb10272 0x10140128bb104fa 0x11ea01ec017006f)) (q (w 0xf41e480cf0182 0x940118139080a 0x5c011804f002e 0x5c0718044807b) (w 0xfe011803d001e 0x5c01e800f01d9 0x3c13e877a808b 0x8c01f815b007a)))) (q (q (q (w 0x4b43bd404f802e 0xfc0ad804f0792 0x5c01680230272 0x19e201fc03d001e) (w 0x1b043718141008a 0x9f41e44045807e 0x8c09c8329025a 0xf40078017005a)) (q (w 0x48200bc045007e 0x32c061855b0c56 0x4c406e8161131a 0x335201ec0170272) (w 0x6340c7814710de 0x1ec00a80830322 0x5c59586ef03f6 0x940118139005a))) (q (q (w 0xfe5da8e14802b 0x5401b82a715ba 0x8c01e86ef03ba 0x5c09c8b2b004a) (w 0x367454f4015805a 0x228c3778add0a0a 0x4e400b8b2b002a 0x228c30e80250046)) (q (w 0x5c5958025002a 0x52c23240158272 0x23fc27687ad01f2 0x8c00b801500c2) (w 0x77401f40158272 0x7c06d81511656 0x285403e401796e6 0xcb40a88b2b16e6))))) (q (q (q (q (w 0xbbc1f64017802e 0xc4c049401f87e2 0x9610b83988047 0xe62016c5dd0731) (w 0x91415f40378392 0xb3c0ee84d0807b 0x5fc0f7403f8026 0x45471340458302)) (q (w 0xcc4496404f88b6 0x2c841cb8c4880c3 0x1ee1bb82da80d7 0x1ea03ec5af0731) (w 0x111c2f8407b8c7e 0x144c1cc40818a36 0x23e2bf89c28113 0x1afa049c29d0159))) (q (q (w 0x1ae2040c8010102 0x15541dd87ed10c2 0x13e2d3804f0102 0x2c74138823f013d) (w 0x20606f84fd0352 0xeec01981870821 0x1c2019c3b900ee 0x337a022c5b9008a)) (q (w 0xa0c5764071822a 0x4541638762812f 0x1ee2038c04f00e2 0x95a04fc0710ab2) (w 0xb1c3e140a581ae 0x1c60278071013e 0x80a04fc9190b2d 0x29e0a784070942)))) (q (q (q (w 0xb52055c447141d 0x15642c086b90232 0x2b0c6428ce8815b 0x156405684071402) (w 0x2ae02780ab0b02 0x2b61d983fd0921 0x3292057c4070851 0x1ae2055c0710156)) (q (w 0x37cc5cc85590246 0xcdc12783b317ca 0x331c1bb8581098e 0x11542ac87ed0ab2) (w 0x2ce14685b28163 0x2341d98df3151d 0x854006842b17ca 0x16042638b99049e))) (q (q (w 0x2cc2ac829d0bf2 0x14c02b866f0fda 0x115402781270162 0x15e055855900e2) (w 0x181401c833b0639 0x74314884d172a 0x1ec02285df0c0e 0x15c1cc805f041a)) (q (w 0x156466387d30dfa 0x337c20e804f0ac2 0x12b42d580710156 0x55c611864a803b) (w 0x18041b387fa8073 0x1c41dd80390a36 0xc5a02bc04f003a 0x30aa046c4fd050e)))))) (q (q (q (q (q (w 0x23432584111606 0x26a423081d301be 0x29428d842b0b62 0x15c1dd803904da) (w 0x1c400e804f024e 0x1c400e851b1206 0x14b40d681f680af 0xbbc2a0408d8776)) (q (w 0xc6405d819304f6 0x146c21785b11352 0x15c1cc89030776 0x1c400e851b009e) (w 0x1ecc04f804e80af 0x76038801d00ae 0x2343e840579b6a 0x13c00e80570f0e))) (q (q (w 0x120c128405780e2 0xeaa04fc05700e2 0x2322055c4791312 0x52457c40b1806a) (w 0x30601a81f30162 0xfe004800f007d 0x161c0ab80a906d1 0x30e24687468153)) (q (w 0x14f2063c5bf15ad 0x13d2054c0a918ce 0x1692065c00110e2 0x1d1c01a884b0152) (w 0xd40f980b10a42 0x1b1c01e80ca8153 0xd43a380350182 0xd414c884a807b)))) (q (q (q (w 0x2a40588747007a 0x55a01ec03503e6 0xe62054c5871a66 0x79c04140cb834a) (w 0x33e0f381da8107 0xe62068c1d10731 0x7d41cc406d80da 0x2160f3808481af)) (q (w 0xe6206dc1e70a01 0x79c47340e189fe 0x396326839881c7 0x25c2074c1e70ac5) (w 0x79c2b640eb83ce 0x3ce45d839881df 0x290a07acc610731 0x326c1cc40f783ce))) (q (q (w 0x3ee0f385b481f3 0x16f2082c1e707f1 0x79c174410783ce 0x43645383988213) (w 0xe62087cc5b0731 0x236c1cc4115916e 0x46e0f3865c8233 0x8ca08ec6010731)) (q (w 0x79c04e411f83ce 0x4860f38222813b 0xe62045c1e70115 0xd2c1cc41279672) (w 0x4be0f38380825b 0xe6209ac6430731 0x1fc1cc41398306 0x4ee0f3833880ff))))) (q (q (q (q (w 0x1aa049c0930731 0x2cc1cc406b83ce 0xe601c83988167 0xe6209ec29d0731) (w 0x405440818102 0xfe169803e8003 0x1542054c05903b1 0x2f2401e413f9192)) (q (w 0x30401a81f30d8e 0x30600d81aa807b 0x5062cb808d0035 0x153c0c98a2101f9) (w 0x51e0848dd4828b 0x13020a5c16905b1 0x100c12d84770a8a 0x10a405680fc829b))) (q (q (w 0xf46bd40ad8326 0x54e6728474829f 0xf9a0b0c2e30345 0x184c0c981610132) (w 0xc7c0814099883a 0x37da04cc09905c2 0x189429e4103807a 0x1b7436881618b2e)) (q (w 0x2aa0b2c6cb0daa 0x2ae228845d13d6 0x29a20b4c15505d9 0x3ca012c50f004a) (w 0x7cc3a340f381ba 0x5b60278d9e82d7 0x3842d285810435 0x5de46480f3194a)))) (q (q (q (w 0x1d1c0bb80e10919 0x7f46ea417f83e6 0x3860bb80e1091a 0x38607080f302fd) (w 0x54a051c1f30145 0x1d4201854f0566 0x2d9407e40758ac2 0x3aa079c0af0326)) (q (w 0x1832069c0d3048e 0x87c0a9c0dd13aa 0x169c0b681f302ef 0x212c0b681c11096) (w 0x120c0848af882ff 0x154407081f30d8e 0x192c46480008303 0x6040f9874702fe))) (q (q (w 0x13dc46480c28303 0x6060c080c383e6 0x15fc047803f0289 0x120c08484fb02fe) (w 0x120c0a3408f81c2 0x314047c08f01c2 0x1dc114853e818b 0x148401f817f005e)) (q (w 0x3140c08dd509f6 0xef42fc403f811e 0x1dc01785590132 0x23e652818102fe) (w 0x4c44385811205 0x6040178077011e 0x1564407408f82fe 0x2e44047c08f0133))))))) (q (q (w 0x14a42a68a20818b 0x17e4481834c8213 0xbc03b851b0772 0x192c0a3c17f0302) (w 0x40c0c1c0c5007e 0x7a4048836e8207 0x6fc1f883df0422 0x14b40ab81090042)) (w 0x1d3432580e1007a 0x1d6418486ed0eba 0x8343b1817f005e 0x63e070875d0ea6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626472924366164551715769466994),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,33),(11,10671595665),(12,1139547611097399374),(13,121510666289266),(14,4543769840549462106147125551431711),(15,10067058759),(16,14161666199),(17,63476280095962207840485510),(18,75264524556531677361709102),(22,137451504246830),(23,136903090692231),(25,8338914723447585562738),(26,1581239),(27,102815948431406),(28,1139547609016188974),(29,616566683083127464639046238323),(30,1581242),(31,1080993117078241438),(32,981893580485443699),(33,1121499123834839191),(34,130869909538296972857040910),(36,75566756115017577067397234),(39,16644522015),(43,554659404363948011002140033055),(45,136905305284761),(46,8154442781860782784658),(48,71939720338712310341820614),(49,14508844018487257410486286),(51,87421241925767),(52,869297544500691095),(53,8892402614051859054639),(54,87420906364974),(56,119860593377311),(57,2170443156859309945195031657848846),(58,9335174021313937924211),(59,14698537099),(60,7305734899341093560366),(61,8356649896469834682729152039370784),(62,15771516974),(63,8264965591174728122414),(64,8670793951449684262958),(65,7600707155339020124207),(66,7600770205733803311151),(67,1945608371244236832),(68,6863013036624194723886),(69,972869889697169455),(70,9335174018014597628018),(71,932347388051218463),(72,64080706301457851414093963),(73,74962256091032533139726382),(75,136901480063123),(76,119859250618399),(77,131957033074838),(78,113261979787311),(79,554659404363947973618744688671),(81,15101018294),(82,113261979787378),(83,626472924402999489221218549936),(84,34155954793723862473629713),(85,5132068672287366446936518758211728),(86,623997044324419714325071544435),(87,1135044011469906035),(88,1581171),(89,9187316318854703898670),(90,131952066846832),(92,116562327077014),(96,72846082648512558559133810),(97,132505044205750),(98,113811937017971),(99,119857438842995),(100,12953313433),(101,100616656707630),(102,36573585072016539659739153),(103,1053936882281431087),(104,102815813951534),(105,6752224484141545963567),(107,97317987409966),(109,1080995317913600047),(112,13893058606),(113,92370185011247),(114,16040878126),(115,1072111387911702669827462397966),(116,56221802796031451767660591),(117,824256598411100207),(118,123708078530705),(119,56221802796031452371640367),(120,1121528810715816089),(121,623997044324352153732181549171),(122,58639691477374792870477870),(123,9187564044321865908271),(124,16778911790),(125,9224389950985741418543),(126,116561924391106),(127,100614307520609),(129,8855369502768635576351),(130,102816619323439),(131,63777699997708313093365807),(132,9335174029560812052594),(133,1053962723153895571),(134,87971601670190),(135,100615985389614),(136,995415378242396298),(137,1085484072456216710),(138,87421241876526),(139,16644915306),(140,9224245837999104901166),(141,11208302639),(142,16779190318),(143,7084346955458032042031),(144,7600882804521184657455),(146,279803768576604373966018437152),(147,10671415342),(148,1013410532143898771),(150,139104395681838),(151,65288894165714747585019951),(154,7158178967747667476526),(156,752188559012806702),(157,7600882804521855770671),(158,837770145065492526),(159,15772278966),(160,1139547608748408946),(161,1013423729303707798),(162,626472924366092483677579133043),(163,8338914723447048487026),(164,120408737988662),(165,1121520015293784209),(166,9298280541413325406323),(167,119859250970688),(169,7637776292668536569910),(171,1139547610090717298),(173,15100739608),(176,5132066158321991996705743103713312),(177,123709622419650),(178,344407132413691494812243957335319178903582),(179,100617193595030),(180,9187564039925631541405),(181,16912957622),(182,16644522142),(183,1085491219483205826),(184,1121530463741812936),(185,8301962681904719282310),(186,76473745654660274002067614),(187,7637776292667731099702),(191,16644694202),(192,113811937214622),(193,1080984320985219230),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,1121520016837673154),(198,873791246241448070),(199,39881586512054437052021852508097298464),(200,873797843311214726),(201,136903761952962),(203,8892344067256636416160),(206,1013431426891849922),(207,1139547609016713330),(211,1121499123834757255),(216,123709890977894),(221,1121520564311597170),(223,9335174029560140447858),(224,113811735699591),(234,8302007725051442905245),(236,34155954793723862473629710),(239,1139534413333717165),(240,1139532215182966941),(242,1139534415279677597),(244,22747340240412598083273344210952856103148692299808),(246,1013426478418247825),(248,1121499123901980838),(249,1523767),(254,15973703794),(255,9187523507529656582328),(256,8892344074404938547394),(263,1085484072456282306),(264,9187455945838866030731),(265,1121499123834855559),(268,1135043461982658740),(269,119859250970739),(270,9187460449436949430387),(282,9187491972985744785565),(283,98967590600819),(284,9187320822454533054599),(286,1139513522344231051),(291,100617327632498),(293,9187559533578030284881),(294,819754100241612915),(297,106115020251296),(308,1085484072456175761),(309,15973834866),(311,9187564039926638461042),(320,124829560228981707861385233),(322,1121520016233709768),(336,74960522079073560222236824),(344,76473745654670719161221198),(346,6711361570),(347,118761350373582),(349,9187491979584022790289),(354,123707340349597),(355,1139547609553813618),(356,105559223820352),(357,1121499123834781831),(358,9187433423991565901959),(373,1121528263711826034),(376,11806749435231946006560),(378,76473745654655874479030445),(380,113263121064070),(381,74960558977053760920043654),(382,13577853039091116417041),(390,10671497351),(405,100615985455218),(406,100615985537169),(409,9224425999578198294666),(410,1008913531800895521),(417,120408805466226),(418,9335178522163980886187),(424,12322906976431257542726),(425,10551893411576533925905),(427,1121528263375470704),(428,123707340349585),(429,54977863237638),(433,16644964464),(434,8117553796213210529935),(455,1080987069696835665),(465,9187564045973415370897),(477,14698569842),(480,120410684416114),(481,981901281160478835),(483,36574175444396339576037408),(489,9187564045424129581225),(516,123707273224246),(520,124259512238194),(521,16845856882),(524,16779190507),(537,15772114990),(540,1121520016971898994),(545,8670893063630325391475),(553,118760746180743),(554,120410349166739),(576,623994626214584615929455706284),(581,136901681406105),(582,16980492402),(586,9298280537015010918515),(590,128107601871054),(596,9335178530960275210434),(600,34155069282441684479819793),(603,16644489331),(610,14496981139),(611,1139547611030020277),(615,9224435015573008892019),(621,136904298840259),(629,76473745650150076432449705),(634,1116998822540869784),(653,16846119026),(654,1126034062429274226),(656,16846250098),(660,16980598898),(662,139104933027954),(663,9298289545313575714931),(665,9298280537014675341427),(667,139103322153074),(669,139103389261938),(678,1126024166220931186),(679,1121516167875862643),(680,15772278898),(691,124259512262770),(693,6863013045421294633075),(695,75567051222392007698858098),(707,1139547610090455154),(708,134155586986098),(712,1135041808352469107),(715,139104932823154),(723,2031731),(725,13825368142),(726,16175161458),(731,3514655),(733,1126024163938689138),(735,119856365101171),(736,7785363769252576936051),(738,8043708240133773901939),(739,12550856818),(742,137455329632370),(748,76473745654662473360932978),(749,9298280537012527595635),(751,3383599),(761,1139548159443640434),(764,80273610948710),(765,120411019985010),(769,9224425999577929302130),(771,3383631),(773,16913465459),(774,716152614362857526),(787,1117015867454496920),(789,1013431426018943090),(791,2398328957001978265617),(792,123709756268701),(797,5111746641952664380930695488823343),(805,1917155),(889,1139548160853246157),(895,16980517099),(896,986391135013560459),(913,16980467919),(941,981897980947972174),(987,14496686215),(1009,16980467758),(1031,119859250511903),(1040,9150593986187708997784),(1045,1080943082252017745),(1046,8855148803293056737310),(1055,1008926173902405691),(1061,2031798),(1064,12282224782),(1066,1130536013192077488),(1068,14027399318),(1080,10738720921),(1091,138548264124550),(1103,120411020255379),(1105,113810192195723),(1109,12282224655),(1114,824241204979908742),(1124,1491059),(1136,14508844000472858901004302),(1143,1116998273120706712),(1146,3481969),(1153,16779010243),(1160,137453114974355),(1172,123708011438230),(1180,123708951306390),(1183,14698373290),(1190,129207717552333),(1192,9334926302438879215750),(1198,1126006572021186719),(1209,100616052662419),(1221,113811735699595),(1222,123705729622155),(1227,139103993290957),(1239,136904298872982),(1255,100616656593031),(1258,113810125013131),(1265,136904298954960),(1267,116010826260627),(1272,131957033336999),(1276,12323397906178733899855),(1280,1121528812863414441),(1287,1278067),(1288,824246152782233734),(1296,1139547611030290645),(1297,9150512881256066572303),(1320,9335137988668561154249),(1330,1585386372356243488),(1336,119853613015071),(1337,1080969473349263407),(1346,139103993299117),(1348,1121523865061089449),(1352,15772278971),(1365,1139547610023682256),(1376,16980492475),(1377,1139547609419407541),(1384,7158178974346951868550),(1389,1360181098931675150),(1426,873796744135131270),(1429,10738720915),(1430,115462546571407),(1431,115462546571398),(1432,128106930692230),(1444,1130512370671730834),(1445,76473782561663619088154780),(1452,15638012054),(1459,626465367288330688202999496848),(1460,139102919409821),(1471,927828394320977935),(1473,29319698112943136232964110),(1476,648580475593957425),(1477,2064566),(1480,10604142622),(1498,16980074666),(1504,120960977551547),(1510,1013422626838913172),(1514,824246152782291087),(1516,13355966599),(1519,16175194339),(1528,1071986469458493610),(1545,1080981022584717456),(1564,15772115083),(1585,123708011438222),(1592,13087727775),(1597,115462546645142),(1602,1139548160853246125),(1618,2064499),(1628,101167351849095),(1635,16107069552),(1636,101167352037511),(1652,98967590600806),(1663,106114483216529),(1686,136902151151776),(1697,16644833376),(1707,8892267487367984693384),(1714,80273610948723),(1721,138553096355871),(1726,981863887563644944),(1743,16644292638),(1751,9335178538109181444277),(1757,16912924787),(1758,12215091315),(1765,15704416362),(1770,138553096355998),(1782,1080983769819512863),(1785,954879131560116373),(1786,12885844032),(1788,16644571200),(1797,16644685902),(1798,810735904394248338),(1803,972890782632960159),(1804,264946674421302480245042307086),(1806,945869183794995350),(1811,16644522042),(1813,2064632),(1817,2031772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf40f483851af9 0x20fc538817f01c2 0xfc41ef82110122 0x841238187037e) (w 0x55c2c381090b9a 0x5fc01785290a5a 0x3140c1818f0c96 0x40c1068181007e)) (q (w 0x40e0c18d7301c2 0x6fc1ef82110121 0x2460ab81090042 0x40e0c181031bd9) (w 0x2441f8882d03d1 0x841238187037e 0x1b8c29681570b0e 0x1b7436a86d9041a))) (q (q (w 0x31408186cb0d9e 0x604017803d0c96 0x246070803f02fe 0x40e12383c1033d) (w 0x40c0c481870a39 0x14a42e6802f00ee 0x24e40b841038a5a 0x14b432581570042)) (q (w 0x192c04781468213 0x4246b94147807e 0x5fc01f8091011e 0x60e5c88147828e) (w 0x51c0c181090dc5 0x5401f817f0122 0xd3c02482b0807f 0xfc27b80e100d6)))) (q (q (q (w 0x182024c52902fe 0x15341ef85d9041e 0x2944024864b02ae 0xf40ba85290206) (w 0x384035817f0302 0x9aa024c03f09ee 0x186047803f09ee 0x1846b9864b0065)) (q (w 0x384035808f0092 0xce0c0803f09ee 0xcc06280490dc5 0x20ac1f880868067) (w 0x14c03784c501ce 0x37442880e901d6 0x331c3e38771041a 0xcc070803d0ab2))) (q (q (w 0xfe0bf88c9005e 0x4fc024c02f02ed 0x5fc01f803303e6 0x7cc000874680c3) (w 0x184325803f02fe 0x14a407d81528003 0xbc01980e103e6 0x262c019406b82fe)) (q (w 0xfc325806b110e 0x5fc000802f00c2 0xfc000802f01a6 0x6019817f01c2) (w 0x47c5f8403f8186 0x13741c483d30a3e 0x3a403780f30642 0xf406e8c7110a2))))) (q (q (q (q (w 0x9ac391802f01c2 0xfc0bf84f70066 0x2845b340618002 0x41c05c806f12e6) (w 0xff442880e901d6 0x38401e80dd0916 0x5fc1a78019005e 0xfc01984f7091a)) (q (w 0x11140be40198002 0x1bc4b980f306ca 0x21445088c71020e 0x38401e80dd0916) (w 0x1dc0bf8033005e 0x13dc01f85a50a5e 0x12403080190002 0x7cc0bf8033007e))) (q (q (w 0x37408383ea8003 0x384464802f0806 0x66000803302fe 0x6402480a30001) (w 0x540bf803303e6 0x1cbc04f86c68003 0x6600081f3007a 0x7cc363814900e1)) (q (w 0xf46fa40338002 0xfc02b8b90807f 0x6600c803d0002 0x1d9c024c0010281) (w 0x13c030c77b007a 0x1ae00c803d0d96 0x15c0b681650dc5 0x182035c03300d6)))) (q (q (q (w 0x401e804f00ae 0x367c019c0190066 0x165c2c4801a809f 0x1b8c296848d01ca) (w 0x640008033009e 0x401e801900d6 0xce04984b68033 0x1ea027c7e31949)) (q (w 0x283c303832d1712 0x2e0a030c6fd06a2 0x21440298061003e 0x7e06e87b90636) (w 0x18606e84550271 0x16ac2ac801f1b95 0x184428806d071e 0x158401f8b2f0b82))) (q (q (w 0x4f4000804f0066 0x7e464801901ba 0x3742b580610b89 0x2d4019c001027a) (w 0x7e00c88c9003e 0x7cc39c807f0065 0x214200fc01f0032 0x404e803f81de)) (q (w 0x232400c801f01ba 0x2f5453980e6803f 0xb1a027c0dd00a6 0x5ac00081f30292) (w 0x192a030c01f1096 0x2cbc596856f0102 0x1ae28d83bb1c3a 0x49c06e810f1169)))))) (q (q (q (q (q (w 0x6400f80610656 0x212c0b0874680c3 0x7cc01e872f0e6a 0xf46fc406d8002) (w 0x1fac45581d880df 0x8347058377078e 0x6400f806d00de 0x1daa037c00100c2)) (q (w 0x1da41a1807b8592 0x1b40008019007a 0x1eca03fc01f00c2 0x7643f640818002) (w 0xe3c33c808100b2 0x8340a086c1065a 0x1b4638806f00fe 0x4030801f0032))) (q (q (w 0x1fea030c3630033 0x7c3ca80610282 0x350c00cc0190002 0x1e1c0a087d080c3) (w 0x18400c801f0002 0xc0c55585328033 0x26c1f683b305f2 0x1ae200fc403135e)) (q (w 0x6400084db01da 0x23d417e857a80c3 0xd4c25885cf04ea 0x1dc43d480610cde) (w 0x7c05d85590db2 0xf444f803b02b6 0x28c09e84030166 0x86c00c80010b4e)))) (q (q (q (w 0x364044401f998e 0xcc09486b88077 0x640f985590e7e 0x9940ff401f803e) (w 0xeec21c8411093a 0x1694072840300d6 0x146c481816d0a36 0x64000801f0146)) (q (w 0xbac00d82ba80c3 0x6c2cb8dd480d7 0x186030801f0002 0x5b2036c0010eb5) (w 0xd0c0a4406180c2 0x28c00c406f83e6 0x18400f806e80ff 0x31c409382fa80df))) (q (q (w 0x7c03f832b021e 0x1e4443408180c2 0x3f40f28303061e 0xa3c05b8bcd0316) (w 0x43411a80f51826 0x40aa81290296 0x16ec02e40798032 0x14a401c85370b2e)) (q (w 0x1e4360807d0c96 0x1f432581bb00c2 0x1fc037801f0032 0x1e8202ec0810002) (w 0x7c02e82d10072 0x49c508401f8102 0xfb442c82f88073 0x100c00d80dd13c6))))) (q (q (q (q (w 0x17bc178857a80bb 0x19bc28582810932 0xecc02281ed0c8e 0xadc02f820d06e2) (w 0x1f4c0d8840313c6 0x331c2d586d90ee2 0x6401e816d0ab2 0x278a022c01f0002)) (q (w 0x100c1dd8061856e 0x4022816d087a 0x234360406f8032 0x1bc022816d0002) (w 0x1aa037c14f008b 0x5b404c80190002 0x7644074079808a 0x26400d824b00da))) (q (q (w 0xf4539804502da 0x400f807916fe 0x264000801b06ae 0x762036c04502da) (w 0x6c035824b16fe 0x1b4436e8559041a 0x5b4037806d0db2 0x7c0008019008a)) (q (w 0x3c0098172808b 0x6400080450012 0x1714018856a808b 0x406e809d0082) (w 0x1fc16280188063 0x112035ce33008a 0x1b600c807f06b2 0x1d64331837b0151)))) (q (q (q (w 0x172037c0010e9e 0x3742fd83ed17b2 0x17600085590806 0xc429080ab0fd9) (w 0x18c43dc8e190fca 0x29cc037805902aa 0x19bc1bd801f007a 0x1ac02e87a900da)) (q (w 0x400c807f008a 0x114035805d0d72 0x1743f3801900fe 0x11403f801900d6) (w 0x27c0a44019802a 0x7cc01e805700e2 0x22c138401f8002 0xc6147840b01e2))) (q (q (w 0x1144022c4a10929 0x44f182850c56 0x1dea02bc4030032 0x7c3b885590282) (w 0x7e01e816d0002 0x804142843b0089 0x6400083b302de 0x6c403040458806)) (q (w 0x203c2018001008a 0x15c36040458ab2 0x5b4022814104de 0x7e00f80010032) (w 0x42ac81410dc5 0x540b6801f0db2 0x23244b98032803f 0x15c442a4045803e))))))) (q (q (q (q (q (q (w 0x44c42c83a907da 0x4442880d7004a 0x25c4f383b70b82 0x406e8033165e) (w 0x232401d80b3023a 0x5442d3801902d2 0x3a2012c01f008a 0x2324000813b01ba)) (q (w 0xfa019c025003e 0x232409d803301b2 0x283c00f8001004a 0x941a1884a804b) (w 0x33434a4033803e 0x1c33789cf06f2 0x1ca003c0ff0aaa 0x19dc51187c106f2))) (q (q (w 0x4746428117000e 0x6429486ff0be6 0x389c01e8df91c16 0x38ac00080250036) (w 0x212c00f8033002e 0x862003cd431c66 0x159c0ce81630de6 0x192c28d85fb0b12)) (q (w 0x37400c80250b5a 0x554719401b803e 0x212c003801b0182 0x9400f80190002) (w 0x940a08746800f 0x6e0f98001000e 0x3741dd856f1c39 0x40fe8bdf0a36)))) (q (q (q (w 0x6c01280070032 0x1da403d8033803e 0x7a01dc001007a 0x454052801b0072) (w 0x6c012800101ba 0x5043b1401b803e 0xe60008025000e 0xfe00380250091)) (q (w 0x16b431d40458d82 0xfc01c803b004a 0x7c00b80330002 0xfc3e880190036) (w 0x5a40224017808a 0x64003801f002e 0xcd400e86ce800f 0x1d9c0f987330002))) (q (q (w 0x28440038787007a 0x1ccc009800f0012 0x4c0b9800703e6 0x4003800f0012) (w 0x2003c2a50003 0xabc00040098866 0x4e5da8000801f 0x200bcac10001)) (q (w 0x8ec0004019927e 0x762c680008037 0x200fc1cf0001 0xaac000402583ae) (w 0xe615680008067 0x201dc5830001 0x163c000403d8552 0x1162098000807f))))) (q (q (q (q (w 0x201bc0370001 0x734000404981a2 0x166488800080af 0x202ecc390001) (w 0x257400040619522 0x1b65a4800080d7 0xad2016c02d0001 0x4140004007800e)) (q (w 0x1c611e800080df 0x2039c1190001 0x110c000407992a2 0x1f62e3800080f7) (w 0x203fcbc10001 0x69c00040818216 0x2260f88000810f 0x2021c0430001))) (q (q (w 0x4b4000408b83be 0x23e3808000811b 0x2048c12f0001 0x1a40004093826a) (w 0x25e109800080d3 0x204ccad10001 0xb2c000409d8472 0x2da422383448003)) (q (w 0xfc07c409f807e 0x28401f86028143 0x6446480090092 0x1262d3807c8013) (w 0x32c04440a18012 0x27403940a3851a 0x24050803f006e 0xec07c40098032)))) (q (q (q (w 0x6446482c68033 0x265c580091096 0x2200cc1e10245 0x27404940498092) (w 0x10c0194037806e 0xde01b801280e7 0xdc01d802d0021 0x12465280a3098e)) (q (w 0x23465240118012 0x26004807d0022 0x4a008c09f0025 0xc8c0a1402d838a) (w 0x1260e28032806f 0x13aa046c2530079 0xb346b28071051a 0x1bc4cb81931442))) (q (q (w 0x44426740718012 0x400f8a8509c6 0x7e037801d1aca 0xc01280730b89) (w 0x1bc00e8071003e 0x1ea00fc8c90012 0x26c2b98193064a 0x25c00080df0b22)) (q (w 0x1bc02e8d65010e 0x4943e340718012 0x9d41f885ab0ab2 0x164404d85750ae6) (w 0x1ce043809701be 0x359402180250065 0x7403880730b8a 0xd400f8df500de)))))) (q (q (q (q (q (w 0x7c3fd80091192 0x12944f8401f8b4e 0xce1468a890112 0xcc263808b046d) (w 0x16440b840338806 0x3594201809708a6 0x24037803300ba 0x7e464801f0b4e)) (q (w 0x5a019c0351be9 0x329400f800901b6 0x1c600886b8803f 0x7ba026c04d0109) (w 0x2404481a1005a 0xbd41d184a8805b 0xa341418ce909d2 0xb601680738076))) (q (q (w 0x25403f8cb90099 0x441348179014e 0xc470e821d0766 0x17942db812b0176) (w 0x1bc02f8035005a 0x19bc03980890236 0xcc2ac82090416 0xb600488c9003e)) (q (w 0x2ec021804900c5 0x4c2ef8ada8063 0x10e13a82b90bde 0x10c70e80710439) (w 0x1564037802d0062 0x2324019803b00be 0x32016c5ab0012 0x100c2fc8a011586)))) (q (q (q (w 0x22c000855900de 0x2400f88c9005a 0x65c885a7194a 0x640bc400d80c2) (w 0xe2c05b83c30046 0x2f41ad401985ce 0x1a540d088e1017e 0x1f4c021805b0112)) (q (w 0x1fb43f3820d0dfa 0x1d402d8018803f 0xd401d81451b5e 0x24464806f005e) (w 0x1fb400080770a9e 0x7c02980550cde 0x1bc2fc800d0066 0x232401785590012))) (q (q (w 0xe5c6ab400d8002 0x14401b817a8033 0x18bc05d86b91c1a 0x15c01a80190cde) (w 0x66017806f0bf2 0x38340bd840303a9 0x2ec03686b906c2 0x64032866f0c5e)) (q (w 0xa0c1478ce9008e 0x17e401a8275051a 0x1694017800900de 0x6542ed401989ee) (w 0x6404480f701c6 0x153c00684f7002e 0xcc03785f900ee 0x401780090ab2))))) (q (q (q (q (w 0x545c885a71192 0x360c2800e8003 0x6606a805918f5 0x17400c830d0019) (w 0x242d280db0002 0x12c009400d8076 0x942df81848033 0x4c40be80130022)) (q (w 0x48406e805b10a2 0x2400b80db0002 0x33a006c00d1192 0xe4007824d0332) (w 0x360068dba8027 0x183c3148a6513f1 0x1bc06e8851009e 0x331c3b887c706ee))) (q (q (w 0x400485590b56 0x1bc508400d801a 0xbc00480dd13aa 0x54464800d0002) (w 0x1114056400d8b4e 0x33c00740158022 0x7420c800c802f 0x8e01f80c6803f)) (q (w 0x4040808f00f1 0x5f40808cb8804b 0x19c09b81310122 0x44012800301b2) (w 0x4004801f1192 0x984047860c8023 0x5409140258102 0x2d640b38480802b)))) (q (q (q (w 0x208420d82a311de 0x5f46f980150c4e 0xecc00d8cb90202 0xe409b81310122) (w 0xc06c80670666 0x2401f8011004a 0x7c464800d0002 0x4606e85c4801b)) (q (w 0x36409b802b0081 0x240378010802b 0x33c01e40118002 0x232400680108037) (w 0x4400280148023 0x3600088c9001a 0x4646480dd0001 0x275404c80eb0011))) (q (q (w 0x4646480010022 0x3446481c1001a 0x12c007400d8002 0x4c46968068801f) (w 0x3200ac1330096 0x74035400d8162 0x3e0078012803b 0x278a009c083026d)) (q (w 0x100c24a85331826 0x36f42ad8408803f 0x5740094025801a 0x2e0058b2b01aa) (w 0x2c06e80191169 0x2cc400f401390a2 0x640578e168033 0x2f5406e840307da)))))))) (q (q (q (q (w 0x2c009860b10a2 0x24000800d004a 0x100c3db400b8022 0x58a008c0d9026e) (w 0x240488041129a 0xc0008137001a 0x36409b802b000a 0x16000800b004a)) (q (w 0x8c66488ef002d 0x36409b80290006 0x2c0128011000a 0xe00680010012) (w 0x4006815910e1 0x57c00e40038006 0x6a002c00d0002 0x244c68cff164a))) (q (q (w 0x44948c63004e 0x13d2005c005001a 0x20c00a804b011a 0x318c494802702be) (w 0x6440a682a08023 0x444518197031a 0x2406a800f0076 0x318c013815f006a)) (q (w 0x1400680011252 0xc00080c90016 0x1f2001c1410003 0xc42540058002) (w 0x403e8b8b000a 0x1600085510007 0x2d2a004c0010919 0x6fc203859703c2)))) (q (q (w 0x55c2c480210212 0x14ec00180450a5a 0x212c00080050c96 0x22002c00100fa) (w 0xe001800509ee 0xc000807d1715 0x2001c6f10003 0xc00340018f12)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h111 h115 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4167 u62 62),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1177 u95 95),(R u107 Z2254 107),Z3639⟩,⟨Z347,Z1421,(R Z2537 u115 115),Z3922⟩,⟨Z610,(R u34 Z1814 34),(R Z2855 u115 115),Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,(R u127 Z3153 127),Z4083⟩⟩,⟨⟨(R u65 Z116 65),Z1217,Z2307,Z3759⟩,⟨(R u65 Z440 65),Z1444,Z2690,(R Z3940 u14 14)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1881,(R Z2910 u128 128),(R Z4028 u115 115)⟩,⟨Z917,Z2055,(R (R Z3229 u94 94) u128 128),(R Z4102 u62 62)⟩⟩,⟨⟨Z187,Z1268,Z2362,Z3829⟩,⟨Z518,(R (R Z1657 u95 95) u128 128),Z2733,(R (R Z3960 u14 14) u62 62)⟩,⟨Z785,(R u98 Z1932 98),Z2998,Z4046⟩,⟨(R u82 Z1012 82),Z2109,Z3399,Z4131⟩⟩,⟨⟨Z328,Z1341,Z2381,Z3901⟩,⟨Z559,(R u98 Z1735 98),Z2787,Z3979⟩,⟨Z814,Z1991,Z3071,Z4063⟩,⟨(R u82 Z1109 82),(R u107 Z2200 107),Z3538,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u107 Z2258 107),Z3682⟩,⟨Z389,Z1427,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z614,(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64),Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,(R u127 Z3163 127),Z4089⟩⟩,⟨⟨(R u65 Z126 65),Z1224,(R (R Z2324 u77 77) u111 111),Z3764⟩,⟨(R u65 Z452 65),(R (R (R Z1494 u77 77) u94 94) u95 95),(R Z2696 u115 115),(R Z3945 u14 14)⟩,⟨(R u13 Z735 13),Z1892,Z2946,Z4032⟩,⟨Z960,Z2059,Z3318,(R Z4108 u115 115)⟩⟩,⟨⟨(R Z193 u66 66),Z1280,Z2367,Z3854⟩,⟨Z544,(R u34 (R u1 Z1666 1) 34),Z2748,Z3965⟩,⟨Z795,(R u98 Z1943 98),Z3010,Z4050⟩,⟨Z1051,(R u34 Z2135 34),Z3446,Z4136⟩⟩,⟨⟨Z332,Z1381,(R (R Z2458 u47 47) u64 64),Z3906⟩,⟨Z585,(R u98 Z1740 98),Z2794,Z3984⟩,⟨Z818,(R Z2006 u111 111),Z3091,Z4067⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u107 Z2218 107) u111 111),Z3582,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1202,Z2265,Z3706⟩,⟨(R Z402 u70 70),Z1432,(R u59 Z2602 59),Z3931⟩,⟨(R u13 Z630 13),(R u98 Z1839 98),Z2892,Z4017⟩,⟨(R u82 Z903 82),Z2044,Z3175,Z4094⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2329,Z3801⟩,⟨Z497,(R (R Z1498 u77 77) u94 94),Z2710,(R Z3949 u14 14)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1900,(R Z2960 u123 123),Z4036⟩,⟨(R u82 Z998 82),(R Z2088 u43 43),Z3327,Z4112⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1287,Z2371,Z3868⟩,⟨(R u107 Z548 107),(R u98 (R u65 Z1694 65) 98),Z2752,Z3969⟩,⟨Z805,(R (R Z1979 u47 47) u55 55),Z3017,Z4055⟩,⟨Z1063,(R u98 Z2152 98),Z3465,(R Z4140 u62 62)⟩⟩,⟨⟨Z336,(R (R Z1392 u95 95) u123 123),Z2476,Z3913⟩,⟨Z592,Z1752,Z2804,Z3990⟩,⟨Z822,Z2011,Z3117,(R Z4073 u115 115)⟩,⟨Z1156,Z2223,Z3616,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1213,Z2269,Z3735⟩,⟨Z406,Z1438,Z2647,Z3936⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1852,Z2904,Z4022⟩,⟨(R u82 Z910 82),Z2051,(R Z3224 u128 128),Z4098⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1234,Z2357,Z3813⟩,⟨(R Z510 u66 66),(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R (R Z3955 u14 14) u115 115)⟩,⟨Z777,(R u34 Z1906 34),Z2992,Z4041⟩,⟨(R u82 Z1008 82),Z2096,Z3339,(R Z4127 u115 115)⟩⟩,⟨⟨Z310,(R u82 Z1328 82),Z2377,(R Z3896 u14 14)⟩,⟨Z555,(R u34 (R Z1729 u2 2) 34),(R (R Z2779 u22 22) u62 62),(R Z3975 u115 115)⟩,⟨Z810,Z1985,(R u63 (R u59 Z3029 59) 63),(R Z4059 u115 115)⟩,⟨Z1070,(R u98 Z2160 98),Z3491,Z4145⟩⟩,⟨⟨Z343,Z1401,(R (R Z2485 u111 111) u128 128),(R Z3917 u62 62)⟩,⟨Z598,(R Z1795 u115 115),(R u127 Z2841 127),Z3998⟩,⟨Z826,Z2020,(R Z3121 u123 123),Z4077⟩,⟨Z1167,(R Z2247 u43 43),Z3620,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1179 u95 95),(R u107 Z2255 107),Z3641⟩,⟨Z349,Z1424,(R Z2538 u115 115),Z3923⟩,⟨Z611,(R u98 Z1826 98),Z2859,Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),Z2029,(R u127 Z3154 127),Z4084⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2308,Z3761⟩,⟨(R u65 Z441 65),Z1446,Z2691,(R Z3942 u14 14)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1882,(R Z2911 u128 128),Z4029⟩,⟨Z935,Z2056,(R u127 Z3254 127),Z4104⟩⟩,⟨⟨(R Z189 u66 66),Z1273,Z2363,Z3830⟩,⟨(R Z536 u43 43),(R (R Z1658 u94 94) u128 128),Z2736,Z3962⟩,⟨Z786,(R u98 Z1936 98),Z3003,Z4047⟩,⟨Z1021,Z2115,Z3422,(R Z4132 u62 62)⟩⟩,⟨⟨Z329,Z1369,Z2435,Z3902⟩,⟨Z565,(R u98 Z1736 98),Z2788,(R Z3980 u62 62)⟩,⟨Z815,Z1996,(R u59 Z3079 59),(R Z4064 u62 62)⟩,⟨(R u82 Z1115 82),(R u107 Z2205 107),Z3540,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R u107 Z2259 107),Z3684⟩,⟨Z398,Z1428,(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z615,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z4014⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2041,(R u127 Z3164 127),Z4090⟩⟩,⟨⟨(R u65 Z127 65),Z1225,(R (R Z2325 u77 77) u111 111),Z3793⟩,⟨(R Z455 u77 77),(R (R Z1495 u94 94) u95 95),(R Z2697 u115 115),(R Z3946 u14 14)⟩,⟨(R (R Z749 u31 31) u47 47),Z1893,Z2948,(R Z4033 u62 62)⟩,⟨(R Z966 u115 115),Z2060,Z3322,Z4109⟩⟩,⟨⟨(R u65 Z232 65),Z1282,Z2368,Z3857⟩,⟨(R u107 Z545 107),(R u34 (R u1 Z1668 1) 34),Z2749,Z3966⟩,⟨Z796,(R u98 Z1948 98),Z3013,Z4051⟩,⟨Z1052,(R u98 Z2145 98),Z3460,Z4137⟩⟩,⟨⟨Z333,(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z587,(R u98 Z1742 98),Z2795,Z3985⟩,⟨Z819,(R Z2008 u111 111),Z3111,Z4069⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3601,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,Z2266,Z3725⟩,⟨(R Z403 u70 70),Z1433,(R u59 Z2603 59),Z3933⟩,⟨(R u13 Z631 13),(R u98 Z1840 98),Z2897,Z4018⟩,⟨(R u82 Z906 82),Z2045,Z3208,Z4095⟩⟩,⟨⟨Z139,Z1229,Z2330,Z3803⟩,⟨Z498,(R (R Z1499 u77 77) u95 95),(R (R Z2721 u55 55) u61 61),(R Z3951 u14 14)⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1901,(R Z2961 u123 123),Z4037⟩,⟨(R u82 Z999 82),(R u107 Z2091 107),Z3328,(R Z4113 u62 62)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2374,Z3875⟩,⟨Z550,(R u98 (R u65 Z1695 65) 98),Z2753,Z3971⟩,⟨Z806,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63),Z4056⟩,⟨Z1064,(R u98 Z2154 98),Z3467,(R Z4141 u115 115)⟩⟩,⟨⟨Z340,(R (R Z1393 u95 95) u123 123),Z2479,Z3914⟩,⟨Z594,(R u107 Z1777 107),Z2805,Z3991⟩,⟨Z823,Z2013,(R (R Z3118 u123 123) u128 128),Z4074⟩,⟨Z1158,Z2236,Z3617,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,Z2275,Z3738⟩,⟨(R u13 (R u1 Z411 1) 13),Z1439,Z2652,Z3937⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1866,(R Z2906 u128 128),Z4024⟩,⟨(R u82 Z912 82),Z2052,(R (R Z3225 u94 94) u128 128),Z4099⟩⟩,⟨⟨Z172,Z1262,Z2358,Z3817⟩,⟨Z512,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2727,(R Z3957 u14 14)⟩,⟨Z782,(R u34 Z1910 34),Z2994,Z4042⟩,⟨(R u82 Z1009 82),(R u107 Z2102 107),Z3357,Z4128⟩⟩,⟨⟨Z317,(R u82 Z1329 82),Z2378,Z3897⟩,⟨(R u107 Z556 107),(R u98 Z1730 98),Z2781,Z3976⟩,⟨Z811,Z1987,(R u63 (R u59 Z3031 59) 63),Z4060⟩,⟨Z1072,(R u98 Z2161 98),Z3495,Z4146⟩⟩,⟨⟨Z344,Z1404,(R (R Z2486 u111 111) u128 128),(R Z3918 u14 14)⟩,⟨Z600,Z1799,(R u127 Z2846 127),Z4000⟩,⟨Z828,Z2021,(R (R Z3122 u123 123) u128 128),(R Z4078 u62 62)⟩,⟨Z1171,(R u107 Z2250 107),Z3632,(R Z4164 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1180 u95 95),(R u107 Z2256 107),Z3670⟩,⟨Z352,Z1425,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z612,(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R u127 Z3161 127),Z4085⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2319,Z3762⟩,⟨(R u65 Z446 65),Z1447,Z2693,(R Z3943 u14 14)⟩,⟨(R (R Z723 u70 70) u94 94),Z1886,Z2912,Z4030⟩,⟨Z948,Z2057,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4105⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2364,Z3831⟩,⟨Z541,Z1659,Z2738,Z3963⟩,⟨Z787,(R u98 Z1937 98),Z3004,Z4048⟩,⟨Z1023,Z2117,Z3434,Z4134⟩⟩,⟨⟨Z330,Z1370,(R (R Z2456 u47 47) u64 64),Z3903⟩,⟨Z574,(R u98 Z1737 98),Z2789,Z3982⟩,⟨Z816,Z1997,(R u59 Z3080 59),Z4065⟩,⟨(R (R Z1126 u70 70) u94 94),(R u107 Z2211 107),Z3542,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,Z2261,Z3686⟩,⟨(R Z400 u70 70),Z1429,(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z616,(R u98 Z1837 98),Z2888,(R Z4015 u62 62)⟩,⟨(R u82 Z901 82),Z2042,(R u127 Z3165 127),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1226,(R (R Z2326 u77 77) u111 111),Z3799⟩,⟨Z459,(R (R (R Z1496 u77 77) u94 94) u95 95),Z2699,(R Z3947 u14 14)⟩,⟨Z755,Z1894,Z2958,Z4034⟩,⟨(R Z967 u115 115),Z2063,Z3323,Z4110⟩⟩,⟨⟨(R u65 Z233 65),Z1285,Z2369,Z3861⟩,⟨Z546,(R u98 (R u65 Z1689 65) 98),Z2750,Z3967⟩,⟨Z797,(R Z1955 u70 70),Z3015,Z4052⟩,⟨Z1057,(R u98 Z2148 98),Z3463,Z4138⟩⟩,⟨⟨Z334,(R (R Z1390 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z588,(R u98 (R Z1745 u66 66) 98),Z2799,Z3986⟩,⟨Z820,(R Z2009 u111 111),Z3112,Z4070⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3613,(R (R Z4157 u62 62) u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1211,Z2267,Z3729⟩,⟨Z404,Z1436,(R u59 Z2609 59),(R Z3934 u115 115)⟩,⟨(R u13 Z634 13),(R u98 Z1841 98),Z2898,Z4019⟩,⟨(R u82 Z907 82),Z2046,Z3209,Z4096⟩⟩,⟨⟨Z141,Z1230,Z2331,Z3806⟩,⟨(R Z507 u66 66),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2722 u55 55) u61 61),(R Z3952 u14 14)⟩,⟨(R (R Z775 u95 95) u111 111),Z1903,(R Z2962 u123 123),Z4038⟩,⟨(R u82 Z1000 82),(R u107 Z2093 107),Z3335,Z4124⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2375,Z3881⟩,⟨(R u107 Z551 107),(R u34 Z1719 34),Z2756,Z3972⟩,⟨Z807,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63),Z4057⟩,⟨Z1065,(R u98 Z2157 98),Z3488,(R Z4142 u115 115)⟩⟩,⟨⟨Z341,Z1394,(R (R Z2482 u111 111) u128 128),Z3915⟩,⟨Z595,(R u107 Z1781 107),(R u127 Z2834 127),Z3992⟩,⟨Z824,Z2016,(R (R Z3119 u123 123) u128 128),Z4075⟩,⟨Z1161,Z2241,Z3618,(R Z4161 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2276,Z3756⟩,⟨(R u13 (R u1 Z417 1) 13),Z1440,Z2653,Z3938⟩,⟨(R (R Z719 u70 70) u77 77),(R Z1877 u5 5),(R Z2907 u128 128),Z4025⟩,⟨(R u82 Z914 82),Z2053,(R (R Z3226 u94 94) u128 128),Z4100⟩⟩,⟨⟨Z184,Z1264,Z2359,Z3823⟩,⟨Z513,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2730,(R Z3958 u14 14)⟩,⟨Z783,(R u34 Z1916 34),Z2995,Z4043⟩,⟨(R u82 Z1010 82),(R u107 Z2103 107),Z3395,Z4129⟩⟩,⟨⟨Z318,(R u82 Z1334 82),Z2379,Z3899⟩,⟨(R u107 Z557 107),(R u98 Z1731 98),Z2782,Z3977⟩,⟨Z812,Z1988,(R u63 (R u59 Z3036 59) 63),Z4061⟩,⟨Z1075,(R u98 Z2163 98),Z3496,Z4147⟩⟩,⟨⟨Z345,Z1413,(R Z2487 u128 128),Z3919⟩,⟨Z604,(R u34 Z1812 34),(R u127 Z2847 127),(R Z4005 u115 115)⟩,⟨Z829,Z2025,(R u127 Z3151 127),Z4079⟩,⟨Z1174,(R u107 Z2252 107),Z3635,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1181 u95 95),(R u107 Z2257 107),Z3680⟩,⟨Z378,Z1426,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z613,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),Z4011⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,(R u127 Z3162 127),Z4086⟩⟩,⟨⟨(R u65 Z125 65),Z1223,(R Z2323 u111 111),Z3763⟩,⟨(R u65 Z447 65),(R u30 (R u13 Z1455 13) 30),(R Z2695 u115 115),(R Z3944 u14 14)⟩,⟨Z724,Z1887,Z2945,Z4031⟩,⟨Z951,Z2058,Z3317,Z4107⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2365,Z3832⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1663 1) 34),Z2747,Z3964⟩,⟨Z794,(R u98 Z1942 98),Z3007,(R Z4049 u62 62)⟩,⟨Z1038,(R u34 Z2126 34),Z3439,(R Z4135 u115 115)⟩⟩,⟨⟨Z331,Z1375,(R Z2457 u47 47),Z3905⟩,⟨Z575,(R u98 Z1739 98),Z2793,Z3983⟩,⟨Z817,(R Z2005 u111 111),(R u59 Z3081 59),Z4066⟩,⟨Z1129,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3543,(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,Z2262,Z3688⟩,⟨(R Z401 u70 70),Z1430,(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨Z617,(R u98 Z1838 98),Z2889,(R Z4016 u62 62)⟩,⟨(R u82 Z902 82),Z2043,(R u127 Z3166 127),(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R (R Z2328 u77 77) u111 111),Z3800⟩,⟨Z486,(R (R (R Z1497 u77 77) u94 94) u95 95),Z2700,(R Z3948 u14 14)⟩,⟨(R (R Z772 u77 77) u111 111),Z1898,(R Z2959 u123 123),Z4035⟩,⟨(R u82 Z997 82),Z2064,Z3325,Z4111⟩⟩,⟨⟨(R u65 Z239 65),Z1286,Z2370,Z3866⟩,⟨(R u107 Z547 107),(R u98 (R u65 Z1692 65) 98),Z2751,Z3968⟩,⟨Z804,Z1958,Z3016,Z4053⟩,⟨Z1058,(R u98 Z2151 98),Z3464,Z4139⟩⟩,⟨⟨Z335,(R Z1391 u123 123),Z2474,(R Z3912 u115 115)⟩,⟨Z590,Z1746,Z2802,Z3988⟩,⟨Z821,(R Z2010 u111 111),Z3113,Z4072⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3614,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1212,Z2268,Z3733⟩,⟨(R Z405 u70 70),Z1437,(R u59 Z2614 59),Z3935⟩,⟨(R u13 Z637 13),Z1850,Z2901,Z4021⟩,⟨(R u82 Z909 82),Z2047,Z3220,Z4097⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1231,Z2356,Z3808⟩,⟨(R Z509 u66 66),Z1606,(R (R Z2724 u55 55) u61 61),(R Z3954 u14 14)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z1905,(R Z2964 u123 123),Z4040⟩,⟨(R u82 Z1007 82),(R u107 Z2094 107),Z3337,Z4126⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2376,Z3895⟩,⟨(R u107 Z554 107),(R u34 Z1723 34),(R (R Z2778 u22 22) u62 62),Z3974⟩,⟨Z809,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63),Z4058⟩,⟨Z1069,(R u98 Z2158 98),Z3489,Z4144⟩⟩,⟨⟨Z342,Z1400,(R (R Z2484 u111 111) u128 128),Z3916⟩,⟨Z597,(R u107 Z1790 107),(R u127 Z2840 127),Z3994⟩,⟨Z825,Z2019,(R (R Z3120 u123 123) u128 128),Z4076⟩,⟨Z1162,Z2242,Z3619,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1216,(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨(R u65 Z434 65),Z1441,(R Z2671 u20 20),(R Z3939 u62 62)⟩,⟨(R (R Z720 u77 77) u94 94),Z1880,(R Z2909 u128 128),Z4027⟩,⟨(R u82 (R Z916 u66 66) 82),Z2054,(R (R Z3227 u94 94) u128 128),(R Z4101 u62 62)⟩⟩,⟨⟨Z185,Z1265,Z2361,Z3826⟩,⟨Z517,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2732,(R Z3959 u14 14)⟩,⟨Z784,(R u34 Z1922 34),Z2997,(R Z4044 u115 115)⟩,⟨(R u82 Z1011 82),(R u107 Z2106 107),Z3397,Z4130⟩⟩,⟨⟨Z320,(R Z1337 u94 94),Z2380,Z3900⟩,⟨(R u107 Z558 107),(R u98 Z1732 98),Z2783,Z3978⟩,⟨Z813,Z1990,(R u59 (R Z3042 u43 43) 59),Z4062⟩,⟨(R u82 Z1103 82),(R u107 Z2198 107),Z3536,Z4148⟩⟩,⟨⟨Z346,(R (R Z1418 u20 20) u26 26),Z2499,Z3921⟩,⟨Z607,(R u34 Z1813 34),(R u127 Z2852 127),(R Z4006 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2026,(R u127 Z3152 127),Z4080⟩,⟨(R Z1176 u95 95),(R u107 Z2253 107),Z3637,(R Z4166 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
