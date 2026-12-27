import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103366643826858) (lf 1908936) (lf 86871619387416)) (node (lf 14228324501) (lf 15638012103) (lf 66528306077785) (lf 11677777966)) (node (lf 87421510402190) (lf 6241820755) (lf 3211559) (lf 15033221216)) (node (lf 1548465) (lf 68725987057741) (lf 3211625) (lf 1548465))) (node (node (lf 7305658333200028598407) (lf 139101174472861) (lf 68727060930637) (lf 138548666662936)) (node (lf 48929945346057) (lf 7315497035) (lf 139104060407996) (lf 12483182650)) (node (lf 88521357598865) (lf 52232775721031) (lf 3506491) (lf 138554169589866)) (node (lf 96768768688270) (lf 9298167940976811278492) (lf 3506545) (lf 96768768688270))) (node (node (lf 17043571204107) (lf 614467) (lf 7449927727) (lf 95668115193886)) (node (lf 50029725442059) (lf 53331750395921) (lf 3187075) (lf 1597526)) (node (lf 8265006124671490523280) (lf 66526963769429) (lf 3162451) (lf 8265006124671490523280)) (node (lf 1466419) (lf 123709622460577) (lf 3375485) (lf 1466419))) (node (node (lf 1187857) (lf 116561924391106) (lf 1085497268139327664) (lf 12482723875)) (node (lf 121508719730837) (lf 123709085556881) (lf 3522833) (lf 827478)) (node (lf 3825606697) (lf 121510733373595) (lf 3375457) (lf 3825606697)) (node (lf 1515577) (lf 57731273482311) (lf 9663963152) (lf 1515577)))) (node (node (node (lf 4764803079) (lf 1548349) (lf 13355938164705535475754) (lf 12886147096)) (node (lf 47830433718291) (lf 15638143177) (lf 13872528070710125068344) (lf 11677925422)) (node (lf 53328528793629) (lf 14564368595) (lf 3359023) (lf 15033368672)) (node (lf 1941693) (lf 123709890978005) (lf 3441003) (lf 1941693))) (node (node (lf 109960827576454) (lf 4228243487) (lf 16175177963) (lf 12886179868)) (node (lf 6789122479188201341064) (lf 14832738507) (lf 1056831) (lf 1597632)) (node (lf 123705863954577) (lf 12617996333166656897094) (lf 3350935) (lf 983154)) (node (lf 62125695688745) (lf 6510338135) (lf 3473779) (lf 62125695688745))) (node (node (lf 25840603750407) (lf 1663171) (lf 62129856946257) (lf 13087522846)) (node (lf 50029859659787) (lf 62127843385361) (lf 3293443) (lf 15033983072)) (node (lf 811043) (lf 66526426767385) (lf 3359063) (lf 811043)) (node (lf 3825639475) (lf 123709823778976) (lf 3473789) (lf 3825639475))) (node (node (lf 97316511015049) (lf 12027664485213765386246) (lf 1666395641519816754) (lf 15033172003)) (node (lf 18144022454295) (lf 1728595) (lf 3408159) (lf 933974)) (node (lf 58827026554891) (lf 120960977551514) (lf 3490145) (lf 58827026554891)) (node (lf 12953526425) (lf 13208364209916567371814) (lf 13087408144) (lf 12953526425)))) (node (node (node (lf 9597689991) (lf 1423171021246464028) (lf 129758144512170) (lf 119856968712216)) (node (lf 47830836371475) (lf 12175256454401242972170) (lf 68727329366109) (lf 13087752250)) (node (lf 18143888220177) (lf 16443449557) (lf 3162419) (lf 15704342630)) (node (lf 34637770743847) (lf 139103053766869) (lf 3309933) (lf 34637770743847))) (node (node (lf 2885804043) (lf 106115557105825) (lf 16980517101) (lf 123155772080156)) (node (lf 7969822190145161576584) (lf 14027415751) (lf 1720445433782452286) (lf 1572965)) (node (lf 123705863938201) (lf 1777753) (lf 3293509) (lf 123705863938201)) (node (lf 11879702673) (lf 6376054815) (lf 3408249) (lf 11879702673))) (node (node (lf 96217938927759) (lf 696397) (lf 111225898279995991999184976) (lf 10604027934)) (node (lf 120409073885339) (lf 16174948557) (lf 3449251) (lf 16107044931)) (node (lf 56628003266567) (lf 119311240331416) (lf 3490135) (lf 56628003266567)) (node (lf 7852204085) (lf 106993846205060452603936802) (lf 3408255) (lf 7852204085))) (node (node (lf 1812127763) (lf 1646665) (lf 68727597867123) (lf 102266258800686)) (node (lf 86441664369572614550798350) (lf 63227757748243) (lf 3522847) (lf 14630559834)) (node (lf 12550791339) (lf 53332555817037) (lf 3195235) (lf 12550791339)) (node (lf 32439015923739) (lf 66528037642343) (lf 9664503824) (lf 32439015923739)))) (node (node (node (lf 13355835527) (lf 16980091067) (lf 1941613) (lf 128653061865496)) (node (lf 10268893319) (lf 15772377291) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 88521357631641) (lf 9003002018649834406036) (lf 3359035) (lf 16912449638)) (node (lf 91277957943849737030778894) (lf 139103322218701) (lf 3408241) (lf 91277957943849737030778894))) (node (node (lf 1207006482650996746) (lf 106115490054304) (lf 7584211047) (lf 10469916700)) (node (lf 17044376608779) (lf 13960265870) (lf 8658034801) (lf 1572978)) (node (lf 106113677861009) (lf 66526963769431) (lf 3342663) (lf 106113677861009)) (node (lf 132503030849681) (lf 106390194929471084095471648) (lf 3506553) (lf 132503030849681))) (node (node (lf 10671480967) (lf 1745091) (lf 132506990739664) (lf 10604134430)) (node (lf 1286173) (lf 16175079633) (lf 3383707) (lf 1597560)) (node (lf 11678310534) (lf 12765570287955625001034) (lf 3440987) (lf 11678310534)) (node (lf 1515687) (lf 860261) (lf 3539327) (lf 1515687))) (node (node (lf 5570453523) (lf 7047094345) (lf 68727597867093) (lf 11677646894)) (node (lf 88521357615247) (lf 14228807874) (lf 3260709) (lf 14630666330)) (node (lf 128655344124075) (lf 68725718605901) (lf 3408231) (lf 128655344124075)) (node (lf 103916399648923) (lf 66528037642313) (lf 9664610320) (lf 103916399648923))))) (node (node (node (node (lf 1597575) (lf 103366643826842) (lf 1925227) (lf 10200834072)) (node (lf 14228357269) (lf 14564335817) (lf 66528306077753) (lf 128654538260526)) (node (lf 1318945) (lf 6241853525) (lf 3162411) (lf 128657893703776)) (node (lf 1450125) (lf 68725987057693) (lf 3309929) (lf 1450125))) (node (node (lf 22541666230281) (lf 16980091037) (lf 13429734148749317144652) (lf 86871887822876)) (node (lf 84628054252200188107210772) (lf 6241787981) (lf 1139544861982818492) (lf 12483231802)) (node (lf 106113677910169) (lf 48934106488855) (lf 3522875) (lf 16107061360)) (node (lf 96768768655502) (lf 9298154428528259072156) (lf 3359091) (lf 96768768655502))) (node (node (lf 25839664226315) (lf 680003) (lf 13503521126143666995246) (lf 102265185058846)) (node (lf 50031738724379) (lf 62127843418129) (lf 3195139) (lf 14630469699)) (node (lf 319523) (lf 66526426865689) (lf 3293523) (lf 319523)) (node (lf 63225878454323) (lf 123709823844560) (lf 3391869) (lf 63225878454323))) (node (node (lf 82208726765350394861289480) (lf 1630279) (lf 64329148424243) (lf 1572899)) (node (lf 6936696433977169445004) (lf 132506252353737) (lf 3522841) (lf 835670)) (node (lf 7046897705) (lf 120410684874907) (lf 3408225) (lf 7046897705)) (node (lf 66524279119897) (lf 57731273482279) (lf 95667175669776) (lf 66524279119897)))) (node (node (node (lf 2617434119) (lf 68723570860085) (lf 13355938164705535279146) (lf 10201096216)) (node (lf 17044108140551) (lf 15638012041) (lf 13872528070709319761976) (lf 138550143057966)) (node (lf 18144022437905) (lf 14832804051) (lf 3408175) (lf 138553498501216)) (node (lf 1062952877965000844) (lf 123709890977997) (lf 3457387) (lf 1062952877965000844))) (node (node (lf 109961364504713) (lf 1432179320012783646) (lf 139104127639757) (lf 13087506460)) (node (lf 7969714099905612644488) (lf 15906480331) (lf 909407) (lf 1572950)) (node (lf 123708011454623) (lf 12617996333166656897046) (lf 3547567) (lf 16912449650)) (node (lf 62125695688721) (lf 6510338079) (lf 3506547) (lf 62125695688721))) (node (node (lf 87420906365063) (lf 1728707) (lf 62129856913489) (lf 10603905054)) (node (lf 50031738740763) (lf 62128917192721) (lf 3326211) (lf 835651)) (node (lf 1315106070263562274) (lf 123709622493337) (lf 3408215) (lf 1315106070263562274)) (node (lf 7852171315) (lf 123709555343520) (lf 3506557) (lf 7852171315))) (node (node (lf 97317584773263) (lf 12027736542807803314182) (lf 1666395641519685682) (lf 835619)) (node (lf 17044242358287) (lf 63227757764691) (lf 3440927) (lf 983126)) (node (lf 58827831861259) (lf 120410617757850) (lf 3514795) (lf 58827831861259)) (node (lf 12886417560) (lf 13208364209916567142438) (lf 9664380944) (lf 12886417560)))) (node (node (node (lf 13355786375) (lf 12953559227) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 47830836371463) (lf 12175328511995280900106) (lf 14020102025498824900700) (lf 12482953274)) (node (lf 53328528777241) (lf 14564368533) (lf 3277107) (lf 16107044966)) (node (lf 91277957943850287122169894) (lf 139103053766861) (lf 3211631) (lf 91277957943850287122169894))) (node (node (lf 5033385995) (lf 106115288670369) (lf 16175177933) (lf 10469818396)) (node (lf 7969822190145161560200) (lf 14027415695) (lf 8658067577) (lf 1572966)) (node (lf 106113677893777) (lf 53332287348821) (lf 3342661) (lf 106113677893777)) (node (lf 16174686383) (lf 1843297) (lf 3424633) (lf 16174686383))) (node (node (lf 10671497359) (lf 11953940565911115726914) (lf 111225898279995991999184944) (lf 10604036126)) (node (lf 120409073901723) (lf 14027432081) (lf 3482023) (lf 16107724912)) (node (lf 10846892702916925472774) (lf 123159866572952) (lf 3539287) (lf 10846892702916925472774)) (node (lf 12416606375) (lf 106994141370980030466244642) (lf 3441023) (lf 12416606375))) (node (node (lf 3422740499) (lf 5436416071) (lf 66528306159701) (lf 12886327342)) (node (lf 86441664369572614550765582) (lf 63228026183699) (lf 3178789) (lf 14630568026)) (node (lf 15772016811) (lf 68725987057755) (lf 3309923) (lf 15772016811)) (node (lf 11584834534455804051482) (lf 62129454243913) (lf 9664512016) (lf 11584834534455804051482)))) (node (node (node (lf 11208417415) (lf 139100906021021) (lf 68727060930667) (lf 131951596797976)) (node (lf 10671546503) (lf 1053962173263995074) (lf 139104597410012) (lf 12483084346)) (node (lf 88521357631633) (lf 52232775721043) (lf 3391803) (lf 131957099724906)) (node (lf 97318524510375) (lf 123709890863261) (lf 3441009) (lf 97318524510375))) (node (node (lf 10537279629) (lf 106115489988768) (lf 7584210991) (lf 10469965852)) (node (lf 32437673631771) (lf 13557612686) (lf 8658034785) (lf 1572984)) (node (lf 123708011454617) (lf 53332287348761) (lf 3162443) (lf 123708011454617)) (node (lf 12953460881) (lf 106390194929471083827036192) (lf 3539321) (lf 12953460881))) (node (node (lf 11745222791) (lf 1679561) (lf 132506990739632) (lf 10604183582)) (node (lf 51131384569877) (lf 15101206673) (lf 3244301) (lf 16913031292)) (node (lf 3288670247) (lf 12765570287955625000986) (lf 3473755) (lf 3288670247)) (node (lf 1515671) (lf 893029) (lf 83572547584016) (lf 1515671))) (node (node (lf 29139004497941) (lf 7047028745) (lf 68727597867061) (lf 119858445107246)) (node (lf 87971601793174) (lf 14631461058) (lf 3309861) (lf 14630715482)) (node (lf 1450155) (lf 68725718605853) (lf 3424615) (lf 1450155)) (node (lf 103916399583387) (lf 66528037642281) (lf 9664659472) (lf 103916399583387))))) (node (node (node (node (lf 1589382) (lf 103366643761306) (lf 59930565173323) (lf 95667712540696)) (node (lf 1237015) (lf 15638077641) (lf 13872528070710125199448) (lf 131953073193006)) (node (lf 18144022470681) (lf 7852499029) (lf 3244331) (lf 131956428636256)) (node (lf 1941681) (lf 68725718556701) (lf 3359083) (lf 1941681))) (node (node (lf 40133852274697) (lf 4228341807) (lf 139104396091627) (lf 95667980976156)) (node (lf 84628054252200188107210760) (lf 7315529805) (lf 1056879) (lf 138550948364346)) (node (lf 123705863954585) (lf 52232641470535) (lf 3277117) (lf 16107110512)) (node (lf 96218677297294) (lf 9298167940976408625308) (lf 3391859) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 811075) (lf 1974385) (lf 12886196254)) (node (lf 32437673615379) (lf 62128917192777) (lf 3227907) (lf 14631329882)) (node (lf 352291) (lf 66526963769417) (lf 3342675) (lf 352291)) (node (lf 11289668610479358230546) (lf 1013430876934635680) (lf 3416479) (lf 11289668610479358230546))) (node (node (lf 82209907356971112272592904) (lf 56630687899719) (lf 63228563054643) (lf 704547)) (node (lf 8117414157133615939724) (lf 132506252353681) (lf 3522845) (lf 15704342614)) (node (lf 1400875) (lf 120960977617098) (lf 3440993) (lf 1400875)) (node (lf 66524279021593) (lf 61029808365639) (lf 102264245534736) (lf 66524279021593)))) (node (node (node (lf 4764917767) (lf 68723570860061) (lf 13355938164155175485482) (lf 13087473688)) (node (lf 47830836387863) (lf 1663051) (lf 2072701) (lf 12886425658)) (node (lf 53328528793625) (lf 16443416787) (lf 3457327) (lf 16107044965)) (node (lf 1433647) (lf 139103322218715) (lf 3539307) (lf 1433647))) (node (node (lf 2885787659) (lf 106115557171377) (lf 16980484331) (lf 10469687324)) (node (lf 7969822190145161576596) (lf 14832771277) (lf 909375) (lf 14631305306)) (node (lf 88521223381137) (lf 12617996333166656798742) (lf 3178821) (lf 16912449656)) (node (lf 62125695639569) (lf 6376087639) (lf 3252619) (lf 62125695639569))) (node (node (lf 96216999387271) (lf 1859779) (lf 62129722695761) (lf 119857371365406)) (node (lf 102815008792731) (lf 12396716473473078755400) (lf 3350935) (lf 1597542)) (node (lf 1368103) (lf 123709622395033) (lf 3424599) (lf 1368103)) (node (lf 4094107701) (lf 1013430876934635680) (lf 3359103) (lf 4094107701))) (node (node (lf 114909770817673) (lf 13490512007) (lf 1666395090623021106) (lf 16107044899)) (node (lf 86441664234464075638292494) (lf 63227623530515) (lf 3473695) (lf 16912449622)) (node (lf 10994520702000933650442) (lf 1810525) (lf 3539297) (lf 10994520702000933650442)) (node (lf 1531963) (lf 13208364209366475784230) (lf 119856431841296) (lf 1531963)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 129758144315562) (lf 10201374744)) (node (lf 87421443301511) (lf 14698520779) (lf 14020102025498824900668) (lf 119859250413626)) (node (lf 53328528777233) (lf 16443482325) (lf 3309875) (lf 933990)) (node (lf 91277957943850287122169870) (lf 139103322218709) (lf 3285391) (lf 91277957943850287122169870))) (node (node (lf 5033517067) (lf 869298094524989600) (lf 1135039063399416012) (lf 128653330300956)) (node (lf 1269787) (lf 13960298694) (lf 8658067569) (lf 15705047146)) (node (lf 123705863938193) (lf 66526426882133) (lf 3162439) (lf 123705863938193)) (node (lf 106114751783057) (lf 106390194929471084095537232) (lf 3449251) (lf 106114751783057))) (node (node (lf 11745239183) (lf 1646787) (lf 111225898279995991998988336) (lf 128653464518686)) (node (lf 102265185861787) (lf 15101206729) (lf 3514795) (lf 1597554)) (node (lf 10847144904496058220550) (lf 1794139) (lf 3359067) (lf 10847144904496058220550)) (node (lf 12416606359) (lf 1859778) (lf 3473791) (lf 12416606359))) (node (node (lf 5570224147) (lf 4899528713) (lf 66528306159669) (lf 11677491246)) (node (lf 86441664369572064459407374) (lf 102157552558725185994768402) (lf 3195173) (lf 128657491050586)) (node (lf 15772115115) (lf 53332555816989) (lf 3342691) (lf 15772115115)) (node (lf 11584834534455803985946) (lf 66527500755017) (lf 128652524994576) (lf 11584834534455803985946)))) (node (node (node (lf 13355901063) (lf 12953559197) (lf 62129722712141) (lf 10201481240)) (node (lf 1253401) (lf 1679437) (lf 139104597409980) (lf 128655343566906)) (node (lf 106113677910173) (lf 48934106587207) (lf 3440955) (lf 15704408170)) (node (lf 792729753094504590) (lf 139103322218653) (lf 3457393) (lf 792729753094504590))) (node (node (lf 112160656195725) (lf 106115221553312) (lf 7449960551) (lf 138548935098396)) (node (lf 50029859676187) (lf 1712209) (lf 8657969249) (lf 16913006716)) (node (lf 123708011454609) (lf 66526426882121) (lf 3342667) (lf 123708011454609)) (node (lf 16174817457) (lf 106390194929469984315408416) (lf 3187075) (lf 16174817457))) (node (node (lf 11745353871) (lf 1745097) (lf 132506990543024) (lf 138549069316126)) (node (lf 85837127663781805736280076) (lf 16174948497) (lf 3375377) (lf 14630469718)) (node (lf 3825541159) (lf 12765570287955624935450) (lf 3490139) (lf 3825541159)) (node (lf 1466519) (lf 958565) (lf 85771570872336) (lf 1466519))) (node (node (lf 117108525703317) (lf 14027399367) (lf 2064629) (lf 123156980039726)) (node (lf 87971601793166) (lf 1744981) (lf 3326245) (lf 138553095848026)) (node (lf 1548459) (lf 68725987057749) (lf 3457383) (lf 1548459)) (node (lf 102816351084699) (lf 108807456308923179341512744) (lf 138548129792016) (lf 102816351084699))))) (node (node (node (node (lf 1105927) (lf 102816283967642) (lf 13355938164705535475786) (lf 102264782405656)) (node (lf 17044108140563) (lf 14027399305) (lf 13872528070710125199416) (lf 11677876270)) (node (lf 18144022470673) (lf 102762974726248130400632852) (lf 3309867) (lf 15033319520)) (node (lf 1548429) (lf 68725718491165) (lf 3391851) (lf 1548429))) (node (node (lf 84122371432583) (lf 4228341791) (lf 132507057873101) (lf 102265050841116)) (node (lf 84628054252200188107194376) (lf 7315496973) (lf 1056863) (lf 1572931)) (node (lf 106113677910161) (lf 47834326425623) (lf 3162431) (lf 138554572243056)) (node (lf 1450033) (lf 6510338139) (lf 3424627) (lf 1450033))) (node (node (lf 25840603750411) (lf 1630403) (lf 62129856946281) (lf 10603749406)) (node (lf 32437673615371) (lf 53331750363153) (lf 3260675) (lf 15033172035)) (node (lf 417827) (lf 66526963769369) (lf 3375445) (lf 417827)) (node (lf 1523891) (lf 123709823844512) (lf 3441021) (lf 1523891))) (node (node (lf 82209907429036952849072136) (lf 56630687883271) (lf 1666395641519816786) (lf 14630469667)) (node (lf 1302559) (lf 8855446076609772716176) (lf 3359007) (lf 16107044950)) (node (lf 58827831894059) (lf 120960977617050) (lf 3473761) (lf 58827831894059)) (node (lf 1405154423310975000) (lf 13208364209916567371846) (lf 12886081552) (lf 1405154423310975000)))) (node (node (node (lf 4765048839) (lf 68723570810909) (lf 129758144512202) (lf 10201251864)) (node (lf 47830433718279) (lf 58829979607051) (lf 70926889361469) (lf 12482797626)) (node (lf 53328528793617) (lf 14832836821) (lf 3522863) (lf 983141)) (node (lf 26941189349415) (lf 123709890977949) (lf 3244397) (lf 26941189349415))) (node (node (lf 1812062219) (lf 106115557171361) (lf 139104396091597) (lf 119857237147676)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 778303) (lf 15033958496)) (node (lf 106113677893785) (lf 12617996332616565440534) (lf 3195205) (lf 106113677893785)) (node (lf 12953460911) (lf 6376087583) (lf 3375481) (lf 12953460911))) (node (node (lf 9731956871) (lf 630857) (lf 62129722695729) (lf 123155906297886)) (node (lf 120407194837147) (lf 15101206733) (lf 3416479) (lf 15705071722)) (node (lf 56628003282983) (lf 123159866671256) (lf 3473751) (lf 56628003282983)) (node (lf 3825639445) (lf 63229100089443) (lf 3383707) (lf 3825639445))) (node (node (lf 7674638256168252850316) (lf 109964519030918) (lf 2007157) (lf 983075)) (node (lf 86441664369572614550798358) (lf 63228026216531) (lf 3490079) (lf 123159932829786)) (node (lf 10994736881380117200906) (lf 53332555817045) (lf 3162467) (lf 10994736881380117200906)) (node (lf 33539064487963) (lf 1908841) (lf 123154966773776) (lf 33539064487963)))) (node (node (node (lf 11208351879) (lf 139101174472891) (lf 129207784521898) (lf 10201382936)) (node (lf 10671562903) (lf 15772262603) (lf 14020102025498824769596) (lf 123157785346106)) (node (lf 53328528744465) (lf 14832803989) (lf 3211577) (lf 983142)) (node (lf 91277957943850287122137102) (lf 123709890928797) (lf 3375473) (lf 91277957943850287122137102))) (node (node (lf 15944059559947) (lf 106115490054320) (lf 7584211051) (lf 131951865233436)) (node (lf 17044376608787) (lf 13960298638) (lf 8658067553) (lf 16107700336)) (node (lf 123708011454621) (lf 53332287348809) (lf 3211591) (lf 123708011454621)) (node (lf 132504104607919) (lf 106390194929471084095537184) (lf 3473785) (lf 132504104607919))) (node (node (lf 96217938911367) (lf 1679555) (lf 111225898279995991730552880) (lf 131951999451166)) (node (lf 119859250954395) (lf 16174948553) (lf 3547567) (lf 983107)) (node (lf 11745419399) (lf 51133398278171) (lf 3391835) (lf 11745419399)) (node (lf 1515699) (lf 827491) (lf 3506559) (lf 1515699))) (node (node (lf 3422773267) (lf 5973352521) (lf 68727329415221) (lf 13087653934)) (node (lf 88521357615255) (lf 102158438020455122562727954) (lf 3227941) (lf 131956025983066)) (node (lf 129205167055019) (lf 68725718605909) (lf 3359079) (lf 129205167055019)) (node (lf 11584834533905444192282) (lf 66527500754985) (lf 131951059927056) (lf 11584834533905444192282)))) (node (node (node (lf 13356032135) (lf 16980123837) (lf 68726792478797) (lf 10201530392)) (node (lf 31337759301641) (lf 5436448843) (lf 139104597278908) (lf 131953878499386)) (node (lf 123705863954589) (lf 48934106587159) (lf 3473723) (lf 15704457322)) (node (lf 96768768688294) (lf 9298167940976811344028) (lf 3482023) (lf 96768768688294))) (node (node (lf 1171471) (lf 581699) (lf 7449960495) (lf 10603487262)) (node (lf 50029725442067) (lf 62128917192781) (lf 3162371) (lf 704579)) (node (lf 8264866511433774596240) (lf 66526426882073) (lf 3211601) (lf 8264866511433774596240)) (node (lf 132504104607889) (lf 123709890896033) (lf 3219847) (lf 132504104607889))) (node (node (lf 783713206245908614) (lf 1745101) (lf 132506722107568) (lf 11677319203)) (node (lf 103914386186389) (lf 132506252353741) (lf 3408145) (lf 15033172054)) (node (lf 7046766631) (lf 12765570287405265141786) (lf 3318163) (lf 7046766631)) (node (lf 101167016493206) (lf 61029942616163) (lf 86871082516496) (lf 101167016493206))) (node (node (lf 10470228117) (lf 14564270279) (lf 2007252) (lf 11677769774)) (node (lf 87971601760398) (lf 5973385299) (lf 3162407) (lf 15033213024)) (node (lf 1941675) (lf 53332555767837) (lf 3178857) (lf 1941675)) (node (lf 846779546229620890) (lf 108807751488355205353373736) (lf 85772107743256) (lf 846779546229620890))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbe2f781ab0cf9 0x1cc62f381ab0ce5 0x1cce11f824507cd 0x1cd60a1814907d1) (w 0xada39bc28304c1 0x115a39cc2bb04fa 0x10ec340473b8e62 0x1104342473d8e26)) (q (w 0x65239ec73d0872 0x173c2bb473f808a 0x139e2e784e68e83 0x1d0e38083f10e11) (w 0x186a3a2c3470c2d 0x1d1e3928705068e 0x1c02169c2d3056d 0x16ca3a2c7170e8a))) (q (q (w 0x16d42cd47498b6a 0x173c284474b8b66 0x1d3e2da85648e9b 0x1d4e1dd87518b66) (w 0xfc424247558912 0x1d6627385608eaf 0x1d6e26c85cd0961 0x17323aec5cf0b5d)) (q (w 0x12c42b0875f8b9e 0x16ba3b1c3bb0ec3 0x173c28c47658e82 0x1c4c16585f28ecf) (w 0x1dae16585de8ed3 0xfb42bec4d30af9 0x1d7e3af85ae8edb 0xa641b2476f8962)))) (q (q (q (w 0x1dce2e785968ee3 0x13542dc45cd8b9a 0x1dde26b84f08eeb 0x18da3bcc1770349) (w 0x12c23bdc6f706ea 0x135c2ec45d78bae 0xaea278c4f10962 0x98c15c477d84c6)) (q (w 0x1e0604a80fe8eff 0x45c1dd478380b6 0x89433947858596 0x1e2619c86aa8f0f) (w 0x1e2e21b843d0e25 0x1e361d383a90db9 0x1e3436f83ad0ddd 0x1e3e06580f08f1b))) (q (q (w 0x65239dc3f10e75 0x16f4288479182ce 0x6a41fd84528a23 0x122c3a584528353) (w 0x12cc20d83f10f27 0x4ac07f4795887a 0x4bc09886ae8f2f 0x1abc1c686bc8f33)) (q (w 0x109422c479b8d5a 0x170c2e285628f3b 0x1e8616c83ca8f3f 0x123d1c6c10009) (w 0x88432e46db8db6 0x15ac2b447a58c8a 0x1ea617183ca8f4f 0x15523d5c3ad0c99))))) (q (q (q (q (w 0x1eb62b085558b9e 0x13a43d7c5c50a35 0x1a4634880048f63 0x344362c6c50009) (w 0x15542e047b38d22 0x1ede35480048f6b 0x14ca3dcc6c90009 0x1eee27e8253099a)) (q (w 0xe543dec2d504c1 0x1efe1e383cb0732 0x12c23dec38b0f79 0xb3c1e445d38ba6) (w 0xd341a582610732 0xe5413047c18f7e 0x61411d47c38732 0x1f1e10f84a10f8b))) (q (q (w 0x1f261c9829506d1 0x1e8a286c4d30a19 0x19f23e5c7b90752 0xea435547cd80ba) (w 0xb3c13047cf8d5e 0x19741d886ec8fa3 0x19141d886aa8fa7 0x92412583648fab)) (q (w 0x1dd63ba84888faf 0x13ac3ecc5b50a99 0x15223eec32d0fb7 0x1f7e2d785498b9e) (w 0x19123f0c489065a 0x25c05447e3844e 0x135c28747e583d2 0x1dd63ba85508a1f)))) (q (q (q (w 0x1f9e10f81af0475 0x15821c9c39304c1 0x17142e147e98a92 0x13be26a84ee8fd7) (w 0x135626a85690771 0x13f23f6c52d04a5 0x193a266c14b099a 0x80227ec3b10752)) (q (w 0x1fbe109823702f6 0x1a4a3f8c0d30201 0x1b123f9c6970752 0x17408047f581a6) (w 0x1fe60db82368fef 0x155a3fdc79f0779 0x1ffe2a587fd8b8a 0x12cc32e480186b6))) (q (q (w 0x201625986ba9007 0x1c22403c4b90d75 0x1c22404c4b70966 0x1aea405c4b9097a) (w 0x8ea406c6af0976 0x204610f880f837a 0x38618b80e10105 0x204e32083b10cf1)) (q (w 0x9ba40ac05f0571 0xaa41304817848e 0x20661e482b50492 0x20623eec7dd01e5) (w 0x3841e342cf859e 0x89c33848198166 0x894321481b8c82 0x20a40dc81b0452)))))) (q (q (q (q (q (w 0x206407d831301be 0x4ec11c80970fca 0x1eac32547e583d2 0xec41d786dc8f57) (w 0x192400247ab8f56 0x191411486729033 0x207e0bf819e903b 0x208616c81b308ba)) (q (w 0x1baa411c3f107d5 0x12412c65b0762 0xeac32548278cee 0x1952414c4fd0dbe) (w 0x1002415c659079e 0x20b622e845b050a 0x20be21e84390e35 0x1a6c32980bb0c65))) (q (q (w 0x13c627880f29063 0x202c38284bb0e49 0xa0c144845e9017 0x1676269859c9067) (w 0x20d638d843f0d09 0x20d421d84370d05 0x19e419c8688906b 0x1c2c1bd86ee906f)) (q (w 0x62420a48398c62 0x7640d1441582fa 0x161241ec1a71077 0x21062d7883f8b9e) (w 0x210e07f80950009 0x210c422c1230f9d 0x1c24364833f0c26 0x211e27e83a900ba)))) (q (q (q (w 0x784380883d0f29 0xea402e8709108e 0x76c07f479589fa 0x76c0678100907b) (w 0x20ec0db81b90282 0x1c0c3ca8705107a 0x1e341d4805d0e16 0x17441e884509fa)) (q (w 0x59c0fa414189fa 0x1a5c3188795841a 0x12bc05a80d3019e 0x20ec0ed81009077) (w 0x11c438348478a32 0x211c26c85af0912 0x129c4228613067e 0x1c243c684fd03c2))) (q (q (w 0x50433e87030e16 0x50627e883d0752 0x504422c0590f95 0x16d42d3414189fa) (w 0x114c3b9858489fb 0x173e2e785a28ee7 0x1e8a423c1410dbd 0x173c2cb484980b2)) (q (w 0xdac06783a49097 0x92c12b82590fae 0x16bc24542598492 0x125c26885c6874b) (w 0x122410685b38b66 0x2122426c4710fe6 0x210a427c8290282 0xaf415c48438246))))) (q (q (q (q (w 0x34c1c1884c90a3 0x76c080862d0dd2 0x213c0f084a7023a 0x20a40a088470f9e) (w 0xd1c414884f107a 0x1fac2d841db908e 0x5040ed860e907b 0x20a43e782591086)) (q (w 0x504376878d109e 0x12fa0a0c1410dd6 0x427981db8b7a 0x11cc24448478296) (w 0x213e02c87b8909b 0x1692429c4710cb5 0x173c2d748558b8a 0x20a242cc46910af))) (q (q (w 0xfb242dc3a91092 0x70419281df029a 0x15dc2d1846908ce 0x213c41443258956) (w 0x17142bc457790b6 0xc4c04145a38b4a 0x1972054c0a90162 0x7040ef431390a6)) (q (w 0x12fc00045a5829a 0x26c00244bf8982 0x33c08e80fc8983 0x84c0bd823690a7) (w 0x1304080417982f2 0x1e34414825910b7 0x1fac2cc485d8aee 0x6840be823690bf)))) (q (q (q (w 0x19e40db845e90c3 0x59c15e86e707de 0x7d41de8757090a 0x133c28c85630b62) (w 0x125c2e085c309b2 0x1bac3718471068e 0x34c3f9820d0dd2 0xe0c089885d016a)) (q (w 0x1bb4421860f0c5a 0x12bc25386df0dca 0x1e34414885304b2 0x60411e485d8aee) (w 0x2182432c23910c7 0x21862bb8141035e 0xc92433c47108d5 0x1c141e787570eba))) (q (q (w 0x1c1c3808471067e 0x62404d8709105a 0x1c2c0a084a7046e 0x210c3dc86130e06) (w 0x15dc3c6882904b2 0x11a2192c85d0752 0x142c2d381930b4a 0x14740b384cf09a2)) (q (w 0x34c41d86970a36 0x1c040808471079e 0x12ac04d87090e0e 0x69c414878d095e) (w 0x1c0c38587b9064a 0xea42bb88610cfa 0x142a0a0c14110ba 0x134628d83258b8a))))))) (q (q (q (q (q (q (w 0x14760d2817b0345 0x1a220a0c1410f9d 0x9822bbc6a302ce 0x135c29145a585ae) (w 0x148e14c840e89af 0xf542d3c17f081d 0x1e3441482590532 0xf5420b475d8282)) (q (w 0x9643ae81410532 0x1d9c2e041419052 0x1d7602c80fe84b3 0x10420a0c1410f19) (w 0x105a3b3c1650832 0x20ee14c85a78b4e 0x1e3242ec2990575 0x1d4424548618532))) (q (q (w 0x10942084869877a 0x21b6237849a90d7 0x1baa437c4250935 0xbe2438c7090752) (w 0x21ce1b583690722 0xaec15b826d05cd 0x21cc07c800505cf 0xf5420784250856)) (q (w 0x49c43081410d92 0x3e417387a28d93 0x103c212842b10e6 0xea409386c107aa) (w 0x21840a087cf0d92 0xe4e1c8839285cf 0xb9e41482e70f19 0xaec360c01d0f95)))) (q (q (q (w 0xb9c430882901fe 0x11fa173c829108a 0x106443646c98622 0x167c2c547cb88ce) (w 0x682430c51f0b3f 0x682436c17f030a 0x1284439c17d0302 0x21840fa487590da)) (q (w 0x106424d48778816 0x21ee2e2858690f3 0x59c0fa88610811 0x14741e7867910c3) (w 0x7c37182090832 0x1e8c3f9849f0936 0xbe405a80d3061a 0x1ba41c9836506d2))) (q (q (w 0x50425784ab0dca 0x91c3c6882905ce 0x21f615d82b704fa 0x1c0433e83cf10c1) (w 0x7c10484190a3a 0x143f9849f0936 0xbe405a80d3061a 0xe4c383836506d2)) (q (w 0x9f443e83a90e06 0x12ac15d82b7048e 0x20a41738141095e 0x8cc22f48618f1a) (w 0x70438287cf03be 0xf9c0fb83ef0e86 0x133c26985790a3e 0xf3c20685870b16))))) (q (q (q (q (w 0x218414684af0956 0x59c05a870101fe 0xb9c381851d0cfa 0x20a408080d30fe6) (w 0x1b0400f87070f1a 0x92400282630562 0x86424f46c190c2 0x34c1b382f9061a)) (q (w 0x21fe0c4849a90fb 0xc3417c4881893e 0x221621881409107 0x221425081811059) (w 0x87c3e748858282 0x1d0c22848878282 0x102c2c284d90b2e 0x1064436867d02ce))) (q (q (w 0x221438288870942 0x1c0c14684ab094e 0xae443e87f3057a 0xea40a082e70d82) (w 0x20a43c688610492 0x1b0616b82b88b0b 0x20a42c2836110b5 0x161643082490f1a)) (q (w 0x92441480d310b5 0x103242dc78d10c2 0x1304414486d879e 0x128243ec8610492) (w 0x102c10488858832 0x146c25784ab03ea 0x21d433c48898b0e 0x8da43ac6e502ce)))) (q (q (q (w 0xd1c24481e1030a 0x1f3c421860f10e2 0x221c250849f08de 0x21d444484cf0b62) (w 0x21f408080b506c2 0x1b7c372885b0fe6 0x2184124828d0b0a 0xb9c0a084a70f1a)) (q (w 0xc942c341419052 0x12bc255840d032a 0xc9620c845885cf 0xdaa2c2c3150941) (w 0x15022c3c2490496 0xfc443445418b7a 0x11bc244478d8596 0x14ee2de853a8fe7))) (q (q (w 0x210e12982910a5a 0x50641488450281 0xf1c1e583890f79 0x20a616c83c28f7b) (w 0x211602c805d104d 0x122a3c0c0590f01 0x85c24f485b87de 0x21a619f848a90c3)) (q (w 0x1eda438c41b0931 0x1643db4875803e 0x21d4443c2bb10fb 0xeb435687d50532) (w 0x221c3ea48758d56 0x221c00f8004910f 0x106c35e488b8d52 0x133c2cb888908aa)))))) (q (q (q (q (q (w 0x64c284850b09b2 0x129c339873102ce 0x1adc0ab84af0956 0x53415c82bd05b2) (w 0x7c14688750d6a 0x4a44458361016a 0x1ab408080d30d1a 0x6c07f86ab075a)) (q (w 0x1aa400287d50f9e 0x115200dc7d510fa 0x16d42bd45098836 0x16d616a87d08af7) (w 0xe2c13047d18d52 0x8416a802a90eb 0x1162015c01b0572 0x106c35b82d58802))) (q (q (w 0x134c2c5840b0832 0x12ac10681f50a3e 0x82443b440b895e 0x1af424d849f0832) (w 0x9841e183110816 0x59c015826d0562 0x1a3435a851d0ce6 0x4a43148299052a)) (q (w 0x2d4002836101a6 0x3fc08f81250d5a 0x1aac3ea83ad0202 0x1aa425784ab0282) (w 0x1aaa015c28d0036 0x982158c6ad075a 0x21f43ea436184fe 0x102e443802b8056)))) (q (q (q (w 0x1243bc87d0201 0x1022443c6a904da 0x162c229819307c6 0x133c26985970a16) (w 0x146428d851f09b2 0x129c106841b03ea 0x64e0b384af0956 0x64a267c38910e9)) (q (w 0xcfc24444d38e62 0xac43e82b689b3 0x134c339450b8faa 0x6c2d386b50a3a) (w 0x1af200dc68d016a 0x1adc00d84d39102 0xb6418686b307aa 0x1f4443e862905b6))) (q (q (w 0xda43ea80d3019e 0x142c01586a906ca 0xe24158401b8562 0x9f400d82ad04c2) (w 0x1f3c20586a90a16 0xae1e786b48037 0x1302158c7cb080d 0x1f5400d840b8d52)) (q (w 0x142e0c487c48037 0x1e8a28cc05d0575 0x1228dc6c5075a 0x76c296451f8c1a) (w 0x9820edc2530002 0xab41e342e385c6 0x97c1a8852d8796 0x84c102458b84b6))))) (q (q (q (q (w 0x1eee3dd814a8f8b 0xf1a3e5c1810471 0x126a3e7c3c90506 0xeb433d47d18622) (w 0x97c1d047d58cf2 0xb2c1dd439f873e 0x21d62b585a08743 0x127a440c2990569)) (q (w 0x127c3454889871a 0xec404680ee9117 0x223e2e284e8911b 0x1d7e258875f0911) (w 0x1d841db489188e2 0x224e3fe85d08ec3 0x12dc1b984b106b2 0x7940524895874e))) (q (q (w 0x7c423648978046 0x106c20341f1881a 0x89c0774899886e 0x4bc11c489b8196) (w 0x155e4478556913b 0xd361a6834b04c1 0x116216fc2df05c5 0xeea171c45f030a)) (q (w 0x2ec07747598eb2 0x1d4c245488f844e 0x17fa3a9c3f1068e 0xeda44fc5db020e) (w 0x16aa3d6c35b0f5a 0x22862ae84670ad6 0xa4c26585290a79 0x21d42b448a38002)))) (q (q (q (w 0xfcc16284508ad3 0x21d61ba862487e7 0x15362a6874f076d 0x1d3e19587db01e5) (w 0xeda3acc75901dd 0x88411c47db868e 0x229e2e884b0914b 0x1892454c3830ec1)) (q (w 0xdcc1ba868b0436 0x222e1b9888b0437 0x222a455c3730ec1 0x85444e488b86da) (w 0x170c2e285d0915b 0x171624985c38962 0x12522e8c53304a5 0x4ec3e048af8b82))) (q (q (w 0x15462b585509163 0x7dc459c4d70bb1 0x49440e41f78962 0x1d5c3a58450916b) (w 0x1a04342873d07e2 0x22e615e8450916f 0xad245dc0bd0c81 0x7ca45ec2b70032)) (q (w 0xb6445e48bf841a 0x1e0609287809183 0x9be15a88bd04dd 0x230e33b88bd0009) (w 0x206c462c12b0ce5 0x23263b78756918f 0x12c2465c88d0c81 0x4ec33945cd8b9a)))))))) (q (q (q (q (q (q (q (w 0x207410b881a919b 0x23461f883e6919f 0x1594469c7d90655 0x114442f849291ab) (w 0x235e00b82b890bf 0x9842da829704dd 0x236e065835c91b3 0x14b2298c53104a5)) (q (w 0x1d44242452d8256 0xfb40af83fe91bb 0x15ac2ae415f87ce 0xffe45984b087db) (w 0x1a04342873d1191 0x15ae09d88b48abb 0x19f2459c09b01fd 0x1f541d487710712))) (q (q (w 0x108412943a98cf2 0x224c1ad45338a66 0xc3c1e547d58962 0xea446c48938792) (w 0x12121d4c6770282 0x5341f448b587de 0xf5612683d49193 0xbea17cc24b05f1)) (q (w 0x92414d42fb8496 0x92e12588828537 0xff23abc4b90ead 0x90414943fd87b2) (w 0xa4612082908527 0x7120b7c14502dd 0x50c0a941c5828e 0x108e1ed842282a7)))) (q (q (q (w 0xbd217bc24305ed 0x5140b642f58486 0x5560a1815482db 0x9a2135c23f04d5) (w 0x5241e84269847e 0xf4e0a483d287a3 0x1e12441c3af1135 0x12e40d44785897a)) (q (w 0xe8625e83a08353 0x1cea44dc2411145 0xe9c455473b8872 0xeae1d587589147) (w 0xb3a3acc3a70f59 0x12ec3a942cf84b6 0x1eb608588828ea7 0x23c6c4bd0f19))) (q (q (w 0x132c00044c98992 0x130e26180008997 0x2262c4c50001 0x13cc0a54001898e) (w 0x13ce27a814a898f 0x52a27ac4f70295 0x13ec0a544f789f2 0x8ae293822a8297)) (q (w 0xc1a129c52f04a5 0x164c22143078a8e 0x13e62ec84b08887 0x1382258c5d50961) (w 0x14ac27144e18a56 0x139629584e489c7 0x14d227dc5bd0add 0x16f427f45278b7a))))) (q (q (q (q (w 0x140e2de850289ff 0x15c2115c5bd0455 0x16fc261452b8b7e 0x13ce2df84f28987) (w 0x1312129c5bf04a5 0x16b427a44c58b5a 0x62ca800089eb 0x150a27bc59509ed)) (q (w 0x157c264452f8abe 0x14c62af85308993 0xf42265c5290995 0x9141e943d1848a) (w 0xf461eb83d087a7 0x121e9c3d707a5 0x1b3400243d7849a 0x14d636a80048a53))) (q (q (w 0x122a1c6d30009 0x1b6400245478c56 0x15be36780048abf 0x6a22b8c5e90009) (w 0x8943ca41a98876 0x165625c873a8b27 0x14c22d6c4b71145 0xad22dec33d066a)) (q (w 0x26c41345bf84c6 0x614200845e8bab 0x30c45f45d985aa 0x18ae09b86728bd3) (w 0x1eea366c36d0791 0x20f43ab46cf84ee 0xfd41fb87ba8e77 0x14be29785148f2b)))) (q (q (q (w 0x228e103817d0405 0x14522e6c5cd08a9 0x4941a848ab8992 0x237e10b8888917f) (w 0x9ba470c8c50c81 0x218434548e3852a 0x239621782d490c3 0x1902473c0b501f9)) (q (w 0xa6c15a48e981e2 0x22642cf84b091d7 0x23b63418685106a 0x3cc04980910995) (w 0x23c610e823a91df 0xf22479c7fd114d 0xb861cd82e1026a 0x223247ac62b0791))) (q (q (w 0x181431288f7817a 0x23e6081813b026e 0x234a47dc8450c81 0x1282469c4eb067e) (w 0x106c2e648fd842e 0x2d417483668b9b 0x240644688ff8656 0x3ba481c2d90791)) (q (w 0x8ea077c5d709de 0x115c24b81a70412 0x156c2aa859d0b82 0xacc473835c8ab7) (w 0xd72473c40f051a 0xa3433d88e71176 0x142c2ad83a9081e 0xf541cb86250616)))))) (q (q (q (q (q (w 0x217c20d8683077e 0xdb41c482bd0e7a 0x9841ca868b0d0a 0x1a141f886730cee) (w 0xe54345868708e2 0xea6340867704c2 0xea22adc1e90c09 0x15e21d4c68905b2)) (q (w 0x106424945798fd6 0x22ee3da835a90bf 0x2341ad87ff0655 0x19e43ffc2ef067e) (w 0x4ec3208605017a 0x18941e586870256 0xdb41c4867b072e 0x19dc130830f0d12))) (q (q (w 0xf2a1cbc6730752 0xea41cb83af11c2 0x9841c4867b061e 0xbbc33c43898cee) (w 0x16ac1f6835a872f 0x22342ab835a8753 0x4ec3208605017a 0x125a2d5c1030256)) (q (w 0x239e10680c31176 0xd6423384050925 0x233430244058fd6 0x16ac3394905867e) (w 0x241e14d826e8b57 0x125c2f4846306b5 0x2426214845c88c7 0x3ba485c0bd0ffd)))) (q (q (q (w 0x16742ca490d811a 0x2446186849e921f 0x8da489c3fb0f75 0x122c46781a703c2) (w 0x16742d7868b08ae 0x1ffc2a7854906f6 0x190404680bd0656 0x15ac302833f0256)) (q (w 0x19cc177862b0c4a 0x23e4320454f87e2 0x153c33c49158256 0x234a2a7c4ad0d02) (w 0x190417788f9011a 0x234e09d86050256 0x153c33988f98cf2 0xe241e183c7057a))) (q (q (w 0x153e34286870d12 0x245e238841b116d 0x190248cc0170009 0xacc042808d0f2e) (w 0x1a0c2a4840f0656 0x22dc3ab841b0b5e 0x11c428583d50d02 0x1a2a48dc2bd0d0a)) (q (w 0xbbc48d891d8f8e 0x1a241c488930ce6 0x19e41a586050662 0x1a1c33b82610a9e) (w 0x1ffc1bd88609237 0x21860958641017a 0x19ca2d9c5b30911 0x18ac31288c710c2))))) (q (q (q (q (w 0x234e469867290c3 0x19e4302891b10c2 0x9842a7834b0622 0x1a1c34483890cee) (w 0x234085874e8a9f 0xe244144861867e 0x247e42a84669237 0x24862a783891205)) (q (w 0x1894320837b1215 0x181433981370256 0x14c42c8490b8ad6 0x109448345918846) (w 0xe24485868b0936 0xf0418883550d0e 0x19dc130891b0cf2 0xca41f28466920f))) (q (q (w 0x19e448388d29217 0x1a1c344854f1242 0x241e48b86848a9f 0x12842378419116d) (w 0x241c34588cf1112 0x1dc41b3868301a6 0x106429148cf857a 0xf5448388b70d06)) (q (w 0x181419f82bd08e2 0xa641b445238ad6 0x1a2c43f8888916f 0xcfc467830d0a46) (w 0x15ac30283c30cf2 0x98434383c7118e 0x1a0a291c3890cee 0x21fe15e8771120e)))) (q (q (q (w 0x2472025c04b01fd 0xcc434383c910fe 0x98429183090ce6 0x226243fc3890cee) (w 0x11c41e787571082 0x1dc434186811083 0xa3434286890d0e 0x237c345489986ca)) (q (w 0x19cc43f88c71132 0x148c19883090622 0x1a241c4867704c2 0x1dfa291c54f0cf6) (w 0x3b43bfc32d007e 0x16342c487770fb2 0x1a0c20c83cf080e 0x1904046877105aa))) (q (q (w 0x240c08183c10256 0x181414680b50ce6 0xd2c33c836506ce 0x1a0441483310612) (w 0x19dc13084ad0a46 0x153c33d86870712 0x181444688e081db 0x20d427c8777119a)) (q (w 0x40c1b38771016a 0xa6441a85d28783 0x1ddc44680b506d2 0x23419585530fb2) (w 0xba4466860511c2 0x40c33c89050782 0x230a1e0c389078e 0xf04344436386c6))))))) (q (q (q (q (q (q (w 0x20a4076854f0cf6 0x11c42ae43c18712 0x23408280ee8a47 0x2266085888c90ff) (w 0x226432085d50f2d 0xf2416d82b30bc6 0x20d427c86730eee 0xd941b380b50ee2)) (q (w 0x1ddc09588ca919b 0x1dc441a84f90ce6 0xd9c05a88cd0206 0x233621e86809197) (w 0x4ac312864110fe 0xf243418673026e 0x2d446582d90ee2 0xd2c33c83670c0a))) (q (q (w 0x19ec07683c10612 0xe2433b82610a9e 0x19cc04d879681db 0x204c41388451026) (w 0xdec47340ed81da 0xe2621087ba8697 0x120c11e81a708ad 0x165c2d7848b03c2)) (q (w 0x8e21e0c5af090a 0x84c11d44838412 0x9aa43fc1bd0a9f 0x118a465c4cb0a72) (w 0xd6a231c37b0186 0xd62467c0bd06f6 0x7a444e48a19142 0x207440d821511bf)))) (q (q (q (w 0x7a443248e181ce 0x240e23f849a91cf 0x1282482c1e90471 0xff210dc36d0436) (w 0x132c29c43fd82c6 0x1f4618787d0920f 0x7c41af49179206 0x115c0b0848683e3)) (q (w 0x106c249491b87f6 0x24864078672923b 0xc92211c58f0845 0x6fc11d458f87de) (w 0x24961e884689247 0x249e140827d08b1 0xa1622e828508b5 0x1902494c1bf08bd))) (q (q (w 0x227408e8605011a 0x1d417b492b8472 0x122203ac329065a 0x24aa17bc48507fa) (w 0x1e417a43fd8442 0xeda495c46908ce 0x2472496c4970f3e 0x1f7c242491d88e2)) (q (w 0x24be10b82048fbf 0x54a46ac8d5076d 0xa243ce415389fe 0x23427844ff8506) (w 0xf2c19885229263 0xcfc29149338d16 0x24cc339813b0c0a 0x5d420b49338d16))))) (q (q (q (q (w 0x8e407080b2926b 0x84c0ba82048167 0x24de1e8846681c3 0x175a49cc1bf0479) (w 0x124420344d589aa 0xda4174828d08ce 0xe0c31280cf06ce 0x1e7e3cf84989277)) (q (w 0x24f61c1820d0772 0xda4174828d0561 0x109c20742b186ce 0xc3c1568736884f) (w 0x24fe17c83648e6f 0x19e03380a101e5 0x28621682190941 0x5b6263850302d9))) (q (q (w 0x140e2e984fd08cd 0x250621682230941 0x250e12e825f01d9 0x7c40b582f30995) (w 0xdbc10d85d10ce2 0x197c33a867f06e2 0x5ae2038419081a 0xdb41ba89410c49)) (q (w 0x86e15e845e83e3 0x9824a0c2bd08b9 0xaf419242ad855a 0x15842e083b50926) (w 0x10c424e432586e6 0x251e1098236928b 0xf4e1e984fb098d 0x118a2dfc28d0b7d)))) (q (q (q (w 0x16fc1ac4463841a 0x25262a485550652 0x3a405a80fb0c81 0xfb4195835b010a) (w 0x210a074c1030aa2 0x9fc1374843806a 0xc243b8426f856a 0x175c07487609297)) (q (w 0xfc42288e881d3 0x253614a893e91d3 0x9aa074c2ef01d1 0x132c44d8539049e) (w 0xd6c006803300e2 0x93e195832906b2 0xa4a29cc04f104d 0x103a149c7ed0a76))) (q (q (w 0x10b424e453b87aa 0xc541868770904f 0x253e29c82b6861b 0x254616581150771) (w 0x254e07880b911dd 0x253e165894f0bc5 0x9aa4aac56908a9 0x9ae1958329001a)) (q (w 0x11c424284470925 0x9842158902888f 0x93e177824e8857 0xc962d788b50649) (w 0xc942a485cf1215 0x24da45ac2ef08e2 0xc9422185cf0a56 0xbbc2228471116a)))))) (q (q (q (q (q (w 0x110e146853a864b 0x111a45ac30f1295 0x15943ad87eb0e92 0x111e1da85610ac6) (w 0xda2213c297084d 0x240e14c877106c6 0x2d419488e90ef9 0xa643b8836905d2)) (q (w 0x125c10489208efb 0x248623884969217 0x52a3a8c751076d 0x122c1f4853102ba) (w 0xb1415f847308ea 0x19fc342855d07e2 0x16bc1e7865f0cea 0x10f42e9857b0eb6))) (q (q (w 0x94c29b415d8d02 0x157642f868a8a6f 0xed414c82bd129d 0x1d6c07485610cf6) (w 0x124c41e848481d3 0x11c422384490896 0x217e1778948888f 0x1a1c342873d01d1)) (q (w 0x3a633e88370cf2 0xfbc3ce855d08b1 0x17041da8485057a 0x14ea2aec5610b5e) (w 0x124c33d84190532 0x158c3f58403064a 0xc3443743258d0e 0xf7c233430d8726)))) (q (q (q (w 0xc3433d82ef049e 0x1e7416882d704c2 0x12141f783250d16 0x19d433b85650e92) (w 0x15542a484030cbe 0xc36343855d0b9e 0xa643398415101d 0xaf442f81030cf6)) (q (w 0x1d6c18683b7076a 0xd62186c6870aba 0xc962aa82ef0886 0xa641c982d71185) (w 0x19dc2b083250cf6 0x1172192c4250d0e 0xc941da82bd0302 0x1a2c212886f093a))) (q (q (w 0x3a4186846f08e2 0x20dc33c86870d12 0x5741da40e98cfa 0x1a0c41a875b0ac2) (w 0x1584466875a82bb 0xc96081890a861b 0x121420ac3ef05c5 0xc942e387490887)) (q (w 0xaf4343868b08e2 0x1a0c18683b7076a 0x1a0a192c68702ba 0x2044339430d861a) (w 0xc9418683b70206 0x1a2434380e902ba 0xada074c67d106e 0x4cc11c415d851a))))) (q (q (q (q (w 0x54e0a984c6861b 0x1692169c29705a5 0x1dc25f432585a2 0x13fc3e882608a77) (w 0x1554127455d884a 0x93e1db85610a92 0x1fca2d2c5130389 0xfcc421479d83c2)) (q (w 0x23b443d859d0812 0x19fc1e788a70962 0x1a1420d88350cea 0x10541f343f38d06) (w 0x20ea20ac2b904c6 0xfcc34047f387aa 0xe041be88438fe6 0x19f407483730cf6))) (q (q (w 0x1df2437c68b0d0e 0x15b42b087770a92 0x240c15e867d0776 0x20dc3bec0e906da) (w 0x3a41b9867b0cf2 0x9e43f648ed8cfa 0xc9c01883e7097e 0x2d407780f10126)) (q (w 0x119c03c82e906ce 0x1034203849108d2 0xeec15e88c3051a 0x13bc43d88550af6) (w 0x175c45385d30ac2 0x1a041e7843d0eb6 0xdb432f86750cfe 0xdcc33d838106fa)))) (q (q (q (w 0x19e4341867d01d2 0xc6343868b11da 0x13c4077802f0a75 0xc74191826708da) (w 0x174c42a857b02be 0x1a041e7843d114e 0xcdc3f685310b06 0x1a0c33c80310672)) (q (w 0x19fc437844511da 0xe041be865f0cea 0x1a2c343867d01d2 0x21ec42a893a805f) (w 0x1a0c1e7843d114e 0x189406783690532 0xdcc33d836d0706 0x1904340867d01d2))) (q (q (w 0xbe3458687005e 0xfe4018c8dd0775 0x7c4017415f858a 0x7c633d867d01d2) (w 0x17440b5828f0995 0x11b4006826500e6 0x21ec42a832b0652 0x175c453855107da)) (q (w 0x1a0c340843d079e 0x197c33a867f03e2 0x3a41b78371005e 0x1a1c33c82ef0cfa) (w 0x5ae33e88370cf6 0x1a120f8c0b511d1 0xf9c1f7844d08b2 0xaf415c841904c6))))))))) (q (q (q (q (q (q (q (q (w 0x15ec1dd81f1080e 0x174c2b084ef10f6 0xf3c3ad85d7114e 0x1dc41468683087a) (w 0xdb433e836506ce 0x1a1c340816b01d2 0xac415e836283e3 0x158443d88550776)) (q (w 0x10f41e7875b114e 0x1df433c43378d06 0x19f40f8833702d6 0x5ac01780e906da) (w 0x19f2017c6870d02 0xbe017816b906e 0xa543e4836306c9 0xe842b4845683e3))) (q (q (w 0x9b415c43378596 0x1904422885286c7 0x10521b7c10f0ce6 0x10f42e9857b0a72) (w 0x1a0c34083f3079e 0xe041be836d1206 0x18941b785e30d0e 0x1a2c1b9867b0706)) (q (w 0xdc633e802f01d2 0x178c1b882dd1085 0xe041be802f06de 0xe0c31283730cf6) (w 0x1a1c33e80e90d16 0xdc6177832a86df 0xadc146839706bd 0xfce1778328872f)))) (q (q (q (w 0x1a2420ac3f108ad 0x40c3e386728923 0xbc074836d06de 0xd641778686805f) (w 0x23407984e90ffa 0x1a1a074c6790c82 0x1a2433989290a46 0xb8419880ed0512)) (q (w 0x19dc4a185b50796 0x4d601781350d16 0xb8604682ef0e9d 0xbc4a185b511e9) (w 0x2114074436f8cee 0xd34302867b06da 0xa3415c803f071e 0x3b41e5827f056a))) (q (q (w 0x250c2da836f0736 0x23ea074c677005e 0x181415c80e90216 0x16d41e5834d04fe) (w 0x4d42f186771286 0xbc1b7839b01da 0x23ea074c02f0c56 0xfcc2a587fd119e)) (q (w 0x98c15b867905de 0xcc41d182cf0552 0x250c2da83cb0792 0x1a2c33d8677005e) (w 0x16aa09ac0e90c4a 0xb3e017867905de 0x1894345867b06f6 0x1a22074c13501d2))))) (q (q (q (q (w 0xbc4a185b51266 0x1a2209ac6790cee 0xdbe34583310a46 0x3b41cdc28905c5) (w 0x12fe33b89430b6a 0xdbc25f825b11c5 0x19dc01789430b6a 0x231402f436f81d2)) (q (w 0xadc140845f00d6 0x16d414c88bd056a 0x121202fc6771286 0x1d241f38467063a) (w 0xf3c2e9857b09fa 0xb8c34083ef087a 0x1a24238805f0d06 0xe2c07681350cf2))) (q (q (w 0x3a41b783cb0786 0x19dc01789430b6a 0x10aa02fc6870d16 0x234c1e4406b8f86) (w 0x250c2da86790d12 0x229a074c677005e 0xdb41ac87fd0e7a 0xad4177828d01d2)) (q (w 0x16d4035827f0cf2 0xbc02f86771286 0x16d41cb406b8d0e 0x3a633b802f1286) (w 0x17c3e188bf0791 0xbc33b89430b6a 0x3c401f80e8826b 0x189409a8641017a)))) (q (q (q (w 0x1f0c1e481030c56 0x17c33b89430b6a 0xfb427c8777005e 0x9fc47540e98bae) (w 0x20d4074825b026b 0xbc4a185b500d6 0x1ae343867b0cee 0x11740c0847f0945)) (q (w 0x16d407687c3085e 0xbc02f86771286 0x9fc27f88ea81d3 0x1ac074831d84b6) (w 0x19dc01789430b6a 0xb3c33d406b80be 0x1894343836d0796 0x16d403583c3073a))) (q (q (w 0x17c01786771286 0x23446684f080d7 0x240c34181030c82 0xfc1a686050cf2) (w 0x7c4076827f0572 0x1ac1c683c90786 0x19dc4a185b500be 0xe341e488c5005e)) (q (w 0x250c2da805f00d6 0x152a017c02f0cee 0x135c0fa405f923e 0xbc25d868880d7) (w 0x1a2c259868881d3 0x23e434342cf805e 0x1a1416c83c90cf6 0xbc34486730972)))))) (q (q (q (q (q (w 0xc743e180e90cfa 0x1a2425c868505b2 0x3a433e802f0cee 0x16fc196431d859e) (w 0x13ac3fe87d906ba 0xcfc48a808d09d2 0x181432080bd0cf2 0x1a24339813b0256)) (q (w 0xf0c1b6839d0c4a 0xb3c18e87bf0cf6 0xb3e074867d0cee 0xb6434284b90d11) (w 0x3a433e802f059e 0xd9c10b80d481d3 0x98418883091112 0x7c41e481370256))) (q (q (w 0xe6c33b838d05b2 0x1a2c339868505b2 0x12ec25984b90cfa 0x7c6074802f0d12) (w 0x1a2c342838d1051 0x12ec25984b90cfa 0xbc07481f10d12 0x3a60c2849c805f)) (q (w 0x7c608e82151035 0xb3e1c1879f076d 0xe82184c4710d0d 0x24b2188c2cb12aa) (w 0x454496431d8706 0x6ec2f1436f8706 0x12b42548311072f 0x10ae08181a7005e)))) (q (q (q (w 0x14941be8211092d 0x246c0f184f70712 0x16743f587490912 0x89c2b385630aca) (w 0x181432082cb0742 0x4cc097811d0bc6 0x197c33a867f01b2 0x40c238815f095a)) (q (w 0x712217c02f0952 0xf44233846905da 0x133426385750a22 0x8341fd82ed8712) (w 0x125c2428757041e 0x15942e787eb0e92 0xe0c1db85610ac6 0x11c40af842f0c4a))) (q (q (w 0x12a432f86750cfe 0x57e20d8103005e 0x23843028785072d 0x11c42d9442f805e) (w 0x12fe34384a38952 0x1d2424583f10d01 0x14461db84ff8aca 0x174410883810931)) (q (w 0x13dc26683890a4a 0xfec1fc847b08f2 0x1fac3a4848b0912 0xe8411385630aca) (w 0x4cc08e85e30c82 0x197c33a867f01b2 0x40c0f0802f0952 0x33c2ea80fa81b3))))) (q (q (q (q (w 0x11ec23c83888423 0xfec1fc82ec8a47 0x12143ab820f041a 0x11c424b891d0926) (w 0x1fac2b085cf0952 0xbb62b287490ac6 0xe2427d81c91249 0xe041fc841b0fda)) (q (w 0x12143ab849506fa 0x12a423884970912 0x158c3f585610b9e 0x124a27dc5650e92) (w 0xbc254847102be 0xfec0f2848a8a4b 0x4342ad45398952 0x854108881a8a77))) (q (q (w 0xdcc1c1867b0c4a 0x1a2429286868423 0x12a41db85630fd6 0x2194342802f0206) (w 0xd6a292c68b0cfa 0xcec33c455b8186 0xe2410784968aeb 0x115c22a83fb0902)) (q (w 0x159c2b1859d0fd6 0x18942f182cb0772 0xd1c302889d0272 0x69c3448341068a) (w 0x197c33a867f046e 0x40c01784ad0952 0xd164a3881a8683 0x1a241a386050246)))) (q (q (q (w 0xbc29283410462 0x1a2c33e88650d0a 0xd1c0af842a8683 0x181411b86870d12) (w 0xe0c312812f03e2 0x1a1401788650682 0x13fa0afc67d0d16 0xe5a1a0c02f0952)) (q (w 0xd041da83b98596 0xbc254823b0d12 0x61c037442b83c2 0xaf432085e300a6) (w 0xedc1da853b022a 0x87431286890682 0xbc254842b045a 0x60c072405383c2))) (q (q (w 0xd042178641019e 0x19ec312823b0d12 0xdb41b983830422 0x784342802f00a6) (w 0x12a42884053906e 0x40c0f08685005e 0x19f40af80530d12 0x364344406f8d16)) (q (w 0x1a1403783830c4a 0x1a2c33e815f00a6 0x57c0f486050aea 0xfec1c440538cfa) (w 0x10dc284406f87f2 0x31406384ca819f 0x57e1ba875881b3 0x61e1f982ef1001))))))) (q (q (q (q (q (q (w 0x2502108c08d0fb9 0x1e9c24983bd0832 0xd062d885b90fd6 0xd4a215c05d0571) (w 0xf221a7c34f04ba 0x6ec478435385b6 0xae41548360885f 0x1d941f542a9856e)) (q (w 0x61425043618916 0xebc07843eb8302 0x4543114481817a 0x164c12c887089ff) (w 0xe4c1b34259841a 0xb2c3fd88708727 0x14462d184668a13 0x119a292c1b31059))) (q (q (w 0x102229dc75710ae 0x167c22983e9031e 0x12ac253859d0afa 0xda418582ac831f) (w 0x55c28e42ad86d6 0x160e04d87a28aeb 0x146612382490a31 0xab22d1c0591165)) (q (w 0x9f615d82b704fa 0x53e0a8814f108d 0xab606785690779 0x9a21dec1ab0bc9) (w 0x11aa11fc23f0a6e 0x6f44a3453790aa 0x131426d80388ad3 0x11cc23a87ba8073)))) (q (q (q (w 0x16ae04d87b889b7 0xbe22dfc83d0929 0x9b436042f98616 0xb8c14082b88617) (w 0x24441c942d785ae 0xe462c3825d0722 0x11c41a383410911 0x94c29f82cc8683)) (q (w 0xb363cb801a84a7 0x146a1c9c12b0035 0x1b1228dc7ab0136 0x1eac28d80ff00b2) (w 0x1eac0a08393075a 0x175625388688a7f 0x552315c41b0929 0x205a0aac4c30a02))) (q (q (w 0xdc423427f84fe 0x130e1e78468806f 0x1abc322810f0bcd 0x195c05d86368a03) (w 0x10a420846c18d3e 0x1d9611486868e9f 0x1dc6073819f1039 0x67a3bec3390eb1)) (q (w 0x5c43cfc1a11232 0xc5423f47bf8c92 0x1f262508315893a 0x121a3eec859090d) (w 0x19123fdc4a90b7e 0x1044015480183d2 0x1e7c1ea818508d2 0xfc424385af0b9e))))) (q (q (q (q (w 0x1ae435481c10952 0xae35981710402 0x1a3440e86bb03c2 0x1dc241bc1e90fc6) (w 0x74c41b846f01d2 0x1a3440e81710402 0x3a60f487e31002 0x1adc3b8c1b30f3d)) (q (w 0x5c4354821901d2 0x7a440e87e30d1a 0x1dc401586b681d3 0x1aa40f086b908e2) (w 0x1f8c34681710d76 0x7a407486bd103a 0x106c1f887fa8057 0x1dc60ec819e81d3))) (q (q (w 0x1a340b8802b0302 0xae0f487e3103a 0x1ada3fdc0570f6d 0x1ae423880e9105a) (w 0x60435d82090d66 0x20060f481e10312 0x8341c183390945 0xd2a41bc6290d5e)) (q (w 0x147241ec2ef08e2 0x89433988438ff6 0xea423348538d1a 0x1ab431482ef06f6) (w 0x2d442980d3019a 0x20dc34643a9895e 0x3ec1018119024a 0x1ae423883cf0752)))) (q (q (q (w 0x1ae21d4c0970d56 0x12242d785cf0986 0x1ae241bc4a90f12 0x20de41b885388e2) (w 0x20dc07f81250d5d 0x1aec1d481c110fa 0x1acc01581e1012e 0x214a1d4c80103d2)) (q (w 0x1d44244480183d2 0xdec35583390ea3 0x46409286290d5e 0x78425784a90206) (w 0x56208cc02b03d2 0x3fc3ae883780ba 0x20de00b883690a7 0xac04b811910a5))) (q (q (w 0x19ca08cc8010752 0x1a343db822502ae 0x200604b810101a6 0x200400b87fb02b1) (w 0x7a401581190d5a 0x4660f486bb0752 0x8021d4c7870d19 0xf540eb84110312)) (q (w 0x46435a878782ea 0x7a433982250d1a 0x214e0b981a49003 0x7a442bc1570f6d) (w 0x46435a88531002 0xd2a08cc80103d2 0x17408c434b85de 0x28208cc02b1002)))))) (q (q (q (q (q (w 0x28610c842d062a 0x1f22090c1210095 0x7a408c86bd0432 0x20060eb8200862b) (w 0x86418a885382fe 0x4660f481190d7a 0xaa10cc74107d1 0x1a3411286731086)) (q (w 0xae0ec81e90232 0x46625482ef0ef9 0x149218ac58508fd 0xc5423e45858862) (w 0xdcc1ba863c862b 0x210e09280fe8efb 0xc4242cc4291059 0x12bc25684a90356))) (q (q (w 0x1894089860490d3 0x181c089862690df 0x57e254815e9167 0x22fe08b82cb0ea5) (w 0x178c340867d0d0a 0x189a461c6890c0a 0x812462c69706ea 0xd0434348cd81a6)) (q (w 0x1814345868900a6 0xac0f084af0952 0x18bc1c186fc8683 0x11c438e477d8efa) (w 0x17f423885f891a7 0x12bc254875091bb 0x23861a384710ea3 0x23522a6c54d06e1)))) (q (q (q (w 0xe8a46ac4af0952 0x20e2471c25b04ba 0x238c3e7477d8efa 0xdb419883c69073) (w 0x1efe0c287be91d3 0x1b3a476c43d0ca5 0x11440b081cd0546 0x12d422984950926)) (q (w 0x78c1a483888d9f 0xaf41e548f583ca 0x23ee21d845691f3 0x712481c3f108a5) (w 0x8da485c1c900e6 0x55c40c4911842e 0x24660688366922b 0x1022288c51107cd))) (q (q (w 0x94053491b82ce 0x8dc26681e10ba2 0x1eea012c1a7035a 0xa6415b40238046) (w 0x249602d8818923f 0x1cb2494c2990576 0x2026404870b0976 0x12c2496c12b0795)) (q (w 0x2b23b6c3cf0eda 0xcfc30340ad8056 0xcfc33c49338d46 0x24ee3028689126f) (w 0x196c4a4c05d0f2d 0xcec19f87090d76 0x180402e80fe9297 0x89449d82271296))))) (q (q (q (q (w 0x1b7c2c189489297 0x1aac32586eb068e 0x26c2af49498c1e 0x1aec32d812b1296) (w 0x252419d833f0e12 0x253e11382251276 0x252c4aac09b0a3d 0x187c19c86130256)) (q (w 0x25244a786010c12 0x2526112893b044e 0x124a5c2ef0ab5 0x1e5c04d894f8a32) (w 0x147c19f855e92af 0x255e02e895692b3 0x15c04d81570041 0xce419f861292b7))) (q (q (w 0x187c19d870892bb 0xd1c307495f92ba 0x257c37589618dbe 0x1fec20580fe92c7) (w 0x15e62bc83e892cb 0x6bc4b3c21f046d 0x25ae091886492d3 0x1aea4b6c02b0752)) (q (w 0x25be35787898f12 0xa406f825d0105 0x25c05680b101f6 0x8e411e81b50f06) (w 0xcc44b6896f0246 0x2b64a4802b03da 0x2cc0da82870051 0x1fec42140b3847a)))) (q (q (q (w 0x2cc1e340df812e 0xac3c180df0796 0xa1c1e540b3824a 0x250c29687e504c2) (w 0x49405983a90cee 0x12a40f68331015a 0x8f2056c949044a 0x2ce015813b035e)) (q (w 0x193c32583390cb5 0x89c32289490166 0x2b60f680ad1036 0x2ce12d834d0f51) (w 0x37e12d829b0e71 0xa1e3ab84390edd 0x14b62e880470995 0x258239cc43f0f21))) (q (q (w 0xebc46d476f92ba 0x33e25a80ce8f07 0x21c23c8c4b31241 0xeb41b847a9896a) (w 0x25604a812086e3 0x1e3a090c3af119d 0x41447b478f875e 0x14e0a08052919f)) (q (w 0xa4a3ffc3ad0ffd 0x12d412c42418482 0xa4e18782a884b3 0xa1a154c4a90b65) (w 0x12cc44842878972 0x21861d888608b67 0xc421c4c3db0711 0xf640374311897a)))))))) (q (q (q (q (q (q (q (w 0xdbe25b836e80df 0xb82291c3db0a45 0x50c0a742e1875e 0x142625e8508829f) (w 0x8423cac3d90f29 0x12d415642118762 0x22460a088c2855b 0xc23b6c43d0ed9)) (q (w 0xec447740318976 0x111e25584469187 0x93a1e0c4b90781 0x89c3c7424f874e) (w 0xfce1d683f28f1f 0x247246dc43f1235 0x1cdc14948ef8972 0x1cde25b893c8527))) (q (q (w 0x111a0c3c3ad030d 0xeb442f4447894a 0x71401988aa875b 0xd64038808f0396) (w 0xdc4236846706b6 0x1c625783cf05de 0x1dd61f984710ee9 0x9f2455c3850711)) (q (w 0x62422e48f78532 0x247615e891b8476 0xe0c490c7a7076d 0x122c34585b9127b) (w 0x12a40f086890862 0x25260568225095e 0xb3e25784a9059d 0x824167821f0d15)))) (q (q (q (w 0x19f43128949046e 0xfbc08e8103015a 0x4ac22e841908be 0x247615e8225123a) (w 0x6824a4c20d059d 0x24744aec05d02fe 0x252248ec2bd08ba 0x245440f4949815a)) (q (w 0x247440d845d044e 0x117248ac2bd03da 0xea43f182bd12ba 0x68a48ac91503da) (w 0x1f8c1d487fb10ae 0x122c34443a983da 0x1cdc345485783c2 0x23c239bc4190862))) (q (q (w 0xb6448d491d823a 0x1d2442d491b8256 0xeec39b856508b6 0x784015886f0d12) (w 0x245405684af0952 0x20b239bc2250c4a 0x1cdc11b885b8312 0x1cde48e891b0cfa)) (q (w 0x253a437c2250752 0x21bc0d1891582ae 0x71c0ef486f80ba 0x89443787369237) (w 0x207c41647378752 0x7b439b881b03b2 0x21be0c48524903f 0x8da48dc0151235))))) (q (q (q (q (w 0xea440f886f90de 0x1cde0f687371036 0xc7625784a90639 0x1ea62b187eb0f51) (w 0x206240fc03700c9 0x89c02d80050a32 0x5440c491d8346 0x1f3611287cc929f)) (q (w 0xea411e81d91239 0x13ec0e883d292bb 0xf4e2b287490eae 0x13ee38c83f10e59) (w 0xd8625684a906c1 0x17b24b0c9151239 0x12b4411496d86ea 0x834238836e9047))) (q (q (w 0x25c6189865892df 0x208c3a085af0eae 0x25ce113865b015a 0x125a4bac22712e1) (w 0x16c43f584951156 0x25cc13289750eae 0x8dc10489690cba 0x12a40f081e503c6)) (q (w 0x18fc323814d015a 0x194c32d87370cae 0x188c09d8601123a 0x89c4ae83a9026e) (w 0x24a432648ab92c2 0x3a4154865506f6 0x98c32e8975041a 0x196c1f880ad06c2)))) (q (q (q (w 0x7644b440e9844e 0x188c45580e90553 0x25740a683a9026e 0x258432b891d0ca6) (w 0xae2074c2270e6e 0x22ae15e85df00aa 0x98c3d383bb0742 0x12a424583610b72)) (q (w 0x40c0568227095e 0x98c455436187e2 0x1e9c41183bb0742 0x12a42d785b90e82) (w 0x22ae0568227095e 0x106c2b083d30431 0x8341c18949076e 0x2b425784ad0952))) (q (q (w 0x1dac22b421987e2 0x159c300859d0272 0x8641db853902c2 0x12b425488ab0706) (w 0x191c08180ad095e 0xfc411386510c7e 0x994291421986c2 0x1d042ce882308a2)) (q (w 0x79401885610ace 0x177c30082cb0f0a 0x8643118133025e 0xd840f089690cba) (w 0x12b425480e90c9e 0x5341d480ad095e 0x18fc323895d0206 0x2474329865b07e2)))))) (q (q (q (q (q (w 0x89c39b89610cae 0xc611389610c96 0x1f3c1b687910d0d 0xac104858b01da) (w 0xea4095823d0476 0x16c43f581ed1036 0x1cdc34283f10916 0x12a411280310d12)) (q (w 0x1cdc1d48053015a 0x1a0424682250062 0x8ea074c2250062 0x11cc2e84219843e) (w 0x894018868086c3 0x18142f182cb0ea6 0x231c09181270cfa 0x3a434582190206))) (q (q (w 0x7b440d83a9095e 0xc434487370d0a 0x259c1d440e9844a 0x8f210cc0e903c2) (w 0x78410c80530256 0xea4018881b01d2 0xc611281ed0e6e 0x215a074c11d1149)) (q (w 0x86611280ad0952 0x89401881bd0ce5 0x206c42282928753 0xf24112867703da) (w 0x19cc09582bd125a 0xf4e0f6881b044a 0xf042da86cd0759 0x12a4095894307a6)))) (q (q (q (w 0x7b440d80ad095a 0x1a1c33d86770ce6 0x1a0434483f10cf2 0xeb611283a90d0a) (w 0xed410c83fd10e9 0x15243d3874906e2 0x115c2cb85a10b36 0x2b425784ad0952)) (q (w 0x8943398031034e 0xeb433e80530772 0x1a1c344867907e2 0x1a0433980310cf6) (w 0x86611283a90d0a 0x8940f0802b1121 0x159c2ce8490875b 0x3a431281150742))) (q (q (w 0x6ec2f182cb075a 0x12b4254867d00a6 0xc40d380ad095e 0x1a0433981ed1036) (w 0x3a611283a90d0a 0x12fa1d4c12b0f95 0xe34312868b041a 0x3b43e7836d071e)) (q (w 0x784015858b0d12 0x864074812b0752 0x206c01880ad0952 0x3a6112867303da) (w 0x86628e81570009 0x1f8c074851900a2 0x17410c40518bce 0x6d42ef85190433))))) (q (q (q (q (w 0x14407482270062 0x255c07440518596 0x1f342ba87b8844b 0x14602880e9044a) (w 0x8963fd85750f6d 0x1f8a028c0e900a2 0x89e0748031035e 0x87411c405180a2)) (q (w 0xeb610687908753 0x1ca21dcc83b0df5 0x1e6a1e9c71507e2 0x18a41f5836d1296) (w 0x1abc238811f0d7a 0x1e9c3a483bb0eae 0x165c2d0859b0aaa 0x1aec35583f108ae))) (q (q (w 0x12b425486b30d72 0xc40d380ad095e 0x146081822700a2 0x142056c1e3117d) (w 0x1460748031035e 0xff607481af0061 0x89c074805112ca 0x89e20d831080a3)) (q (w 0x1c1c37783710dbd 0x1ba423886ec8623 0xc40d986b68923 0xc61fe805101d2) (w 0x4fa028c0031031 0x802074c2dd05b2 0x6dc0cf87f903a6 0x1a421fec1710426)))) (q (q (q (w 0x12fe1fe803102ae 0x68c018805b0d21 0xff625f83fd036e 0x8da25fc1e50f75) (w 0x1d440f08523837a 0x1a2c445834708e2 0x1814344867b0cfa 0x1d4229cc47d0d0e)) (q (w 0xc4c1a3837303c2 0x196c326864f046e 0x6f432c865d0c02 0xff440d85390452) (w 0xff443f881a8a73 0x3b441983c28aeb 0x117421884330746 0x12a409b894305be))) (q (q (w 0x248216fc2290cee 0x122c34585b906e6 0x117c22e83ef0862 0xd021d1c4af0952) (w 0x116c218868b06e6 0x15943a4848b07de 0xd1c1d182bd0776 0x12bc25482df0cfa)) (q (w 0x19ec34481e10206 0xff401582290c0a 0x117a16fc575037a 0x1d2424383ef01d2) (w 0x196418984930b8e 0x1064218865d06f6 0x12a409b8623105a 0x15d401581e1037a))))))) (q (q (q (q (q (w 0xd0616f864d0cb6 0x1d4423789450a71 0x12821d1c5750206 0xdb41b9865d0862) (w 0x193c1a3864d0746 0xb7c1a086010cb6 0x15d40f0802b045e 0x6f41fe881b128e)) (q (w 0x24ec2b5816a85bf 0x194c114868082d7 0x1974114868a8683 0x6f41fe83448747) (w 0x10c418a8944868b 0x5fc0eb81fe8867 0xe0c311845d01a2 0xc4c3aa8751057a))) (q (q (w 0xd1c32c84330746 0x40c0de84af0952 0x8bc0f0881b05be 0x180432d83fd0aea) (w 0x117222dc3450056 0x8bc29cc2d910a6 0x206c0de83450b43 0x8a422d864f07fa)) (q (w 0x6f429c445b8aea 0x15d4117881b0d9b 0x1d5239bc3fd068a 0xe8c34384711282) (w 0x40c0de84af0952 0x19f41a3857503c2 0x116c30286890e6e 0x1dae1a2802b07fa)))) (q (q (q (w 0x25141b6846f0ea1 0x19f41a3876b0942 0x8bc0f081030e6e 0x116c30286890aea) (w 0x1cde1a2802b07fa 0x1dae1a383830ea1 0x11c43b585390cf9 0xe8c06887650c4a)) (q (w 0x1cdc0bf84310f8a 0x116c32086890c0a 0xd140f0802b045e 0x6f42ba810305be) (w 0x122216fc3fd1036 0x12a42e38749126e 0x121c1a48912868b 0x8a1fec4a90912))) (q (q (w 0x94053845304f6 0x16742da83c30662 0xff42dd85b709c6 0xe141c3820f01b6) (w 0xd14249849506da 0x12b43c386830836 0x197c1d182df0d0a 0x250c33b86750cfe)) (q (w 0x189440d82130952 0x8e09e85e3026e 0x84c11d817b1001 0x8e011881b004b) (w 0xdb43e78351078d 0x82434389370946 0x12a44a183a30472 0x36c24a40a7813a))))) (q (q (q (q (w 0x9d403d83890926 0xcac05280a305d6 0x12bc254808d065a 0x1d9433c808d112e) (w 0x16c427185490fd6 0x12a424485bb0b5e 0x197c32082df0d0a 0x189449b85e30cea)) (q (w 0xe8c0538137027a 0x15ac43240238046 0x6ec11d40a78056 0x178c312821501b7) (w 0x8c081810b020a 0x190440d80a70c0a 0xf3c2bc84948047 0x29e25684a90836))) (q (q (w 0x19ec2d7837b10bd 0x5ac33c883b0eae 0x19dc34284af0b6a 0x1a1c34484a91286) (w 0xcfc1a1823e82d7 0x1d5c007829f0592 0x1d241f3840708a2 0x171c3a0883f0b3a)) (q (w 0x29c24a85c10b92 0x5ac341841b079e 0x12a41a083d507e2 0x19fc1d18685095a) (w 0x3e34382090d12 0x2f4053c37b0ffd 0x178c007860482d7 0x7c409e813b0c4a)))) (q (q (q (w 0x8c0f08237047a 0xe22007c2df0d12 0x12a422984570592 0xd243dd41f1895a) (w 0x7c42cd87490eae 0x78c1f88385070e 0x1d5c1a188f483e3 0x166c3f587490926)) (q (w 0x1a0a13ac4a90b32 0x9d4229841b0822 0x189430281e503e2 0x5ec0c281370276) (w 0x12b425483d510ca 0x69c33a867f0cbe 0x784007834107e2 0x1a141d186890046))) (w 0x3e007839705be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(7,623989788998411907096488960046),(13,1572959),(18,106115422953632),(21,12416393279),(23,95663820357678),(24,516155),(27,16616688715103144019930474951534026758),(28,188186834501861113768557232134),(37,720663361621205127),(40,13087522846),(41,9298240000218438680622),(47,1544798451580813394),(51,3189376806225323373304488776745499767196491790),(53,15975159623998677270554),(55,2535600816102142132265419658395682),(56,2268352339660451890939053325606752926706107787283620184089),(58,6937420966373282454330931436748870),(74,87421443252359),(80,16980467899),(83,2535600816705940878192147867844633),(84,6789122480837670125704),(86,299615645461932319828399562769),(89,8892344063958101262489),(103,13577366650333239574576),(108,123615100291544634567647238),(109,106115489857681),(111,128657491828878),(112,129205569806490),(116,8892271984371414827160),(118,8301953677456122576942),(119,316945898985363879305039527958),(140,2454456317570733495200563322945562),(144,12765709898993713274909),(154,8634058130525808853193),(160,1835103),(165,1819509228529057826),(167,255045873673483133110011969546),(169,30225064158936970870145030),(170,252559716766156402435941285894),(174,13959807051),(175,240187873930756292923244126234),(181,309521584070549423607439925273),(182,247605539200129039993695125514),(183,1342130966965346314),(188,1053948428026233003),(195,34760011924706101771681818),(199,8620303888645783627377463232553007),(201,20771479611374824904953459660200058906),(212,13577348635934796931113),(226,1378133375302656018),(237,2028448957264014187361744988487686),(251,316945898985363894149721702426),(264,217903743633626957657296543758),(268,13020553375),(269,132506721845329),(274,12886335647),(275,20771479618803674140429980210865373201),(277,1751934893556088862),(287,30226318708690562383929350),(288,32040223946946570214768650),(293,2007251),(295,1427404240209083502869363181046295735086366752),(297,277328795487568756363026300994),(300,309519165923766777377276010522),(308,1468220762355195910),(309,846849518089057878094811643976),(311,119310971912386),(318,986399382088925326),(319,14564253830),(322,132506990485680),(323,36574286196931022201487422),(328,1486237360156401674),(329,121510599082126),(333,128657491853515),(340,139101174358183),(342,2535581007247682056356713288040480),(344,61484137663793039905343291003197284450),(358,1013397337400262751),(359,309517654397539365418002808861),(361,129206374768782),(362,132506990543048),(363,16174882958),(367,132504104452159),(368,2332702436106670082195404007612430),(369,16175136976),(371,264948790594866604011866636302),(374,3936251688831021646868733900778557884997058589),(378,12470404365078758055954),(379,7627077366491404415415201427030088),(380,1810643),(381,1786067),(387,124523639479311455545344020),(388,783695062760333358),(389,132504641192071),(390,869298094524833937),(392,12618581872587074895894),(393,1134993975368638494),(394,16443605180),(398,309520072249178594676352221213),(402,132505379938498),(411,21269940117222110898404196886589472785),(421,2596457949340327102683570799861789),(422,1013429226861772953),(423,15034163352),(425,123709823385745),(432,1010195646379969729036085166146),(433,114362699333767),(439,309520072249205630018011766801),(440,12618090910408166268950),(452,2535581007851665260734022372622370),(456,1139531116543705242),(457,123705863954527),(461,132505715474633),(463,1135030266232520860),(464,106389641527148872540094481),(465,1135002774213197887),(466,15200693644016407478328),(468,106115221422237),(469,2596388616234354967852985130106902),(470,114852565094406981989916701),(476,129207783850074),(478,6862837375892594237487),(480,8356830649921149777070621303963728),(488,194620672491619),(489,7651336297),(490,227),(491,1859718),(501,16980345009),(502,3514715),(505,12618090910408166268998),(511,1418704258748629054),(514,4650209049288385189583074884517069763633700946),(517,12886204567),(522,911162559004888583535002779696),(529,1783487032405606476),(531,132506923581645),(533,114362498277535),(535,106113610784913),(537,16980517052),(545,113647919311237769784623192),(547,2535600816706752643054070257090622),(561,517286693199637728055689100903967705489437),(576,86441553689108172293513230),(577,106115221422141),(584,138546586230870),(593,309521584070553927758970847288),(600,1909596618132013118),(607,20106601885204116591857456178394316825),(608,13020422295),(609,13651113095330943262770),(610,14647012050793696149510),(611,1747451634491129890),(612,14942159955973048975366),(613,15089733908562725388294),(614,1842027226665910306),(615,1013431426891710658),(616,2580783),(617,134155184111740),(618,316945899096188491924010156064),(619,3547451),(620,113643749955257344492765209),(621,2454461274771351905330433012072482),(624,3547409),(625,3547417),(626,3547421),(627,3383583),(631,3514655),(632,316945898985363879305039495182),(633,1769969632627982370),(634,1787984031137464354),(635,1805998429646946338),(636,1945625415150977086),(637,138546787524713),(638,3449203),(639,5829873742162616893457),(640,1008911880251637793),(641,316947713149072761414828572734),(644,2535581007247682056356711945732113),(645,15906381984),(646,3481903),(647,3547439),(648,287236849790274271574143680582),(652,13087662239),(653,14630969439),(654,11745411214),(655,10201645080),(657,132504104698040),(658,16175169711),(659,3187015),(660,1097830),(661,3219811),(662,136126905203972540194209550650157849239558),(663,2777395),(664,14942313105852063088706),(665,1010196855158188369478356107330),(666,1097842),(667,1878064824006098994),(669,299616552599090951114170499154),(671,14630510679),(672,3187027),(673,16107225200),(675,10470080540),(676,3383639),(678,21269980649851854681295169527417667606),(679,106115422879904),(680,3514711),(682,3383643),(683,2842911),(685,104575551798932480008347677),(686,9335137998014409965762),(687,1097848),(692,132504104689848),(695,15704572010),(696,9664774160),(699,837765196256469035),(701,3449191),(702,3481959),(705,10671546454),(706,16980517039),(707,14698438810),(709,123708816752792),(711,132505110683753),(712,277331515939669829996165791810),(713,94905289007684416478355482),(714,911181903773496907051444265040),(718,3481969),(719,3481963),(720,72846082535912121910558881),(721,10738720903),(722,1801471740275482642),(723,15772434634),(725,123155973857376),(726,37782990583552575351013408),(729,309521584070634995852476137528),(730,123709286916290),(734,122408203798455938494070850),(735,13909421561056567590972),(737,1715941834155081790),(738,316950433269060387975448985662),(742,2596457948433448329080305776836656),(743,3383667),(744,15052993570294320398402),(745,1891582219622531134),(746,113643491624267574021652505),(747,1927611016641495102),(748,16174940360),(756,94905288935628472513347613),(789,114852675792886373922201660),(840,12483346490),(864,8855274911783164182555),(866,14630830170),(868,2007257),(870,8892344059559652319417),(871,284383374490713567236819640542284531886791210102628386),(877,16912531580),(919,8264925050529462878257),(920,864786795631353905),(921,1612349146718330947),(922,1612349146718330915),(924,91277847263391892245962766),(925,14056963983500848717912),(926,16107552879),(927,747749031476021552104815714321),(928,3383655),(929,123152886472800),(930,123155503693913),(931,1080987066072694873),(932,3449209),(933,3088753),(934,3383599),(935,132506923581610),(936,299616551934913580619765579808),(937,2454451367624149564049094705676313),(938,2596448045819348736853068325781536),(939,13872496542763753201752),(940,316941969902793790644325449754),(941,1860057022230937662),(942,87971601760391),(943,316949224343240765649289986104),(944,316945899096188491924547026976),(945,316945899096188489724986900512),(947,129207783759915),(948,1080943082252017745),(949,2535600817008393585952042715947033),(950,316947410622438425180156444710),(951,123155503849561),(952,101716638163114),(953,109714741005477705530802224),(954,2596457950851484363689409118781496),(955,3547423),(956,1058448728514674830),(957,8855419025868775497821),(958,1135030266030686301),(959,103370831845972206933950479),(960,123705729687687),(961,12765561280205473407007),(963,15772115129),(964,12885696601),(965,16107036779),(966,2454451367624149555046293497446417),(967,10551947470165694996494),(968,14020088512500852293692),(969,2596448044913134050547204306174000),(970,299613227610234533880162320418),(971,1013416029701980302),(972,88521223381088),(973,995401079087431770),(974,13873055027051705081944),(975,106664440488106),(976,132506252411040),(977,1097814),(978,851267201528725534),(979,3514721),(980,13023964328121953124412),(981,14631026783),(982,86441553675596823252877329),(983,3416379),(984,2580767),(985,707150362641645626),(986,3121499),(987,1572998),(988,15033483360),(989,247613398103517356856889901090),(990,1013430327178707104),(991,1067455927769350174),(992,1139534413803290777),(993,1139534415615557826),(994,106115422830746),(995,139102986444960),(996,16980476092),(997,106115221561504),(999,123709823721632),(1000,139104060383445),(1001,138549069316191),(1002,316945898985499019732876509210),(1003,14765744323),(1004,3449175),(1005,871548477747684348347361263641),(1006,316949224343263289145656016946),(1007,12655042961845294792792),(1008,2596448045819238029366477877346326),(1010,1013416029702004872),(1011,139101174358176),(1012,2892119),(1013,3416445),(1014,14315123807345938333762),(1015,106115422945458),(1016,986391133402873998),(1017,1925339),(1018,842260551895662682),(1019,96217939001494),(1020,1085473625686343855),(1022,3416411),(1023,299616249518986732073845473305),(1025,1134993976173994014),(1026,12885958781),(1027,12885958769),(1028,16913268865),(1029,16107962497),(1030,15033958529),(1031,132504104698016),(1032,139104395731104),(1033,95668115595310),(1034,7674737343057508827270),(1035,13423403142),(1036,10604298270),(1038,105564794503231),(1039,203543699298603833270842144165082365667243009937309702),(1040,132506252075174),(1042,10604183647),(1043,139104597401788),(1044,132506252443864),(1045,1053929181136314398),(1046,16175169712),(1047,131957099716711),(1048,837756402579324955),(1049,132505715417264),(1050,131957100232815),(1051,11208482959),(1052,9298172442926029996188),(1053,15772434651),(1054,2596457950851484377201857268244509),(1055,3383659),(1056,309521584070648513799190675530),(1057,1013397337601654926),(1059,247607957051741242705001398278),(1060,10671480918),(1061,3039601),(1062,113643749955256794804297784),(1063,123155973791840),(1064,13288718417),(1065,130304745889977),(1066,3416435),(1068,16175161520),(1069,16174784688),(1070,129207314727054),(1072,299607786669183913019509448718),(1073,106115557163168),(1074,12953518240),(1075,13651153631026661179442),(1076,279807093454690238819551412241),(1077,1139543212648317098),(1078,109412029921715683303440426),(1079,1085473625417842863),(1080,114852675792884724251983932),(1081,12685009038),(1083,105563787837590),(1084,139104597278829),(1085,3416427),(1086,12886204559),(1087,132504104689824),(1088,129207314809030),(1089,10551947470165694996502),(1090,139102986403949),(1091,13490512064),(1092,1139544861244612796),(1094,86441406115155582617075737),(1095,86441664356061815668711446),(1097,123709354016928),(1098,37782990583552574948458558),(1099,693282995252667918627511648273),(1100,86441406115155032525709329),(1101,32039338462675541940060166),(1102,869298094524833945),(1103,5756068777307792465944),(1104,287236849347507371761057022026),(1105,12550815898),(1106,1139516820946157725),(1107,1873567821113049150),(1108,2596457947526274290473322548559901),(1110,869297544769020057),(1111,15200693646216236204092),(1112,1139534413803561113),(1113,6862891440531216744481),(1114,129207314882773),(1115,129207382007962),(1116,111228886720091576758796392),(1117,14056842373115293614106),(1118,13960298631),(1119,299615645461932319828600889361),(1120,132506252296327),(1121,67962582269071984779177599206112215050),(1122,8264979100320718872634),(1124,13208620918393929523298),(1125,252561531298705554139634548742),(1126,986391685037899935),(1127,86441553801714655652192281),(1128,108203325476542386793103430),(1129,1053911040402563178),(1130,240188176162233725026115518486),(1131,114362498211975),(1132,1058469621718909122),(1133,13355929156955920621615),(1134,1134986279055695888),(1135,106115489833113),(1136,2535600816706162261656624517349401),(1137,1135028616763613340),(1138,1139543210836205768),(1139,12953321625),(1140,123705796304985),(1141,1053962173532438726),(1142,86868868554782),(1143,114852565094406983399596124),(1144,106114684551325),(1145,1562819446824484926),(1147,1058466321975689358),(1148,123709554950225),(1149,111225898279992691584794671),(1150,1139540462862344379),(1151,846817485871376203669716557846),(1152,3813816748534706075352523109547033485602136086),(1153,911162559004888583535338512432),(1154,106115489857689),(1155,12064467880474358923270),(1156,132506923434160),(1157,1378133375638200343),(1158,2596420804489023371579108203118617),(1159,1052307068252030258389944426576),(1160,1139516821147680944),(1162,11745419423),(1163,139104060408025),(1164,990912328639144093),(1165,837770696901910663),(1167,129207314808974),(1169,1085473625686147217),(1170,96217871802398),(1171,132506990485703),(1173,916177787583101432530488442964),(1174,1013428677374386335),(1175,1139516821147566234),(1176,2596420804489023371579108203110414),(1177,837753099548024890),(1178,129207784521915),(1180,1085473625417711761),(1182,1062191243945206863271234371613),(1183,120960977633482),(1186,139104597450940),(1187,106115422945456),(1190,120960977633485),(1191,86871553204254),(1192,871548477452536443168008413201),(1193,556749474090266561228193417926154849067022),(1194,87421376192536),(1196,83571877027927),(1197,891808944158212231),(1199,123155503587415),(1201,15033630809),(1204,139101174431919),(1205,106115221414041),(1206,8043428987816261165072),(1207,2535600816706162270677567868739601),(1208,138549069258782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c00783090d11 0x10d401e818a801f 0x6bc0b887708047 0x6bc4a3400f801e) (w 0x1c9c2388722807b 0x18ec1bd86fa8317 0x11a4425845283e3 0x12b425483cf07e2)) (q (w 0x9ee046837084eb 0x9be13782470569 0x24d2164c3f1090d 0x132a126c24d0492) (w 0x2542184c0b9016e 0x8e21a0c4af0952 0xb7c32243458426 0x1efc1ea8410872f))) (q (q (w 0xe8e018864302ee 0xff601887ef0c85 0x1b3a21ac47f093d 0x1214243846705fe) (w 0x1d2427e85970b82 0xfc42048589107e 0x194431f86471056 0x195420d84ad0952)) (q (w 0x19744b8865b0cb2 0x5d40bf8315093a 0x191416f865702fa 0x59401886430ca6) (w 0x80410981ea88a3 0xc432181d708a2 0x12a43ee402b8056 0x12bc25487da83d7)))) (q (q (q (w 0x11fe19f837088b7 0x12a41a382cb0ea9 0x6cc0cf44af895e 0x55c1fe881c8367) (w 0x20721fec02b1032 0x253c0d285398426 0x190c01583fd03be 0x24bc32243fd8062)) (q (w 0xff40fc80310c86 0x9d22b5c0310c86 0x194c0d386550836 0x195c492819d0ef2) (w 0x19740e0865b0366 0xff432c856b0626 0x195a0cec0310c86 0x15f41f483f10a4a))) (q (q (w 0x62441584690b52 0x6740a686530746 0x196c256856b0626 0x6761fe86590382) (w 0x14e213ac82b0ca5 0x6760188643033a 0xb7c40e81570365 0x196c1f886571032)) (q (w 0x190c0ce82008367 0xc0c36743a38062 0xc0e256841b11de 0x24441fec1850f91) (w 0x1d5c181865d0a4b 0x173c2ce85af0b82 0x20ac23481eb0b52 0x194431f86470caa))))) (q (q (q (q (w 0x67432c865b0056 0xe8c0e080310c86 0x6ce0d983970cae 0x177a181c1850821) (w 0xac11b43978356 0x19140d98303033a 0x14920d9c65307aa 0x19640d983130056)) (q (w 0xae0188643033a 0xac40e83fd0f3d 0x19640d9831300a2 0x1e42015c451033a) (w 0x1c42028c4b30b86 0x19c20cec441087e 0x18ba0d9c02f0062 0x3c43c783a38176))) (q (q (w 0xe8e06583a288a3 0x1d8229cc2170401 0x1c1c30e84bb068e 0x4542b8456b8282) (w 0x44c2ed45718a8e 0x12ec3b14115822a 0x190c04686928aeb 0xb7422f45798c0e)) (q (w 0xc425a84b08b33 0x170e093823a8b37 0xc42090c5570241 0x8a401546418aa2) (w 0x19c639886b68057 0x3c233ac41b11b5 0x19ee0658677808a 0x174239bc37d0a61)))) (q (q (q (w 0x1cda3b2c38106fa 0x113424947378702 0x1e3e2cf84088f0b 0x108a2e6c4370b99) (w 0x2ec316442389ea 0x106c3c7859a89eb 0x1ac27c478f886e 0x1efe16d83ca80d7)) (q (w 0xd3609d834d0f79 0xe2e12f838b1299 0x1b7c165838309a9 0x1b8a3e6c4b50282) (w 0x10f437147db8872 0x5041c687aa8fbb 0x5044b1875e8fc7 0x20cc15782608fdf))) (q (q (w 0x6fc2cc42af88ba 0x1fee0de89088b33 0x1e5a400c20d06dd 0x11c264481b9092) (w 0x109422e48238092 0xd4e09e8352908b 0x1e3a157c30f055d 0xf3c236430f879e)) (q (w 0x86e0d3821a8f1f 0xf3c453887b0819 0x1ce426881f49093 0xb401c44d182ce) (w 0x1264043808b054e 0x1fac44780dd03ea 0x158c3bb84e509ae 0x2ec10680310ada)))))) (q (q (q (q (q (w 0xe621786aa805b 0x1aac06ec21f01b5 0x139610f8238854f 0x212e31c84710c79) (w 0x1e2e3c5882f0e21 0x692417c0330481 0x10fc3b0485780b6 0xeec163876490bf)) (q (w 0x1c9a43ac3b70ecb 0xdcc24b488b8596 0x195c22386589123 0xb2c21d84d49157) (w 0xe0c1768340918f 0x24261b9854c91eb 0x6c60b881b10341 0x17421f2c3e507a1))) (q (q (w 0xc7c1ad49138612 0x124296491d87da 0x120417982ff053e 0x9dc3bb835b06ba) (w 0x135427c87610ffa 0xbce05e8375114e 0x1c3c337863b0e52 0x247407742ff8dae)) (q (w 0xcaa296c7610bae 0x1d84077855106ae 0x254c2e843578bae 0x1c9c1b986f6923b) (w 0x17f41b985ec9243 0x24a603c81c4924b 0x1212296c0cb0a59 0x12021ecc3dd07b2)))) (q (q (q (w 0xa942c843dd89de 0xec07245918926 0x18b417986e88077 0x1afc37086650dba) (w 0xee111803a926b 0x1c7a111c3750a59 0xa7c417452d8aee 0x20be03788fa8aef)) (q (w 0x1eea49bc3390dc5 0x1c36336870d0da2 0x1bd639083730de9 0xd7a1bac3750c51) (w 0x124a064c0c9051e 0x87c219428f8f6a 0x1eee05d80f08f6b 0x1c7a49dc3390ebd))) (q (q (w 0x2506388871b0592 0x250e084810f0bb9 0x164a1cbc3970cad 0x1cb431d865b0176) (w 0x6ac2fe49498d46 0x253609c89389297 0x13fe4a184ff0bbd 0x14a1dec3bd0d3d)) (q (w 0x13d4349494385be 0x196c19c833689eb 0xe5c32b85df0c96 0x1ae05d806a929f) (w 0xba4a8c43b0a85 0x43430449439286 0xcec046835692af 0x2576165876286af))))) (q (q (q (q (w 0x1a6c31982230de5 0x43408485fe8447 0x1804089862292c3 0x50c0aa496592c2) (w 0x6ac22b819707f6 0x5561a386a28287 0x19e3bb84e100cd 0x1772270c1bb0b85)) (q (w 0x45608a85ff022e 0x1c9a2e1c21f09c1 0xaf41b986f50ff6 0xeec1db843f0876) (w 0x139c27785610bae 0x1142f244e786aa 0x55430347fb81e6 0x259e1c1863a82ab))) (q (q (w 0x32c33d888d0bb5 0x25d602280f292e7 0x1fee4b985790ff5 0x25ce39383830c6d) (w 0x25d24b3c9670e59 0x1142ed4975811a 0x192a4bbc0f1111a 0x1be233bc5eb0cee)) (q (w 0x3a422e49798b66 0x1176273888281d3 0x188437688cf0c79 0x43c08b860089cf) (w 0x1c94284871e92f7 0xab438f45098bf6 0xbb437c42ad8e4a 0x18bc37e86670dee)))) (q (q (q (w 0x125a333c6c30df6 0x1b0e37686eb0922 0x38c07283170101 0x3bc3ec88fe8103) (w 0x1dfa071c08d0ba6 0x3962e984f10fb2 0x67218bc1331271 0xac07283d51076)) (q (w 0x1e54242477f811a 0x24e6220865291ff 0x1dfc311821d0a45 0x3924bec383057a) (w 0x22f41eb497f811a 0xf5e41a82991076 0x195c165830d0bbd 0xf5c4bf8623043a))) (q (q (w 0xac0c682bd12fa 0xb742fa430d8706 0x1ddc046890087af 0xeec2b085490ada) (w 0x240449c85d69203 0xac18683bb0f4e 0xaf43bf430d86da 0x1dfe015836d1202)) (q (w 0xac32c89390b65 0x7843bf865b1203 0x10bc2ef430d861a 0x40c4b2897b021a) (w 0x2192186c09d061a 0xf5c15c477f8266 0x20d43b043d790ba 0xcb413183d710ba))))))) (q (q (q (q (q (q (w 0x15842a4818d10be 0x3cc01f8045076e 0x15b43bb802b011a 0x1d821ebc30d076e) (w 0xc3401583d71272 0x1714226848487af 0x133242ec5d30e92 0x220432a841b0352)) (q (w 0x1fb42a0807504c6 0xc4c23c847b0ba2 0xaf415f82c510ba 0x16743ec8561076a) (w 0x22ac2cd85d30eb6 0x190c32d89230cae 0x177c323863f0ca2 0x25944bd810d043a))) (q (q (w 0xac18683d70206 0x1c6203ac355013a 0xaf407241a98882 0x2340d480e58ec6) (w 0xac03a865d021a 0x39422086f280eb 0xdcc046810d0056 0x6ac11341a980ea)) (q (w 0xdcc49286f50dee 0x6a437e4227891a 0x93a186c3570ec2 0x1bdc368866d0352) (w 0x38a1dac7270e46 0xc32071c76106da 0xcec03a810d0056 0xcec08680e2861b)))) (q (q (q (w 0xb743fd85ec81c7 0xfc02282630572 0x1ddc2a480f3065a 0xf5e015856d0ac2) (w 0xcec03a810d0769 0xc3421d843f0882 0x1a9422e86fc861b 0xc341eb83b70352)) (q (w 0x43404e802b00ea 0x38a03ac08d0676 0x1cf407241a9833a 0xac0c680750f6a) (w 0x1d6046833b021a 0x6a414c8429081d 0x38a0d4c02b07aa 0x6340d487f3106a))) (q (q (w 0xdcc12740e38056 0x1c6433586cb0e2a 0x110421f81a98de6 0x2424391424f81ca) (w 0x93a186c7270dee 0xcec086802b01c6 0x214c3e440e3811a 0x24bc0bf88fc849f)) (q (w 0x3bc3b080b506da 0x1d407187b50e7a 0xcec086802b031a 0x4cc01c4075811a) (w 0x2494113888a8073 0x10ba071c3bb076e 0x2ec12c42278266 0x252438f42598706))))) (q (q (q (q (w 0xf5e02284f0876b 0x1244143442f8bd6 0x258c22ec6e70dc6 0x16cc39144798dd6) (w 0xe0c27d447b8e4e 0x1d243af848b1096 0x1d5c319448d8ba6 0x59c39044cd9096)) (q (w 0x123423d45418d4a 0x23fa246c3b712ce 0xa8c2d781e306fa 0x1d8c3ad875f0ec2) (w 0x258c37184710882 0x1bb433286bf0dd6 0x27401583b30dd2 0x1c9237ac075021a))) (q (q (w 0x1c5c38f852d061e 0xc3e351872d0e52 0x1c923f6c3470dd5 0x23743ab47fb88f6) (w 0x214e2fd87690bee 0x18e41c187a9076d 0x148a3d4c72b0e3a 0x2ec0fa485f843e)) (q (w 0x7d6351852d0c76 0x1bd21d2c75b0749 0x87c413488b8f6a 0x22ae1f883a4904f) (w 0x1a6c34f88bf0bc9 0xc5441348bf8d46 0x8fa18ac21f085a 0xf9c316815106fe)))) (q (q (q (w 0x17ac226803907d2 0x15ec16582bf11b6 0x1d841e782c510f6 0x1b9445385d30ec6) (w 0x1ba437186e70d26 0x5460c6873d0dc2 0x24d211fc8c50d29 0x17ac2d380390532)) (q (w 0x1b9c0a887630596 0x63439e83d5021a 0x222c03a802b0fda 0x1b9c45586ea857f) (w 0xff448881e10dc6 0x63439e82170056 0x1bd444582bf12c6 0x1d604e83b300ea))) (q (q (w 0x248a15fc93d0a41 0xc4c47f442d843a 0x16bc480865903c6 0x1d843ad838106fa) (w 0x191c01586530882 0x196c1a3865d0c7e 0x10b42ef437d80ea 0xdf4081896512f6)) (q (w 0x52a1bec075013a 0x7940f182c50e6e 0x191c2d985750ec2 0xd1c32e86510c7e) (w 0x10ec01586590cb6 0x89c2ef43818cae 0xdf41c0896512f6 0x25921bec075013a)))))) (q (q (q (q (q (w 0x12fa1c0c103114a 0xb141d2847308ea 0x217c32b83f1050e 0x191c2ba87610546) (w 0xd1c1be86510c7e 0x194c01584410cb2 0x2741c080750cb6 0x251432b438186fa)) (q (w 0x1d7c1f8846f043e 0x11041c081e1074a 0xdf432d83470ca6 0x164a03ac0750056) (w 0x8743608637057e 0xafe393869f0e36 0x3921bec10310c9 0x13d433b43818056))) (q (q (w 0x20bc22a442d8056 0xed421f83fe88ab 0x50a1ffc02b0e3e 0x10ec22a400b8016) (w 0x259c46385fa8287 0x6ac47d44558e4a 0x21d2290c3f10596 0x31c30789631186)) (q (w 0x175c2b084ef01e2 0x43c02284410eb6 0x181c31085db0c2e 0xecc30a86030c16) (w 0x56237ac0750056 0x87444e4737803e 0x1d8441d877c8fdb 0x209e27f802b0766)))) (q (q (q (w 0x17cc319896f0e2d 0x110434d87190e2a 0x1143dd4827904e 0xce435185fb0c76) (w 0x1eee27f802b085a 0x175c22089370e2d 0x1fb441387bb09de 0x1bd637a83d50056)) (q (w 0x11043b083830bfd 0x185c1be877f12c6 0x1dfe01583b30c42 0x1dfc09c81bb0479) (w 0x18ca37ac0750dea 0x1a6c38c871104b2 0xce401c42598e26 0x1c6c0c584c28073))) (q (q (w 0x106c469477f8e46 0x1c44238862a904f 0x20be38987190e2a 0x72415082eb0f29) (w 0x236c2818469090a 0xf3c23885b31092 0x258c30e861f02ce 0x188430c86170c1e)) (q (w 0x16bc301860b0c0e 0x229c42a887b0eb6 0x20c0574875833a 0x176412e82890516) (w 0x1b04078408385c6 0x96442980450a42 0x15d404282bd0106 0x13fc21687bb0702))))) (q (q (q (q (w 0x13bc3ad85af0b2e 0x1fb41ff819d0bae 0xecc015807510ea 0x150403540838dea) (w 0xafc26683830d4a 0xac3ad85af0ec2 0x18da035c209033a 0x16bc0358109099a)) (q (w 0x1ae0ce802b0eb6 0x18b436183830dd9 0x8e4104806b0672 0xffc0418139129a) (w 0x1d6c2e088750fda 0xac1d986f5033a 0x6f411e406b80ea 0xe42ef4083825e))) (q (q (w 0x20c32b8521050e 0x1d4300865b0626 0xac32c875b0b2e 0xe603586530882) (w 0xe0c10680510cb5 0x110432c80390c46 0x1ac321865d0ca6 0x11043f740398056)) (q (w 0x78401583b30c2e 0x187c310861d08e2 0xe601c807503d2 0x65c06380c50015) (w 0x6ac16584f101e2 0x175c277810f008a 0x258c3b0400b8876 0x20e3da803880d7)))) (q (q (q (w 0x165c28785210015 0x176c21d875b09f2 0x20c30d861f044e 0x237c30586010c0e) (w 0xe403a802b0442 0x1cc0e1814e8017 0x59c1e781f707d2 0xf541f8883b0c32)) (q (w 0x15ec07880470c2e 0x175c2e9861109de 0x187430f82f301de 0x182c30186150056) (w 0x2c2ff80bb12c2 0x186c21d86070c02 0xcda057c0750106 0x4e415340c58356))) (q (q (w 0x1cf417f83b8818f 0xf54015800b0f6a 0x17ea097c18d0072 0x8e402281978272) (w 0x7d405d820901e2 0x13bc26b86a30c76 0x1cf409785d709f2 0xe4015818d0f6a)) (q (w 0x4be05781e90016 0xc1439a873303b5 0x1d5c162804707e2 0xa643bd84510446) (w 0xa8c04980910b4e 0x1d843b183d901ca 0x13bc3ad85af0672 0x1cf42e9857b0bae)))))))) (q (q (q (q (q (q (q (w 0x31c21640e5831a 0x76e41d8694818f 0xce40728761118a 0xecc2eb84ef018e) (w 0x63439e83d50056 0x2bc00580390f6a 0xf3c15840e5825e 0x20c405d86390c6a)) (q (w 0x59c43641f5816a 0x17d42f985f9051a 0x67401f8045056e 0x11440fa80f08447) (w 0x7d60ce802b0446 0xdfc02282c71239 0x198434786270bca 0xaf41b6802b03ea))) (q (q (w 0x4e43e341f58546 0x1d8c1ec836d03ea 0x215406383390ec2 0x229c2d784ef10f6) (w 0x3940ce875b0bae 0x2c01c802b025e 0x2bc0f4837d015e 0x31e09c84e48017)) (q (w 0x1d6c2cb85210cb5 0x20c32986570e7a 0x7a400580c70bbe 0xac0c68039015e) (w 0xe603a861e8017 0x1712041c9730ec1 0xb0448e40af8836 0x4e41a240c7808a)))) (q (q (q (w 0xccc06385fb01cb 0x175c13b84ef0dd6 0x18ec220876109aa 0x19bc387871712ce) (w 0x2c01588ad0dae 0x18ea01cc03903d2 0x42430f81e9115a 0xe600580750072)) (q (w 0x165c29085690c35 0x8e409985db0eb6 0x1104005802b042a 0x1aa063c0750c2e) (w 0xecc06385ff0706 0x185c22086210056 0x1fba063c03900ea 0x185c220861d08e2))) (q (q (w 0x188401c802b0766 0x31e03a80c703c2 0x43c4b082270bb5 0x23ba063c075018e) (w 0x14d42a3856f0706 0x15a2084c6db0a86 0x43e00580c703d2 0x1d8c42982cb12e5)) (q (w 0x4be3ad85af0ec2 0x1b9c31687cd0dd9 0xecc09783390bd6 0x22b401580e503eb) (w 0xe400580c703d2 0xe60c6810f0e7a 0x43e4a381750605 0x7a401c81030689))))) (q (q (q (q (w 0x149201cc00b018e 0x2c01c80c7842e 0x185c4b188aa8447 0x186421f87b50c36) (w 0x7840f4861f0142 0xac1d980390446 0x39201cc00b00ea 0xfc44a740a183d2)) (q (w 0x195c21d86530cb6 0x28445684ff0ad2 0x2c01c860103d2 0x1df4035400b80ea) (w 0x118c36e40398766 0x1a4c374862d0dda 0x1d6c22081a880d7 0x15542b684d700d6))) (q (q (w 0xedc2b187eb0ac2 0xecc4b183b30efa 0x1d608e83a880d7 0x100c1ea883b00d5) (w 0x824291406b822a 0x1a843518471063a 0x1ac01886a50c4e 0xecc4b18075022a)) (q (w 0x212439540a18016 0xa342a087210e32 0x974425893f0706 0xb8c1f78401090a) (w 0x16bc1b68967057a 0x1d6c01c87610ec6 0x4541d98963033a 0x119c28989288073)))) (q (q (q (w 0x78c2e784f708d2 0x116c3a8856103ca 0x1a8c1e7838308e2 0x1a7434d86270d42) (w 0x181c33086990d4a 0x1d408a80390062 0x2c1d980a112c6 0x177416586368143)) (q (w 0x17f44ae872681cb 0x1d603a800a8447 0x16741a385210bb5 0x12c422a87450e8e) (w 0x63439e812f04b3 0x1d408a80a10766 0x1a8c0aa88f484bb 0xc434786990cc2))) (q (q (w 0x179431386a10d3e 0x1c9a0aac0310d4a 0x392062c5fd018a 0x972145c7630706) (w 0x1d6050807502aa 0x312050c28b0ec1 0x63439e872709f6 0x62c40085f6818b)) (q (w 0x10ec393869f0c6e 0x3f20aac455025e 0x26c02540d781ae 0x14a423882868097) (w 0x1b6c018855f12c6 0xc5c29a86910a86 0x1d4093804b0766 0xe0c028425d8016)))))) (q (q (q (q (q (w 0x151c2af80310876 0x14d434885430db6 0x1a4436d8547041a 0x12c12e823d037e) (w 0x25ac0058075024e 0x22fc30340758016 0x18ec3a9863284bb 0xe92145c5ff0c6e)) (q (w 0x150c1f882a78062 0xac6294855f0d22 0x1a4436d80310b65 0x1daa15bc5350abe) (w 0x1a84351862708e2 0xafe01886070d4a 0xe615f806b0071 0x7a4081800b023a))) (q (q (w 0x552035c07503c2 0xafc035873d04b2 0xecc0c68103023a 0x1d40f481e10016) (w 0x55610e880e80d7 0x55212cc951056d 0x45401c42c580d6 0x1d40f081e9058a)) (q (w 0xe42d182588073 0x2c1d9806b12c6 0xe603a81e903c2 0x1ae01888b3057d) (w 0x12c15b84410a51 0x7a40f083b312c6 0x2c01c812700ea 0x160c2a686c48073)))) (q (q (q (w 0x1b6a03ac0850a6a 0x14d428f855f11c2 0xade0c6867084b3 0x7ca15fc09712a9) (w 0xc411541f38062 0xb1601885e88457 0x322163c0310e71 0xc43ad40c9875e)) (q (w 0x5e00b891a85e7 0x240a059c2550165 0x206c0a042558972 0xc0e01884d085ff) (w 0x3a182c4b90a41 0x5140b6400f8056 0x5b6089876a828b 0x12ba18bc03108a1))) (q (q (w 0x8a433d4333822e 0xd161ed84228453 0x111a0fbc03103ed 0x12ec3aa4347895a) (w 0xcde25e833686fb 0x118a1bfc3a70a99 0xec44a943818062 0x19e0858066874f)) (q (w 0x199a1d4c43d1091 0x12cc0a143db8de2 0x1c601880708287 0x9521ffc43911a1) (w 0x12dc44842558872 0x8a61d782288847 0x17321d7c4b30ee9 0xdb445b4447896a))))) (q (q (q (q (w 0x115602c800488a3 0x80a231c5690071 0x118c117803903ae 0x37c19285d8895f) (w 0x6743b082590006 0xbec03f83190f0e 0x3e4069877d073e 0x118c0f0847d095e)) (q (w 0x258c1a7811d0206 0x2c09183b30072 0xbee02c825880ff 0x1fe01c807f10fd) (w 0x130418cc0590201 0x140058039049a 0x62a192c039049a 0x142424b8499104e))) (q (q (w 0x1c943bf8712869f 0x17ec16582ac873f 0x118e1658852855b 0x33c22b83f10e21) (w 0xe7c23ec2ad08c6 0x80c1cfc1a70382 0x1d241a78209046e 0x15942e7859d0fd6)) (q (w 0x38c2b085670ac6 0x63439e83b30efa 0x5e410344af818a 0xe40c6832503ba) (w 0x11562c3845483bb 0xc9425781dd0202 0x1fc093811d0206 0x2c09189630072)))) (q (q (q (w 0xe7c10041dd8766 0x1d241a78209046e 0x15942e7859d0fd6 0x3142b085670ac6) (w 0x40c0bc8963076e 0x34c3be8123024e 0x2c08e803903ba 0x63403f88350766)) (q (w 0x7761ea810e82f3 0x1c6a0bcc03902f2 0x19b4373871300e2 0x1c8c30d86d1064b) (w 0x82411b81a708fa 0x16743f58749069e 0xf6c2a485550b9e 0x15842b385630aca))) (q (q (w 0x258c1db80c5025e 0xecc3be818d106a 0xecc3be82fa873f 0x11540c68835025e) (w 0x40c10181d50202 0x8bc0f08127023a 0xe403f812312c6 0x7560bc83b30016)) (q (w 0x17c42fd85e105d9 0x11f40d5828b0bf2 0x16740c6883508c6 0x3142b287490ace) (w 0x1c8c192861a8517 0x63441a812f0516 0x15542a483b312c6 0x1d6412185610b9e))))))) (q (q (q (q (q (q (w 0x34c3be80e307b6 0x63441a812f016a 0x40c0ea83b312c6 0x1fc0918127023a) (w 0x5e40f0800b0072 0x5e601c81790f0e 0x1c94373818b09b1 0x258c03a41d58c36)) (q (w 0x3ec00a8075812e 0xa2e1d9877d01fa 0xd3a176c07f073d 0x1fac03f80c50906) (w 0x1fc41a80e30ac6 0x3161d9877d031a 0x442af83390f45 0x3fc06283310162))) (q (q (w 0x5e400582ed012e 0x8d40bd82048163 0x3f2062c0cd042a 0x2a2071c0d308aa) (w 0x25c07f85710022 0x31407180b1022a 0x2a60bc80390016 0x12c1d9807501f5)) (q (w 0x11c408c85c480eb 0x1e8c36d85350836 0x1fd42af856f0a86 0x1d60258075016a) (w 0x3ec15f81130a8d 0xbbc45d40b18096 0x157c3d185350212 0x1d405880b50fea)))) (q (q (q (w 0xecc06280e30efa 0x634054804b106a 0x5e403f80390016 0x10ec08c80a080eb) (w 0x150c3d186db0a6a 0x28605a87f50abe 0x1d601c81dd00e9 0x157c3d183390141)) (q (w 0x2863be828b0b46 0x85404081830475 0x282040c1e9019a 0x7a403f8081022a) (w 0x5e407180750766 0x138203ac0390016 0x1d401c807f8426 0x85c1fe40398016))) (q (q (w 0x286063803880eb 0x1dec07282cb12d9 0x282054c7610ec6 0x28601c8217049e) (w 0x2c601c83fd046d 0x1d841c8836d0869 0xfc419b40c58152 0x1a8c2f281ab01cb)) (q (w 0xc407dc69f0d36 0x15542e7807081fb 0x8fc22d85610a92 0x198435186070d2a) (w 0x1a4c347869b0d42 0xecc4b180310d3a 0xe410f80b080e3 0x63439e87608163))))) (q (q (q (q (w 0xc405484510062 0x1ed40c6873d01f6 0xfec26d40ff8072 0xcdc199841d07f2) (w 0x179430381ab10d2 0x1a8433086990d46 0xc434e869f0d1e 0x314084c18d106a)) (q (w 0x8bc219818d106a 0xe407f80b103c2 0x49c08e81030142 0xecc005812312c6) (w 0x56400f8850818b 0x3f43b181c703be 0x40c050818d106a 0xecc0918963024e))) (q (q (w 0x2c06280f901ee 0x1ca2062c039062a 0x24ec4a088db079e 0x3ec3b4846f0832) (w 0x21ec24f84a102a2 0x229c3b1836d0e92 0x20d408487610ba6 0x40c0508039031a)) (q (w 0x2c0918963024e 0x31411781e10766 0x217c062c039062a 0x8bc21940f78072) (w 0x31601c80c501ee 0x4243b0836d0f8d 0x258c2e1818d106a 0xff411d40f78766)))) (q (q (q (w 0x3f608a822101f7 0x3dc07e804b0561 0x2c40f081e912c6 0x2c1d9818d106a) (w 0xc5406280a10072 0xe406288110072 0x1b9c0d582c68017 0x239c4b140398dca)) (q (w 0x121403784948143 0x78c3a487eb070a 0x16cc2e988a700a2 0x1be2388031041a) (w 0x101202fc05f0651 0x207a058c7fd10aa 0x794044809f007e 0xc4415d82bd03c6))) (q (q (w 0x98c13382b50912 0xa342d884df0a96 0xbbc45080b100be 0x1b1c31886ef0efa) (w 0x11c436f86ff0cd2 0x17e38383cf0e16 0x17c062c84f0fe1 0x184c08187030b56)) (q (w 0xf84233405f8e02 0x15643a484fd090a 0x3de177835b030e 0x1df407b80b501c1) (w 0x1c0438584710dde 0x47402f85ab018a 0x48c4af81270bde 0x4ac38487070dbe)))))) (q (q (q (q (q (w 0xe1c1c288fe80bf 0x16cc02885af03c6 0x1a5c018820d05e6 0x11c4380844100be) (w 0x1b1c08e86310e0e 0x257c33486130e12 0x4ac38586df0246 0x85c219405f8016)) (q (w 0x1e4c0f08524818b 0x1c2410b87c90832 0x1cbc36f812312be 0x4ac3828743024e) (w 0x106410f849c81c3 0xa1c2cb846f04aa 0x38434b803105e6 0x1c2409387050e5e))) (q (q (w 0x1c0436f812312be 0x1c0422087b50256 0x17c005812b031a 0x11c17888ca80bf) (w 0x3cc195832d0092 0xa1c242808d07f2 0x1c24363895f0c26 0x1ddc3ad85af0cd2)) (q (w 0x10ec2e987d909f2 0xcd419e8532808f 0x1c041d3828704aa 0x17bc3978631008a) (w 0x1ddc02381390f32 0x10ec3ad84f90b2e 0x19a43638103031a 0x2c38484710dfe)))) (q (q (q (w 0xbac0e18794808f 0x236c2818469083e 0x12c42cf8471079e 0x1a5a024c5d309fa) (w 0x1b1c38180490ad2 0x12143af81e10cd2 0x11043ad85af08e2 0x662070c00b0e16)) (q (w 0x242c234816f07c6 0x131400085050a26 0x184c3cc86310172 0x3c40488093011a) (w 0x19a4363810309e2 0x13e43bb84b10a1a 0x3f622085d309fa 0x3fe02285990bdd))) (q (q (w 0x2ec30987990c61 0x13c407880fd011a 0xfbc070840301fe 0x11c4081875f090a) (w 0x13e43bb875b0b5e 0x386005870b0882 0x144c07ec20f0389 0xe1c000846b00a2)) (q (w 0x24c18f80b90176 0x13c407885d10122 0x17bc3188045074e 0xcd419e81390f32) (w 0x1ddc27e80e112c6 0x1c0422084f90ba6 0x1c1c23880470e0a 0x1bfc36f864f0e16))))) (q (q (q (q (w 0x2c36387090cd2 0x11e02f802b0206 0x11c402289310c41 0x386015831311ba) (w 0x186c2fb89750cad 0x11449840ff8056 0x44e2ee85ff0213 0x4562f981090c2d)) (q (w 0x1bac022843b1261 0x196c2fd87250c3e 0x45432941518056 0x1ddc24280ff07e2) (w 0x1d6c27c80e10b5e 0x5440c6873d0056 0x17e4084861c81ff 0x1cf401580ff0cb2))) (q (q (w 0x544015845d031a 0x704103893281ff 0x11ac0b280b50176 0x13f418f819512ee) (w 0x174c278850d0eee 0x1140d584b109f2 0x186c2ed84710876 0x17fc300861d0c42)) (q (w 0x19da084c02b067e 0x1ddc04582c31226 0x10ec27c842f00ce 0xd0c1a480450356) (w 0x18b432585eb0dce 0x183c33286e10d7e 0xac0a880ff0212 0x1242b4864280cf)))) (q (q (q (w 0x191c31f802b0caa 0xb6444040498cba 0xcb41b882630c9a 0x18c10d806481ff) (w 0x19341bd85c480c7 0xb6422c891f0832 0x27c01b8063007e 0x12407f8089011e)) (q (w 0x188c2ef81e30ca6 0x18fc32386010cba 0xf642e987d909ba 0x12140b183ef03c2) (w 0xac3af875b0b5e 0x208c04984f0806f 0x71428985150002 0x11a412181470392))) (q (q (w 0x1262e984fd0a06 0x13240cc850702dd 0xf8c196809301d6 0x52412283cf07c2) (w 0x2e405d81150092 0xdc0898977016e 0x1ddc3ec875f090a 0x174c07085af0a1a)) (q (w 0xac3ad84b109f2 0x18cc0538616806f 0x12641886f30e32 0x84437982631101) (w 0x185c16c804505c2 0x1104329819d0be6 0x19c01b80670056 0x13e42208714806f))))))))) (q (q (q (q (q (q (q (q (w 0x11404680f30eee 0xdc32c85f90c3a 0x82402840378056 0x174449983870406) (w 0xe9c0e080b50176 0x13bc27e846b12ee 0x13c42eb85d3063e 0x1854305833d066a)) (q (w 0x176c02284710c06 0xd2c3084063867e 0x18c220861680cb 0x17fc300861d0c42) (w 0xde0158037067e 0x13bc33b80b9108d 0x78c0f2808b010e 0xac2d984f10bae))) (q (q (w 0x11435f86e10cca 0x1b8a031c64b0bd6 0x3f4361409f8882 0x145417a838708d6) (w 0xc2426485450ba2 0x19dc24080b90176 0x170427e83430692 0x18c045808709de)) (q (w 0x13c42eb875b0ba6 0x1ba42f58045013e 0x1afc248862d0c96 0x183c37686650dc2) (w 0x1c5a01bc02b006e 0x11404684f10882 0x196c2fd861f0dd6 0x4dc09e813b006e)))) (q (q (q (w 0x17c0158103008e 0x18e19f8620808f 0x1d4444879d1221 0x1194206409f842e) (w 0x27c321816703ee 0xd9c1b280b5051a 0xcac32682e9071a 0x196c005864f06e2)) (q (w 0x175c2a8875b0b5e 0x196432a84b10b3e 0x2224326409f8056 0x11b423482ef08de) (w 0x10240b285390382 0x1f2420c8275042e 0x29e32a8659042e 0x2de0d380e9072d))) (q (q (w 0xfcc281826506c1 0x132c29e829105de 0xa8405b81950086 0x20ac1d488db0832) (w 0x177c32886470c7e 0x15443258601067e 0x167c27c850f0bae 0x59c01586590962)) (q (w 0x29c32186530caa 0x12c42cf813d026e 0x22401585d309fa 0x196c19f809f011e) (w 0x193c09d8601008e 0xc5402f864b0016 0x10e02f8939008e 0x18c405d80c70d2d))))) (q (q (q (q (w 0x23430981e90f32 0x13bc08184f101e2 0x5fc3e440898bae 0x1a5c047c217125e) (w 0x18c444680bb016a 0x17bc09c81330c26 0x175c2778089008a 0x226081800b0dbe)) (q (w 0x24440bf81d70a71 0x1d610b87c900ea 0x175c27789770ced 0x4f4081808f016a) (w 0x11c02180890276 0x1792047c05f0056 0x27e05d857907ae 0x13bc21689770226))) (q (q (w 0x4ec04780a78bae 0x40c0448137027a 0x10c023805f0056 0x13bc04f89768087) (w 0x17e01585d70226 0x63402187b50e79 0x6441f44043808e 0x223a023c3cf0812)) (q (w 0xac0534089811a 0x20fc023875a811f 0x106c12a85970e82 0x1d743dc40478876) (w 0x16bc2a48311010a 0x1c2407180a10eae 0x7a44b5409f8e0a 0xc414389630143)))) (q (q (q (w 0x1c2c238809f0d2e 0x1c0438287090e0e 0x219204fc0430016 0x11c43f780a783c2) (w 0x110401887090e16 0x2c43f86970e02 0x27c050800b0e0e 0xfc4023409f8086)) (q (w 0x2860218864808f 0xd42012c043004a 0x2e61e580b79126 0x31e29480470add) (w 0x1b8c37380470dc9 0x23a42d940e98dda 0xc4104805101d7 0x3f60d383bd0476))) (q (q (w 0x31e02185a3018d 0x1a7c0ea82f30b5d 0x3fc07e80c681ff 0x239c39e80a103c2) (w 0x6341878043013e 0xcfc15340c7804a 0x42631086a509f6 0x3fc18780c70dda)) (q (w 0x9439e80a103c2 0x31e0c6804311ce 0x35e20982b301ad 0x5f406b411382f6) (w 0x2e428581130476 0x104206bc8e71072 0x87411d818502f6 0x10c04f80c701ae)))))) (q (q (q (q (q (w 0x1a72063c3d5004a 0x33a023c69b008e 0xcc419f861911f2 0xc42cd875f0b3a) (w 0x3a40848471008e 0x252a023c18d0e7a 0x3fc187804701fa 0x1a4a023c18d0e7a)) (q (w 0xc425180cf9266 0x20ec02340d780a2 0x10c04f88e7018e 0x2840f083d5004a) (w 0xc41e983a4808f 0x1ca43508723067e 0x784023861d0dd2 0x10c473873d0142))) (q (q (w 0x17fa023c025031a 0x11c419f893300ca 0x31e1c086f680cb 0x23ca074c37b00a1) (w 0xc407440fd8062 0x1b7410e862d0876 0x1bb437586e70d26 0x1fc02340e98412)) (q (w 0x210c034823c80ff 0x1a604b81e90fca 0x156a07fc59d04a9 0x7c435182ef01fa) (w 0xa1c29440fd8df6 0x1a444ac84710062 0x1e8c2af85430db6 0x1a403f804b0a6a)))) (q (q (q (w 0x11e021809f008e 0x210c00880690051 0x4604b80b30fca 0xa6021880f008d) (w 0x1a631d80fd0e59 0x1fe014804310c5 0xb6404bc833016d 0x11c008822d0f42)) (q (w 0x1fc0148043013e 0x118414480b88023 0x3ac06b40298796 0x23432085d6808f) (w 0x1c144b186130876 0x1fe01586df0c9e 0x27e1d285b309f5 0x187c32d810b02a1))) (q (q (w 0x139c37e40b38bf6 0x42c30840b78cba 0x18e206bc64d0bda 0x18743748659119e) (w 0x3f608585dc81d7 0x1441bd86230bfe 0x2cc03380d701d6 0xac2eb84ef016e)) (q (w 0x426109890481af 0x180c089c2bd0285 0xcd410583cb0c16 0x11c1988933067e) (w 0x2343d641158b66 0x188435286fd0287 0xac08a865d0bfa 0x1b740858228828f))))) (q (q (q (q (w 0x183c32585eb0d26 0x1a840a186f88293 0x51c30e86590bf2 0x7540dd80b30292) (w 0x8e411d81e1034e 0x2c03f80250086 0x13bc3ad85af0b2e 0x50e008802b0bae)) (q (w 0x824008821d01ad 0x78402340d78286 0x6ec113823d016e 0x51e10485d709de) (w 0x3a40a3821d00d1 0x87407540e98056 0x50c06b80e90df2 0xac02185d709de))) (q (q (w 0x2c008807f004a 0xd4c3d685f681af 0x1ffc2a9836d0eee 0x1a7c04680cb08fe) (w 0x1b9c391861b0dee 0x35c21d87250cae 0x94008800b00fe 0x940f480a0804b)) (q (w 0x258c3a18484804b 0x1d6c2d7800b0e12 0x106c3f9870280ff 0x7a411c8209092a) (w 0x11c43ad85c100fe 0x1c24383870b0e0a 0x4401580430016 0x227c300407f804a)))) (q (q (q (w 0x1974082863c81af 0x192c082862c81d3 0x35c07485b3067e 0x5ec3e280d100ce) (w 0x10c11c823b03c2 0x4405980250056 0x195c08286368287 0x22d441783f1028f)) (q (w 0x1f3c1988351090a 0xdb42d785c1078e 0x3a423880510eb6 0x82410a806701ae) (w 0xac02180b30286 0x50e03f80250022 0x50c0a4c21301b5 0xba448c41438086))) (q (q (w 0x1140338861071e 0x187401585f90216 0x52432c87290dd2 0x9400880430286) (w 0x1cf4021810900fe 0xa1c3804067831a 0x1c2c382896308e2 0x1fe015800b0e12)) (q (w 0xf2c1a1820b0225 0x183c33286bf0d26 0x11c2d981150662 0x42c07084d88213) (w 0x197437685fd0c42 0x7840d381d50212 0x16bc2cb82390476 0x386059802b0eb6))))))) (q (q (q (q (q (q (w 0x197431080e9011d 0x2840f08047043a 0xac05980e10412 0x10c008806700fe) (w 0x18f40748088811f 0x197437686210d4a 0x8f40f08047044e 0x13bc06d82090302)) (q (w 0x19c03f802b0bae 0x11e021808f0022 0x18ea03fc105111d 0x196c046807f044e) (w 0x11c375861f0d46 0x19c2eb84ef011e 0xf02023c0110056 0xe3c1e482bd07a6))) (q (q (w 0xcfc046807f0c72 0x1ca432c86a10e46 0x11c383861d0dd2 0x1d6c01280430016) (w 0xac03385d709de 0x1cf402188e70022 0x29c2d94025831a 0x1c24383870b12c6)) (q (w 0x10c43f8024808f 0x188c088803680cf 0x4430085df043a 0x35c08280fc80ff) (w 0x203a01bc011006e 0x23e02180250302 0x17a01bc03700fd 0x187c32d85fb0216)))) (q (q (q (w 0xa417280370dd6 0x203c04781550312 0x10c005804700ce 0x239c01280110056) (w 0x10c40740118086 0x11043804029804a 0x6fc04b83ca808f 0xdc38b405f85ca)) (q (w 0xa4023805f02aa 0x110401280430016 0x2e02188e70022 0x461e386c9093d) (w 0x87c02180fb0015 0x4d405c400b8016 0xe92012c58b0796 0x1862014c76f0e86))) (q (q (w 0x1d5a01bc6e5067e 0x1d5a021c2550e96 0x7f43fb40478b7e 0x14640cd84c103be) (w 0x17c48a81a480bf 0x1a5a02fc23300ba 0xc402f806780e2 0x17e091811d0206)) (q (w 0x1c0c223847110b9 0x4bc2b5870b0e0a 0x1e2c08181a700be 0x258c08e877d024e) (w 0x95c002405f8246 0x5c40d080570046 0x15e01880668047 0x15c097802908f5))))) (q (q (q (q (w 0x17c11b81e10046 0x1e2c00580530206 0x48c4b1811d024e 0x6b411584c680bf) (w 0xab40978509041e 0x1cb4392863b0bf6 0x17c384866f0e1e 0x48c093877d12c6)) (q (w 0x40c00580e7023a 0x11c4021405f8f16 0x1540d040678836 0x27c23d407182e2) (w 0x40c03880570ad6 0x1df44b181e10f16 0x1bec046837e80af 0x1c24375865b0c3e))) (q (q (w 0x1df409f80570e52 0x15e0f489630206 0x1e3438c84710e29 0x1c63a888dd0316) (w 0x122c27d847107a5 0xb2c2b2837d0e92 0x1c449289210742 0xbbc1e7853a80e3)) (q (w 0x1c0c38086ef08e2 0x1c2c36f87070e0a 0x88c2d6897880ff 0x1c63c5807f00e2) (w 0x2342d6837311a9 0x196c30f86fb05de 0x1ca438486eb0e5a 0x258c02b813300e2)))) (q (q (q (w 0x6bc11b81e103d2 0x2c029810300be 0x6bc11b40578f16 0x1c6005805300bf) (w 0x4fc0fa802300d5 0x8e0f0878b0206 0x97406881710409 0x16bc231407f8062)) (q (w 0x1fc3ad876308f6 0x7843c581030046 0x13412c402392c6 0x7a40f081710342) (w 0x684026800480ff 0x1fc1b687d702e2 0x1fe0f481e100d6 0x1fc3ad85610919))) (q (q (w 0x1e2c08180230266 0x7a44b1823303c2 0x7040b882008047 0xf3c01881eb0d2e) (w 0x1c0423885b30e86 0x1c2c38387050e06 0x258c0f0878b0046 0x13409f402383d2)) (q (w 0x68410280d1000a 0x118a026c171119a 0x1d8c2d789670266 0x1a8c01882f30ec2) (w 0x1c2436c8725009a 0x8cc0f489630046 0x40c3c5805700e2 0x1a5a011c00b00a6)))))) (q (q (q (q (q (w 0x1a7c34d85e501ca 0x6a2026c031095a 0xeb434f40578872 0x15c39187270c6e) (w 0x7d41db85630fd6 0x118c37b40718efa 0x88c3b185af06e6 0xc3203fc75b0ec2)) (q (w 0x15c32b861b011a 0x40c038811d00fe 0x1a5a03fc47912c6 0xc402686930672) (w 0x1c6038845c809b 0x1c419c87db0dcd 0x20f4318407183ea 0x1b7c38386ef0d2e))) (q (q (w 0x1e7a038c0710e16 0x974047c177049a 0x1e1c34b40978062 0x4cc3c3806a8143) (w 0x78401880a1012e 0x1fa04bc1e90466 0x1fe1ea84031076 0x1c1438084390b65)) (q (w 0x752050c70b0e0e 0x1d842b280570e92 0x20ec4b1877d076e 0x11e4050807f0266) (w 0xf542018103012e 0x23c0f4896303c2 0x14c011805f0466 0x16b41dc40578016)))) (q (q (q (w 0x1c9438b80310872 0x15c35187090e5a 0x8cc0f48963011e 0x14c08183d500be) (w 0x3fa011c0230016 0x1d5c11b85b7034e 0x11c4007841b067e 0x1a2c33c86810c0a)) (q (w 0x1a1401786890d06 0x42d240578d0e 0x1b9c19f861a8003 0x15c007803c80bf) (w 0x27c1e9407f8016 0xcfc30b4097874a 0x3ac37c409f8dc6 0x1882050c0b708e2))) (q (q (w 0x124419f861d08e2 0x25c04f83f1090e 0x8dc0f080a783aa 0x1fc3ad85af035e) (w 0x4ec09580570f16 0x68203fc00b0046 0x3c2788171007e 0x196c046803d0466)) (q (w 0x15c03f86eb0c3e 0x4ac09d81030016 0x19a01ec78b0046 0x1a8434f869b067e) (w 0x1a7430386930d4a 0x19e05d888c80af 0x106c248865d0c42 0x1fe0188255050e))))) (q (q (q (q (w 0x2ce38c820d105d 0xa1c03f88270e41 0xc426680b304aa 0x106c03186ec80ff) (w 0x1fc01b809f04aa 0x1b04446865680c7 0x13bc03186e70c36 0x175c2cb85af0b82)) (q (w 0x1e2c02b80310eb6 0x167445c82b480af 0x1f8414685b704c6 0x11c41f888410eae) (w 0x1a6c2bc89330836 0x1a4c35286a10d3e 0x18e3c580310d3a 0x18c3ad85af014d))) (q (q (w 0x15c0d3823703c2 0x2ec07740638f16 0x18ec046807f8062 0x1bac30f86a30cb6) (w 0x40c3c5803d00c6 0x8c095813b026e 0x18e007810e807b 0xba047c1af011d)) (q (w 0x76a031c08f00c6 0x1d5c2d7854906e2 0x1a6c2bc833f08e2 0x1a4c35286a10d3e) (w 0x23e1ea86a30c0e 0x175c277883b0141 0x2861ea8439050e 0x194c371883b0091)))) (q (q (q (w 0xf5405080498e2a 0x1fac41d80c68143 0x226427487af0ffa 0x186c36086570c6e) (w 0x1c8c39386e70bee 0x28601883d50142 0x17fc30e83ad0c41 0x18b410686c2814f)) (q (w 0xdb4053833f0dda 0x170422b82bd0786 0x10e41f8875b0b2e 0x27c02f83310062) (w 0x12202fc08f0142 0xf5404b80498872 0x1dc2050c08f0062 0x17c0d3823702e6))) (q (q (w 0x2432059c00b0366 0x196c31d84390176 0x1bac39287170c3e 0x23c01880b3016f) (w 0x2c1ea803d00c6 0x4ac09d81370206 0x189a011c023027a 0x198434b85e511ea)) (q (w 0x1a8434f86990d1e 0x1a5a01ec0310d4a 0x1c14309863100de 0x1b1c334870b0e0e) (w 0x1e2c109803d03ea 0x106c167403d92c6 0x1c7c31d812f00c7 0xf4384872d0e4a)))))))) (q (q (q (q (q (q (w 0x474091812712c6 0xf63c582090206 0x1a5c313833900c5 0x1a7434986a50d3e) (w 0x1ea438340638062 0x188403386a48167 0xa1c05984710626 0x20c3824067899a)) (q (w 0x16bc4b1847900ce 0x170441785d709de 0x19e3c580630eb6 0xe1414386cf090d) (w 0x1d0c02884710836 0x1c1c38286310e06 0x1bfc36386690e16 0x20bc033813903ea))) (q (q (w 0x1d6c2cb85af0b82 0x8743c5810300c6 0xf601e82090426 0xb3c1a0819712bd) (w 0x17042e5875b0f4e 0x40c4b3863b0932 0x106c10e872d0e12 0x1bac39687250e3e)) (q (w 0xf6104878b007a 0x189c19c84710639 0x1a4c35286a10d2e 0x14610480310426) (w 0x40c031c83b00e1 0x184a033c40307aa 0x1b1c334870700de 0x22431040719152)))) (q (q (q (w 0x13bc26680710cba 0x1c63ad85d70b5e 0x10e441d81a90e01 0x1c620183d500e2) (w 0x18dc1c1802d076d 0x1b44393861b0cae 0x23c03887050cda 0x11e40338061024e)) (q (w 0x18a016c10312c6 0x40c028802d0272 0xb610e840307aa 0x1bac394883b00d1) (w 0x1c9438b8439043a 0xf5401e8213005a 0x11c4023402d8046 0x1a7c34d841b1266))) (q (q (w 0x1a7434986a50d42 0x79c0448970807b 0x12440e884f30a2e 0xa1c1ec84cd02c2) (w 0x13bc3ad85af012e 0x15ec1f887350bae 0xffa023c0310ba6 0x187444783cf0646)) (q (w 0x14619f85ff0c02 0x144248862b0dd9 0x1d6c2e08047006e 0x175c27785d30af6) (w 0x22431b40618062 0x1b9c031c61b0cae 0x1704277882f00c2 0xf4018875b0bae))))) (q (q (q (q (w 0x1e2c104821300ae 0x84c03f86a280af 0x18ec30f865b011a 0x15e3c580570dd6) (w 0x1c6438a806f0c2d 0x1334023866b0d96 0x11e018875b0b5e 0x1874310883b00c9)) (q (w 0xd241c44061867e 0x121c0d681e30686 0x1bb42f5860f092a 0x18439a87330922) (w 0x15ec023809f07e2 0x1d6c2e985af0b82 0x124047803107aa 0x20ec37b404787aa))) (q (q (w 0x186c32b863702d6 0x11c39187270dce 0xc405b83d500be 0x82402b8213011e) (w 0x4dc09d812b027a 0x8e0818023005a 0x11c426381e502d9 0x1a1c33f865f0cfa)) (q (w 0x3e40ff402d841e 0x5fc0cf81a103a6 0x11e3fc81b7105a 0xdbc017822b0059) (w 0x178c302862508e2 0x11c343868b0cfa 0x6c2016c0e7024e 0xb44a1813f00aa)))) (q (q (q (w 0x1264b180230016 0x10f42b082df0eb5 0x1c5c4b383b7008e 0x12438486890e3e) (w 0x8c081800b12c6 0x48c3fc89428093 0xb4344405783d2 0xb602b811d008e)) (q (w 0x1b5430682e10c91 0x7fc3cf87b30f46 0x1240ab81d3007e 0x5fc214819f0342) (w 0xb7c3fc81b7105a 0x40c0f6802d1286 0x2c011805712c6 0xc40358696805b))) (q (q (w 0x1c2c2d98706808f 0x17e02a813e8093 0x117c15e87630091 0x1952024c3a507de) (w 0x3643b2406191da 0x176c30a86030c16 0x15e404680930c26 0x1e9c07980f10926)) (q (w 0x16c42dc87770fd6 0x1c52032c4890b76 0x192033c71d087a 0x10f438c406588e2) (w 0x1f7437240698e42 0x184033806900ca 0x10f449840498092 0x1c7c38b861f0cb6)))))) (q (w 0x17c09980490dd6 0x68401f883705be 0x10640bf8429033e 0x1fe40db81e1105a) (w 0x258c081802d0366 0xb6005802300ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616528745694349412614150),(5,106111462785071),(7,76170628539852352140853311),(8,1139534415548350624),(11,102266930585735),(13,1572959),(17,9298239983173860589662),(18,8634089656272955900056),(20,37221467125186623727771339976992079928),(21,10603716655),(22,76170591646364752866705502),(23,95663820357678),(24,516155),(27,1053925883809448025),(28,747788327911010132292324696078),(29,9335043381186522202257),(30,5111761502068101250235405802373178),(33,36574286196933771584536624),(35,76170591614821962684555320),(37,87971601719431),(38,4868332958234364571471216277585952),(40,267913530219943703323389771028706387141019847132405792),(41,9298240000218438680622),(49,47524769018851824986672640400122404896),(58,16980123835),(64,7121285487297769496733),(68,708130115437997659825648148505),(74,87421443252359),(75,5111484169344453507135914356752440),(79,83571004719193),(80,23021327197281877298076175964216342328871433732152),(83,940910597939593495228709298200),(84,326707296871398527473035975797028770267168),(86,299615645461932319828399562769),(87,2596457949340253387773666562637886),(88,69288605738238080202272175032671887442),(98,139104395731131),(100,12765628834200420605963),(103,102264782659642),(110,139101174235281),(111,128657491828878),(113,120409073909919),(118,8301953677456122576942),(123,174244678790001011511763133071718060056602),(140,2454456317570733495200563322945562),(144,10588994098295986184221),(160,1835103),(162,30225285546890751952355338),(163,8855148809891132743705),(165,1819509228529057826),(167,255045873673483133110011969546),(169,30225064158936970870145030),(174,13959807051),(175,240187873930756292923244126234),(195,34760011924706101771681818),(199,8620303888645783627377463232553007),(201,20771479611374824904953459660200058906),(217,102266259095598),(226,1378133375302656018),(234,113648325283735774079877176),(245,299616552599050415966396022834),(249,1414163272303001626),(268,13020553375),(274,12886335647),(277,213859239837726),(288,32040223946946570214768650),(293,2007251),(295,139100838912185),(297,277328795487568756363026300994),(298,13577348635934797389872),(302,594267439516053382294871162936),(308,1468220762355195910),(309,846849518089057878094811643976),(311,14564327626),(317,103367400738063698075312153),(318,986399382088925326),(319,14564253830),(322,132506990485680),(323,36574286196931022201487422),(327,12802616916633994494044),(329,121510599082126),(333,128657491853515),(340,139101174358183),(343,8892326058356624605360),(347,1080969473349263407),(351,10671546392),(354,11585118278274758623261),(356,113643749955257346237980728),(358,1013397337400262751),(361,129206374768782),(362,132506990543048),(363,16174882958),(367,132504104452159),(368,2332702436106670082195404007612430),(369,16175136976),(371,264948790594866604011866636302),(379,7627077366491404415415201427030088),(380,1810643),(383,869282149324021846),(385,32340979549718945017839630),(386,111225640025575111036100625),(387,124523639479311455545344020),(389,132504641192071),(393,1134993975368638494),(394,16980467905),(395,708167594684214036332414230542),(396,87421510402183),(418,33853944816841031007141922),(419,309521584070648515997811310680),(422,8302021233650899099801),(425,123709823656081),(427,21269879237803836386031532947890495513),(433,114362699333767),(440,12618090910408166268950),(442,864776896872423515),(453,15101288653),(457,123705863954527),(459,8855148803289835233310),(461,132505715474633),(464,106389641527148872540094481),(465,981870484633411611),(466,316949224121852815167011143736),(468,316947410622438425180424880170),(469,2596388616234354967852985130106902),(471,309521584070549424160954171448),(474,777502515631768517173306130479),(488,194620672491619),(490,227),(494,129660651740331165289259022),(498,1594335298098847815),(501,16980345009),(502,3514715),(505,12618090910408166268998),(510,16980082865),(511,13208413754460270772294),(517,12886204567),(522,911162559004888583535002779696),(529,14020088509750865256508),(531,132506923581645),(533,114362498277535),(545,113647919311237769784623192),(575,103367622207080622914215958),(576,86441553689108172293513230),(584,138546586230870),(600,1909596618132013118),(607,20106601885204116591857456178394316825),(609,13651113095330943262770),(611,1747451634491129890),(613,15089733908562725388294),(615,1013431426891710658),(617,134155184111740),(619,3547451),(625,3547417),(631,3514655),(632,316945898985363879305039495182),(634,837755298369495067),(638,3449203),(640,1008911880251637793),(641,316947713149072761414828572734),(646,3481903),(648,287236849790274271574143680582),(653,14630969439),(654,11745411214),(658,1139516821214814392),(659,3187015),(660,1097830),(661,3219811),(662,1053944579064004651),(663,2777395),(664,14942313105852063088706),(666,1097842),(667,1878064824006098994),(668,1139516821147631786),(671,14630510679),(672,9298212957725321977899),(673,16107225200),(676,3383639),(679,106115422879904),(680,3514711),(682,3383643),(683,2842911),(686,9335137998014409965762),(687,1097848),(692,132504104689848),(695,15704572010),(699,32040223946949318993838107),(700,837756402310529047),(701,3449191),(702,3481959),(706,16980517039),(709,123708816752792),(711,132505110683753),(712,4237315833064222388369022851401518292576829506),(713,94905289007684416478355482),(714,911181903773496907051444265040),(718,3481969),(719,3481963),(720,72846082535912121910558881),(721,10738720903),(729,309521584070634995852476137528),(730,123709286916290),(734,122408203798455938494070850),(738,316950433269060387975448985662),(743,3383667),(744,15052993570294320398402),(745,1891582219622531134),(746,113643491624267574021652505),(747,1927611016641495102),(748,16174940360),(826,109412398870107956040917039),(865,14020660473500275490876),(868,2007257),(870,8892344059559652319417),(871,284383374490713567236819640542284531886791210102628386),(877,16912531580),(902,72539681625894416395173928),(920,864786795631353905),(921,1612349146718330947),(922,1612349146718330915),(923,13356089511),(925,14056963983500848717912),(926,16107552879),(927,747749031476021552104815714321),(928,3383655),(932,3449209),(934,3383599),(935,132506923581610),(939,13872496542763753201752),(941,1860057022230937662),(942,87971601760391),(944,316945899096188491924547026976),(945,316945899096188489724986900512),(947,129207783759915),(950,316947410622438425180156444710),(953,109714741005477705530802224),(956,1058448728514674830),(960,123705729687687),(961,12765561280205473407007),(962,940873120095325175170542043217),(964,12885696601),(965,16108044399),(967,13651108587333000773682),(968,14020088512500852293692),(969,2596448044913134050547204306174000),(971,1013416029701980302),(972,88521223381088),(973,995401079087431770),(976,132506252411040),(977,1097814),(978,851267201528725534),(979,3514721),(981,14631026783),(983,3416379),(984,2580767),(986,16980517057),(987,1572998),(990,1013430327178707104),(991,123709554950289),(992,1139534413803290777),(993,1139534415615557826),(995,139102986444960),(996,16980476092),(997,106115221561504),(999,123709823721632),(1000,139104060383445),(1001,138549069316191),(1002,316945898985499019732876509210),(1003,14765744323),(1004,3449175),(1007,12655042961845294792792),(1009,139103053267039),(1011,139101174358176),(1012,2892119),(1013,3416445),(1015,554643081503907201267060424760),(1017,1925339),(1020,1085473625686343855),(1021,623994319481574656452543889464),(1022,3416411),(1025,1134993976173994014),(1026,12885958781),(1027,12885958769),(1028,16913268865),(1029,16107962497),(1030,15033958529),(1033,95668115595310),(1034,7674737343057508827270),(1035,13423403142),(1036,10604298270),(1038,105564794503231),(1040,132506252075174),(1042,10604183647),(1044,132506252443864),(1045,1053929181136314398),(1046,16175169712),(1052,9298172442926029996188),(1053,15772434651),(1055,3383659),(1056,309521584070648513799190675530),(1058,1139543212648169648),(1062,113643749955256794804297784),(1066,3416435),(1067,96218677297287),(1068,16175161520),(1069,16174784688),(1075,13651153631026661179442),(1077,1139543212648317098),(1078,109412029921715683303440426),(1079,1085473625417842863),(1080,114852675792884724251983932),(1081,12685009038),(1083,105563787837590),(1084,139104597278829),(1085,3416427),(1086,12886204559),(1087,132504104689824),(1089,10551947470165694996502),(1090,139102986403949),(1091,13490512064),(1092,1139544861244612796),(1095,86441664356061815668711446),(1098,37782990583552574948458558),(1099,693282995252667918627511648273),(1101,32039338462675541940060166),(1105,12550815898),(1107,1873567821113049150),(1109,2596448044913134028023708611231800),(1111,15200693646216236204092),(1112,1139534413803561113),(1116,111228886720091576758796392),(1118,13960298631),(1120,132506252296327),(1124,13208620918393929523298),(1127,86441553801714655652192281),(1131,114362498211975),(1132,1058469621718909122),(1133,13355929156955920621615),(1137,1135028616763613340),(1138,1139543210836205768),(1141,1053962173532438726),(1143,114852565094406983399596124),(1144,106114684551325),(1147,1058466321975689358),(1155,12064467880474358923270),(1159,1052307068252030258389944426576),(1160,1139516821147680944),(1163,139104060408025),(1167,129207314808974),(1171,132506990485703),(1173,916177787583101432530488442964),(1174,1013428677374386335),(1177,837753099548024890),(1187,106115422945456),(1195,864774697848676383),(1197,891808944158212231),(1201,15033630809),(1203,1134992876058189917),(1204,139101174431919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8c016823110b5 0x1260ec8820805b 0x4ac16f802f0ff2 0x216c011802d0016) (w 0x4ac16f802f036e 0x8e0058023005a 0x8c02981af0a9d 0x259c438402d8016)) (q (w 0x25c384872d0e3e 0x1e2c3ad87fb0b82 0x62410483d50822 0x7a44b1804702fa) (w 0x6bc11d823d03c2 0x11c0d788f0808f 0x8c0058053005a 0x8e41048790805b))) (q (q (w 0xdb42d8800f0fd6 0x20e43e7875701c6 0x18140768471067e 0x1a2434586790d02) (w 0x2c3438685005e 0x6bc011802d0b16 0x11c0f487ca808f 0x20400740478046)) (q (w 0x85411c81af005e 0xb4011800b008e 0x6ca007c0230a9e 0x11e005800f035e) (w 0xf5401884110079 0x14e04b87fa807b 0x195c37b814705c1 0x1b9c30d803f00ba)))) (q (q (q (w 0x10e4439883b0e46 0x14e1ea80530f16 0x1b0c499833f014d 0x1d2421c81d480af) (w 0x15c2e085c70eb6 0x14c19883c706da 0x8240c4817d007a 0x21cc02e80a080a7)) (q (w 0x1c4c04f85b30f16 0xf402987190e2a 0xf6104818902fa 0x222029c05d10e5) (w 0x13bc029865b020a 0x18ec21c80310bae 0x1c9438b861f0d46 0xb410e803d0dd6))) (q (q (w 0x8ec005800f0366 0x11c11e81e903c2 0x216c11d400f8046 0x3e011800f037a) (w 0x194a011c4391155 0x1a6c30b86330112 0x18c34f402d8dc6 0x22432d403d8dce)) (q (w 0x1bac30f86a30c76 0x56c01a8144808f 0x17940228480806b 0x1022029c6950c4e) (w 0x20fc1f48407006a 0x1e4c23a85af0e82 0x70419f81eb0916 0x7840f485390c0a))))) (q (q (q (q (w 0xf3c4a3841902fe 0x7b434187c907fa 0xfc4343867f042e 0x1a0418a86890d0a) (w 0x1cf40058679005e 0x6bc00780c5001e 0xd41278910806b 0x6ca01ac00f042e)) (q (w 0x1a8a005c0350016 0x131a026c031009a 0x1a5c2f281ad015a 0x1a64330869b0c0e) (w 0x8ac02686a30d3e 0x1f5c10c404d8062 0x15e3b080a906da 0x1760058969001d))) (q (q (w 0x15c38280290e11 0x1344b1811d03c2 0x4ac02e81e9024e 0x2c0c680e70206) (w 0x3c18a878b006a 0x136005800f0fce 0x1a5c12e81e112d1 0xaa40d140578062)) (q (w 0x15602b81b500aa 0x15602a81e912d1 0xfa403d800902a5 0x225c05180a5065a) (w 0x16bc27185490e82 0x25a40f0848b0b76 0x181c2bc80cf0bca 0x4dc09d813d0c4e)))) (q (q (q (w 0x1a741e783f100aa 0x1a7c34c86610d36 0xc435186930d42 0x2c0c68035001e) (w 0x263c58103009a 0xf402380230059 0x8c1d085f280ab 0x258c2eb87a70052)) (q (w 0x1d8c160870c8047 0xfd41fb884d08ea 0x1c4c39187050bee 0x1d243f783a50046) (w 0x17ea011c9630ba6 0x8c39287090742 0x40c4b180550266 0x8e2eb87a709de))) (q (q (w 0x21c020890704d1 0xc5c1a483ff0116 0x183c44483cf111e 0x1ba4325862d0bd6) (w 0x1cd4243805108de 0xfc406780370e66 0xf4023802d00aa 0x8bc0118137027a)) (q (w 0x15ec02e81e103d2 0x175c2e984ef0e92 0xd4007878b0012 0x10a004c103009a) (w 0x8e23784a10832 0x1f9c00783150011 0x190a004c00b001e 0x1614005402980a6)))))) (q (q (q (q (q (w 0x42004c00f0012 0x1eda005c39d0442 0x255c322400f8012 0xb61ba86ac8023) (w 0xd6359843d0d69 0x98201bc2ef0f1d 0xaac16a404191ca 0x10e47582b504b6)) (q (w 0x10612f82d10081 0xa6a023c28d10d9 0x16416640418082 0x502026c1410136) (w 0x1e5c35540518f7a 0x1eac0a0851b00b2 0xec437240538a7e 0x106c3b940558caa))) (q (q (w 0x15e25584a70cea 0x8c24f405d8fa6 0x1f8c44282548047 0x1d3410486ed0b2e) (w 0x6ac01c83030326 0x2ec3738055008a 0xe5c02e40398c96 0x92c43c825480bb)) (q (w 0x165c1a98367072e 0x103432e883f0fc6 0x12ac13e828d1082 0x204c41280030282) (w 0x195c32c8653079e 0xd4c02e405f809a 0x3541c781370016 0x59c32b83f100be)))) (q (q (q (w 0x194c1e788130c86 0xf5441d80550cb2 0xd341d88601067e 0x20940a0838b0006) (w 0xc2c2ec405d809a 0x1860a0805f85b2 0x4f41a982930f7d 0x2e09b800a80c7)) (q (w 0x19602b862d0dda 0x18c2f581ab0072 0x1a4c37383cf07e2 0x18402e86e90dc6) (w 0x15440988250006 0x1340a083d51076 0x1e9406a405d8036 0xa343f1802306d2))) (q (q (w 0xfc402b82e70cba 0x190c0b38657072e 0x17540f0801680af 0x69c3a4845f07de) (w 0xa3420682e70b12 0xcfc02b88c105b2 0x194c3008167079e 0x12ac1d886430cb2)) (q (w 0x13c01f8813104a 0xe2c001834d00ba 0x19200bc04d0282 0x1b9c01c83f10356) (w 0x1bb201cc0550282 0x18b427a85930f6a 0x10342c684d70c96 0x1ba437183cf0956))))) (q (q (q (q (w 0x15e409869302ce 0x15c1c781370791 0xe446082d9051a 0x1b8c34985eb079e) (w 0x50402a80170dd2 0x1340278813104a 0xf5441d801b00ba 0x55c02d851c802f)) (q (w 0x144200bc0170073 0x15e255831b0642 0x106c0c785b7090a 0x20ac03a87d30626) (w 0x204c02a84a70cb2 0x195c412865307e2 0x13400b801b0762 0x5c03a801a80bb))) (q (q (w 0x24ac29781c480c3 0x23bc0e4830100f2 0x172424384670986 0x106c0c785b70b52) (w 0xfc403087d30922 0x1ba437186e7079e 0x20941aa84a700ba 0x204c02a801703da)) (q (w 0x84c366404d809a 0x5c026801b0ad2 0x5c442b404d8282 0x5c026805582ae) (w 0x206200bc0530fe6 0xbfc355404d8762 0x14e29f87ab0a36 0x13600b804d0f45)))) (q (q (q (w 0x16dc137859d1171 0xcc44208757051a 0xfc420d84ab094e 0x91c12482b480bb) (w 0x624364888880c3 0x18e0a0838d122e 0x1f5c031839300a1 0x1460a0804d071a)) (q (w 0x14a429a847100b9 0x1b6c2a1855f0ade 0xf54028883b002e 0xf1c09587b680bb) (w 0x13400b814100ba 0xf3c02b873a80bb 0x11c420d849307e2 0x157c2b785290a6a))) (q (q (w 0x129c36d85430f46 0xf54028883b002e 0x5e029805d06da 0x6a028c39b0bb1) (w 0xb640268051125a 0x1c9a00bc0170282 0x1c9200dc4b90966 0xd6a026c4b3096a)) (q (w 0x220c2ab80170196 0x6e00d872c80a7 0x68a02bc8070d6d 0x12e438d405d8372) (w 0x12e437b40638e3e 0x12e438940658df6 0x201435e40678e2e 0x6e026801a80d3))))))) (q (q (q (q (q (q (w 0x189c32181210051 0x1f52014c6950d4a 0x5c079404d802e 0x1be00b832880d7) (w 0xeda038c0170775 0x5c0784075802e 0x1ee00b80f480f3 0xd6a03fc01706b9)) (q (w 0x5c1ac4081802e 0x21e00b832e8107 0xd7a045c0170655 0x5c278408f802e) (w 0x25e00b85b28127 0x174a04fc0170eb5 0x5c45340a1802e 0x29600b85d68147))) (q (q (w 0xba053c0170961 0x5c135402f802e 0x2b600b87628153 0x140a059c0170ed9) (w 0x5c14340b7802e 0x31600b85c48173 0xea2063c017062d 0x5c1ab40cf802e)) (q (w 0x35e00b80f681ab 0xf2057c017015d 0x5c044403d802e 0x2c600b80b08113) (w 0x3a004c0170011 0xf74052400f802e 0x36608f8628802f 0x1a4c16287b10901)))) (q (q (q (w 0x1bb436e862d0c96 0x1a54177802881b7 0x2ee05d80788053 0xac21d81ab0e7d) (w 0x4b4055402b81ce 0x1a3402a87b68157 0x55c3bc40e18062 0x39619f86ba81c7)) (q (w 0x1aca074c0bd0c51 0x15440e40eb879e 0x3b63db80310d1a 0xdcc357837b01b1) (w 0x152c3fe808281b3 0x3c620580ec81df 0x3c407680d310ed 0x3ce35680310d1a))) (q (q (w 0x21da07ac33902bd 0x23a07bc0ed01e2 0x7ec2aa8417051a 0xfc422980230b2e) (w 0x106421286b7056e 0xc434684ad0952 0x7ec3e440f9816a 0xc434680f90822)) (q (w 0xaf448785a881f3 0x20a41e184670d6e 0x3ee24d891708de 0x7e43a088c903bd) (w 0x1e4c011859703c2 0x8e1f8873108a6 0x8c35b80411181 0x37c1e780fb0832))))) (q (q (q (q (w 0x12a435480f90d6a 0x3cc1778355095a 0x21f435983d50ce6 0xcfc078875d0252) (w 0x3dc3db87810c12 0x3b4018868d01c2 0x11c406c80d68047 0x182419f80230d7a)) (q (w 0x2d43db875d0f02 0x3b425486b301ee 0x18a2011c0f301e2 0x40c05a80cd01ea) (w 0x1a3402c875d0202 0x3b407980f10062 0x12a401186af001e 0x1ae435d80f305de))) (q (q (w 0x1abc08c86ba801f 0x2d4007836d01e6 0x3c43ae81030d72 0x8e07680f70f6e) (w 0xae413180e507e5 0x8c1df81250c12 0x15643ec887d0eba 0x1edc35c82ef0102)) (q (w 0x3c1b680f7016a 0x1aac07680f101e6 0x8e177804c801f 0x1a40bd83d510d5) (w 0xe344938043050a 0xb6403088290f86 0xc60348057101a 0xc4212888711d5)))) (q (q (q (w 0x20a43e18399071a 0x203416c806100d2 0x10c422c403180ae 0x15c03482830512) (w 0x10c43e840598062 0x1a402c803104c2 0x35e02b82950492 0xb6446080610009)) (q (w 0x35c002c057101a 0x106020805681af 0x1a414b855d00ad 0x10400282490062) (w 0x92406b805900d2 0x11403c4005800a 0x10619d80ac8063 0x15e23484fd0141))) (q (q (w 0x29a02cc5370145 0x27c45740698b3e 0x1f0206bc41b096a 0x200c32d40d9824a) (w 0x1c43f4837081bf 0x11c406240e18676 0x12a4004800e818b 0xfcc17780ee81cb)) (q (w 0x1a6034840c81db 0x188c31787830c4d 0x3c64ab86ae81df 0x1ca2079c4311059) (w 0xf3c02b40f58966 0x44078864e80af 0x1400780a48023 0x3e6046806a81ef)))))) (q (q (q (q (q (w 0x3ee2da836311b1 0x3e207ec7d90141 0x17742ff862d008a 0x4f406e40f98c46) (w 0x376004880b0036 0x3fe017852d0055 0x4ac32d808d00a5 0x16d4032802505de)) (q (w 0x187c1b68395071a 0x6c40586d91162 0x13b428680fe804b 0x196c0ec8089033e) (w 0xfac0bf812b046e 0xc5401284a10f8e 0x44439486eb0d46 0x18ec36c88b10c3e))) (q (q (w 0x202c00d800b0972 0x6c25c821f0bf6 0x21ec46d802e804b 0xf40ec84e9033e) (w 0x10640bf812b046e 0x1a7c25087c707d6 0x98c0c3403d843e 0x16d403288eb0186)) (q (w 0xdb41ca8399071a 0xc5403183cf007a 0x22c430d8111067e 0x17dc37387230c6e) (w 0x9434f87250da6 0x202c00d800b00ce 0x2e06e800901ca 0x235a012c0bb01f1)))) (q (q (q (w 0x1bf201ec1590e6e 0x7cc03f80ef041a 0x31c27487af0ffa 0x17e02f880880a7) (w 0xae402f82d7102d 0x20a202fc80905b2 0x6413f881711c6 0x14e1d180528033)) (q (w 0x14c014c0290d41 0x8cc0ef81c101b6 0xdb4471840108be 0x9ec39540638206) (w 0x7cc24786210dfa 0x13a427587af0fb2 0xa41d180c700a6 0x8cc42c402981b6))) (q (q (w 0xcc401481c103be 0xa3400a80631052 0x6415a8043102a 0xfc16c803d005e) (w 0x4dc09d813d0206 0x56404812b01be 0x15e200cc0f50e55 0x11a012c06b004a)) (q (w 0xad438c87210a82 0xb8c1da82810966 0x20ec40482d9094a 0x9427487af10f6) (w 0x540288829099e 0x4ec09b812b01be 0xb640178103027a 0x564048019007e))))) (q (q (q (q (w 0x1e841e481bd055d 0xb64030805f002a 0x3941ea80091012 0x202400440158016) (w 0x2c3da80148033 0x1240798808802b 0x6dc43781b70012 0x93a005c00b002a)) (q (w 0x1494004801b042e 0x2c004801b042e 0x243da80188013 0x242b4800a802b) (w 0x6411985a08033 0x21fc004800b002a 0x1d72004c0090016 0x179c2808117057e))) (q (q (w 0xdc356400b8206 0x1ad435986ab0d72 0x1acc02b86b8802b 0x179a00cc0050d6a) (w 0x6e3148645020e 0x1d3a012c09d01e1 0x43406a402982ea 0xf625a80ae806f)) (q (w 0x3ea00cc00f0031 0x12cc06240038006 0x11e21b80d68087 0x6201ec4370079) (w 0x46c0254019806a 0xda417c836a8093 0x21ac0bd88448097 0x124c224859080a3)))) (q (q (q (w 0xcd413b85c10146 0x20c07685550ffa 0x1ba029c2ef08e2 0x15e19e82790fbe) (w 0xdec1e287990c51 0x90202fc6af06da 0x204019803d053e 0x1ac4007805f0106)) (q (w 0x4c41e64061857a 0x1abc198833f0c12 0x18e1bd862906da 0xa8c1bb843704a5) (w 0x152c2a880b1014a 0xa94147808280cb 0x18c01e8253053e 0x3c03283f3066a))) (q (q (w 0x15c15e86b10d4e 0x19600282ef08e2 0x1342e084490925 0x90403080330aaa) (w 0x1824029829f04a6 0xcc419a833f00c6 0xaf435886a7001e 0x14177847100ae)) (q (w 0x14ac2c0404d80ca 0x112c1ef83d105ee 0x16bc0528467090a 0x152c2a4855110aa) (w 0x3c032804d00de 0x14177847100ae 0x7240b18344809b 0x219c2498485068e)))))))) (q (q (q (q (q (q (q (w 0x1fac05885af014a 0x152c2a4855110aa 0x3b403783af053e 0x1402683730672) (w 0xbbc2388663001e 0x7341528344809b 0x1224211849302c6 0x11c42d785c1090a)) (q (w 0xcc44d405386e6 0x1cc006829f0067 0x22c041808110ce 0xbbc2a485550b9e) (w 0x121202bc33906e6 0x16bc2e080530f0a 0xce41b9847100ae 0x2a4293857e80a7))) (q (q (w 0x152c051843d05ee 0x14c01e80b10b62 0xbbc23883730672 0x16c4221405384e6) (w 0x15e23880050162 0x15c151837704a5 0xaf435886a70d6e 0x134029827305de)) (q (w 0x15e002800f0cc6 0x14c424283fb0295 0xa8c1bb81cd0b5e 0xf4023809f012e) (w 0x3c0028057086e 0x11c433186b10d4e 0x23aa023c04d04e6 0x18c01e8253053a)))) (q (q (q (w 0x1a9c2018047066a 0xd5423882bd0d62 0x134029827304c6 0xf6002800f0cc6) (w 0x155404185770101 0x1dc0e2404784e6 0x8c28a81cd03de 0x11242de848700b2)) (q (w 0x125c2c88421089a 0x11c2d785c10926 0x1ac4353833500c6 0x9cc1778471057a) (w 0x3c331804d00a6 0x164202bc03d000a 0x17042428493089a 0x9cc23880470b5e))) (q (q (w 0x58c2268344808f 0x12142448493039e 0x11c42d785c1060e 0x1cc019405984a2) (w 0x20c0408867001a 0x15242aa85cf0116 0xbbc023825100b2 0x27c1f284668067)) (q (w 0x112c12940478b9e 0xf841e8405984e6 0x16bc2428059016e 0xddc2988573008e) (w 0xf402b80330546 0xbbc026827300a6 0x1ac4353800f000a 0x12fa019c4710cc6))))) (q (q (q (q (w 0xf61a1834903c6 0x17c03f80e90c89 0x182414681250262 0x108435a803d081e) (w 0x1ac435384190836 0x1b3a01ec3b30cc6 0xb2401e804306ee 0x1ac435384710172)) (q (w 0x165c35683d50cc6 0x1ff404f85c10b5e 0x3c00284390146 0xf635d83f10796) (w 0x2f401f815d00fd 0x1aa406c8645002e 0x1405187fd0d5a 0xa9412a4017801e))) (q (q (w 0x132c39885950ba2 0x98c23981290856 0x2fc0608645001a 0x233c23f83f30eae) (w 0x1824355833f0046 0xe741388629002e 0x1af41e1836d0f86 0x1a9c35486bb007a)) (q (w 0x165c35686630d62 0x2843ec809f0b5e 0x3c00280a509de 0x361e581030872) (w 0x2e357800b0f6d 0x5e35b84390d65 0x1adc35984150d75 0x16c017403d800a)))) (q (q (q (w 0x3e359800f0882 0x23dc35a8437013d 0x1c435680b50ac2 0x4419d80e10756) (w 0x39404280990c12 0x1abc07386a9000a 0x9402040118012 0x113c01e4025800a)) (q (w 0xf3c0a6840707d2 0x182401386b30042 0x165c2be859f004a 0x14072809f014e) (w 0x1adc00886af051a 0xea008c04f0012 0x2d41b6802d025a 0x18241f6808f0106))) (q (q (w 0x225401b80a50d7a 0x1ad414c86ad05de 0xa3400280e50022 0x5c00486b90d5e) (w 0xae415e82dd05b6 0x243db804f0576 0x110402e802e8023 0x101a00bc6b3002e)) (q (w 0x15f42cf83e70b1e 0x2400283cf014e 0x18a403e80aa8043 0xcc404680bd0c12) (w 0xfb41f98087011e 0x1ab417780a50aa2 0xb4c48f8261004b 0x22f414680210d6a)))))) (q (q (q (q (q (w 0x1aac354800505ba 0x13c00b86b30d72 0x92010c0e50012 0x39445e891f051a) (w 0x9635c804f000a 0xfca013c0090f11 0x20ec356802701fa 0x98401282db0d5e)) (q (w 0x1aac354800505a6 0x13c00b83d50d72 0x4c00e80e50012 0x96131826d003e) (w 0x29c2be83ff0d75 0x1adc01286b5079e 0x7435980170042 0x98c136801f0026))) (q (q (w 0x13c00280e50022 0x2435c86ab0f6e 0x22f414680ce8023 0x2b435a82bd02ce) (w 0x34c017868d1076 0x1ae400280e5044a 0x1ab401681868027 0x1acc1ea80170026)) (q (w 0x13c0728263003e 0x182419d80b50d72 0x2b2009c6ab012a 0x1adc4ad802f0876) (w 0xae415e82dd00da 0x1824357833b0026 0x25418c81030252 0x191404d85a30092)))) (q (q (q (w 0x13c00280e50022 0x4600486ab0f6e 0x1abc00587890159 0x2400280e505b2) (w 0xadc01e4013857a 0x165c45e82bd0026 0x140728035013e 0xe401740178012)) (q (w 0x5e0728017003b 0x1a400480eb0d71 0xa34002868d02ce 0x2435a80e5087e) (w 0x1edc0728017003a 0x26c18c40178012 0x2d40658645003b 0x5cc42b401f8012))) (q (q (w 0x5c00487b702ae 0x22f415e803c8043 0x1ae4177808f051a 0x27c052859707da) (w 0x39435b82b70876 0x1a34356801f000a 0x4c45e40258012 0x2941f6808f051a)) (q (w 0xbc00286b30882 0xbbc346801f01ca 0xbc01280090d72 0x1fcc00486ad01ca) (w 0x243db80170042 0xac3b382548027 0xa42f386b7056e 0x1aec2cb80e5005e))))) (q (q (q (q (w 0xf5404f80a70a1a 0x39400286b3001e 0x1edc43e86450012 0x32007c0090026) (w 0x106435e80030fa2 0x95401982bd0d5e 0xadc35d803d060a 0x1ab42f386ab0d6e)) (q (w 0x110404f85970d72 0x39400480050d66 0xde413b82528007 0x1af404183f3112a) (w 0xae4028828d04c6 0x1a9c35882bd117a 0x2941f6855105de 0x3622280e5000a))) (q (q (w 0x1af435d806307e5 0xae4028808304c6 0x1abc46082d9051a 0xf5400486b905de) (w 0x2c3c48070802f 0xbf400680170766 0xc185842704c2 0x2942b0855107da)) (q (w 0x1acc1ea8441013e 0x39401786b9001e 0x443db86a9000a 0xe00486ad0d56) (w 0x292006c05b01c5 0x13bc00286b30882 0x6c322804500f2 0x12c05a80d101a6)))) (q (q (q (w 0x3401780030532 0x4c2f387b701ca 0xe00486ab0022 0x34c00d80310c89) (w 0x362f380b501a2 0x1d40a784770f35 0x24c193831f0166 0x27c2b086a70d62)) (q (w 0xdb4178843f000a 0x2c1c7801a801f 0x240728645001e 0x74322804506aa) (w 0x33c174816906ce 0x704146846d0032 0x179c00688a30096 0x28c42a80f709de))) (q (q (w 0x1acc1e7843f000a 0x39401786b90f6e 0x1ad435580110026 0x134a005c0090006) (w 0x8c314836d06f6 0x3600e80b5019a 0x1407280450c8a 0x1aac35686b5087e)) (q (w 0x32007c0090d72 0x1ad421f800501ca 0x3600486b90d5a 0x403b809100f5) (w 0x3c00686450192 0xbbc05b846f0396 0xf3c00580150d5a 0x13bc1f688550d66))))))) (q (q (w 0x10fc35c80f70146 0x1a9c00280e5005e 0x179c3db80070cc6 0x1aac008801303da) (w 0x15400480030d6a 0x1aac3db80110026 0x12 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h32 h61 h69 h73 h86 h91 h95 h103 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1495 u95 95) u125 125),(R (R (R (R Z2697 u84 84) u114 114) u115 115) u124 124),Z3919⟩,⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u98 Z1828 98),Z3085,(R Z4028 u115 115)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z2122 34),Z3500,(R Z4135 u115 115)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2343,Z3794,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z139,Z1542,Z2767,Z3939⟩,⟨Z574,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),(R Z4062 u121 121)⟩,⟨Z808,Z2175,Z3595,Z4161⟩,⟨(R (R Z1179 u95 95) u119 119),Z2379,Z3831,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z302,(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z3963⟩,⟨Z627,Z2026,Z3318,(R Z4082 u107 107)⟩,⟨Z829,Z2235,Z3697,Z829⟩,⟨Z1235,Z2479,Z3873,Z1235⟩⟩,⟨⟨Z353,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2911 u128 128),Z3985⟩,⟨Z716,Z2052,Z3399,(R Z4116 u107 107)⟩,⟨(R u18 Z981 18),Z2311,Z3758,(R u18 Z981 18)⟩,⟨Z1394,Z2597,Z3898,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1500,(R Z2722 u61 61),(R Z3925 u32 32)⟩,⟨Z516,(R u98 Z1839 98),(R Z3094 u59 59),(R Z4032 u124 124)⟩,⟨Z781,(R u98 Z2145 98),Z3536,(R Z4139 u124 124)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2356,Z3805,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u63 Z1573 63),(R u86 Z2783 86),(R Z3946 u32 32)⟩,⟨Z612,(R u98 Z1936 98),(R u63 Z3236 63),(R Z4066 u32 32)⟩,⟨Z812,(R Z2191 u59 59),Z3613,(R (R Z4165 u121 121) u124 124)⟩,⟨Z1189,(R u63 Z2388 63),Z3839,Z1189⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1692 65) 98),Z2862,Z3968⟩,⟨Z633,Z2030,Z3325,Z4086⟩,⟨(R u18 (R u1 Z840 1) 18),Z2243,Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1290 18),(R (R Z2485 u111 111) u128 128),Z3877,(R u18 Z1290 18)⟩⟩,⟨⟨Z385,(R Z1768 u39 39),(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨Z725,Z2064,Z3462,(R (R Z4121 u107 107) u121 121)⟩,⟨Z1039,(R (R Z2326 u111 111) u125 125),Z3762,Z1039⟩,⟨(R u91 Z1426 91),(R Z2616 u59 59),Z3905,(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1521 u22 22) u32 32),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z525,(R Z1874 u39 39),Z3194,Z4052⟩,⟨Z788,(R u98 Z2157 98),Z3553,(R Z4153 u115 115)⟩,⟨Z1140,Z2361,Z3816,Z1140⟩⟩,⟨⟨(R u1 Z206 1),Z1646,(R u86 Z2794 86),Z3952⟩,⟨Z616,(R u103 Z1985 103),(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4071 u32 32)⟩,⟨Z816,Z2223,Z3639,Z816⟩,⟨(R u86 Z1211 86),(R u63 Z2401 63),Z3859,(R u86 Z1211 86)⟩⟩,⟨⟨Z334,(R u34 Z1723 34),Z2880,Z3973⟩,⟨Z654,(R u103 Z2040 103),Z3333,Z4095⟩,⟨Z936,(R (R Z2273 u107 107) u124 124),Z3722,Z936⟩,⟨(R u18 Z1303 18),Z2511,Z3882,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1799,Z2966,Z4018⟩,⟨Z748,Z2080,Z3467,Z4125⟩,⟨(R u86 Z1051 86),Z2331,Z3767,(R u86 Z1051 86)⟩,⟨Z1464,Z2652,Z3910,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u86 Z1535 86),Z2753,Z3935⟩,⟨(R u91 Z546 91),(R u103 Z1892 103),(R Z3201 u61 61),Z4057⟩,⟨Z804,Z2166,Z3589,(R Z4157 u115 115)⟩,⟨Z1155,Z2369,Z3827,Z1155⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z1655 u95 95) u128 128),(R u63 Z2811 63),(R Z3958 u121 121)⟩,⟨Z620,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3269 63),(R (R Z4076 u32 32) u121 121)⟩,⟨Z820,Z2229,Z3651,Z820⟩,⟨Z1218,Z2459,Z3863,Z1218⟩⟩,⟨⟨(R u103 Z344 103),(R u98 Z1732 98),(R (R Z2906 u119 119) u128 128),(R Z3978 u121 121)⟩,⟨Z671,(R u103 Z2045 103),Z3341,(R Z4100 u124 124)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z2297 u61 61),Z3737,(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R u34 (R u18 Z2557 18) 34),Z3886,(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1811 34),Z2977,(R Z4023 u107 107)⟩,⟨Z752,(R (R (R Z2114 u73 73) u107 107) u121 121),Z3493,(R Z4130 u121 121)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2337,Z3786,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1479,Z2664,(R Z3915 u121 121),Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1496 u95 95) u125 125),Z2700,Z3920⟩,⟨(R (R (R Z510 u66 66) u73 73) u90 90),(R u98 Z1836 98),Z3086,Z4029⟩,⟨Z777,(R u34 Z2128 34),Z3517,Z4136⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2345,Z3799,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z158,(R u86 Z1546 86),(R Z2776 u22 22),Z3940⟩,⟨Z588,(R u34 Z1916 34),(R Z3229 u128 128),(R Z4063 u124 124)⟩,⟨Z809,Z2179,Z3596,(R Z4162 u121 121)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2380,Z3833,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z303,(R u34 (R u1 Z1668 1) 34),(R Z2829 u39 39),Z3965⟩,⟨Z628,Z2027,Z3319,Z4083⟩,⟨(R u18 (R u1 Z833 1) 18),Z2239,Z3704,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1242,(R (R Z2482 u111 111) u128 128),Z3874,Z1242⟩⟩,⟨⟨Z374,Z1746,Z2922,(R Z3987 u32 32)⟩,⟨Z718,Z2054,Z3439,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u18 Z985 18),Z2320,Z3759,(R u18 Z985 18)⟩,⟨Z1410,Z2598,Z3900,Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1507,(R Z2724 u61 61),Z3926⟩,⟨Z517,(R u98 Z1841 98),(R Z3096 u59 59),Z4033⟩,⟨Z782,(R u98 Z2148 98),Z3538,Z4140⟩,⟨(R u86 Z1126 86),Z2357,Z3806,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1574 u27 27) u32 32),Z2787,Z3948⟩,⟨Z613,(R u98 Z1937 98),(R u63 Z3244 63),(R (R Z4068 u32 32) u107 107)⟩,⟨Z813,(R Z2193 u59 59),Z3620,(R Z4166 u121 121)⟩,⟨Z1192,(R u63 Z2392 63),Z3840,Z1192⟩⟩,⟨⟨Z331,(R u98 (R u65 Z1694 65) 98),Z2865,(R Z3970 u107 107)⟩,⟨Z634,Z2031,Z3327,(R Z4091 u115 115)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2262,Z3718,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u18 Z1297 18),(R (R Z2486 u111 111) u128 128),Z3878,(R u18 Z1297 18)⟩⟩,⟨⟨Z387,(R Z1769 u39 39),(R (R Z2935 u59 59) u61 61),(R Z4005 u115 115)⟩,⟨Z735,Z2067,Z3463,(R (R Z4122 u107 107) u124 124)⟩,⟨Z1043,(R (R Z2328 u111 111) u125 125),Z3763,Z1043⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z2619 u59 59),(R Z3907 u107 107),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u86 Z1528 86),(R Z2749 u119 119),Z3931⟩,⟨Z530,(R Z1875 u39 39),(R Z3198 u61 61),(R Z4054 u107 107)⟩,⟨Z790,(R u98 Z2158 98),Z3559,(R Z4154 u115 115)⟩,⟨Z1151,Z2363,Z3820,Z1151⟩⟩,⟨⟨(R u1 Z212 1),Z1649,(R u86 Z2795 86),(R Z3955 u115 115)⟩,⟨Z617,(R u103 Z1988 103),(R u63 Z3265 63),(R (R Z4073 u32 32) u115 115)⟩,⟨Z817,Z2224,Z3641,Z817⟩,⟨(R u86 Z1212 86),Z2435,Z3860,(R u86 Z1212 86)⟩⟩,⟨⟨(R u103 Z335 103),(R u34 (R Z1729 u2 2) 34),Z2881,(R Z3975 u115 115)⟩,⟨Z660,(R u103 Z2041 103),Z3335,Z4096⟩,⟨(R Z938 u27 27),(R (R Z2274 u107 107) u124 124),Z3724,(R Z938 u27 27)⟩,⟨(R u91 Z1369 91),Z2513,Z3883,(R u91 Z1369 91)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1800 34),Z2968,(R Z4019 u32 32)⟩,⟨Z749,Z2083,Z3488,(R Z4127 u115 115)⟩,⟨(R u86 Z1053 86),Z2332,Z3773,(R u86 Z1053 86)⟩,⟨(R Z1470 u61 61),Z2653,(R Z3912 u115 115),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1536,Z2755,Z3936⟩,⟨(R u91 Z555 91),(R Z1903 u69 69),(R (R Z3224 u125 125) u128 128),(R Z4059 u115 115)⟩,⟨Z805,Z2171,Z3591,Z4158⟩,⟨Z1156,Z2370,Z3828,Z1156⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1656 u95 95) u128 128),(R u63 Z2815 63),(R Z3959 u124 124)⟩,⟨Z621,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u63 Z3270 63),(R (R Z4077 u32 32) u124 124)⟩,⟨Z822,Z2230,Z3661,Z822⟩,⟨(R u86 Z1222 86),Z2460,Z3864,(R u86 Z1222 86)⟩⟩,⟨⟨(R u103 Z345 103),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),(R Z3979 u124 124)⟩,⟨Z690,(R u103 Z2046 103),Z3375,Z4102⟩,⟨(R u18 Z971 18),(R Z2299 u61 61),Z3738,(R u18 Z971 18)⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u34 (R u18 Z2560 18) 34),Z3895,(R u123 (R u91 Z1377 91) 123)⟩⟩,⟨⟨Z471,(R u34 Z1815 34),Z2978,Z4024⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2116 u73 73) u107 107) u121 121),Z3495,(R Z4131 u124 124)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2339,Z3787,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1481,Z2665,(R Z3916 u124 124),Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R Z1497 u95 95) u125 125),Z2706,Z3922⟩,⟨Z512,(R u98 Z1837 98),(R Z3092 u59 59),Z4030⟩,⟨Z778,(R u34 Z2134 34),Z3521,Z4137⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2348,Z3801,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z159,(R u63 Z1568 63),Z2781,Z3943⟩,⟨Z590,(R u34 Z1917 34),(R u63 Z3234 63),Z4064⟩,⟨Z810,Z2181,Z3602,(R Z4163 u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2381,Z3835,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1669 1) 34),Z2859,(R Z3966 u32 32)⟩,⟨Z630,Z2028,Z3321,Z4084⟩,⟨(R u18 (R u1 Z836 1) 18),Z2240,Z3706,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1256 u27 27),(R Z2483 u111 111),Z3875,(R Z1256 u27 27)⟩⟩,⟨⟨Z375,Z1754,Z2932,(R Z3995 u107 107)⟩,⟨Z721,Z2057,Z3458,(R Z4119 u107 107)⟩,⟨Z1023,(R (R Z2323 u111 111) u125 125),Z3760,Z1023⟩,⟨Z1414,Z2606,Z3902,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1510,(R Z2726 u61 61),Z3927⟩,⟨Z519,Z1852,Z3177,(R Z4050 u32 32)⟩,⟨Z784,(R u98 Z2151 98),Z3540,Z4145⟩,⟨Z1129,Z2358,Z3809,Z1129⟩⟩,⟨⟨(R u1 Z200 1),Z1643,(R u86 Z2788 86),(R Z3950 u107 107)⟩,⟨Z614,(R u98 Z1942 98),(R u63 Z3245 63),(R Z4069 u32 32)⟩,⟨Z814,(R Z2195 u59 59),Z3632,(R Z4167 u124 124)⟩,⟨Z1201,(R u63 Z2394 63),Z3854,Z1201⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1695 65) 98),Z2871,Z3971⟩,⟨Z647,(R Z2032 u39 39),Z3328,(R Z4092 u115 115)⟩,⟨Z917,Z2267,Z3719,Z917⟩,⟨(R u18 Z1299 18),(R Z2487 u128 128),Z3880,(R u18 Z1299 18)⟩⟩,⟨⟨Z397,(R u103 Z1779 103),(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z746,Z2074,Z3464,(R Z4123 u107 107)⟩,⟨(R Z1044 u22 22),Z2329,Z3764,(R Z1044 u22 22)⟩,⟨Z1447,(R Z2620 u59 59),Z3908,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,(R (R Z2750 u119 119) u125 125),Z3932⟩,⟨Z543,(R u103 Z1880 103),(R Z3199 u61 61),Z4055⟩,⟨Z792,(R u98 Z2160 98),Z3560,(R (R Z4155 u115 115) u121 121)⟩,⟨Z1153,Z2367,Z3823,Z1153⟩⟩,⟨⟨(R u1 Z213 1),(R Z1653 u95 95),(R Z2800 u114 114),Z3956⟩,⟨Z618,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3266 63),(R Z4074 u32 32)⟩,⟨Z818,Z2226,Z3642,Z818⟩,⟨Z1216,Z2456,Z3861,Z1216⟩⟩,⟨⟨(R u103 Z336 103),(R u98 Z1730 98),Z2883,Z3976⟩,⟨(R (R Z665 u69 69) u73 73),(R u103 Z2042 103),Z3337,(R Z4098 u121 121)⟩,⟨(R Z941 u27 27),Z2276,Z3733,(R Z941 u27 27)⟩,⟨(R u91 Z1370 91),(R (R (R (R Z2538 u81 81) u114 114) u115 115) u121 121),Z3884,(R u91 Z1370 91)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1803 34),Z2969,Z4020⟩,⟨Z750,Z2086,Z3489,Z4128⟩,⟨(R u86 Z1058 86),Z2333,Z3774,(R u86 Z1058 86)⟩,⟨(R Z1471 u61 61),Z2655,Z3913,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u86 Z1540 86),Z2756,(R Z3937 u121 121)⟩,⟨Z565,Z1905,(R (R Z3225 u125 125) u128 128),Z4060⟩,⟨Z806,Z2172,Z3593,(R Z4159 u121 121)⟩,⟨(R Z1176 u95 95),Z2371,Z3829,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1657 u95 95) u128 128),(R u63 Z2817 63),Z3960⟩,⟨Z622,Z2011,(R u63 Z3272 63),(R Z4078 u32 32)⟩,⟨Z823,Z2231,Z3670,Z823⟩,⟨(R u86 Z1223 86),Z2461,Z3866,(R u86 Z1223 86)⟩⟩,⟨⟨(R u103 Z346 103),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z3980⟩,⟨Z695,(R u103 Z2047 103),Z3392,(R Z4114 u107 107)⟩,⟨(R u18 Z972 18),(R Z2300 u61 61),Z3739,(R u18 Z972 18)⟩,⟨(R u123 (R u91 Z1383 91) 123),(R u34 (R u18 Z2561 18) 34),Z3896,(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨Z498,(R u98 Z1826 98),(R (R (R (R Z3013 u90 90) u114 114) u121 121) u124 124),Z4025⟩,⟨(R (R Z774 u95 95) u111 111),Z2117,Z3496,Z4132⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2341,Z3789,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1490,Z2670,Z3917,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z1499 u95 95) u125 125),(R Z2721 u61 61),Z3924⟩,⟨Z513,(R u98 Z1838 98),(R Z3093 u59 59),(R Z4031 u121 121)⟩,⟨Z779,Z2140,Z3524,(R Z4138 u121 121)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2349,Z3803,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z172,(R u63 Z1569 63),Z2782,Z3945⟩,⟨Z591,(R u34 Z1924 34),(R u63 Z3235 63),(R Z4065 u32 32)⟩,⟨Z811,Z2185,Z3606,Z4164⟩,⟨Z1182,(R u63 Z2385 63),Z3837,Z1182⟩⟩,⟨⟨Z314,(R u98 (R u65 Z1689 65) 98),Z2860,Z3967⟩,⟨Z632,Z2029,Z3323,Z4085⟩,⟨(R u18 (R u1 Z838 1) 18),Z2242,Z3707,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R Z2484 u111 111) u128 128),Z3876,(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121)⟩⟩,⟨⟨Z378,Z1766,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨Z724,Z2063,Z3460,(R Z4120 u107 107)⟩,⟨Z1038,(R (R Z2325 u111 111) u125 125),Z3761,Z1038⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z2615 u59 59),(R Z3903 u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1519,(R (R Z2747 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z521,Z1872,Z3193,Z4051⟩,⟨Z786,(R u98 Z2154 98),Z3543,(R Z4149 u124 124)⟩,⟨Z1130,Z2359,Z3813,Z1130⟩⟩,⟨⟨(R u1 Z205 1),Z1644,Z2793,Z3951⟩,⟨Z615,(R u98 Z1948 98),(R u63 Z3246 63),(R Z4070 u32 32)⟩,⟨Z815,(R Z2196 u59 59),Z3633,Z815⟩,⟨(R u86 Z1210 86),(R u63 Z2398 63),Z3858,(R u86 Z1210 86)⟩⟩,⟨⟨(R u103 Z333 103),(R u34 Z1719 34),Z2872,Z3972⟩,⟨Z648,(R u103 Z2039 103),Z3331,Z4094⟩,⟨Z924,(R (R Z2272 u107 107) u124 124),Z3721,Z924⟩,⟨(R u18 Z1302 18),Z2499,Z3881,(R u18 Z1302 18)⟩⟩,⟨⟨Z403,(R (R Z1796 u107 107) u115 115),Z2965,(R Z4013 u124 124)⟩,⟨Z747,Z2076,Z3465,Z4124⟩,⟨(R Z1048 u22 22),Z2330,Z3765,(R Z1048 u22 22)⟩,⟨Z1453,Z2647,Z3909,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1530,(R (R Z2752 u119 119) u125 125),(R Z3934 u115 115)⟩,⟨(R u91 Z544 91),(R u103 Z1881 103),(R Z3200 u61 61),Z4056⟩,⟨Z795,(R u98 Z2161 98),Z3582,(R (R Z4156 u115 115) u124 124)⟩,⟨Z1154,Z2368,Z3826,Z1154⟩⟩,⟨⟨Z249,(R (R Z1654 u95 95) u128 128),(R u63 Z2808 63),Z3957⟩,⟨Z619,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3267 63),(R Z4075 u32 32)⟩,⟨Z819,Z2228,Z3644,Z819⟩,⟨Z1217,Z2458,Z3862,Z1217⟩⟩,⟨⟨Z343,(R u98 Z1731 98),Z2884,Z3977⟩,⟨(R (R Z669 u69 69) u73 73),(R u103 Z2043 103),Z3339,(R Z4099 u124 124)⟩,⟨(R u91 Z960 91),Z2283,Z3735,(R u91 Z960 91)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R u34 (R u18 Z2551 18) 34),Z3885,(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1810 34),Z2972,Z4021⟩,⟨Z751,Z2089,Z3491,Z4129⟩,⟨Z1064,Z2335,Z3784,Z1064⟩,⟨(R Z1473 u61 61),Z2656,Z3914,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u86 Z1541 86),Z2761,(R Z3938 u124 124)⟩,⟨Z573,(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),Z4061⟩,⟨Z807,Z2174,Z3594,(R Z4160 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2378,Z3830,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),(R u63 Z2821 63),Z3961⟩,⟨Z625,Z2025,Z3317,(R Z4081 u107 107)⟩,⟨Z825,Z2233,Z3690,Z825⟩,⟨Z1228,Z2476,Z3868,Z1228⟩⟩,⟨⟨(R Z347 u69 69),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z703,Z2051,Z3393,(R Z4115 u107 107)⟩,⟨(R u18 Z974 18),(R Z2302 u61 61),Z3756,(R u18 Z974 18)⟩,⟨(R (R u91 Z1388 91) u95 95),Z2595,Z3897,(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u90 90),(R u98 Z1827 98),(R (R (R (R Z3015 u90 90) u114 114) u121 121) u124 124),Z4026⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z2119 34),Z3498,Z4133⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2342,Z3793,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z1494 u95 95),Z2673,Z3918,(R Z1494 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
