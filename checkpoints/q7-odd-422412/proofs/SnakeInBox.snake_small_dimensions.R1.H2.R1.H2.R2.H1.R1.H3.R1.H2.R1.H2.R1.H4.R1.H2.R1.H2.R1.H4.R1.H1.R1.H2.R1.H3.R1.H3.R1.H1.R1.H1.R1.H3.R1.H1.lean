import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 2064419) (lf 548871) (lf 548871)) (lf 129205167022219) (lf 132505178579089) (lf 991287)) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (lf 8929043885775664726162) (lf 122610379350219) (lf 3260709)) (node (node (lf 84628054252200188107210760) (lf 2064485) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953452704) (lf 8929260084949279064226) (lf 3506539)) (node (lf 106113677861009) (lf 120410282221707) (lf 139104127639725) (lf 1335452))) (node (node (node (lf 4764803079) (lf 136351119769646) (lf 4764803079) (lf 4764803079)) (lf 97318524510375) (lf 1089990970752647314) (lf 136904835801273)) (node (node (lf 792721505079378056) (lf 16643981379) (lf 792721505079378056) (lf 792721505079378056)) (lf 101717107859607) (lf 123709890977949) (lf 3178813)) (node (node (lf 6107389983) (lf 16913465464) (lf 6107389983) (lf 6107389983)) (lf 11953940565911115726914) (lf 131407143526567) (lf 3383707)) (node (lf 1859747) (lf 14832738507) (lf 16040943791) (lf 16241623154))) (node (node (node (lf 13745036271623) (lf 136351656640566) (lf 13745036271623) (lf 13745036271623)) (lf 97318524526737) (lf 5973401623) (lf 3187075)) (node (node (lf 86321931657363) (lf 15033172054) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719529) (lf 9298167940976408625308) (lf 3342663)) (node (lf 999887088878010510) (lf 98531217821732469624815622) (lf 136905372803241) (lf 9664503824)) (node (lf 127005338443943) (lf 122609439694991) (lf 1085498367919587536) (lf 126454441230366))) (node (node (node (lf 25840603766799) (lf 16912957498) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320616) (lf 136904298930389) (lf 3457297)) (node (node (lf 47832447049751) (lf 136354072559706) (lf 47832447049751) (lf 47832447049751)) (lf 9150449853405299277976) (lf 123710025212121) (lf 3375457)) (node (lf 88521357631641) (lf 13490512009) (lf 130307900137643) (lf 10201096216)) (node (lf 11879653513) (lf 62128917192781) (lf 136905641320661) (lf 13825064995)))) (node (node (node (node (lf 1335431) (lf 105564793733166) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 132506252353681) (lf 843863)) (node (node (lf 113811198697607) (lf 14631329882) (lf 113811198697607) (lf 113811198697607)) (lf 16443154611) (lf 999920078253867210) (lf 3211559)) (node (node (lf 119307817394325) (lf 133056342933606) (lf 119307817394325) (lf 119307817394325)) (lf 581699) (lf 893029) (lf 3285391)) (node (lf 7084274890716363292816) (lf 129206509461643) (lf 132507057627309) (lf 12886179904))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 7674638256168252850312) (lf 13825130574) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828762948696850582) (lf 121510733389981) (lf 3375425)) (node (lf 10738704532) (lf 1679561) (lf 1044962122311188646) (lf 9663963152)) (node (lf 1482915) (lf 15906611405) (lf 8855513644349823500462) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 12617969311018801217558) (lf 3293443)) (node (node (lf 117108525703317) (lf 15704342614) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 14967070927) (lf 3457359)) (node (lf 122056462221454) (lf 127007486173319) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 100617059360903) (lf 8781587041621250719886) (lf 1085497268139327664) (lf 136350046027806))) (node (node (node (lf 43432789794823) (lf 12885606464) (lf 43432789794823) (lf 43432789794823)) (lf 8855301943827363070096) (lf 123709622395033) (lf 3424537)) (node (node (lf 100615985504407) (lf 128657893703776) (lf 100615985504407) (lf 100615985504407)) (lf 12550815914) (lf 123710025113761) (lf 3514795)) (node (lf 88521357598865) (lf 15638143177) (lf 1071986469458690218) (lf 119856968712216)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 134706483601589) (lf 14630469667)))) (node (node (node (node (lf 1597579) (lf 11677646894) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 1728595) (lf 8121032793)) (node (node (lf 7600842263877932630150) (lf 1876163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1098979476296319124) (lf 122060489244874) (lf 3408175)) (node (node (lf 6789122479188201341064) (lf 133056611369066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1630403) (lf 2007269) (lf 3506545)) (node (lf 8265006124671490523280) (lf 8634004080183119200394) (lf 9298226494919463764140) (lf 1278038))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 1071953480082833550) (lf 14832836821) (lf 16980541676)) (node (node (lf 188435) (lf 15369617486) (lf 188435) (lf 188435)) (lf 35737953558553) (lf 139103322218701) (lf 3522881)) (node (lf 14765236372) (lf 1876173) (lf 66528037642343) (lf 102264245534736)) (node (lf 1482925) (lf 1504246261309063182) (lf 13577312604388730732592) (lf 105563719991326))) (node (node (node (lf 900812294652502150) (lf 123157785346106) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751766673) (lf 53332287348809) (lf 3514795)) (node (node (lf 17044108140563) (lf 2064470) (lf 17044108140563) (lf 17044108140563)) (lf 136901614280857) (lf 1843297) (lf 3359063)) (node (lf 53328528793625) (lf 5973286983) (lf 1630362445917470762) (lf 10470227992)) (node (lf 6715398561535624495238) (lf 1712209) (lf 134706483585203) (lf 12215148598))) (node (node (node (lf 113809185431691) (lf 15369502784) (lf 113809185431691) (lf 113809185431691)) (lf 102816485367955) (lf 1117015867454554264) (lf 3408159)) (node (node (lf 711652314142883974) (lf 16913268832) (lf 711652314142883974) (lf 711652314142883974)) (lf 2588730) (lf 1013431976714764448) (lf 3342691)) (node (lf 123705863954577) (lf 50033081294923) (lf 1941613) (lf 126454038577176)) (node (lf 96218878664843) (lf 123709085573321) (lf 139104664330421) (lf 1876131)))) (node (node (node (node (lf 1105927) (lf 126455514972206) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 133604958691475) (lf 13872496542763149099064)) (node (node (lf 88520417992841) (lf 16107044931) (lf 88520417992841) (lf 88520417992841)) (lf 3825655831) (lf 1567303803656110156) (lf 3178809)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 598083) (lf 128108608643271) (lf 3449251)) (node (lf 811043) (lf 7315497035) (lf 16175194319) (lf 1876124))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 14832803989) (lf 139104597410012)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 1405189058262908952) (lf 139103053652125) (lf 3227973)) (node (lf 88521357582479) (lf 47834058006599) (lf 132506789404841) (lf 113259361976336)) (node (lf 1368103) (lf 131405666967755) (lf 132507192074449) (lf 10603905054))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 132504104607913) (lf 66526963769429) (lf 3260681)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 1585320401323098192) (lf 3440987)) (node (lf 35736342700049) (lf 5973286921) (lf 131407546245323) (lf 95667712540696)) (node (lf 12416524455) (lf 62127843434569) (lf 134156727763122) (lf 12886237248))) (node (node (node (lf 96217938927759) (lf 133053792796736) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 6241869907) (lf 3522847)) (node (node (lf 819742003734659206) (lf 16241279077) (lf 819742003734659206) (lf 819742003734659206)) (lf 1441187618644951072) (lf 1859683) (lf 3342697)) (node (lf 123705863938201) (lf 120410416455883) (lf 139104396091627) (lf 136349643374616)) (node (lf 129204227498123) (lf 123709085573265) (lf 9298276040562678857908) (lf 16241279011))))) (node (node (node (node (node (lf 1161964990027153414) (lf 2064547) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 6862972516324592599178) (lf 132506252353737) (lf 942183)) (node (node (lf 113811198697611) (lf 704579) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3309861)) (node (node (lf 88520954929301) (lf 2064613) (lf 88520954929301) (lf 88520954929301)) (lf 106115221553312) (lf 8929278099347788546210) (lf 3539307)) (node (lf 123705863905425) (lf 129206375243915) (lf 130307900154029) (lf 11678220334))) (node (node (node (lf 2617368583) (lf 16912859182) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 1744981) (lf 136905574121688)) (node (node (lf 936836693155233928) (lf 16644595832) (lf 936836693155233928) (lf 936836693155233928)) (lf 100617327796375) (lf 139103053766869) (lf 3244349)) (node (lf 6107389971) (lf 1646787) (lf 1071984270166999238) (lf 83572547584016)) (node (lf 19596607522) (lf 15906480331) (lf 16040911055) (lf 16644276344))) (node (node (node (lf 1188989885655097350) (lf 16912924726) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 132503030849709) (lf 5839151175) (lf 3195139)) (node (node (lf 99516071190675) (lf 827478) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719513) (lf 15101321435) (lf 3342667)) (node (lf 122056529404054) (lf 127007486189767) (lf 136904835670185) (lf 15369109520)) (node (lf 100616656707719) (lf 122609439662223) (lf 1085498367919587504) (lf 128653464518686))) (node (node (node (lf 43432789811215) (lf 12885450816) (lf 43432789811215) (lf 43432789811215)) (lf 8855234388183685070992) (lf 123709622493337) (lf 3490065)) (node (node (lf 87421443301523) (lf 16913219674) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 123710025212113) (lf 3440993)) (node (lf 88521357631633) (lf 14564335817) (lf 131407411765419) (lf 13087473688)) (node (lf 15637815465) (lf 62127843418129) (lf 136905641320629) (lf 13825761358)))) (node (node (node (node (lf 1597575) (lf 11677491246) (lf 1597575) (lf 1597575)) (lf 8633913991695749628042) (lf 8265082710607389065360) (lf 843831)) (node (node (lf 113811198828687) (lf 15033172035) (lf 113811198828687) (lf 113811198828687)) (lf 12416622741) (lf 122060556427474) (lf 3309863)) (node (node (lf 119307280490633) (lf 136354877866086) (lf 119307280490633) (lf 119307280490633)) (lf 614467) (lf 1876195) (lf 3375473)) (node (lf 8264866511433774596240) (lf 129207314768011) (lf 139104127393965) (lf 1278019))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 792729753094504590) (lf 14832804051) (lf 136904768684216)) (node (node (lf 936845490254913672) (lf 119860592590926) (lf 936845490254913672) (lf 936845490254913672)) (lf 101167352037526) (lf 139103053766813) (lf 3440961)) (node (lf 120957017759892) (lf 1745097) (lf 1071984270166769830) (lf 10939924496)) (node (lf 1417385) (lf 1695823) (lf 1974385) (lf 95668115193886))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 1777753) (lf 3326211)) (node (node (lf 954862087250813074) (lf 16107044950) (lf 954862087250813074) (lf 954862087250813074)) (lf 136901614297241) (lf 14967070879) (lf 3490127)) (node (lf 1318945) (lf 927851487757353094) (lf 1925227) (lf 133050571571216)) (node (lf 127005875364007) (lf 8781650092566125297806) (lf 1990771) (lf 16912728094))) (node (node (node (lf 43433863667727) (lf 119859653066816) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 136904298930329) (lf 3522841)) (node (node (lf 100615582834823) (lf 131956428636256) (lf 100615582834823) (lf 100615582834823)) (lf 1532082) (lf 123709890961617) (lf 3539297)) (node (lf 106113677910169) (lf 14564270217) (lf 1071986469458493610) (lf 123155503644696)) (node (lf 58827831894059) (lf 123709085573325) (lf 139104933028053) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (lf 129754184655018) (lf 50033618231379) (lf 8121032761)) (node (node (lf 7600842271574514024582) (lf 15435874371) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1499191) (lf 1810525) (lf 3457327)) (node (node (lf 7969714099905612644488) (lf 136355146301546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1663171) (lf 1892455) (lf 3539313)) (node (lf 1335331) (lf 8634058123378647646346) (lf 9298240007367613317292) (lf 14631010394))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 1071952929991475342) (lf 16443449557) (lf 16980541660)) (node (node (lf 679955) (lf 126457662455886) (lf 679955) (lf 679955)) (lf 66524816023607) (lf 123709890863261) (lf 3547567)) (node (lf 120957017759892) (lf 1876181) (lf 13282196222757368004680) (lf 105562780467216)) (node (lf 1876141) (lf 1504246261309030414) (lf 1657386792527724592) (lf 10603749406))) (node (node (node (lf 900812294652559497) (lf 12483076154) (lf 900812294652559497) (lf 900812294652559497)) (lf 132504104607917) (lf 66526963769431) (lf 3547567)) (node (node (lf 17044108140551) (lf 123159932829786) (lf 17044108140551) (lf 17044108140551)) (lf 106115288604825) (lf 53332555800657) (lf 3424599)) (node (lf 35736342749201) (lf 7047028807) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 87420906365063) (lf 126456722931776) (lf 87420906365063) (lf 87420906365063)) (lf 133603213615283) (lf 1117012018828214424) (lf 3440927)) (node (node (lf 819742003801809042) (lf 15436914790) (lf 819742003801809042) (lf 819742003801809042)) (lf 2588736) (lf 1013431976714698912) (lf 3178857)) (node (lf 123708011454623) (lf 58829174317131) (lf 62129722712141) (lf 128653061865496)) (node (lf 129204361732267) (lf 132505178595529) (lf 9298276040563618513076) (lf 15436374118)))) (node (node (node (node (lf 1006706695) (lf 128654538260526) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 133605361344659) (lf 136905641238745)) (node (node (lf 97317584773263) (lf 16107724912) (lf 97317584773263) (lf 97317584773263)) (lf 3691307031) (lf 123709890978005) (lf 3211577)) (node (node (lf 7969822190145161560200) (lf 16913399920) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 630851) (lf 128108608643239) (lf 3187075)) (node (lf 1368227) (lf 7315628109) (lf 16175194287) (lf 15436316774))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 16443416725) (lf 1958111)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 106115288719541) (lf 9298167940976811344076) (lf 3293509)) (node (lf 122606352326807) (lf 56630687948871) (lf 136904835915977) (lf 9664380944)) (node (lf 10847144912192639614982) (lf 114912858267791) (lf 132507057856721) (lf 119857371365406))) (node (node (node (lf 111062084075659) (lf 131953878499386) (lf 111062084075659) (lf 111062084075659)) (lf 132503030800529) (lf 53332287332377) (lf 3178765)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 7084382990303170461848) (lf 1585320401323098144) (lf 3473755)) (node (lf 53328528744465) (lf 14027399367) (lf 131407546245291) (lf 100065759117336)) (node (lf 11342766217) (lf 62128917192783) (lf 133605831098546) (lf 1597475))) (node (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 6107586635) (lf 3178789)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 106115288670369) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 106113677893777) (lf 129206509478091) (lf 132507057873101) (lf 16912678936)) (node (lf 102816082649227) (lf 132505178595473) (lf 991347) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 100067235512366) (lf 1138823) (lf 1138823)) (lf 8633913991695816810658) (lf 123709085524113) (lf 942167)) (node (node (lf 96217938911367) (lf 1597526) (lf 96217938911367) (lf 96217938911367)) (lf 12416622771) (lf 122610245066955) (lf 3326245)) (node (node (lf 119307280507029) (lf 128658296356966) (lf 119307280507029) (lf 119307280507029)) (lf 106115221553312) (lf 827491) (lf 3244397)) (node (lf 123708011454617) (lf 129207314800843) (lf 139104396091597) (lf 12215091254))) (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 131403519221931) (lf 6241853525) (lf 136905574121656)) (node (node (lf 936845489248256136) (lf 2064451) (lf 936845489248256136) (lf 936845489248256136)) (lf 101167352135846) (lf 121510733455517) (lf 3277117)) (node (lf 155037179789330) (lf 1679555) (lf 1071984270166999206) (lf 10470162448)) (node (lf 1384611) (lf 14832771277) (lf 16040911023) (lf 2064540))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 5839151127) (lf 3219847)) (node (node (lf 99516339626131) (lf 1876054) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184567) (lf 15101321423) (lf 3359055)) (node (lf 122056529404046) (lf 113812943986823) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 1085498367919390896) (lf 131951999451166))) (node (node (node (lf 43433863553039) (lf 13087801408) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827497320592) (lf 136903762026649) (lf 3522833)) (node (node (lf 100615582834835) (lf 15369764960) (lf 100615582834835) (lf 100615582834835)) (lf 483371) (lf 123710025212065) (lf 3473761)) (node (lf 106113677910173) (lf 15638077641) (lf 129207851638955) (lf 113259898847256)) (node (lf 15637881001) (lf 62128917192777) (lf 139104664576213) (lf 704547)))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 8855378520966094717072) (lf 712759)) (node (node (lf 6420178585566483398790) (lf 15033983072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16443187381) (lf 122060556427466) (lf 3162411)) (node (node (lf 119309428007061) (lf 16913317990) (lf 119309428007061) (lf 119309428007061)) (lf 680003) (lf 1908965) (lf 3457393)) (node (lf 8265006124671624773776) (lf 8634058124478226456770) (lf 9298240007368016167116) (lf 1597596))) (node (node (node (lf 11208302727) (lf 113261912113206) (lf 11208302727) (lf 11208302727)) (lf 1071953480082866342) (lf 16443416787) (lf 139104664527069)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 100617260679318) (lf 139103322218709) (lf 3473729)) (node (lf 120957017759892) (lf 1876169) (lf 1071983720075411622) (lf 95667175669776)) (node (lf 1482921) (lf 44535523139599) (lf 1657386792527921232) (lf 100066161770526))) (node (node (node (lf 110512261243017) (lf 12482953274) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 53332287348821) (lf 3350935)) (node (node (lf 954862087519248530) (lf 16241279062) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288703129) (lf 14966972575) (lf 3539279)) (node (lf 18144022437905) (lf 1035937878814244998) (lf 59930564976683) (lf 136349106503696)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 134706483716307) (lf 11678277678))) (node (node (node (lf 87420906365067) (lf 123158187999296) (lf 87420906365067) (lf 87420906365067)) (lf 100617462112403) (lf 136903761928345) (lf 3162395)) (node (node (lf 100615985488019) (lf 133055940280416) (lf 100615985488019) (lf 100615985488019)) (lf 1532074) (lf 123709890961569) (lf 3162467)) (node (lf 123705863954585) (lf 15638012041) (lf 1062978719843958954) (lf 10201374744)) (node (lf 1342130966965346338) (lf 132505178595533) (lf 139104933028021) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 47834460741651) (lf 8120901689)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 31339772698647) (lf 53332555817045) (lf 3506479)) (node (node (lf 7969822190145161576596) (lf 16913350762) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1728707) (lf 7047274535) (lf 3252619)) (node (lf 319523) (lf 5436448843) (lf 16175194347) (lf 15033663584))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14564368533) (lf 16980476124)) (node (node (lf 10134659219) (lf 128656685744206) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 139103322218653) (lf 3178821)) (node (lf 1302559) (lf 1026937276964864194) (lf 136905372803303) (lf 9664225296)) (node (lf 1876149) (lf 1504245711217672206) (lf 1657386792259289136) (lf 13087522846))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 53332287348761) (lf 3383707)) (node (node (lf 30238650343447) (lf 14630559834) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184553) (lf 53332555800609) (lf 3359067)) (node (lf 53328528793617) (lf 4899528713) (lf 1630361895557480490) (lf 10200834072)) (node (lf 8486322021408760414342) (lf 62127843434573) (lf 134156727894226) (lf 12483584058))) (node (node (node (lf 96216999387271) (lf 128655746220096) (lf 96216999387271) (lf 96216999387271)) (lf 133602810945683) (lf 1117015867454455960) (lf 3473695)) (node (node (lf 819738705199775878) (lf 16107044965) (lf 819738705199775878) (lf 819738705199775878)) (lf 1581121) (lf 1013431976446263456) (lf 3211625)) (node (lf 88521223381137) (lf 58829979639883) (lf 1639370194860933196) (lf 131951596797976)) (node (lf 102815948431499) (lf 114912858284177) (lf 9150688575524852891828) (lf 16107044899)))) (node (node (node (node (lf 1543577607) (lf 131953073193006) (lf 1543577607) (lf 1543577607)) (lf 1360113478899384334) (lf 981901281160872082) (lf 136905641238713)) (node (node (lf 114909770817673) (lf 16241279043) (lf 114909770817673) (lf 114909770817673)) (lf 101717107957927) (lf 123709890977997) (lf 3277113)) (node (node (lf 3959676947) (lf 136355683172466) (lf 3959676947) (lf 3959676947)) (lf 696387) (lf 131407277777063) (lf 3219847)) (node (lf 1400995) (lf 761933) (lf 16040943847) (lf 15704752234))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 5973401683) (lf 1949918)) (node (node (lf 14161207443) (lf 16913121358) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 8265136760400524181660) (lf 3342661)) (node (lf 122606352326799) (lf 47834057990151) (lf 136904835915945) (lf 119856431841296)) (node (lf 100617059377319) (lf 122609573945487) (lf 132507057856689) (lf 123155906297886))) (node (node (node (lf 2195532) (lf 133053390143546) (lf 2195532) (lf 2195532)) (lf 132504104607889) (lf 53332287234073) (lf 3293453)) (node (node (lf 30238650327047) (lf 131956025983066) (lf 30238650327047) (lf 30238650327047)) (lf 9150449853405433594024) (lf 1585320401323032608) (lf 3244381)) (node (lf 53330676293657) (lf 14564270279) (lf 130307900334283) (lf 102264782405656)) (node (lf 15637749927) (lf 53331750412305) (lf 2007157) (lf 1335363))) (node (node (node (lf 113811198713999) (lf 16913006656) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 1558296054712647754) (lf 3195173)) (node (node (lf 48929945346057) (lf 16643981413) (lf 48929945346057) (lf 48929945346057)) (lf 12953518256) (lf 133606435250403) (lf 3391851)) (node (lf 123705863938193) (lf 113813212455051) (lf 132507057873069) (lf 10604478494)) (node (lf 129205167055019) (lf 132506252353741) (lf 991335) (lf 16643981347))))) (node (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 132505178546321) (lf 942135)) (node (node (lf 113810124955783) (lf 14630469699) (lf 113810124955783) (lf 113810124955783)) (lf 12148170901) (lf 999920078253867210) (lf 3162407)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 1597507) (lf 860261) (lf 3342701)) (node (lf 123708011454609) (lf 120410416439435) (lf 139104396091565) (lf 12483526714))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 6241820693) (lf 136905573990584)) (node (node (lf 936845490254913678) (lf 2064579) (lf 936845490254913678) (lf 936845490254913678)) (lf 101167352135830) (lf 139103053766861) (lf 3350935)) (node (lf 121506840682645) (lf 1745091) (lf 8781695141208057757862) (lf 86871082516496)) (node (lf 1417379) (lf 15906513101) (lf 16040714415) (lf 10603487262))) (node (node (node (lf 110511187370119) (lf 12482797626) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 5839052823) (lf 3252619)) (node (node (lf 99516339658901) (lf 15435874390) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 15101321375) (lf 3408207)) (node (lf 999887088878010510) (lf 127007083520135) (lf 9150634525732254580904) (lf 128652524994576)) (node (lf 127004935774343) (lf 8191291231262545068174) (lf 1085498367650955440) (lf 133051511095326))) (node (node (node (lf 25840603750407) (lf 113262583201856) (lf 25840603750407) (lf 25840603750407)) (lf 8855301943827497287824) (lf 136904298930377) (lf 3375385)) (node (node (lf 87421443301511) (lf 126458870415456) (lf 87421443301511) (lf 87421443301511)) (lf 12550815914) (lf 123710025179297) (lf 3490145)) (node (lf 123705863954589) (lf 14027399305) (lf 1071986469458690250) (lf 10201251864)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 139104664576181) (lf 1335382)))) (node (node (node (node (lf 1335435) (lf 113261375242286) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 8855446076609772716176) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 1597541) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16443154581) (lf 120960977617098) (lf 3359023)) (node (node (lf 119309428072601) (lf 131957099724906) (lf 119309428072601) (lf 119309428072601)) (lf 811075) (lf 1941733) (lf 3482023)) (node (lf 8265006124671624741008) (lf 8043708269824413548682) (lf 8855504637150434525356) (lf 13825704014))) (node (node (node (lf 13355786375) (lf 12214517814) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866318) (lf 14295916693) (lf 139104597410012)) (node (node (lf 172051) (lf 13825253454) (lf 172051) (lf 172051)) (lf 1515577) (lf 123709890928797) (lf 3506497)) (node (lf 14765260957) (lf 1745101) (lf 1908841) (lf 100065222246416)) (node (lf 1876137) (lf 1504246261309063238) (lf 1657386792527921200) (lf 102265185058846))) (node (node (node (lf 900812294115631238) (lf 119859250413626) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849681) (lf 48934106603545) (lf 3482023)) (node (node (lf 1237015) (lf 16643981398) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 1008928926708908190) (lf 3211601)) (node (lf 35736342749209) (lf 1646665) (lf 1630362445917470794) (lf 16912613392)) (node (lf 127005875298439) (lf 8781650092016033906830) (lf 134706483716275) (lf 12214255651))) (node (node (node (lf 96216999387275) (lf 12885729344) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 1008925627771322520) (lf 3359007)) (node (node (lf 100615985488007) (lf 136354475212896) (lf 100615985488007) (lf 100615985488007)) (lf 12550815914) (lf 1013431976714764496) (lf 3309923)) (node (lf 106113677910161) (lf 1663051) (lf 1071985919098699946) (lf 15369175064)) (node (lf 102816082665643) (lf 114912858316945) (lf 136905641074869) (lf 1335397)))) (node (node (node (node (lf 873787397950750854) (lf 15369355310) (lf 873787397950750854) (lf 873787397950750854)) (lf 11142049619144025096206) (lf 133605361361107) (lf 66527500640313)) (node (node (lf 82209907429036952849072136) (lf 15704342595) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825655847) (lf 53332555817037) (lf 3522863)) (node (node (lf 7969822186296669536392) (lf 133057014022256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1859779) (lf 131407277777123) (lf 3424633)) (node (lf 352291) (lf 6241755211) (lf 16175194343) (lf 1278053))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 16443482325) (lf 139104597410012)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 66524816023577) (lf 139103053717661) (lf 3195205)) (node (lf 1288047087694561294) (lf 1630279) (lf 132506789404873) (lf 13087408144)) (node (lf 1026919682631073954) (lf 114912858300615) (lf 132507192107217) (lf 113260301500446))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 106114751733905) (lf 66526426882073) (lf 3211529)) (node (node (lf 47830836387863) (lf 15369715802) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184537) (lf 53332287299617) (lf 3391835)) (node (lf 53330676293663) (lf 7047159881) (lf 131407546245347) (lf 10939990040)) (node (lf 11879653543) (lf 53331750412361) (lf 134156727894194) (lf 12885426211))) (node (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 102816619585683) (lf 1794139) (lf 3490079)) (node (node (lf 819742003801809030) (lf 16108003440) (lf 819742003801809030) (lf 819742003801809030)) (lf 4362477601) (lf 1013430876934635680) (lf 3309929)) (node (lf 106113677893785) (lf 12175328519691929477186) (lf 1639371844329701452) (lf 133051108442136)) (node (lf 129205167038635) (lf 132506252353743) (lf 9298262528114529304756) (lf 16107462768)))) (node (node (node (node (lf 2617319431) (lf 133052584837166) (lf 2617319431) (lf 2617319431)) (lf 1360112928808026126) (lf 1089987672217763986) (lf 136905641107641)) (node (node (lf 114910844690577) (lf 16241942642) (lf 114910844690577) (lf 114910844690577)) (lf 101717107957911) (lf 139103322218715) (lf 3309881)) (node (node (lf 6107160595) (lf 16913416306) (lf 6107160595) (lf 6107160595)) (lf 630857) (lf 128108608413863) (lf 3416479)) (node (lf 1466531) (lf 14027432139) (lf 16040943823) (lf 16107405424))) (node (node (node (lf 1122313) (lf 133053121708086) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 5973401671) (lf 3162371)) (node (node (lf 14161436819) (lf 14630469718) (lf 14161436819) (lf 14161436819)) (lf 136901614297269) (lf 9298154428528259072156) (lf 3293511)) (node (lf 87971601760398) (lf 98531217785703672605851654) (lf 136905372803273) (lf 123154966773776)) (node (lf 96218610196615) (lf 113813078204559) (lf 132507057660081) (lf 15369224222))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 7084346957107568115856) (lf 66526963769369) (lf 3326221)) (node (node (lf 47830836371463) (lf 133055537627226) (lf 47830836371463) (lf 47830836371463)) (lf 9150418326558640242840) (lf 1585320401054597152) (lf 3318163)) (node (lf 53330676293649) (lf 15638012103) (lf 130307900334251) (lf 105563317338136)) (node (lf 12416589993) (lf 62127843434513) (lf 139104933028083) (lf 1597603))) (node (node (node (lf 96217938911371) (lf 13825065027) (lf 96217938911371) (lf 96217938911371)) (lf 6863008549520194945170) (lf 122610379350227) (lf 3227941)) (node (node (lf 84628054252200188107210772) (lf 16644874360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953518240) (lf 8634112179769926238370) (lf 3457387)) (node (lf 123708011454621) (lf 129207314784459) (lf 139104127639757) (lf 1277987)) (node (lf 129204361715851) (lf 123709085556881) (lf 991319) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e39f823b1029 0x2022492c5090ae9 0x1cca493c23b047a 0x1cb6493872d0472) (w 0xcd2493c3db075d 0x1824467492986c6 0x19be390866e9257 0x1dd2496c7210d51)) (q (w 0x24be48c88eb08be 0x23843e4812110bd 0x1ac632986b09263 0x1944357493385f2) (w 0x1c5a49ac67705f2 0x13f429147178e32 0x24e6390868e926f 0x1b8249dc15709bd))) (q (q (w 0x24fe09b893d8cde 0x68c35d86df0d05 0x4843e249418642 0x1a3a4a1c8dd10b6) (w 0x484426492d925a 0xc4c18b8566928b 0x25260ee8548928f 0x1c2a4a5c39f1251)) (q (w 0xfd419a494d8e42 0x1a0c0d1494f87de 0x254606081328d07 0x1c124a9c6530cf1) (w 0xc842ba86b90e2a 0x198e37486628aeb 0x1a8c17849558e22 0x191e0d1867f0c8e)))) (q (q (q (w 0xbb2351c1fd0465 0x256610d895783d2 0xaaa347c6550d1e 0x1c2a4adc0eb0392) (w 0x8e417c495d9272 0x25860a5814492bf 0x19d24b1c27d05d5 0x1ef24b2c6930e1e)) (q (w 0x1f224b3c8d30242 0x137a4b4c8e10242 0x231a4b5c3e702b6 0x242a4b6c5fd0bfe) (w 0x2042495c96d1256 0x21024b7c8210bfe 0x20ba4b8c5ff0c1a 0x25ce4b888cf0c02))) (q (q (w 0x25d62fe86011071 0x25d4420860b1215 0x25de0f5821a92eb 0x1cfa4bcc7ab0f5e) (w 0x1e424bdc15702a6 0x117c3b3897d82c2 0x25fe0a584df08a6 0xbe426f86170b69)) (q (w 0x185e35486e10e16 0x26060cf827d002d 0x260e11780570ad5 0x18c24c2c28504fd) (w 0x127c43e4987841e 0x262e435886d1313 0x252a4c6c5790b81 0x122c27884f30852))))) (q (q (q (q (w 0x14924a5c4c3091a 0x165c29a898f8396 0x264e2ef85d89323 0x13d24cac2cd036d) (w 0x14fc311499788d2 0x50c074882e9333 0x22143f380169337 0x267e37486e6933b)) (q (w 0x268e26e89a18d5e 0xc0a364c70f0d91 0x100c27a49a584b2 0x1b2e37486ca934f) (w 0x1c8436a49a98d2a 0x5a4d5c6e10dab 0x5a3f5c8890fd6 0x5a4d6c803114e))) (q (q (w 0x5a3ecc8650fb2 0x5a3f6c7ed111a 0xcd23eac8490faa 0x12c425689af87e2) (w 0x26ba4d8c4f109ea 0xfac27949af893a 0x11a423183350962 0xcd24d8c4c51362)) (q (w 0xc024d9c4b1095a 0x26524dac6350422 0xde4246499585a6 0x72c11649b7894e) (w 0x26ee4d888a89373 0x874349c64f0d25 0x144431849bd8d5a 0xfac19a49bf8a1e)))) (q (q (q (w 0xcd43f880169383 0x143c288862e8fe3 0x1b4e38c86d29387 0x2482368c7210da1) (w 0x271e46889c58bfe 0x27262da86530e25 0x272e45d86011059 0x2736434860d104d)) (q (w 0x1eb44e7c60d0f71 0x20ac3e8801693a3 0x194e32986968fa3 0x7c411749d3843a) (w 0x275e11f830093ab 0xab24ecc60d1085 0x129c19a49db8396 0x1946328867693bb))) (q (q (w 0x19f233bc1dd036d 0x277e0d1869b0e3a 0x278646085ff11dd 0x200c411823f036d) (w 0x22c11749e39206 0x278c122882293cb 0x23143f381b693c7 0x1ad635a83208fcf)) (q (w 0x279e0ce819f05d1 0x26564f389bf1329 0x200e4818803036d 0x265616682d3132a) (w 0x279e42685ff10bd 0x27a63dc85ff0f91 0x27ae3d686010f91 0x19360d1864d0d09)))))) (q (q (q (q (q (w 0x512342c1ef05d9 0x38c0a149ed80fe 0x27c62ef862693df 0x27ce17e820d05d1) (w 0x18ac28885e30ced 0x1b8233bc19b0c4e 0x27de10e89f59272 0x2043ec49f989ba)) (q (w 0x7f42b549fb90ce 0x21ec2fd887893fb 0x209c300887a93ff 0x280e30088ee9403) (w 0x2816434860510f1 0x175a503c24d05f9 0x16d43ba4a098bbe 0x283627e85689417))) (q (q (w 0x1b12507c4c50c79 0x284637086c58e42 0x1c7c36b4a138766 0xcd41fe84ee8daf) (w 0x18ac2f5853f1366 0x14d448d4a158c4e 0x177c3114a17921a 0x286e36486749433)) (q (w 0x14d44634a1d8766 0x16142e24a1f9196 0x288e12983009443 0xb0c512c18505fd) (w 0x287650e8136944f 0xf341e280570119 0x28a6188834c811b 0xf1418983a10669)))) (q (q (q (w 0x2312515c3eb09e6 0x14aa516c8ff0bfe 0x8ca517c1cb0b4a 0xd3402c8a318396) (w 0x20c2d383cd0796 0xc4418b852c9467 0x24d649a8136946b 0xbb24efc9df0571)) (q (w 0x203400b4a3783f6 0x1f8c00b4a398f9a 0xa1c06647e39102 0x142c28885d49477) (w 0x28fe0fd822e947b 0x290610e8965026d 0x151a0e9c19b03a5 0x290e2e285c306ca))) (q (q (w 0x291630486031199 0x291e28685110c49 0x29260728277054d 0x292e1b183690b8d) (w 0x103a526c64f0e19 0x1bea527c32b065e 0x83413447218e42 0x294e1a483cc94a3)) (q (w 0x29560d581b105bd 0x28252bc23705f1 0x253437d4a5980aa 0xb724a6c5510b5e) (w 0x97a16ec1ab0362 0xc542484a5b83be 0x143c2c84a5d8626 0x298614282ea94bf))))) (q (q (q (q (w 0xc33d871b0c7d 0x190c0014a638346 0x18fc00146438c8a 0xd6c514463f8c82) (w 0x195437d85508c83 0x195601c83cc8c8b 0x19061e786410795 0xbaa37dc20d0411)) (q (w 0xacc3bc4a658176 0x96417e4a678562 0x217c0f5882094d3 0x29b61f9833494d7) (w 0x14060d0850b0a01 0xf3a537c087028d 0xd942054a71870a 0x15ba539c5c30b8a))) (q (q (w 0xbe253ac05500ae 0x12ac3c742b38566 0x29e62bc856894ef 0x193e386864f0d59) (w 0x5843ca470d85f2 0x29f6074814294f7 0x18ca4eec4a313b9 0x75c1174a7f8512)) (q (w 0x2a0e0f585529503 0x1bf2542c5710c5d 0x10b431946fd8e3e 0x2a1e216841e8e3f) (w 0xf32544c2c105f9 0x15c431a4a8b87e6 0x2a3e29b85c0951b 0x18d24aec95d0435)))) (q (q (q (w 0x5cc0a14a91886e 0x26be24d89ae9527 0x2aa54ac3f709dd 0x17ac3194a9786d6) (w 0x2a6e2e388769533 0x2a7640e82370e91 0x2a7254fc2150472 0xad443d4a9d8e5a)) (q (w 0x2a8e24e83349543 0xf2a552c4310669 0xf1a553c08b0b4e 0x27ea554c0330076) (w 0x12324fdc867010e 0x6c41344aab893a 0x2abe0b384f2955b 0xb82558c4670669))) (q (q (w 0x7ac4224ab38356 0x18ac14685f6956b 0x13444c54ab78c46 0x2a8e24d8aa29573) (w 0x99613381ab04c9 0xb6a133c2ed04fd 0x7942a24abb850a 0x18aa55ec6230c4e)) (q (w 0x7fc1194abf83c6 0xfc61f889c09583 0xf3a4aec95d0b65 0x1a5a4e0c5a70116) (w 0x7640e946979392 0x50a4e4c2ad054e 0x1d5c00b4ac381da 0x1b40a247578ec6))))))) (q (q (q (q (q (q (w 0x16942d084fe958b 0x6960d28016958f 0xc0417f81df05bd 0x100e201833485bf) (w 0x2b263118511156d 0x13c2565c2790559 0x11cc566c4f5074a 0xbfa567c329065e)) (q (w 0xd8c2784ad1858a 0x10cc3174ad389e6 0x2b5e0b8814495ab 0x142c27f4ad980da) (w 0x2b6e1ae834a89ff 0x1c4256ec3e709bd 0x9e417546e98dd2 0x2b8621b85d495bf))) (q (q (w 0x18ca571c20105d9 0x7943134ae5893e 0x1843974ae78c46 0x18cc4114ae9900a) (w 0x28362ce8a0c95d7 0x2bb624883a10915 0xa9a577c2790bb5 0xffc2794af184da)) (q (w 0xd6c2954af3830e 0x17442fa4af586ca 0xea42c84af78512 0xbc1b080508b23) (w 0x2be629a85c680a3 0x110426d4afb8c76 0x2bfe0bb82fe95fb 0x2c0623484630669)))) (q (q (q (w 0x100a558c4611561 0x8442c8440387fa 0x1b6a2c8c5c70b82 0x155423e86ff0e1e) (w 0x24f426f46ff86ea 0x2a065408232927b 0xcc0464b038b4e 0x1ba43734b05879a)) (q (w 0x99e14482668dcf 0x18ac374c5810bf1 0x99c0e2829d036e 0x14942ea85db0512) (w 0x2b6c195835f083a 0x13f431d85690696 0x2c1e2be854884cf 0x2c262f485e1036e))) (q (q (w 0xa740db8627160d 0x17542eb842904de 0x2c1e0ee83351612 0x201e56f8121100d) (w 0x6da585c80d0839 0x17542ed82890dd2 0x2c1c195853b1616 0x148c29681dd03a2)) (q (w 0x18ec40688170f9a 0x179441146e989fa 0xe0c13386e8960f 0x15bc2b483890716) (w 0x18ec40688170f9a 0x9fa133c00d09fa 0x17542ed82010bd2 0x343e684fd04ce))))) (q (q (q (q (w 0x1b40b4813e8dd3 0x2c3650883ae9617 0x15f40db4b0f89be 0x189c5738abd050a) (w 0x206430588049623 0xf6c2d646e98dd2 0x2c5629c85249627 0x6dc2c98b17838a)) (q (w 0x17540fc85e90bca 0x205c3e684fd04ce 0xc0a133c63b065e 0x182440c4b1984ae) (w 0x99c58ec8111637 0x183440842678dd2 0x9ec58385d88dd3 0x99c00b86e9100a))) (q (q (w 0x2baa133c7cd101a 0x17842ec8b110862 0xaaa374c8170f9a 0xbfa588c1c3058e) (w 0x1af41904b1f8586 0x1ba42fe88208d7b 0x71c58a46e99032 0x14920e3c1b70b26)) (q (w 0x2c2429188218076 0x17a42f281c70356 0x1ba419784fd0baa 0x205c3e6863b04ce) (w 0x1ba62cf863c84cf 0x188a3e6c0810291 0x155c31e4b098b76 0x99e1338b070baa)))) (q (q (q (w 0x2c5641189b30c65 0x2c861e580350789 0x2c82591c1e50605 0x205c58a43f787ee) (w 0x2c841a64b15901a 0xf6c2d94b25878a 0x18ec1a683c8964f 0xa9c01b81d2869b)) (q (w 0x15fc4114b29854a 0x203413383351657 0xb2c3ac4267902e 0xea41d384ee965b) (w 0x10b42158aea965f 0x203440b8b2b066a 0xb04152426784ce 0x2cae05e82a695d7))) (q (q (w 0x14f429281d90c55 0x2cce0e285249663 0x9bc2eb4b358a7a 0x2cb44024b378bc6) (w 0x1ae41904b2d88aa 0x149401d834a8d73 0xd242964b398a46 0x148c4a4852c9677)) (q (w 0x2cf629a86229293 0x208a59fc0330799 0x177c3184b418c62 0x2d162ef862e9687) (w 0x2d1e0f4836f0ad5 0x2c925a4c4b90f05 0xcd42cf83f106f6 0x2d360ee85449697)))))) (q (q (q (q (q (w 0x2d3e2f1826f0bb1 0x17e235dc6bb0641 0x2d462ea85db0512 0xcd44118b490c69) (w 0x2d261338817101a 0x4da5a9c4010b89 0x19e635980cf0cf2 0x189a509ca1309bd)) (q (w 0x99c5a04b5588ca 0x2d045838b489683 0x2d26251862e9683 0x15a42b38059071d) (w 0x1794256862e96af 0x13cc21884f496b3 0x2d762b283ce96b7 0x50a5afc49309b1))) (q (q (w 0x131454a4b618176 0x2d8e29a85c0952b 0x2d9615380370549 0x189a555c37f1555) (w 0xc5c2804b67858a 0x28ee05b8a3a8a03 0xa0a27fc1a109fd 0x66c0e84283833e)) (q (w 0x107618a841c83a3 0x17da2fac5110be9 0x68428145f78a22 0xd2e188834a8a07) (w 0x80a140c19f0501 0x6741024203833a 0x8260ce8208840b 0xe3a103c19d040d)))) (q (q (q (w 0xc5420f438f8626 0x108618a8420883f 0x17ca0eac19b03a9 0x67c13f45f38a22) (w 0x17e628885f884ff 0xe4a105c19d0415 0x143c2c743938626 0xe4618983908b1f)) (q (w 0x15121c6c3130719 0x14342a445458a1a 0x164e28785928a93 0x151a2c6c50f0b19) (w 0x13244db45478a1a 0x26160cf8984936f 0x2a72553c4cd154d 0xc545434a9d85ea))) (q (q (w 0x1bee0ce86fa950f 0x2b1a4e0c4cd1381 0xc4456d4ac78342 0x2bde2888af695b7) (w 0xdda1a0c3090681 0x65c0f643778616 0x14ce283853283db 0x6ea2bbc5090aed)) (q (w 0xc2419f41bb832a 0x6660cc84fa867f 0x2b0227dc4c715b1 0x13141fb4ad980fe) (w 0x2c460758b1087ef 0x28aa519c0111465 0x291c50a4a2b8652 0x71e00481c6942b))))) (q (q (q (q (w 0xa324c6490005 0x19ec0d140038c96 0x19ee33e81a28c97 0x68a33ec67f0345) (w 0x1adc19041a38d02 0x19a638c86688643 0x1992330c70f0cc1 0x1acc33546658d66)) (q (w 0x19fe38d86ec8cd7 0x1a1a336c71b0cd9 0x1c6c34646818e36 0x19ee38e867a8d0f) (w 0x19f2190c71d0641 0x1c5435c467d8e2a 0x196638486588d1b 0x19720d1c7090345))) (q (q (w 0x1b7c35f465d8dbe 0x192636f86488d67 0x197a35bc6df0d75 0x1a9c001465f8d4e) (w 0x66e0cd80168007 0x5a0d4c1a9002d 0x64c00b41a18342 0x6760ce80168327)) (q (w 0x5a0cfc19f002d 0x1f7400b41a7834e 0x1ae63f780168d4f 0x5a35dc7a9002d) (w 0x1fec00b46bf8fe6 0x1bb63fb80168dbf 0x5a384c781002d 0x1cac00b470f8ffe)))) (q (q (q (w 0x2600481b6802f 0x6da007c00f036d 0x1f7c0db40138026 0x14141878198836f) (w 0x13fe18b84fe8333 0x2b1a281c50b0a05 0x10b457b45058a16 0x68618b81a08e2b)) (q (w 0x1a9a0c9c7db0325 0x223c35c46a7860e 0x6de44881b68d73 0xfda38cc5a115b1) (w 0x1ed435d43f78b32 0x1afe44a86be8d77 0x1bb236fc89f0dbd 0x1e3438446ed9136))) (q (q (w 0x1c3e451870e8e13 0x28ca00bc737002d 0xcc4515471b800a 0x71e28781c68e3b) (w 0x1072395c4c31555 0xa7c4c24781817e 0x3c004819e8f53 0x1f7e2c286348fbb)) (q (w 0x12323f7c03101e9 0xde459243818702 0x1fde2f286328fe7 0x176a3fdc42b15c1) (w 0x18f23ffc5d7085a 0x15c1c948918b2e 0x297a44dc3cd078a 0x28ae2e085c70422)))))))) (q (q (q (q (q (q (q (w 0x205c19a8b071629 0x178459e4a33901a 0x3bc07681a09557 0x2b6605e841c958f) (w 0x12cc1ff817d09e5 0x4c0048a3895c3 0xe9c31a4a39801e 0x2c1e2ef863295ef)) (q (w 0x28cc41184b112de 0x9ec07682a69467 0x164629a8590962b 0xa92592c3a30c69) (w 0x11845554b6983ae 0x2db620b848a96d7 0x2dbe2b7820f0b25 0x51a5b8c6b70ded))) (q (q (w 0x168c31e4b7380e6 0x2dde26286e896eb 0x18e25bcc57d0b85 0x193c2da4b7b9612) (w 0xb0c57f4b7d85f2 0x2e06249863296ff 0x18d25c1c3a10acd 0x205c51c4b858926)) (q (w 0x2e1e3fb83349473 0x18d25c4c5850c61 0xd025c5c5670742 0xf6c1d88927004a) (w 0x2e362bc8634804b 0x2e3e25b84b90669 0x19343834b918c6a 0x2b562188ad49727)))) (q (q (q (w 0x2e1a5cac2551471 0x14dc2914b878b0a 0x2e6614482ea972f 0x17025cdc25d0601) (w 0x170a5cec35f06b6 0x24da5cfc5c506ca 0x9742e349378b3a 0x2e8e27e8b509743)) (q (w 0x16745d2c4fd0acd 0x2ea6249812e974f 0x175a182c25d0609 0x1b7424c4bab8bce) (w 0xe8c1c844998d1a 0x15ec1bf85668d1b 0x26362ca898c8dbb 0x1e0a2bac39b0ae9))) (q (q (w 0x193437c47838956 0x2ebe2bc8630975b 0x4ba5d8c9dd0915 0x120431a4bb38956) (w 0xbaa5dbc567176b 0x39c5b94bb984d6 0x2ef62ce863c9777 0x2efe296835f0a49)) (q (w 0x13f45d283a116ad 0xd8c1b4898c96af 0x2f0e20184f29783 0x28aa5e2c1f705d9) (w 0x2f1e19485970a6e 0x12325e4c3a30919 0x107c0068bcb8722 0x9e41524bcd8916))))) (q (q (q (q (w 0x46c05a80cc979f 0x129419a4bd18232 0xb5c17f4bd38952 0x2dc65b8853297ab) (w 0x7425ebc2c505f9 0x16143174bd98076 0x14945ec852297b7 0xaac142828297b3)) (q (w 0x2f7607781cf055a 0x2f7e40f86051021 0xbe22c8c5970b21 0x2e542054be1855e) (w 0x2e562e185c103be 0xcd25f1c2af0c49 0x14ec2914be58a7e 0x148c1ae8b3897cf))) (q (q (w 0x2f863588be097d3 0x2fae23684650669 0xc0a5f6c5950c79 0x10dc55b4bef85ae) (w 0x2fce29a8b3d17e3 0x24a621883a51251 0x2ade195853f156d 0x18d25fac57b0b81)) (q (w 0xb5c3154bf78b02 0x28e4129880897f3 0x2e7c11a81df05f2 0x3f409b4bfb855e) (w 0x162c31a40fd812e 0x2ffe29a8be897fb 0x30062f682bf0c49 0x1402601c5ed0c65)))) (q (q (q (w 0x9dc1564c058b3a 0x302615f8626980f 0xb243154c0b8bde 0x18aa607c53d181b) (w 0x16542a085c303be 0x12408c4c118af2 0x3056106825e9827 0x4c25cac5971729)) (q (w 0x146c1554c17885e 0x306e0a5812e9833 0x2b6a60cc6211831 0x33c09f4c1d8072) (w 0x100c5fa4c1f80be 0x24dc1ae8b4097eb 0x30262f18c089843 0x176a611cb3117b1))) (q (q (w 0xda45a04c258836 0x309e2bf86309683 0x2d065a08c211639 0x28e4610c5810c61) (w 0x177c5a08ae71812 0x99c5ab8b449853 0x30ae406859d0a76 0x20643058c291009)) (q (w 0x11dc5a086231856 0x2d125a0c5df0756 0x20341338c2993ba 0x24dc58e4267902e) (w 0x2c72406c35d06d2 0x203440bc6230a76 0x177c5a0881304ce 0x99e4b78bdf1046)))))) (q (q (q (q (q (w 0x1b54493844308f9 0xf6c26c86e10d8a 0x14d440e8b81101b 0x2e5258ec6091032) (w 0x2e242c386b117f6 0x136c40e86eb0b2e 0x182440c83ab101a 0x5741648c011472)) (q (w 0xb2c3ac82c51012 0xdd42258b1d0c4a 0x25bc5ef85df1036 0x208c408860d100a) (w 0x177c5c0881504ce 0x20364b78bdf1046 0x2c7240cc6e709b9 0x189c408860d165a))) (q (q (w 0x203441185df0c46 0x20544b78bdf06ea 0x121a133c2671036 0x18ca243c3a90746) (w 0x25bc41185df0f06 0x99e5ef82671026 0xcd23c1c99f0e01 0xb2c313480d874a)) (q (w 0x206e4c382ec902b 0x18c240ec4cb0289 0x16145a24b1d8b0e 0x2cb620b89dd066a) (w 0x1e062ea87810bad 0x205a5a0c2791651 0x28cc23388230bbe 0x99e4b78bdf04ce)))) (q (q (q (w 0x205e03d81630289 0xcd24b7c1e30a89 0x83c1014a338af6 0x2e562f58abc9713) (w 0x2fee19a84b71531 0x74a5cac32b1729 0xcd2615c5410a6a 0x17b43184c2d8bd6)) (q (w 0x18ac1658c22985f 0x2a6654c83349847 0x1232618c6e70b65 0x2dd44074c3397a6) (w 0x52c17f4c3584ce 0x30e60708136986f 0xbfa61dc4ab0c65 0x30d458d4c3d82f6))) (q (q (w 0x30d61d08aa49637 0x14aa58dcb1b1021 0xe241e54c3f8a5e 0x310e2f085d49883) (w 0x1702622c41b0921 0x186c3c04c478746 0xfb61f68a6c9893 0xcd41f9853f1455)) (q (w 0x105c2ea4a6d8b32 0x2f0456a83349897 0x24cc3754c4d8af2 0x311e6238a2a9267) (w 0xbba627c1650601 0x14d46114c5184fa 0x201c4024c238c76 0x13343d588110c1a))))) (q (q (q (q (w 0x99c40784c91026 0x137a133cb1b17be 0x204e2d688078dce 0x2cea58dc45309bd) (w 0xd242954bdf839e 0x17ac5bd4c53839e 0x315621a812a96f7 0x315e29e82d90c55)) (q (w 0x2f9e2d1834317cd 0x316629e82c90c49 0x163a62dc5df1701 0x83c1764c5d865e) (w 0x3186264863c98bf 0x2b74631c6e70b69 0xd141e64c6587ce 0x31a6064812c98cf))) (q (q (w 0xbfa635c14b0265 0x26041754c6d85a6 0x31be06b81369303 0xcd2638c5ed0c4d) (w 0x24a43114c73886e 0x119c4d94c758c5e 0x18ba63bc4f509e6 0x179c3194c798afe)) (q (w 0x31f62f3863098f7 0x31fe19a83a90b81 0x18aa640c3eb1561 0x186c2e04c8385aa) (w 0x18c2642c5850c5e 0xa343184c878422 0x322e11a82fc9913 0x1894646c4330bed)))) (q (q (q (w 0xf9c6188adc991f 0x43608681329923 0x2522649c52f0b69 0x2f40cd4c9589fa) (w 0x24cc26f4c97806e 0xadc4204c99856e 0x327637584dc9937 0x15ba64fc0370339)) (q (w 0x20c1e54ca189fa 0x24b6496821a9947 0x1922652c11d0005 0x12bc19a4ca7823e) (w 0x10045104ca98966 0x32ae13982ee9443 0x20dc009800f0fa1 0x32be0908824995b))) (q (q (w 0x1752656c0091959 0x8c2658c4330852 0x7f41764cb380ea 0x32de27e8cb0996b) (w 0xf3a65cc243045d 0x10a420e4cbb8106 0x32fe370893a997b 0x330641281211061)) (q (w 0x330e11886fb0465 0x2fd62308bf51561 0x1492662c24f0461 0x59c0a24cc78382) (w 0x124c26d4cc9898e 0x33362148ad89997 0x11f2667c39f0725 0xe3a4d5c4db1356))))))) (q (q (q (q (q (q (w 0x33462b785690746 0x11d2508ca110761 0x32b2238c4710656 0xb4c1814475906e) (w 0xb3417f4cad84ae 0x3356128830099a7 0x1f4266bc1dd03a9 0x2dba66cc07700e2)) (q (w 0xcd25b7cba509fa 0x32dc5f48ba586d2 0x175a66dc4fd0b3a 0x8b266ec2730bc6) (w 0xb4c23a4cdf8382 0xd0c19a4ce1859a 0x6e410e49b7936e 0x2fc65f8862299c7))) (q (q (w 0x16ca672c65319c5 0x166431e4ce78ae2 0x2ec018819e99d3 0x6ac1218a4299d7) (w 0x7a4329821a99db 0x33c634b821c99df 0x67a679c4ab0f29 0x10ac4064cf58176)) (q (w 0x9fa406c491091a 0x33de2ed85d50512 0xaaa667cccf0799 0xe942444cf98396) (w 0x6740cd82328913 0xc4418989c099f7 0x33f610785c29383 0x148c29681dd03a1)))) (q (q (q (w 0x34060ae876899ff 0x1552681c0c10229 0x168c5294d0589f2 0x15bc5c4856694a7) (w 0x341e1b4852a9713 0x3412684c12b0f21 0xd6c4064d058e42 0x12f2685c3cf0796)) (q (w 0x18cc3188d0d8752 0x344614486249a1f 0x8ec3984d138506 0x345e52388fe9a2b) (w 0x18c268cc6530431 0x94c17e4d1b8a1e 0x347e2ca8b889a3b 0xbb204ec09d00a5))) (q (q (w 0x1541054d2180aa 0xcc01a852c9a47 0x33be67786ea9a4b 0x2672693c4ab0919) (w 0x1232694c0ef01da 0x34ae248841f0856 0x34b6002800d01e9 0x163a697c1650f29)) (q (w 0x3bc67a4d318422 0x4c2699c2ab054a 0xd145454d358196 0x105c5d84a8b8b32) (w 0x1c7c5d84d37866a 0x1c7e52e832b0946 0x8625d8c5350a49 0x75c17e4d398372))))) (q (q (q (q (w 0x13d425783f09a77 0x21c5294d3d89e2 0x168c1a18d069a7f 0x28ce5258a329a83) (w 0x3a6a1c4b50f25 0xd745144d458426 0x352629f85c09a8f 0x2e943124d4b8b32)) (q (w 0x2e9613f8985036a 0x156c31e847f0c65 0x18944c2863105da 0xc5419a83690f02) (w 0x175c2ea80bf184e 0x177c68d8cb10bbe 0x143461087dc984f 0x189c5738623050a))) (q (q (w 0x175418a80bf184e 0x15ba610c5df0bae 0x21ca613c5690746 0x35364348d1b8c12) (w 0x353e4658609120d 0x3546032806b0e4d 0x35443db80610e71 0x354e19d83b29aa3)) (q (w 0x204a6aac3df0b69 0x284426f481387b6 0x5543994a1187b6 0x23ca6abc86d0f62) (w 0x18244684d598c16 0x210c305890c9ab7 0x2b6c67f4d5d9842 0x1e526afc203000a)))) (q (q (q (w 0x14bc3c7879f1026 0xbc088814b1ac3 0x67c0e6852d0072 0xa1c0988d5f03fe) (w 0x14f423787dd04e6 0x15c42c183290c42 0x2dbc2b78be90a1e 0x11fc26184c9174e)) (q (w 0x2ef42ce8781090a 0x175405f83151842 0x3574658844b0bae 0x2fa60ef8624805f) (w 0x1f7419a85431496 0x15bc66e81f70a1e 0x1b742428ba50ace 0xbc5f685950f02))) (q (q (w 0x175405f83151962 0x15f42b4402f8bae 0x183445f4ba58b2a 0x2f143ee4cdd9062) (w 0x189c4c28ae7050a 0x143418a85d7017e 0xbe2ea802f0c46 0x355a6aec23910f9)) (q (w 0x357e0a580ab12f6 0x219a6b1c3db0761 0x16b42d783db0472 0x219c03587b09acb) (w 0x2b062d08ac09acf 0x35a63a5824b10f1 0x23ec00780090dbd 0x91411f80089ad7)))))) (q (q (q (q (q (w 0x91411f87dc9adb 0x3c00487d49adf 0x2140a34d7190aa 0x8ac2d281d49ae7) (w 0x66c1164d75845e 0x6dc0078009033a 0x35c60098d709aef 0xbb2537c4cd14dd)) (q (w 0x4c6bb4d7983ea 0x2400786ba9aef 0x8341764d7b8f7e 0x1efc0098d7a9afb) (w 0x18c421b85f49af7 0x360600987d89aff 0x21c40f781fb0012 0x240078d809b07))) (q (q (w 0x3ac1564d8190e2 0x2143ec4d858392 0x36262cd822c9b0f 0x170c2e383a714bd) (w 0x361e03f8d8694bf 0x8c40f880850339 0x362e1218d890b36 0xf26c6c1610f11)) (q (w 0x2efc1a54d8f8692 0x364e27e852c9b23 0x8b26cac4fd0a49 0x2fda6cbc1df03b2) (w 0x2dca6bfc5811afe 0x17c09f4d9982d2 0x3676215841c9b37 0x330a548ca910be9)))) (q (q (q (w 0x33b26cfc23303e6 0x15a2676c5870b36 0x36862d081f30b02 0x367a6d1c1610f0d) (w 0x17ca6d2c1490c76 0xf9c45b45f39522 0x100c2e34a9187ba 0x36a62cb8a4a9b4f)) (q (w 0xec26d5c1650f09 0x15e42e14dad8d8a 0x36c61ba83ae9b5f 0x4a26d9c3750761) (w 0x2bb41c84db58516 0xf7426f43918922 0x36de2ce852a95db 0x5126dcc0910291))) (q (q (w 0x165c27f4dbb9a42 0x33ac1754dbd8b2a 0x512675cdbb028a 0xea42c74dbf898e) (w 0x370e29785249b83 0x4a26e2c0e3027d 0x16843514dc7818e 0x372616a83028d47)) (q (w 0x37063188dc10c65 0x32426e5c4c30839 0x8c26e6c45f02b6 0x32ca6e7cd25039a) (w 0x101419a4dd1837e 0xdc1184dd387fe 0x375e31d8dd58062 0x376615582a519ea))))) (q (q (q (q (w 0x26cc6edc9dd0979 0x377621b8b8f074a 0x377e1078635130e 0x2d326f0c1f31749) (w 0x378e312862706d2 0x10cc1958b4d0c55 0x10a5a6cde30bee 0x102a00fc359003e)) (q (w 0x377c6c44de5865e 0x83c108822c9bbf 0xb2c3d64de78c76 0x37a63dc89e90c1a) (w 0x1f2a6f5c3db09b9 0x37b63df87b51366 0x17f43e38b430f91 0x1541044def8c06))) (q (q (w 0x6ac6cb8df18462 0x16ba6f9c1df03b2 0x1402298c2390a62 0x12c0894df58b9e) (w 0xc8c2018bc69bef 0x75c6bd4bc78656 0x37e62e085c70b0e 0x1f1a6fdc5ff0f71)) (q (w 0x1f242ef8dfd8c0a 0x10a6fdc7b91bf6 0x137c1d983590042 0x2a3a010c3dd012e) (w 0x14fc2e440438b2e 0x37be6f787c0951f 0x37ee2c38dfb0c61 0x18d26ffc3a50979)))) (q (q (q (w 0x170a6eec6311bba 0x3772700c5350b2e 0x151a701c7bf0f6a 0x151e2e285c90b2e) (w 0xb243e386070f59 0x1504573862b0bbe 0x165c30587c09c0b 0xb240ef87ad0b8e)) (q (w 0x1ed43df89290a82 0x17042cb8dee9c0f 0x24a470386250c5a 0x15043df87b51c0a) (w 0x381e16a82fc9bdf 0x2b9a704c40309dd 0x182c3d64e0b8bd6 0x17b459e87c1057e))) (q (q (w 0x38146bd85ed0c4e 0x1f0430487b89c0b 0x2742707c5351c1b 0x37bc6bd4e119802) (w 0x1f026f7ce0f1c22 0x177c3e385970c06 0x29143e04e118c66 0x140c7088df90a4a)) (q (w 0x1ed44c686330bbe 0x16fc1b18e029bf3 0x161454c45bf9bf2 0x1efc3da85bf0b86) (w 0x37722dfcdf906c6 0x37e41b185bf0b6e 0x383c70287bf0f6a 0x16de6f78c031bde))))))))) (q (q (q (q (q (q (q (q (w 0xbaa2dfc4b50ef9 0x101c19a4def84e6 0x7941b485489bf3 0x7ac2a84e038c42) (w 0xda41ae89368aa3 0x383e29e85249c0b 0x1072708c54917b1 0xd2a709c34b000e)) (q (w 0x283270ac38f000a 0x2cd46bd8581130e 0x177c61085d704de 0x27a43e584fd0b3a) (w 0x15ec29b83349c2f 0xf1c31d83c89c33 0xf262cc85c6878f 0xa9270dcb8f0c71))) (q (q (w 0x168c2a24e1d858a 0xaec17f4e1f8b32 0x388e162862a9c43 0x115e22984570ed5) (w 0x115c3bc845511dd 0x230422f876688af 0x389e16083029c4b 0x2b34278836518e5)) (q (w 0xa0a639c4c709ea 0x38a614485d1017e 0x38ae195832f0819 0x389622b8e25119d) (w 0x38b63b284551151 0x28c2717c2890549 0x11544764a318b4a 0x8fc17e4e318eee)))) (q (q (q (w 0x38d602a822c9c67 0xaac15280bb0505 0x38e62d0863c9c6f 0x260a71dc16b05fd) (w 0x38d4118498383fe 0xca458089a69c6b 0xec45a387c29c7b 0x35441ee89790436)) (q (w 0x1eae3d587270f6e 0x1f045a3ce170f8d 0x28ca70bc5fd0bf6 0x18ac52f86250866) (w 0x78c0ee82309467 0x39062a08a5e9c7f 0x389251fc07f147d 0x188a721c44b0c56))) (q (q (w 0x1444199850d08de 0x7ec67a4e45865a 0x18f2723c2eb05da 0x40dd4e498b4a) (w 0x1bcc37a86810642 0x1ef2000c5070a66 0x1bce4bd872702be 0x1bd612c825308e9)) (q (w 0x25ee41e83db1059 0x11d22f7c5ef0669 0x252a725c25104ae 0x31c08d494b8942) (w 0x393e035882c9c9b 0x4ca728c4ab0f09 0x17c419a4133818e 0x2fac1688e4c8be3))))) (q (q (q (q (w 0x38c07387d09c9b 0xca4197846e81c7 0x140e18b85029ca7 0x325a282c3170a09) (w 0x165436e4c97862a 0x27f62d089fc8dbb 0x33825b1c59716c5 0x1bcc6ab4ce18586)) (q (w 0x349e2658d269aaf 0x32b272ac17719a5 0x133469f4cad8302 0x30d61898c349a7f) (w 0x2d22071c0e901c5 0x133440b4b498bca 0x1f7600987dc902f 0x352a72bc4c90dd1))) (q (q (w 0x169466f4d4b87e6 0x36660738d9899bf 0x36ba676c1b319d9 0xcb455b4daf8b2a) (w 0x35fe0d88d7e956f 0x260a70cc50f1c31 0xcbc38e49838b42 0x28f651e8b508e3b)) (q (w 0x2f725a8c3331729 0xc545964b95800e 0x2f762ca8bf4965b 0x20325fac1351abd) (w 0xc444db480d94ba 0x1c7e199871e936f 0x378a639c50d18e5 0x6cc70d4d5f948e)))) (q (q (q (w 0x386e0d58e409bc7 0x2d2a720c1b51c99 0xca43f94b4b898a 0x342e2648d0a8fe7) (w 0x3ce079800701ed 0x159c2b48059071d 0x1f760db87dc81ef 0x2dba38ec4c50e39)) (q (w 0x13243f94b6f8b3a 0x2d5e2ce8b568fe7 0xeca64ac59d1929 0xcee19d83dd00ca) (w 0x35c252aca5505f9 0x17e42eb485590aa 0x92c1804d718ffe 0x31606281289c9b))) (q (q (w 0x24dc27e88210695 0x39661d3840a9043 0x335a72dc3851a15 0x136a66bc03b0a3e) (w 0xaec17e4e5d933e 0x22f41ee874e9cbf 0x1c941ee878e9cc3 0x38d410782089cc7)) (q (w 0x543ec4e65845a 0x3b45784e678022 0x39ae1cf838e9cd3 0x39b6198850f01ed) (w 0x1c0e94e6f8a16 0x143c2e14e718506 0x6f45214e738a1a 0x357a521c59b0396)))))) (q (q (q (q (q (w 0x9ec1564e758396 0x39e66c38e7781da 0x9ec6c081f1034d 0x1902733ce6704de) (w 0x2b542374e7b80b2 0x39f673a82aa95ab 0x39fe2928bbf0a91 0x4a549c4c71525)) (q (w 0x131c5614e819cd2 0x34dc4ee83809d07 0x16410143818022 0x80a69bc5690ace) (w 0x28345d38059041a 0x3a1e0b282fe9d0b 0x32a5d6cbad0a65 0x140c2914e898876))) (q (q (w 0x3a360eb8e369d17 0x3a3e69981c90335 0x3a4607680ef19f5 0x3a4e39f83df1159) (w 0x3a5604480830d75 0x3a5e3128289054d 0x9bc2f18e750549 0x15a461385929d33)) (q (w 0x3a760098cfa9d37 0x9140db8d6d001e 0x3a1c3d14d6d847e 0x3c009870e9d3f) (w 0x23fe47f8ea18012 0x14b2751cb4310f9 0xe243204d919b22 0x18144604641800a)))) (q (q (q (w 0x1552753c8ed1d4b 0x130c2464ea986ea 0x3ab61298bd69d57 0x170a544c2591511) (w 0x17946ff4eaf8abe 0x161c31a4dff8b8a 0x161c2f98b1c9d63 0x2d040eb8bce9d67)) (q (w 0x16362c682129683 0x6824aac955012d 0x142c004800f0026 0x3ade13587dc9d6b) (w 0x3c75cc0130335 0x10b42fb4ebb836e 0x1d2c1ef88b89d7b 0x3b0612282fc9d7f))) (q (q (w 0x169c5074ec385aa 0x3b1e26484909d8b 0x944764ceb705d5 0x93c1174ecb84ae) (w 0x15ac602856c9d9b 0x94412b8eb68adb 0x3b3e13c82e8980b 0xa9a768c0390555)) (q (w 0x3b4e13c8bcf006e 0xdc0e18eb7054d 0x27f64fe85029dab 0x18c276bc27705cd) (w 0x31742fa4ed98be6 0x163a62ecdc11db2 0x4435d4edb890e 0x10c43134edd8016))))) (q (q (q (q (w 0x3ac08b4edf8bd6 0x3b8e2b7858e9dc3 0x3b9601980310555 0x3b9e1b283630c55) (w 0x3c2774c345078d 0x9ac2fb4eeb88d6 0x7241194eed84f2 0x3bc62d0856e9ddf)) (q (w 0x3bce62e82111db1 0x3a6e74d82110ad1 0x39fa77ac23b0e4d 0x72c1524ef783c6) (w 0xaac0e28eb69df3 0x7146c84efb854e 0xaac08380f09dfb 0x3adc0f181d71c46))) (q (q (w 0x3bfe1758bd705fe 0x1504780cc8f1c45 0x1894646862a9e07 0x3c1e2d18a0e9e0b) (w 0x3c2615f82c91d69 0x1d5a785c4c90695 0x1d5a786c0ed01de 0x243b7800f0026)) (q (w 0x111c09b4f0f8ede 0x3c4e31d8dce9e23 0xe741ac844d1281 0x1b8404b893b09ba) (w 0x3c5633a866f0cc2 0x3c5e16381bd0555 0x3c6600980090339 0x4c00780090fc5)))) (q (q (q (w 0x16142054f1b9162 0x84a78ec5c30b8e 0x6dc5c485870416 0x171278fc0110626) (w 0x3c7c19a85851bba 0x177c2f685eb0a02 0x18c42de86249e3f 0x3c8e30188389e43)) (q (w 0x62a792c26d0549 0x3c9e69982ab01d6 0xbf2794c1210f25 0xa9437a4f219e42) (w 0x3cae29a8bd88deb 0x6dc0cd86070de9 0x3c0048d6b04a6 0x177c2f687dd0026))) (q (q (w 0x94c5348f210a22 0x177c31246f585fa 0x188c275862e9e43 0x14442f5840289d7) (w 0x11d2275c5c909d6 0x2436f82c50c0e 0x1f74504800f0026 0xb3c2c38eb50a1e)) (q (w 0x2f62796c6f505aa 0x165453c4f2f8b2e 0x11d430586be9e63 0x1bd416782d5058a) (w 0xb1430584749e67 0x23cc37a82cf05aa 0xb541678f330012 0x35640074f338dea))))))) (q (q (q (q (q (q (w 0xb5416284751e66 0x4a799c6f5059e 0xb3c23a8f331ab2 0x356637a82c505aa) (w 0x3564797c5351e5d 0xb5475a82c5042a 0x35da6acc6f5059e 0x28e4126859b1ce6)) (q (w 0x1bd416a82cf1ab2 0x2334303882e9473 0x181430489089ab3 0x2d0c1628f339ab2) (w 0x18c430e85c30b2e 0x3cb451c82530dea 0x3cb603288b89473 0x35607080d50ecd))) (q (q (w 0x217479ac12111bd 0x3ce630588c69e6f 0x20ea79dc6030f35 0x1c2279ec82503d6) (w 0x3cfe00780130012 0x3c00980090fd9 0x3d0e2fd87769e83 0x1e1c7a2c1210ef9)) (q (w 0x1ebc06b884c9e8f 0x35c4174f498eba 0x26ca06ac0d50eb6 0x1cfa7a5c4b50f32) (w 0x5a7a6c14d02a2 0x23947a04f4f801e 0x3d464fa821a9e83 0x3c00980090d7d)))) (q (q (q (w 0x543844f5391e6 0x3d564d9800b0022 0xec27abc0131ad5 0x154a4d4c21b1352) (w 0x1843e14f5986de 0x1e527adc1eb0e8e 0x4843de8f5d9d0e 0x3d8609087c29ebf)) (q (w 0xf227b1c5970a49 0x1ac49f4f6587f6 0x3da60b783009ecf 0x14c611c870d0a61) (w 0x50a386c1f71d9d 0x14f46414f6b8062 0x3db609088d29907 0x278430285e311d9))) (q (q (w 0x1ac4564f6f9182 0x3dce0358a409ee3 0x1e527bac4c91ed9 0x18449a4f7795fe) (w 0x18344664f79846e 0x31cc3154f7b8c0e 0x188a7bec46b0c4e 0x35127bfc5110a1a)) (q (w 0x1cb443b4d4580aa 0x77c130472d953e 0x12cc4428b009f03 0x9fa7c1c8c50f22) (w 0x7841304f85801a 0x8b27c3c0a70146 0x8fc1748f89853a 0xc9c51e4f8b83de))))) (q (q (q (q (w 0x176251ec317062a 0x1e47664f8d84f2 0x265e0b689969d9b 0x22fa559c1b11565) (w 0x379a7c7c1210bfe 0x6643224f918396 0x192c2d7867f0e16 0x19162fd85fd0c26)) (q (w 0x1e4233fc211014d 0x389464c4f93825e 0x32663b388c1119e 0x23143c88b8f11a1) (w 0x33ac0a14f95910a 0x90412387e699d7 0x3e661c5856e9f2f 0xaaa0f6c1ed0431))) (q (q (w 0x3e760e78f9b81d6 0x3bda59dc1cd1675 0x6ea77bc98f0396 0x8e10c821b0046) (w 0xbaa7cfc0791991 0xd5c26f427184e2 0x39fa2d6c3e50b5a 0x1f9a7d0c5251c7e)) (q (w 0x7ec1744fa3837a 0x3e9609088be85d3 0x2efc19a4fa78f72 0x3eae56f88cc9f53) (w 0x3eb632586810045 0x182c7bd84fd118d 0x17ec27e88cc9f5f 0x294a7d8c8cf1256)))) (q (q (q (w 0x184426f4fb380ee 0x1abc526899f0b6a 0x3ac08a4fb58d5a 0x3ee6041822e9f6f) (w 0xd027ddcd251b21 0x330a001c0030d82 0x14d43124fbd8112 0x3f0623586269f7f)) (q (w 0x13f4707c1c11c1d 0x38642e24fc38b42 0x3f167e187e69c33 0x3f1e700820f14bd) (w 0x3f2612482430fcd 0x3f2e26283f909e9 0x13d427884af1ba5 0x1e447e6cae11602))) (q (q (w 0x55c0a988c10e76 0x1d9c44288c50296 0x8f46aa4fcf829e 0x5644f787669fa3) (w 0x21403f873b133a 0x10727e9c14b00f2 0x25827eac5db0ffe 0x2dac2014fd39fa6)) (q (w 0x3f5e0bb830096d7 0x3954122823f0fcd 0x392479c4fd99fae 0x230209ec13d1e73) (w 0x374c27a4fdb898e 0x37606e863e9fbb 0xcd27efc5cf0a45 0x10042038beb1556)))))) (q (q (q (q (q (w 0xfac5804aab95f6 0x3f86266863c95f7 0xbe27f1c285140d 0x2e7c5c74fe59346) (w 0x2e127f3c5870c6a 0x267c2d984dd0ae2 0x2e1635686af149a 0x18cc7f4c5df12e5)) (q (w 0x12ac7d24feb91a2 0x3040944fed8c66 0xf7c4dd88c09fdf 0x16cc44288c507ce) (w 0x116622c86bc9377 0x3fb27f8c5810fcd 0x1ee4468884d1fd2 0x153c4644fe98f22))) (q (q (w 0x15c427c836f0aba 0x13ba2aec5d70c5e 0x17b43f34fed87e2 0x15045f5862a9fe7) (w 0x35627fac2d90b0a 0x161c3f34d599fd2 0x22144628ff51fd3 0x3fe629f8da69fef)) (q (w 0x3fee5e1846109e1 0x3f4e0af8fdb1fa5 0x3f6e4178feb1ef5 0x13c42798c551ba5) (w 0x3fae1f385b298ab 0x13c427984631ba5 0x205e40b873a9ffb 0x1e4279ccf39105d)))) (q (q (q (w 0xf747f24fff896a 0x12c0504fe59fa6 0x2f8c7f2500180f2 0x93c3f3873b0bda) (w 0x8d429f82430492 0x3dec7d7878097c7 0x1f9c2f686310b1e 0x27c27d7c241048e)) (q (w 0xac47bd876708da 0x3ebc39d8fe5055e 0x12dc5c784b917c6 0x8d42498885118a) (w 0x18b43114be38f22 0x3ebe29f8a4b173e 0x2eb45a185711625 0x1b943058f7b149a))) (q (q (w 0x183c3f288c31bd6 0x1cec80087669627 0x2c4c0a58fd302ba 0x2e3c1a78faf1196) (w 0x1e442498885118a 0x22a4460897317c6 0x18ec26684cb098e 0x21a46ac8fdb1e72)) (q (w 0x2892589c8d1105e 0x36bc6f94a25859a 0x3fa45f1c1e50b36 0x3ebe29e8f209e73) (w 0x3f4e2da852f0c49 0xbfc7e9814b1031 0x1f9c1f385ed059e 0x8d4125823f0e76))))) (q (q (q (q (w 0x20667618a391196 0x8ba7e9c5811685 0x177c09e85a5130e 0x1f9c3058f7b118e) (w 0x206418082fd059e 0x1f9a09ec8c11d86 0xc0417f823f059e 0x356409e81731d86)) (q (w 0x2c4c4b98fdb0926 0x1e4209ec82f11a2 0x4da40bc15f102e 0x287c7b24295852a) (w 0x47431f48199196 0x36c06e4b138c96 0x37624e8ab081b7 0x13cc27a84b31561))) (q (q (w 0x12ce5cf8ddc893b 0x3f967428fdb8b8a 0x30827f4c5eb07d9 0xb9410c500189fa) (w 0x57472e870085cb 0x2fac46487670aa2 0x188c27c84fd0896 0x12e4255853b0f02)) (q (w 0x15c424984b7171e 0x23142ef8b43160e 0x397646388c1110a 0x25cc3c8860b1ef6) (w 0x2044417884d10d2 0x2a6209ec8d1027a 0x400e195832f0ff6 0x9fa802c0670c91)))) (q (q (q (w 0x1a941795007817e 0x1f9446182f38346 0x4f609e900985ea 0x402e2bc85950b89) (w 0x40360b8840909e5 0x167427e85e51f51 0x403e06a87b89f53 0x2c1a808d0050d05)) (q (w 0x59c0974fff9ffe 0x13c2809c791096a 0x404c6ac50159366 0x14a26acc13d11a2) (w 0x86a80bcdb70a06 0x13f46c8501992ca 0xafc16487e6a037 0x407e0698ca4a03b))) (q (q (w 0x15aa625c5e11895 0x2f92810c20d0422 0x16262e285c70b12 0x16245f2c4011bf1) (w 0x408e67182aa9bf3 0x409612d82550fcd 0x33d2813c52f131d 0x33e41528e351baa)) (q (w 0x1e409f50298396 0xa245a6502b81d2 0x3acc3f3502d9abe 0x290c4c18dd8a05f) (w 0x40c64a288be9307 0x36225f1c24917c5 0x362612181f31486 0x15e46c48c890fcd)))))))) (q (q (q (q (q (q (q (w 0x11fc7c75033918a 0xa3414285d90c66 0x290c6ef4f8f909a 0x161c12185c5173e) (w 0x231431e8f8f0fce 0x35645f188cf110a 0x377e2fd88cc9487 0x290e3dc88cf1486)) (q (w 0xa9c23f842b15b1 0x2b6613785e70bb2 0x9243f38b8d1bbe 0x2fb42bc89831b12) (w 0x233c6ac8885118a 0x2eac77c84fea06b 0x38d46ec503784de 0x33b43f381bd2073))) (q (q (w 0x18f481b8fc92052 0x3e8c71b4ced910a 0x33b66768dde9f47 0x233c6ac8a43206a) (w 0x15745534a439196 0x17ec24988a9119a 0x267c26d83d107ba 0x1abc7128c990e42)) (q (w 0xa3414282bd0d52 0x93c7e482f90e76 0xabc46788c1046a 0x72c27f455d9ab2) (w 0xa1463e8bab1cca 0x31f479c8fda98fb 0x2f8c8198885118a 0x233c2ae8ddf1ab2)))) (q (q (q (w 0x72c2808a788abb 0x3a3c56c871903fe 0x9247e48e81171a 0x2fb42bc89831b12) (w 0x35646768885118a 0x21a4521855d119e 0x1e422aec8cb11a2 0x170c5cf861d1bc6)) (q (w 0xafc80e8fc91e72 0x1e424c1cd59110a 0x2e3429f8a43971e 0x22144628fc91802) (w 0x12cc8054a799ab2 0x23142bc8a7917c7 0x16f46174a79910a 0x35644658fc91802))) (q (q (w 0x292c596841c98fb 0x27c42ea8cb104f6 0x291446285df0bae 0x356481488c709fe) (w 0x260c53c8c7d110a 0x1576468855d1196 0x90439d83e71709 0xbe40ef8f8f0fce)) (q (w 0x18f446082af046a 0xf6c7da49839bbe 0x260c3dc84cd1152 0xabc11a82f90c7a) (w 0x3e3c6ef49839182 0x3ec44c74a79919e 0x7cc53c87e703ca 0x260c49581cb045a))))) (q (q (q (q (w 0x2cb66ac863d119e 0x8c40428fb11b21 0x1ee4266892b0396 0x260c6ac863d165a) (w 0x29e43f34983919e 0x1cec26682410f72 0xf6c1f38e491152 0x8d417c892b1f6a)) (q (w 0x29e615788cf1182 0x3614596c0e51339 0x2acc31885cf055a 0x399473f82090a06) (w 0x37cc0e58e35045a 0x37cc4958a791ab2 0x16ac46888691306 0x3bda4c1c8110aba))) (q (q (w 0x221449590291f62 0x29e62d58d591022 0x18cc31884b91a61 0x3bdc28185cf0f22) (w 0x16ac4429029054a 0x29e44958d590396 0x20442ae88d11306 0xbe41ed8b849307)) (q (w 0x8b41e082351152 0x3f4c28081cb1462 0x16040f985690ad6 0x356431e82af203a) (w 0x3c841b4896e8783 0x16ac522896f93e2 0xda45c74a79918e 0x31f64f88f21160e)))) (q (q (q (w 0x6f46af81f31fe5 0x15a2676c231045e 0x357c11485ed1fe2 0x221453a8dd9037a) (w 0x40e2676cced0c7a 0x14042ef8d319abe 0x16ac4428a7919da 0x33b61e08d590c7a)) (q (w 0x361674c8fd31f89 0x15fc76f8b8f1bb5 0x17b429d86310c66 0x72c6c28e371802) (w 0x221446283c119da 0xf066ac85ab1182 0x844676cb431489 0x28244c38f889b0b))) (q (q (w 0x40746c28a450bbe 0x361646384ff1ab2 0x140c52690270b69 0x1cec5a186ad07ce) (w 0x8d47cb821105f2 0x3e5431c4d899ab2 0x140c4c78bbf0c3a 0x72c6c48e651686)) (q (w 0xabc15f901d1b0a 0xda431346399ab2 0x361660085ed0a8a 0x34c62ef8d310c79) (w 0x34c46c4ca45118d 0x16ac6ac888514f2 0x14bc632873a94f3 0x27c47908f970896)))))) (q (q (q (q (q (w 0x34c611a85ab1d32 0x6c46ecc5ed1b81 0x40a46988e371bb7 0xf0431c8a790396) (w 0x20442ae85ab1306 0x21a44608d59110a 0x79459943c191a2 0x18e61378baa8abb)) (q (w 0x2314521498389fa 0x101c0214a43910a 0x15e412f8a4314f3 0x6b40d88b8d17c6) (w 0xf0410a8885118a 0x3f92599c8d10af2 0x34c62bc8885118a 0x75c4c68af51bb9))) (q (q (w 0x15e444288c50a72 0x2f8c10a8d31205e 0x23142bc892b1666 0x2cce46883c1110a) (w 0x3ea25f1c3db0b69 0x18d43198d318afe 0x7145df8791171e 0x13f444288c50fce)) (q (w 0x1162740cd591306 0x136c32683e107ca 0x24e4249899f0c2e 0x7a410c86350d2a) (w 0x160473f8a0d0372 0x220c27e8e810356 0x8e446787e51186 0x2ccc4958ddf1196)))) (q (q (q (w 0xf0446888691182 0x5840a34459919e 0x1ee445484cd01d2 0x2cce02f806100ca) (w 0x267c17c861509b5 0x154438187010d62 0x18c431985710926 0x21342f3863909f2)) (q (w 0xe642bb4e819ab2 0x1a4437e85510aaa 0x19ec38386890046 0x71429284f90c9a) (w 0x230c74087e70a72 0x233c46082930fca 0x3564289884d03d6 0xdd44d443998b56))) (q (q (w 0x1cec64c88a91666 0x22fc12a83d107e6 0x2e3c2558fe70086 0xe642c386350f22) (w 0x7ac6ac8885118a 0xe664678ddf109a 0x14de29b84070b8d 0x1e445c78b870c69)) (q (w 0x15de29b8885118a 0x17d2383c175025d 0x15dc6ef4b338876 0xe6411a82370e76) (w 0xe6649588c9119e 0x15c430a8ccb0c69 0x267c354855105f2 0x1a4434a89390dfa))))) (q (q (q (q (w 0x1bc434481990046 0x172c0f5864d0cf6 0x233c46585130472 0x1f944268d590526) (w 0x24ac1cc8ddf1186 0x21a446784591192 0x8e1e088d11182 0x177c63e8b1d2039)) (q (w 0x1e445228885118a 0x24ca1ccc8c71ab2 0x124c77384dd055e 0xf4411a86351bba) (w 0x23142bc898d1b5e 0x11661cc8535110a 0x2e7459c8fe91bc5 0x148c3f3858716c6))) (q (q (w 0x1e4472e8503166a 0x144c29a8c0108b2 0x213444288c50732 0x29121cccd591182) (w 0x40743c8845998fa 0x231c6ac8885118a 0x15dc2c08cec8aef 0xd742954577918e)) (q (w 0x14ec0e28c0f0d13 0x18d42f68a430fce 0x11ba5c3cd590c62 0x17ac5f581c50d12) (w 0x3004312862b0fce 0x1a2680e8885118a 0x15fc344853b17f5 0x22144628791170e)))) (q (q (q (w 0x6e417246899ab2 0xf6c45483430a56 0xbe43548b851272 0x14ec11c884d055e) (w 0x6e432982e4970f 0xd7426d852b0dd6 0x14ec5c3862b0896 0x160431a84931486)) (q (w 0x230442685770d12 0x8c1cc88cb0472 0xb961e0886911a2 0x400c58384ab0f01) (w 0x1e4452285778bbe 0x221446288c709fe 0x2cd46ec87e68d13 0x144c3c88e5d0a06))) (q (q (w 0x21346ac83990d12 0x2e3c383873a9487 0x112c1ae846f15ba 0xabc312862b0bd6) (w 0x24e44cf86a905f2 0x148c0dc82190d2a 0x230444288c50a4a 0x1c1e1cc88cb0472)) (q (w 0x2314383853b1721 0x16b45d64707910a 0x24e44cf870b0b5e 0x2f8471b45ad8d2a) (w 0x149429785af0e26 0x15c42d682190372 0x1e4472e85030e0e 0x1a242898a430362))))))) (q (q (q (q (q (q (w 0x8e417288c903d6 0x8c30783991196 0x21343f288c30782 0x234443488c11ab2) (w 0xb967d88d368047 0x336c3f3855d1825 0x17ec7d888cd0c72 0x221446282e50afe)) (q (w 0x17ca172c8cf1ab2 0x16045fb863116ae 0x18f426582e50362 0x40ac07488851256) (w 0x366c4bb42e59ab2 0xf06149899a8733 0xe62383ca791721 0xd3c01243998ca6))) (q (q (w 0x1c1c3598b8f1196 0x6642b886ef0c6a 0x1c0c2aa85530bf6 0x144c44288c50d9a) (w 0x9417b8398804b 0x23240f5892b06ea 0x3a442688cf05ca 0x205c454902b1022)) (q (w 0x1cec1e084cb117e 0x1e440ae876702be 0x55c3dc8d590296 0x31f46c440259182) (w 0x23144428d590596 0x14ec236862a85cb 0x3fcc31942f78596 0x71417b8b8f17ee)))) (q (q (q (w 0x356444288c505ca 0x8e41cc871285cb 0x14bc50f85711aca 0xbdc5c78b390c6a) (w 0x23242818a45118e 0xb2c63e82ab05ca 0x3a48158811004a 0x1e443b3873b102e)) (q (w 0x55c0ae815f0f72 0x221446280230296 0x21a44608d59109a 0x1674495402391a2) (w 0xbe41578458804b 0xf6c0128b850f22 0x232c45488c70472 0x16542cf859d1022))) (q (q (w 0xb9644288c50b42 0x204422cc5a51255 0x1ee40ba83c0902f 0x19403587670e76) (w 0x213417c8977056e 0x185c5c289391ab2 0x232c454823907b6 0x205c49585970b46)) (q (w 0x232431d88cf0f22 0x15da30bc8c105ca 0x36243c88885118a 0x8c30b85050b4a) (w 0x38da282c86911a2 0x17b42d685779a72 0x183c31a86330ae2 0x194c2bb45ad8472))))) (q (q (q (q (w 0x37ac29d86eb1802 0x31f42d68493171e 0x2e144af82af0f22 0x232c454823907b6) (w 0x1a2428985970b46 0x185c282881103d6 0x231446182e51192 0x356442688850fca)) (q (w 0x8c46888691182 0x1ee41e0876685cb 0xb940a5815702ba 0x356446080230c76) (w 0x130c7d3402390d2 0x1e456b42e5898e 0x15de0be87908a0b 0x213409090130f71))) (q (q (w 0x16b601188d1117e 0x18d42b88f590919 0x407450a4617893e 0x23142c285871562) (w 0xdd45414817910a 0x290e0de8e369337 0x29e66ac901d1f45 0x18f2541c5ed1c6d)) (q (w 0xb96011884d05ca 0x1d9c4d881790f21 0x22144628531056e 0x2b5e55884f08a63) (w 0x33c1554b8787fe 0x13d25c8c1370372 0x13c206ec4f301ba 0xffc6e98ab10936)))) (q (q (q (w 0x1cec0b880dd81ba 0x126e5c384f287ff 0x1e442b884b50c69 0x233c2d188c70a62) (w 0x2e1e20289b28a63 0x16ca5fdc5971255 0x29344bb8553075a 0x1aa435689390e42)) (q (w 0x18d42b8864505f2 0x23240f585311152 0x20445fd88cb004a 0x21343f288c308b2) (w 0x8c2d6849f05ca 0x9643488cf11a2 0x232a1d6c1831ff9 0x1164408823917f6))) (q (q (w 0x961728869004a 0x17b45e6858b14f1 0x3ffc57286350bd6 0x127c31d85a70b42) (w 0xb9446885ad004a 0x156424644598046 0x16b424f863b0c6a 0x14c601182e511a2)) (q (w 0x1ac03283ff0f71 0x185a1ffc885118a 0xffc4bb86910dfa 0x1a240f585a31152) (w 0x116440885311192 0xb9431d8023109a 0xffe01285ad11a2 0x18bc2dc861b09dd)))))) (q (q (q (q (q (w 0x18ec442881709d6 0x1cec2bb80dc88b3 0x8d422c88cb047a 0x16b424f802507fe) (w 0x21a46ac8885118a 0x2344172863b0046 0x1cec0ac8766804b 0x2214462849b08d6)) (q (w 0x342206ec14b09e2 0xf021ffc473086a 0x18ec7e787b90296 0x3564434802505ca) (w 0x2b4c27880dd07fe 0xb9431d814b0046 0x2342012c02510d2 0x943c880dd896a))) (q (q (w 0x28cc2e140238046 0xb0466a87e6804b 0xbfc6ac80230576 0x93459442e58046) (w 0x86a1e0c2c50a6a 0x24721ffc23700ca 0xaca22cc5ff0c0a 0x24fc26f42b3846e)) (q (w 0x13ae65386828937 0xaac0f481b9042d 0x254c09b80cf05da 0x181448f45318ca6) (w 0x16b60b087a48aef 0x137422983dd1175 0x14e47b245b989b6 0x1916264882c8c2f)))) (q (q (q (w 0x87a344c1750f49 0x33c0f4813712ca 0xa9415382ef0372 0x20c41ee86448d23) (w 0x132439e46458e5e 0x123a40bc0611aa2 0x3c441d94965883e 0x29e64a986c51467)) (q (w 0x2872572c6eb0dc2 0x2b9426f8441087e 0x19144168063143b 0x183439784770992) (w 0x24247ce86de8c8b 0x15aa5e6c6090c0a 0x181441f45838b06 0x174c0174bfb8c1a))) (q (q (w 0x132c3c94c138ba2 0x1147704c998efa 0x3bb4193843b033e 0x332e1658a490c4e) (w 0x8ca66dc2551bf1 0x18144764ced8112 0x18343c24d0984f2 0x34e60bb87a49a6f)) (q (w 0x16e426d84530e99 0x1e8c7318b1a9acb 0x20e429a883c9b13 0x1ce41ed87489b37) (w 0x35f417e4a919522 0x376622989189b5f 0x19d43728afd026d 0x14aa6f1c21b0d26))))) (q (q (q (q (w 0x10dc7764e5d8a7a 0x276413c85769d03 0x5dc3ca457785d6 0x183430488389d33) (w 0x3b861b4846e9073 0x3bde31386250862 0xfec2a0825b0b8d 0x3d66120822e9e73)) (q (w 0x393c3d64f8983de 0x3e3e4d0897e9c9f 0x326e5338c9b0eb5 0x299e5338aa10ebd) (w 0x36606a80d90ea5 0x35c550c06b026d 0x91c0de82309f2b 0x6dc0078f189f2f))) (q (q (w 0x17b416886269e33 0x3e9e06081309f47 0x1e4a7d4cb070502 0x2ec08b4fb18992) (w 0x27c42f582811476 0x3e8c02482d915ce 0x315c40d87dc9f6b 0x3dfc5fd88390bbe)) (q (w 0x3f162bb844b1f46 0x1f727e4c5df0f01 0x2d0a7dacfa31f6a 0x3ed2686cb071a1a) (w 0x316c43c4fb59efe 0x19bc370860509b6 0x5d439980611872 0x1ec441387890296)))) (q (q (q (w 0x124c11b8de298b7 0x2c1c3978ae903d2 0x99c0a5817505da 0x18345fd87ad0f0a) (w 0x13341338fc518b6 0x18344194ae98aee 0x2ba61758ae918b7 0x3c623a0c7410c8d)) (q (w 0xbb428181f5166a 0x18145e6890915c6 0x2924523863b0c12 0x378e13582790596) (w 0x1712574c2eb15d2 0x18143d04fc58b0e 0x2e3c3ef83349fb7 0x3f9e14b821c9fcb))) (q (q (w 0x295a7f4c1d717b1 0x194435481370532 0x7a410d86951272 0x8dc0a5882f05da) (w 0x3fac4654ff180c2 0x2e3c31a85711fee 0x1c4c52288c705ee 0xb2c13c826b0a62)) (q (w 0x8dc03088d11fe2 0x99c0a581750e76 0x1ee43c88885118a 0x2ba44608869099a) (w 0x3fae4b88ae985d6 0x1ac429882af14ad 0x15e44894ff1846e 0x9e422c4ffd9232)))))))))) (q (q (q (q (q (q (w 0xbac5748feb1fff 0x400e0ba87949fd7 0x25ca809c1750f21 0x17ec7d5502795d2) (w 0x2ba47f5902b919e 0x3ea41754ae9a04e 0x6347d4c4ab1806 0x409e4ee8b069fd7)) (q (w 0x112c23688131102 0x143c31289f10a5e 0x20f2817c5df0ae2 0x18942a0902f0c1a) (w 0x317c7da87dd021e 0x5d40a585df04e6 0x81c176410f8a1e 0x37042f68281001a))) (q (q (w 0x180c35f428198be 0x40d667f90338dbe 0x2c1888011002a 0x16142c38fb517d6) (w 0x5d408785030502 0x43e287863b0aee 0x2fac18b8c2117f5 0x43c2c0857f1f6a)) (q (w 0x15dc26781750a1e 0x175418b8bea821f 0x3ed65a18bfa8503 0x15dc2678feb021e) (w 0x170a087c2eb15d2 0x40de31d854104b6 0x15a27abc8fb1ead 0x40ee31d8eb51e32)))) (q (q (q (w 0x2faa087c10f18b5 0x1e0427f83170afe 0x2b9c79084650a7a 0x177c13987dd05b2) (w 0x317c5fd903d8a1e 0x3d467a884dca07f 0x18d4176849303d2 0x346668c86eaa083)) (q (w 0x40fc7da50438372 0x132c2bb8fb585d6 0x12cc2c4410f821e 0xbb458e820d0bd6) (w 0x40da259c63b18be 0x158410350379fea 0x1c5462f848f00b2 0x12ac31982eb0c6a))) (q (q (w 0x2e144af503f85da 0x123a822c23907b6 0x25c238ac6330e2a 0x1584346410f821e) (w 0x18d4543848f00b2 0xbb42558633160e 0x411e30288b88d1b 0x4126165814b205e)) (q (w 0x22dc81b84b31d91 0xb2c52388812092 0x2c9e11c8b26a093 0x8e459385310e25) (w 0x2a1c247504b80d6 0x1642c78dc1094e 0x2c4482586ed0402 0xbac13c826b0fba))))) (q (q (q (q (w 0xb2c5248a4705da 0x40bc3e3504d8ae2 0x181462f904d0f8a 0x44819502f8596) (w 0x140c5889037162e 0xbac13c826b0fba 0x412481785790b0e 0x2924523814b0c76)) (q (w 0x33d2824c2670596 0x45c75b80eb03ea 0xcd4315804b0a86 0x41361658a4717d6) (w 0x33482680111799 0xbac253843705da 0x1a3431a86311686 0x413661782cb1492))) (q (q (w 0x413e31d838b0ad5 0x3c828c19b0549 0x412482650538012 0xbac13c8a04a093) (w 0xbaa824d04920ab 0x63482490579a12 0x43c1658a490d1a 0x41265748577099e)) (q (w 0x2a443968d1909bd 0x18ac225846d1e3a 0x99c31d81d703ba 0x137282cc1b90596) (w 0x12cc548872d1a32 0x17ac24984bd064a 0x3adc62f89870c6a 0x99c17681e920b2)))) (q (q (q (w 0x34660dc82cb148e 0x416643380650e65 0x170a684cd191a11 0x342415545c39fea) (w 0x132c09d8169054e 0x52c165904902c2 0x3426087857715d2 0x3b6268ccfff054d)) (q (w 0x1f7413c8ff598be 0x270a7ffc9bf05d6 0x41261988333097a 0x416e16382bd1ffd) (w 0x2ba4267813b1a32 0x3466684810f0aee 0x80435d904b0dd9 0x412e76c857118ba))) (q (q (w 0x41764ee84070149 0x16438a825b00aa 0x412c2bc82070022 0x317c0248b110f1e) (w 0x9e41358ed91ffe 0x99c4df82ed05d6 0x417e524903f0996 0x417a348c06b0d21)) (q (w 0x2ba43c485770296 0x15dc684903f031a 0x41860878d190996 0x6c4831c1ab1ffd) (w 0x1c5412d905ca0cb 0x80402c805518ba 0x1fb4175827905da 0x23947a080491622)))))) (q (q (q (w 0x40c14848e5911a 0x23941358f6f054e 0x43c8308a4920ca 0x15dc684903f031a) (w 0x342482d8d190996 0x3172087c577021e 0x37aa472c2ed0402 0x37aa373cb270dce)) (q (w 0x2342684c3db18c6 0x8e46844d19821e 0x418621d8a3aa0bb 0x99c548872d1ea1) (w 0x17141d2840a9ea3 0xf744d15067973e 0x41a64d0895e9347 0x3c641774deb9bd6))) (w 0x872836c7dd20d7 0x194c4a98a57052a 0x14ac2370d62 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,252565762575990229080561827846),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1188999232510689289),(16,479173073410974450647488144716274939863054),(17,12886425686),(18,41875732783975197844542025782923755692),(23,9187577560622870315190),(33,1085497268072218825),(40,109412682498185),(70,4827763193918320733557128191672454),(78,7711639835105849180297),(98,99516541018259),(106,100065758928919),(108,6715326495140123959319),(109,14351864157160289329175),(110,123709890469974),(113,716156463526002742),(121,100066162573463),(123,71939794188743398680805580),(126,47525417885100442990887960881211252750),(134,8117544775266906382489),(135,554664542298685871834401022039),(153,990891434562527385),(158,123157786050646),(201,80273610948643),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,26911473698),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(221,1324114369164140550),(227,5111756551216299013700069774164103),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(246,91284894117785883143168038),(257,837765199746654346),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(306,1080969475564880016),(307,1425454),(312,12550840467),(319,837769598330101906),(320,616567893005260429128409645209),(321,1089973376486105234),(330,1072075721095061590671534202894),(345,96718529974000387191210001),(366,1116998273120780461),(367,9150454355355659141272),(370,102265319989334),(372,102816284008587),(377,6711410722),(379,1121523314298642585),(386,1085473625417711761),(400,14499591248083033849922),(413,100949106403997718168330257),(415,12027736546106405347334),(416,12027736550504451858438),(421,113263121064070),(422,4665506392969185958954794556178566),(443,1486246157188956235),(448,76473524235187893671886987),(454,1053962173398221003),(455,981897982156300426),(456,8634076146023964197002),(457,1053962173263995018),(460,1072104436920664117441204715567),(470,68917073752787108832157841),(480,616566985941803192001534238888),(483,936862535504150670),(484,1085495067505451184),(502,8892357580805304344770),(504,8412728724089973891266),(507,1085491219147604103),(511,11142189240628413808657),(513,8892357587952331268290),(526,119860996235410),(527,133055135768722),(528,133055538421906),(555,1117015863091470423),(556,16644980823),(568,136354476007576),(570,819754099772031030),(579,1067475172176052429),(580,8191340772508183404746),(588,30226576990133590396829762),(589,29319698112917294823948302),(590,616563056637872157411526312093),(601,626472924403031016616693817517),(629,3689758678594166710278),(637,123705729622155),(639,15705358563),(640,16242229475),(641,16242262243),(642,1013431973694398609),(664,8782746403573205452594514596454414),(665,1621361843598311496),(667,8892402627246401388689),(674,1080992019110232232),(675,74962293209714411527602344),(676,1117024664621220008),(680,13355929156955920621615),(686,8781690634856899731625),(694,1090000867967975594),(698,32947139744653367101161538),(699,16912965719),(705,8781708637711677890730),(708,5050916750347700426100897631043757),(710,76171182126831493394571434),(711,1080994218401956012),(712,623997044324487282064988283088),(713,1135039063399170220),(726,138549270929561),(731,9335174030106943537182),(732,871584748658219278653379051537),(735,1139534415615213598),(737,42041886283448312328655001664921870489),(759,75264672202539662455619765),(760,76473598022154291630325941),(761,1117027414004564148),(762,1117027414004367540),(763,1135041812513849524),(764,1135043461982617780),(779,8892371088853192482961),(796,1139544311555612853),(799,1751936541212688390),(800,71939757272735053362872459),(801,1769950939722170374),(802,552187452925166918061095387167),(803,6711361570),(804,1823994135250616326),(805,26039058466),(806,27448344610),(807,3023169),(808,3514655),(809,3547439),(810,71939277558301695017074823),(812,3285257),(814,3318029),(815,3350797),(816,3481873),(817,3514641),(818,3547409),(820,3449113),(821,3547417),(822,3186971),(823,3383583),(827,9187573042176412975271),(828,1950141653927059470),(829,26374602786),(830,26643038242),(831,8744693534779314937998),(832,3186983),(833,27112800290),(834,12550791341),(835,3186987),(836,138549270880401),(838,76473745555575583299313810),(839,1860089453662822414),(840,463045192032744510899540459551),(841,3481903),(843,1364652816480206896),(849,1058448728514674830),(851,80273610948675),(856,3547457),(857,3318087),(858,14315123807345938333762),(859,14942313105852063088706),(860,80273610948709),(861,711649014735487006),(862,15052993570294320398402),(863,1035908187906162790),(866,3383631),(868,3481935),(869,3514703),(872,3383639),(873,3449175),(874,3383643),(875,3416411),(878,1085496717980950733),(879,1089951383434608754),(883,279807093454708262015361998880),(884,15772401871),(886,1080944184179867760),(889,1008893187613794337),(890,1139547611097211064),(893,1053944579265749130),(894,3416427),(895,32342381650910976496230442),(899,626470506366937860168909824145),(900,85771705991302),(902,1094503914618151085),(903,1116972981198831736),(906,9335169514965598552243),(907,3449209),(908,1058442130840871051),(909,67103057766501668680491147),(910,8781663602815117344928),(911,139103120875733),(912,3383659),(917,129207717552333),(918,8855301942176215605295),(928,79168729792528),(939,684627416971264024),(960,1099011914909565140),(961,2974049),(980,837771247530205330),(981,3724635548803174591655555377533704620600590366),(998,999912927401263243),(1000,819735405792378934),(1002,837749804301860922),(1004,864771402066083904),(1006,1026919683100868776),(1007,139104395952333),(1009,927821796849270862),(1011,98967590600790),(1013,981864992377716826),(1014,1008886590141939808),(1015,819738705199775887),(1016,64080595611984007657504902),(1017,71939572755747023785402562),(1019,139104530170069),(1021,133605831188693),(1023,133605831123122),(1025,138550546104488),(1027,1661881594719895584),(1030,8412715217139382436040),(1033,34156139369260888915304480),(1034,1121530462130856089),(1035,67403444263210696227151887),(1036,75263270015770438407077974),(1037,139104597008557),(1038,120407261962382),(1040,73451025250241279394693320),(1052,15436529751),(1066,837768498281513018),(1096,16175128798),(1101,589330189051624734467613622470),(1138,626472622208523624510198743179),(1151,1116991675178483832),(1169,8264925050529462878257),(1170,200118431989836),(1171,12322934001327489499206),(1172,1026942225639678146),(1173,2031846),(1174,1445681871819456526),(1175,9150666047626010296409),(1176,1117012566838853752),(1177,1589806406348177440),(1178,19647110820264355939139598),(1179,1094503917638443206),(1180,3383599),(1181,12986944725439260139551),(1182,1292586425275514912),(1183,1589788262728384526),(1184,3689727158896883679266),(1185,1080983769819889776),(1186,102260688994335),(1187,130857723322563),(1188,614090803816416130059610947782),(1189,8412728727937257570461),(1190,34156139382775536758947882),(1191,8412670175645416308881),(1192,990879889489076371),(1193,3547423),(1194,111526358554691710335696904),(1195,1531947),(1196,1360189895024697358),(1197,828762948495417479),(1198,34156139261147557071765518),(1199,11806425149669892284448),(1200,122056462155809),(1201,16308986003),(1202,8929215044004196466834),(1203,1008926173902405691),(1204,1117012564959494203),(1205,12987016787981636935697),(1206,1884281),(1207,76473745663680668939780273),(1208,16644489303),(1209,2031798),(1210,16644882614),(1211,11142315338119512449038),(1212,747772005199160331514836926478),(1213,8855364996965891448886),(1214,88521357598806),(1215,12987232994850826362960),(1216,1094481374629412998),(1217,9335147005214604058805),(1218,837771247731761298),(1219,139104596893867),(1220,1013431426891644992),(1221,995401077208334400),(1222,1139543212648366288),(1223,8781695141208057634991),(1224,9187564043226314105007),(1225,1139547611231568050),(1226,869297544836251801),(1227,8302034746649273950361),(1228,1121530463808848073),(1229,109411771653779054783848495),(1230,80273610948694),(1231,3514721),(1232,2892097),(1233,11843246595068223815697),(1234,1085473625417785504),(1235,8892344075504450085024),(1236,24181431311148993462222862),(1237,29319845736440270149992480),(1238,138548264124550),(1239,68917073748282960456048834),(1240,76472970819346635487969433),(1241,9335079445721964413122),(1242,1139531664957218976),(1243,76473081513328474905501895),(1244,8781690611216795689130),(1245,7464553180166371115669546833674257),(1246,1445681871819423758),(1247,2072805),(1248,113812541137055),(1249,16980418780),(1250,16913465431),(1251,2064632),(1252,8486326530506415587462),(1253,136353267761230),(1254,12886392896),(1255,10603651102),(1256,12215107614),(1257,1950085030084919310),(1258,8781442908839042203787),(1259,106114617548960),(1260,16912924759),(1261,1040432131183337622),(1262,9335079443522806939842),(1263,4427668968992734986264),(1264,16644833376),(1265,1135013221050490926),(1266,8781582520977380950175),(1267,16644522042),(1268,16644292638),(1269,136351656951838),(1270,999895335282401419),(1271,999887088878035091),(1272,1139547611231617208),(1273,869297544769192109),(1274,2892079),(1275,1589797059895279630),(1276,240188175866910160218164035598),(1277,7084265876919165763648),(1278,8929287105995609694383),(1279,136355683762240),(1280,136352328237120),(1281,136354475016247),(1282,16241918016),(1283,132504104665263),(1284,1139547611231699122),(1285,111230030526305587991805976),(1286,1094504467595583658),(1287,15973753039),(1288,34155733468823776722681870),(1289,29319698112943135964528654),(1290,626472924403017505269532344504),(1291,1135044010932306022),(1292,1139547611231748312),(1293,2744607),(1294,29319661219454985995280398),(1295,1121524407836917846),(1296,9335137999662871871633),(1297,132504104575136),(1298,123708011618457),(1299,123708011634841),(1300,126457260597382),(1301,76171219038350535755956428),(1302,2031845),(1303,1044962120432017583),(1304,1040432130981970062),(1305,827030387648830269847115128846),(1306,130857387450534),(1307,12550791307),(1308,139104932995265),(1309,116560246309013),(1310,138555110088899),(1311,8781492448984833450123),(1312,14508844000472858901004302),(1313,73146875104243433854066857),(1314,1982567),(1315,16711983288),(1316,842274297670213779),(1317,1085498366644265136),(1318,3481969),(1319,1080987070167130256),(1320,8855301943827295961232),(1321,8523395675534191083655),(1322,9150454355355390812312),(1323,11806208971939372072977),(1324,6494024117452704669832),(1325,7084382987553988771984),(1326,14899962051),(1327,76171219038350535755694252),(1328,12550873269),(1329,450396248902615046),(1330,12550594707),(1331,1116998270905163831),(1332,132504104665257),(1333,9150422825756194070571),(1334,5111783787106199801156788100366530),(1335,932333094467453063),(1336,71939757236704607076925582),(1337,596759038729692485308101558416),(1338,1071985919098216587),(1339,1139532216458133582),(1340,1072180898822108328753438646286),(1341,1008894837888589920),(1342,999899733328912537),(1343,139102986346675),(1344,1071952929991499918),(1345,626472924550667999259517182118),(1346,139104597278829),(1347,134706416476306),(1348,132504104657065),(1349,8892330556458223648903),(1350,16980344941),(1351,9187564045973885362352),(1352,1080977169931051089),(1353,123708011438230),(1354,1085491220020134095),(1355,8006823787225169526929),(1356,76473745596115677668245698),(1357,71939646493174924548374592),(1358,1080959577744744497),(1359,1080943079768596527),(1360,10551893420373096783894),(1361,8412728729038447247554),(1362,8412710712439907877058),(1363,936862535503962271),(1364,8191291231262544814215),(1365,41377150591096116714399758262404849809),(1366,8855301946026721869968),(1367,8302034753246813479069),(1368,9187505493132019597506),(1369,1116998273120706712),(1370,7084387452663326171179),(1371,9298280542513911234761),(1372,1013431425078870080),(1373,7084382990303103352984),(1374,75264635363109006095352008),(1375,1121515066820534441),(1376,1058442130840731787),(1377,999899733328912531),(1378,999887088877969547),(1379,1022417731398590602),(1380,9298280542513307254996),(1381,1094477526070509718),(1382,1013431976446238880),(1383,9150598492535645274264),(1384,136902151168160),(1385,1013431976714641568),(1386,9335115473968959127704),(1387,616563056637872164009267445920),(1388,76473524212669343430271157),(1389,119310837670022),(1390,12987016787981636993041),(1391,16308986039),(1392,1013431975707648145),(1393,15772115083),(1394,106690913674791253176475662),(1395,136905573990569),(1396,554664542852110719191522484377),(1397,869295345343209638),(1398,12986944725439192760337),(1399,1094498968359362743),(1400,828762948898046099),(1401,8302034753246612430993),(1402,1071983718934585510),(1403,139102986576077),(1404,9187564047074940551344),(1405,68917073730263064254103705),(1406,12986944727638752886807),(1407,106115221397657),(1408,8412728726838417309849),(1409,932341341543014542),(1410,4827763193918320733557128795766928),(1411,139104933011676),(1412,9187577559523492823249),(1413,716156463458951307),(1414,1589814654229102662),(1415,29319698112943136233275424),(1416,100616656593031),(1417,3689646084755191750662),(1418,1094475876803010707),(1419,8892402627248079167657),(1420,869295894494970001),(1421,12987052816778589241376),(1422,139104597450925),(1423,106115154313369),(1424,8781650092566125297799),(1425,1049444827861950624),(1426,139102986543307),(1427,111225344855148633803726895),(1428,8486331036855090659496),(1429,950360688727310483),(1430,6752197464743073595478),(1431,1067476821644869837),(1432,9187550532427432263849),(1433,1117027414004105365),(1434,9187550532427431993513),(1435,1121529913046130869),(1436,71939646596776409689555138),(1437,8781690634858376061063),(1438,1121530463808970968),(1439,71939277558301698171396231),(1440,73450729886136926427553966),(1441,139104933011692),(1442,1139547611231781084),(1443,1058472916629209118),(1444,1139544312226996437),(1445,581901340111485294469973606594),(1446,5111783787408652626005323712725159),(1447,1121529911972389045),(1448,9335174029561080512725),(1449,8892402629995448893585),(1450,1121530461929537689),(1451,601710194387062244390360170690),(1452,1139544312227045589),(1453,1013431976244936864),(1454,589330491467565092710152233102),(1455,1585388571379564624),(1456,999897534305656979),(1457,1121528814205984976),(1458,101167352135815),(1459,1121530462130938039),(1460,828762948696940713),(1461,616567590700032066023480500418),(1462,1094496770007458005),(1463,76171292834334579537576138),(1464,297137347494842347175700660290),(1465,8191075032088662122631),(1466,15503966415),(1467,15772426447),(1468,8892402629447505019053),(1469,76473745654662473629475025),(1470,34155991687204313848217632),(1471,106115154288793),(1472,16980541533),(1473,8781713157805590683853),(1474,97025631585535377879203872),(1475,76472970819354333076275345),(1476,71939757254709658328088714),(1477,9335124487766491807949),(1478,139104396075228),(1479,9335079443521531822237),(1480,86444985328445285539766286),(1481,24495554594),(1482,8929264565456209174663),(1483,8892402627248079315142),(1484,16443203765),(1485,132504104468625),(1486,1085498367919333575),(1487,1085498367919333552),(1488,8892402627796627103889),(1489,623996742166823858302160109778),(1490,1085496717980573866),(1491,1094504467595583690),(1492,10738704477),(1493,1139544311555596466),(1494,4427691511732970782754),(1495,139104597450987),(1496,9187564047074940698790),(1497,139102919065757),(1498,1139540463063883979),(1499,76473339803783100890865883),(1500,12550856885),(1501,8191075032088863449223),(1502,15772475614),(1503,1071983720075436198),(1504,1139543212648243401),(1505,596756016009306079611418329248),(1506,15772115117),(1507,76171219020334487710736585),(1508,1067475172243235021),(1509,70730351792736862132076682),(1510,73146801312747044432068695),(1511,1094477526137757862),(1512,534854176828936409132123234440),(1513,8412710713539151020189),(1514,136902150979737),(1515,136902151168176),(1516,71939646596776408078729384),(1517,1139544862318362829),(1518,616566986015765833424005963970),(1519,8781690634858376126599),(1520,1950160347839463456),(1521,13577312602189237706800),(1522,8892357580805304238225),(1523,1121523315976560841),(1524,1121530463204548777),(1525,9187505488733100589209),(1526,16175161566),(1527,1121502421899804825),(1528,76171514204269013838307544),(1529,623997044361412295409798979800),(1530,67707520608741791562473503),(1531,139103993299117),(1532,1121523865061171353),(1533,16241836119),(1534,139102986543277),(1535,616566986126441793166587314370),(1536,1139547610493149365),(1537,139104932823221),(1538,68915893003520062491336849),(1539,842273746773524627),(1540,1121529912375042229),(1541,1121515068766740661),(1542,1121523865061089449),(1543,1121523315305275561),(1544,9335174030111171870889),(1545,9187573052623585460403),(1546,7084346957107501006992),(1547,120960574972061),(1548,75264229494205337832972438),(1549,14765236257),(1550,119310837670039),(1551,87971600719887),(1552,9335174031210683580598),(1553,616566985868164856487181926553),(1554,1094498968963268755),(1555,1071985919098724522),(1556,626472924476854024459007885506),(1557,9187564044322335940742),(1558,76473745672681269380055234),(1559,139104932954293),(1560,1589832798117167152),(1561,68916963058801972491075741),(1562,1026942225639629000),(1563,12953518113),(1564,10551929453568162258958),(1565,139104597270685),(1566,106115221397649),(1567,1071983718196101225),(1568,71939757236698559762514059),(1569,1121529913046376658),(1570,1094496769940209811),(1571,76171219038350535755956427),(1572,75264598438093461590319316),(1573,1121529913046425813),(1574,76473450479740094625972418),(1575,106114684543133),(1576,133603213525139),(1577,8781695141206782566535),(1578,564568668182831995553506893969),(1579,1121523315305160857),(1580,1121530463137489065),(1581,123157516910679),(1582,76473708765688922161709228),(1583,15906332845),(1584,15973703887),(1585,1589832797848731696),(1586,34155991763778151360233489),(1587,71939277558301698372518023),(1588,990909026748571801),(1589,120956816359457),(1590,106114214789273),(1591,10551929440923711381518),(1592,1139547609419415733),(1593,74055303647563062036398239),(1594,626472924513747514806054297794),(1595,626472923923402159352547131552),(1596,1139544861915709645),(1597,139104530170037),(1598,76473745663674069454094493),(1599,4888650044064862661540323073261762),(1600,75264044999737504878420162),(1601,1121523315305357481),(1602,626472924403076050965243756749),(1603,139104596926637),(1604,139104060121269),(1605,12953518129),(1606,1135041812513890484),(1607,76171514204269013099806900),(1608,34156139337730741036646417),(1609,1657452763560935472),(1610,614091710584585833374241325254),(1611,116009685147786),(1612,122606016217118),(1613,1116992773347090489),(1614,1945608371512672288),(1615,7158106907954941935754),(1616,8966189605742276329642),(1617,71939277558301698439897227),(1618,15089733922307694649350),(1619,14942272563556993196038),(1620,8412728729037172129949),(1621,133603213615274),(1622,106114214731921),(1623,837769592356388895),(1624,133605831155925),(1625,8781442908838572466311),(1626,15772115119),(1627,1094503917571219669),(1628,8892402596458196713614),(1629,71939277553795349765021835),(1630,119861331779730),(1631,15200554014284406333471),(1632,981886985562406943),(1633,71939720181062681064751242),(1634,8892402596457726746766),(1635,8781695141208057569449),(1636,123705729720462),(1637,5111783779548679231942298262708362),(1638,119861331779735),(1639,4827792908710909820252891741536394),(1640,71939757254718455763255434),(1641,106115020095641),(1642,106114483224721),(1643,128106460790951),(1644,7637771781922016583734),(1645,616566986126428274669580034193),(1646,14631223386),(1647,1040428282691272873),(1648,869296444452053046),(1649,1360178899908419598),(1650,1950150451093954574),(1651,1657454962584191024),(1652,16175055055),(1653,999905782454812831),(1654,8781582520427289559175),(1655,1589864679927570446),(1656,34155991687194967395319822),(1657,1139533865859899488),(1658,873796744135131270),(1659,8966135548799832473746),(1660,1040432681274695830),(1661,71938244391981243870298246),(1662,8892402627794479456427),(1663,71939609680754869359984774),(1664,8043465016613079097377),(1665,65288783381671362860073107),(1666,1860111447855022122),(1667,8781690629910171271334),(1668,34155991763780352463994912),(1669,71939498968770178855747726),(1670,76473745663671872041681052),(1671,9335151502766045298844),(1672,1121523862913589427),(1673,75264561540079722029277330),(1674,6862837375892594237487),(1675,15369437304),(1676,623989487873842728601872769177),(1677,126456722808896),(1678,132504104665261),(1679,72846451619420630209118346),(1680,12550529163),(1681,1053944579064422543),(1682,1071983720074961031),(1683,1139531115805270173),(1684,824246153117778006),(1685,1089993170312839314),(1686,100065759912075),(1687,1008912430208901216),(1688,5132056293794110810345937164583078),(1689,7158165463547197513866),(1690,8117522254519789093010),(1691,12215091287),(1692,138551418429593),(1693,106115221495975),(1694,564568668182813988304104718493),(1695,1040445877024710791),(1696,1040450824827379878),(1697,1139534415615705178),(1698,71335035883305434088595595),(1699,126458401448070),(1700,9187564047075276095689),(1701,1121528814205788361),(1702,15436611648),(1703,16108011632),(1704,927828394320977935),(1705,12322888959833724805134),(1706,13577312602188029493265),(1707,1008911880251637793),(1708,12483739734),(1709,2064487),(1710,1135012666797334575),(1711,9187577558973266985127),(1712,594281647051044256415279153184),(1713,12322934001327489499150),(1714,871584748658430950584980529184),(1715,7600923336362504347663),(1716,8929021365024385925136),(1717,8929034874177625145458),(1718,71939498851661743459262606),(1719,564559297937638673671957897362),(1720,9298276039463032750258),(1721,8191142586633432514695),(1722,55012618834602977764950150),(1723,71939498793112749145948328),(1724,12550774923),(1725,810742502202261534),(1726,12550807725),(1727,1139547061408850093),(1728,864790096045736000),(1729,58035339234529919429312576),(1730,626472924366146514227314466984),(1731,7084337941660231131200),(1732,871584748658485019619367772192),(1733,72844938756707060769087634),(1734,864779649812734016),(1735,69823103782471361639809159),(1736,8781690634858308878470),(1737,8966189605742276296870),(1738,8966189605742343676070),(1739,1071958427885191337),(1740,999886538719502471),(1741,9187527987483609186358),(1742,121510666330258),(1743,71937949244090909535092874),(1744,1139539913509036205),(1745,837758052048511034),(1746,460566591502090736751757869194),(1747,596759038582136557562832109744),(1748,1085494518353567920),(1749,869294794446463030),(1750,1860030631871332366),(1751,106115422945453),(1752,12322906976431257542726),(1753,12322906976431257542670),(1754,101716973584541),(1755,1058473471284658342),(1756,549707643542602087922421284998),(1757,999901932352168075),(1758,16175194339),(1759,123705796845710),(1760,1139544862251368620),(1761,1071983720075149417),(1762,720663361822548110),(1763,99516541018265),(1764,1121502421899878560),(1765,1013432525933666450),(1766,36574175493945280184918033),(1767,8781690634856295686279),(1768,8781442908838773792903),(1769,8412728724089973784721),(1770,1071953480082710663),(1771,1004399485672153223),(1772,9150665986049667965015),(1773,1139547611030438069),(1774,9335115476167445512386),(1775,16241336406),(1776,1085496717980590253),(1777,75263860361141288231444567),(1778,8265100726655300206736),(1779,1067475718978773158),(1780,101715430023198),(1781,279803768724178326555694850080),(1782,1013431425616298014),(1783,16308986037),(1784,589330187723269991831885406374),(1785,8781704123665549222057),(1786,134705611301043),(1787,65289410570967669760229521),(1788,5050916750347700426093199841665169),(1789,1139543208487010334),(1790,133051510874142),(1791,344406467860582930799628387324907956338844),(1792,1121528814205984944),(1793,131957033476281),(1794,1094503917571219657),(1795,136902151110825),(1796,596756016009306079611686912194),(1797,1139547609419653289),(1798,15436333086),(1799,9187550532427431927977),(1800,5030631864864080928426838770172072),(1801,8043735295270669844679),(1802,8043708269824413597895),(1803,129203220455454),(1804,4888650044971741538728028323463344),(1805,76171514199768713148104873),(1806,1121502422369714342),(1807,1076488417939357864),(1808,106115154485408),(1809,1121523865061171383),(1810,136354475475033),(1811,869295345208991904),(1812,134704335896755),(1813,1080981022584717456),(1814,927825092632322126),(1815,1103483076057931942),(1816,8929233021562488823895),(1817,106115221545133),(1818,1071953480082833547),(1819,8929061902373466046630),(1820,15772401839),(1821,106115221414041),(1822,596756016009306069164849627289),(1823,1071984816164249742),(1824,616555801939071663091001532552),(1825,1044958271201542233),(1826,136904567423128),(1827,873801143792361606),(1828,15503966383),(1829,7121262966551994310710),(1830,106114617442449),(1831,7600878300365559554063),(1832,1139532216457936950),(1833,123159866613912),(1834,106115020071065),(1835,15772377295),(1836,8744765612167649624208),(1837,71939757263726204841115790),(1838,9187550532425552830630),(1839,106115154485424),(1840,1135020365459497041),(1841,927827294809759825),(1842,71939831077705953421156518),(1843,4929100957977402469016370397888576),(1844,828762948898119827),(1845,981899631557959818),(1846,8781708650907428405454),(1847,1071985919300157646),(1848,599232499111751435999570624679),(1849,132507124932784),(1850,75264635363083714307678375),(1851,1094475325906346131),(1852,601696894284332867983982583872),(1853,589328980125755559897210118278),(1854,75264635363083714307678358),(1855,74962256325246109491724454),(1856,9298262516566905512115),(1857,1013410532211024019),(1858,73450951463264431780536494),(1859,106115221414045),(1860,1103480874954039442),(1861,8929296117045168758982),(1862,73146875104243433854083241),(1863,58639691477383589835980938),(1864,589318098354388868700751118474),(1865,8265069165717538734161),(1866,7637740263321761865758),(1867,9187523484988258820246),(1868,1008912430208852064),(1869,76171182144862937689759914),(1870,39549157744366023161490262293113553030),(1871,1116998822809297016),(1872,9150611980242568675448),(1873,1121529913717293120),(1874,15033327712),(1875,16242180192),(1876,13355924648408021327914),(1877,123709823869130),(1878,1121528811319910573),(1879,72846562340433964538658987),(1880,139104395952301),(1881,9335169527061702672557),(1882,124806650757288),(1883,8412557571359201657000),(1884,564559297457987292910505246854),(1885,8412526040113757872262),(1886,1135041812513841332),(1887,8929151952371149840465),(1888,106115221545129),(1889,136902151102633),(1890,15101190319),(1891,120410617798858),(1892,1026923531660001448),(1893,8412584595156257611921),(1894,8892402596457995296913),(1895,133603213631658),(1896,896317493198766215),(1897,1094477526137757831),(1898,68915671629080378624761991),(1899,102816619511955),(1900,1139547061408858292),(1901,72544293987533062103777452),(1902,107212988104734),(1903,1139547609755197624),(1904,1049461873043996824),(1905,594283158688024219005331275946),(1906,101167351849095),(1907,136903225057464),(1908,7674777890850203615367),(1909,75263934283211826116313222),(1910,9298262511619103187123),(1911,8781474434036232470663),(1912,1058470170803429546),(1913,76473708765688922161709233),(1914,5829819707764255350814),(1915,9187577550176569983128),(1916,1040432681274720431),(1917,69823878640316744065187990),(1918,71939609680759267473563782),(1919,41376846236096518360437497175026581638),(1920,623997044361371742119478616244),(1921,5111783787408689352836095596200105),(1922,9298280542513306992820),(1923,15503990991),(1924,1121521114201645228),(1925,1004423126850265222),(1926,6752224486891466080280),(1927,810742502202212376),(1928,10551929462364255281166),(1929,8523413698176957669511),(1930,26216800788927012968970154280804049089308794167310),(1931,824254950418882710),(1932,1026919682631098536),(1933,927840490828922958),(1934,5132046388762454735791372732072080),(1935,2821383229564073103070386889935254113242955944),(1936,1139547611231748280),(1937,126456051949622),(1938,828762948898177171),(1939,37222319125058001803680351685369217159),(1940,119857236893727),(1941,616566986126441793164238241960),(1942,8929151935873978343439),(1943,75264524642109965081100456),(1944,1139543212648317098),(1945,16242229430),(1946,1089990964241981471),(1947,1089990969074270239),(1948,9187564047073329619089),(1949,15436316787),(1950,8633913996085943459883),(1951,1026919682631073948),(1952,1008905284121591904),(1953,133051108499480),(1954,86871888322619),(1955,102265185861723),(1956,837756402310529047),(1957,1139534415615557826),(1958,1008885483583037465),(1959,564555065922452710034360025104),(1960,39881018525347397103059999845098192910),(1961,1035926881885814886),(1962,9335079445721964413084),(1963,1089970077414260850),(1964,8781438404139701903502),(1965,70727990267133884027461647),(1966,1008912431752405088),(1967,8265010640911474581563),(1968,1053929181337575483),(1969,1085495069049110694),(1970,1085495067438088337),(1971,13023757126250176700438),(1972,106114684543121),(1973,999887088877953159),(1974,1008926169741352991),(1975,134705208270944),(1976,8265069139324829949967),(1977,23878056036510077672480790),(1978,8265145761544679153695),(1979,1008912431752355936),(1980,19647110815760756311769105),(1981,1982519),(1982,75263934179643328942039193),(1983,16711983320),(1984,8855301948225745174700),(1985,1013431426757107798),(1986,837769598330101899),(1987,594274090083935937877033230478),(1988,8781492448434943303822),(1989,71938207552557735208149165),(1990,1099011913835569335),(1991,11843534862280834162768),(1992,8744797145060078903469),(1993,14765260886),(1994,86441406191725022686732313),(1995,8781474434036165386382),(1996,8781708649257690808459),(1997,828762947891437703),(1998,1040432681274515591),(1999,1013406134097387665),(2000,614090803816416128956676489358),(2001,1139547609419391129),(2002,119852539273247),(2003,120956816400531),(2004,76473745555565137603305625),(2005,102816619053142),(2006,747746615026361894596247896098),(2007,9335174031210414801065),(2008,122609439309914),(2009,8523395675534191108231),(2010,76473745551061537975902295),(2011,65288783485255803557019783),(2012,8781582520977380950155),(2013,8781690634858308878479),(2014,589330188498078278923557355655),(2015,1121530463808970936),(2016,1121530462734844057),(2017,9187573052624927580329),(2018,9335137999663073198253),(2019,5111783787106347402141972267663531),(2020,9335174031210079535316),(2021,1013428677307007121),(2022,564568668182714883271296229521),(2023,999846400638591007),(2024,13577312602188029632529),(2025,1139547611231772845),(2026,1094498968896159890),(2027,106114684526745),(2028,869290945887281238),(2029,16241623127),(2030,564568668182813991052883787921),(2031,74055672641000129959608499),(2032,15973605535),(2033,1085473625216540847),(2034,76473450448206100000424093),(2035,11142090155939120668686),(2036,589329584920792334981152489639),(2037,344407132089160557521999648769711990317200),(2038,564568668182832007651624870082),(2039,87971467567251),(2040,8782746403266620561577615816794126),(2041,9335174032305966874710),(2042,9335169527058078793901),(2043,76473745654671817061900374),(2044,5050916750347700484649892280025264),(2045,616566985757479887895810031776),(2046,9335169524304802873450),(2047,9335169496821240594600),(2048,9335174031210683621558),(2049,1008894837485871200),(2050,122406174417886809864421391),(2051,950361788171845811),(2052,1581142),(2053,1139543212648169648),(2054,8892344075504718176401),(2055,819742003801276439),(2056,30225580672271335293075471),(2057,88520954880086),(2058,626466576952155204009168748704),(2059,1089998668676251814),(2060,1292559484488859662),(2061,73451025250240727960830086),(2062,1121498024323154006),(2063,123615100291544634567630871),(2064,1071985917487882413),(2065,91280688606964826207805454),(2066,1085466478122246230),(2067,76473745663674071131947202),(2068,71939609536631984769859759),(2069,136351992701014),(2070,5111783787408652626005323712716967),(2071,12706380457592316421742900278418603817128681267535624414814240),(2072,119859250380831),(2073,1089997563459879046),(2074,4908932451854018622236623639756934),(2075,5132066196709630088123954544976017),(2076,589326863472449989976341733542),(2077,71335294353921087464898728),(2078,5132066197314425016802750147952793),(2079,9335169514413695025309),(2080,5132033993943276412396982155608078),(2081,1589862480904314922),(2082,626431815611830702781243973664),(2083,133054732099662),(2084,1139536614840287388),(2085,852710346785133193655625246508918647919818894851693204797657975218208),(2086,42041886271063168578742683960874246231),(2087,8707921671313585160331),(2088,58639691477385238230941830),(2089,4624869765985163605556354891448466),(2090,105565667123264),(2091,1008909133149896791),(2092,7600923328665922953231),(2093,9335169496821374836889),(2094,279805884528888647386187292704),(2095,189339731855505680628666055655585866243046582556041248),(2096,134702188167317),(2097,9335169496821240594605),(2098,1139547057717436589),(2099,596759038729692493554572984464),(2100,13023910258534722691104),(2101,8412557569709867106472),(2102,1026923531458674856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a4abc9571ea1 0x43c574897d1fd6 0xa5464e497d9a32 0x1f3c3234c9d87ba) (w 0x1ca43a04f51906a 0x28041718f51193a 0x268c159474184ce 0x1ec43d687c90e4e)) (q (w 0x99c4e58d510e82 0x268e46a84988e83 0x268c1ba86011ff9 0xc2c1cb842506a2) (w 0xec41d984df164e 0xa5436686eb0e26 0x1d3214ac57107ba 0x124c31a82950c02))) (q (q (w 0x1d044f58a011ea2 0x6346a8903f1396 0xa5613382e30296 0x233c1ee8f8f0565) (w 0x21a4454882f0e76 0x2ba40a5897d052a 0x230468c8267021e 0x1a3c3544295821e)) (q (w 0xd4662f86348567 0xa52159c2b305f1 0x137214ac10f2026 0x1a3426743978926) (w 0x6e44fc460182c2 0x292430087908d1f 0x43c5748d190596 0x40fc2674601852a)))) (q (q (q (w 0x3394155474182c2 0x25fc82d897d8dd6 0x23443a0818d0276 0x1cec1ee8065046e) (w 0x233c43488c1052a 0x99c57488a90c02 0x43e0879013021e 0x21e214ac2370e9d)) (q (w 0x2182300c5fb15be 0x13243a0c8e30242 0x268e2648cdc92ff 0x484412c60d1049) (w 0x43c4d1c0231346 0x27ae26687ca9397 0x272c4fcc60d0f59 0x272e266810f0046))) (q (q (w 0x1324574cf290f0d 0x339632284ce993b 0x3466011813511e2 0x4d4267864518b5) (w 0x34da7a8c0230296 0x27e27c7c4cf02c2 0x272c7a88f8f0996 0x1ef24e5c10f0046)) (q (w 0x37ec2db4a7b94f6 0x34da7a8c2390f8a 0x43c01189cb02ea 0x3e3e09088e29397) (w 0x1ec27f5c1210f0d 0x1ec27fec86b0242 0x5d43c44d8d9b1a 0x119460c8780a027))))) (q (q (q (q (w 0x177c4f88f21020e 0x181442b885d10c2 0xb2c01184c90c12 0x41c4be893aa0df) (w 0x27c4430497d8896 0x1ebc4be860510ba 0x212c1ee80651b46 0x99c398823720de)) (q (w 0x43c4e582cb0046 0x368c0ba87869b47 0x48439e4da3821e 0x41c62648f8ea0df) (w 0x14fc2a085351e3d 0x291c31d862b0c4e 0x177c7df4f1f8596 0x119418b8780a0e7))) (q (q (w 0x291c4f885df18fa 0xb2c3028f3520eb 0x43c011818d20e2 0x132409a8da31396) (w 0x5d40908fb0a0e3 0x285a6d1cda320e2 0x14bc304844118ca 0x25f478a862b026e)) (q (w 0x2404400874f1cc2 0x3544165814b114a 0x3964700497d826a 0xa5614a897c9cb3) (w 0xa524becae51275 0x25f214ac2670d12 0xf7478a81370882 0x1fe444e88f90d13)))) (q (q (q (w 0x181458388b90e96 0x18ca4bec1351aa2 0x3c7c2368f1d0c36 0x12ac4be8235153a) (w 0x133c0a5863b031a 0x368c14a8267026a 0x2b9608780231396 0x177c23f84a70501)) (q (w 0x18143d08b0713e2 0x1e3a140c2cb148e 0x41cc3d04f1580d6 0xa0278ec6050f36) (w 0x133c14a8ae502ea 0x43c01181351b46 0x14bc63242959396 0x27c4790844b15cb))) (q (q (w 0x2e3a6fecdfd1b47 0x16dc2c386351a96 0x6343938dfd0f8a 0x13343da8a470296) (w 0x352c0ba877c9a97 0x352e26689eb1ea2 0x16da2d6c5ad0f95 0x12ac6fe87c51d62)) (q (w 0x133c0c687271ea2 0x368c7ed4dfd8296 0x3c726d1c79f0e4a 0x87434a86cb0676) (w 0x368c392878f00ca 0x368c11b87249b47 0x58409d82ab0372 0x352c2d6814b1bfa)))))) (q (q (q (q (q (w 0x8c4e582950596 0x1df22d6c10f04ce 0xa542d6817502d2 0x181463e88ec852b) (w 0x4d44468a47031a 0xb2c01188f12006 0x29ec08782951396 0x1f4c3234295852a)) (q (w 0x38da2d6c10f10a6 0x17fc47049cb838a 0x8c2d6812114f7 0x16b62648295021e) (w 0x22ea6a5cf6d10a1 0x23f43fe874d0d12 0x4d46a885ff1142 0x17fc3a646898296))) (q (q (w 0x8c34482371bfb 0x43c13382950b5a 0x1a262ff87a28b5b 0x43c01185ad02ea) (w 0x16b614a89e1052a 0x16b4344816113d1 0xa560878023052a 0x13242d6c12110d5)) (q (w 0x1ccc1ee8a1c9e3b 0x359c809886d0296 0x8c1338f1d10ce 0x4d40878295108a) (w 0x3c762ff887a821f 0x43e14a810f1b19 0x6e414ac2af0555 0x21126c6c21d05f2)))) (q (q (q (w 0x14d43154f1f9ffa 0xa5c41a89de9edb 0x1aa410e8a57032a 0x55c33a866f0d26) (w 0xa5e03082370c1e 0x3ec645f80e11061 0x183c0ab82b90565 0x37c653869f046e)) (q (w 0x38441487cf1f62 0x55c07d8297026e 0x230c3254fb180c2 0x1f9441780db0fca) (w 0xa5c09b8fb11106 0x36e0ab806101f6 0x36c39d860d0e5d 0x378c17540db84ce))) (q (q (w 0x3fdc4dd88ca852f 0x2e3c60186350ae2 0x221446382f711a2 0x1c4c56f8a45052e) (w 0x55c11b80611fe2 0x1cea4ddc2cb148e 0x43c06d89bb052e 0x116206dc4c904ce)) (q (w 0x40ac4b989bb95be 0x1cea7d8c9731bc7 0x36c7d84dfd9bfa 0x19160ab864481b7) (w 0xb2c524868d1179 0x3fde2ff88ba9fe3 0x133c45486451fe2 0x256206dc13501b6))))) (q (q (q (q (w 0x55c61c86750d26 0x99c3c28061046e 0x1e4406d872501b6 0x2b7c7ed464581b6) (w 0x32f47c649598f22 0x19127f8c5df13e2 0x148a06dc0db12b2 0x238a322c3170622)) (q (w 0x95481d49598992 0x2e127fec5792016 0x37044af867f07a2 0x324c315467f855e) (w 0x191a269c44b09a6 0x13243f488d505c6 0x400e12a80a6970b 0xbc2809cb990c4d))) (q (q (w 0x400433f46a18d42 0x210c83a85df1686 0x55c13385ab0472 0x20e45fd860d0992) (w 0x37bc75a467f80be 0xfec79c8f2b2006 0x2c1c421502b8c76 0x19fc41e50718926)) (q (w 0x2fec41c805f2056 0xae44af467f8c1a 0x1a7c36783e920e7 0x11f41ca86b70642) (w 0x1374228844d087a 0x1b5c35486e109b6 0x55c09b86710cde 0x81c62843218c1a)))) (q (q (q (w 0x13f462f807119b2 0x3ce47958b632056 0x1ac4839883d07f6 0x2bf465386eb0d3e) (w 0x41c433f832101be 0x20e441a87cf1052 0x18ec5c2860d17f6 0x2540ab826701f6)) (q (w 0x220c27543218c1e 0x132445f87e51186 0xfbc051439580ce 0xe5413343e997d6) (w 0x8e47f3895e872b 0x19bc35486750d26 0x20646f7902489d7 0xa64159467f9196))) (q (q (w 0x19fc11c84eb026e 0x20bc1ca8f7b0c16 0xa660ab82670642 0xc864f884651a19) (w 0x36c08782991a6d 0x36c08782990f22 0x1f94323429992e6 0x208464643959186)) (q (w 0x18ec7df862b08da 0x254434644eb8a6a 0x43c3c788bd0956 0x19fe14c8135099e) (w 0x19fc3c7903f1179 0xa6609a8299099e 0x11407583e90231 0x23421f4c2cb148e))))))) (q (q (q (q (q (q (w 0x2c1f4467f852e 0xfd45c743e980ee 0x400c3ee469f9f0e 0x1a7c31d83fb1e72) (w 0x267403881f5025e 0xbb41358297110a 0x292433f83e905d6 0x1e9414bc2cb148e)) (q (w 0xfa608780db0532 0x3fc433fcfdb0f21 0xb2c524829707d2 0x132414c80db021e) (w 0x1dc0e78d8e852f 0x23421f4c04501d6 0xfec051469f9376 0x2672367c07111ca))) (q (q (w 0x9e413b86cf08b2 0x418c17580491622 0xa5c5dc869f1ffe 0x36e14c810f01b6) (w 0x46408884351475 0xbb410680a0852f 0x1145888ee50012 0x9dc346469f9772)) (q (w 0x1e3c45e903f05d6 0x4d414c80db099e 0x255c773858881b7 0x4bc24984a517a6) (w 0x371c00482ed041a 0xa66523863b0016 0x40fa2c4c9d911a1 0xeac26785891f52)))) (q (q (q (w 0x26b2367c13501b6 0x55c14c8eb71af2 0xb2c524860f1a2e 0x1cd4394863e8533) (w 0x4dc01080b101be 0x1a7433186510cb2 0x1bac15c86950d32 0x14c4159821b0d9a)) (q (w 0x86149806b02ae 0x2a7400b8ae31c35 0x2c440108235046e 0x18ec17681e90532) (w 0x183c03583ab01f6 0x99c16586911492 0x292434688d102ae 0x28206fc3ab0596))) (q (q (w 0x83466580930216 0xbb475b81291af2 0xb2c3078d170d3e 0x19b405881248217) (w 0xae43288699026e 0x55c10d82b30d2a 0x496149806b05c6 0x1bb46658541191d)) (q (w 0x49411a823914b2 0x183c07d82ed03d2 0xb2c34882791492 0x1a7c085804902ae) (w 0x2924348868d01be 0x4d430782cb1a2e 0x11dc13383ab02ae 0x40fc4e240df9772))))) (q (q (q (q (w 0x1b3c06f903f11a2 0x36c1d584cf021e 0x4c7a740df826a 0x34dc3c8410b8012) (w 0x83c700412581be 0xace14487dc8533 0x2d94155802d052d 0x386c54e429781d6)) (q (w 0x2b8c8368021046a 0x9ac523863b03ea 0xbb40f481570d22 0x14c64d682670c1e) (w 0x5c2a080110b85 0x8411a8237153a 0x183c13380fb0c76 0x861658a471492))) (q (q (w 0x170e5248d791799 0x3adc17681e90041 0x99c34882790b86 0x14c41658a4702ae) (w 0xa5c52480db01f6 0x43c06f81250596 0xc94260848e8043 0x14c618a83270626)) (q (w 0x29640f18c8f1819 0x291c0fa800f0092 0x14c40cf82ed0596 0x1a4413582791492) (w 0x4d41d584cf052e 0x40da298c1570596 0x15e475b82070022 0xbb4826902f18be)))) (q (q (q (w 0x1a4452383ab026a 0x14c40ab82670596 0x133c133810f0042 0x37c09a80db0756) (w 0x37c3d24021824a 0x1bac33c81108a63 0x27746b28a3b009a 0x16438a84930946)) (q (w 0x412c2bc82070022 0xbb47ff89bf1db2 0x292403583ab026a 0x9ac8318279052e) (w 0x417c0ab82670d22 0x14c482d83ab02ae 0xeac267810f0042 0x49406f813501b6))) (q (q (w 0x22f2010c0df0f22 0x3cac35f40db92fe 0x240098eb5001e 0x17bc31340df8c76) (w 0x4967208beb0096 0xa5e31d825516f1 0x330206dc02101b5 0x4843ea45318c1a)) (q (w 0x12e431945c38fd6 0x17be16885ed024a 0x464051803101f1 0x2c00885c28cb3) (w 0x17ac31345c3802a 0x19b65d984ce8cc7 0x4d408780db1346 0x14fc31546798042)))))) (q (q (q (q (q (w 0x18aa346cbeb066a 0x3b9c32c46918a82 0x12a45e98beb0096 0x3fbc09a84cf025e) (w 0x37ac66d891a8cb3 0xabc0978493094a 0x133c0ab863b0cb2 0x99c48181350756)) (q (w 0x5467b90348cb3 0x2c18a83110022 0x417234cc63b062e 0x1a34315891b0a5e) (w 0x124c25484a517d6 0x200a34ec157025e 0x196434e82d105b2 0x55c0878d191206))) (q (q (w 0x4d41d584cf04ce 0x196601086790d32 0x196409a83ab0cd9 0x46a32cc10f0cf2) (w 0x1a3419580c9009e 0x1a44336ca4717d6 0x19e61658a4717d6 0x1a3433680c91f6d)) (q (w 0x19b61658a4717d6 0x2c00880151359 0x19e4588866c8d3b 0x150c3ee8b288cdb) (w 0x19e61658a4705ee 0xcd406484370259 0x2fac31586270cf2 0x4961658a47024a)))) (q (q (q (w 0x462252c4a518d1 0xbdc1b68b290546 0x18ac31385eb066a 0x1a7e1658a4717d6) (w 0x38da367c4b917f9 0x6ac36790750d3e 0x30b238ac2cb0362 0x3e8c31586270cf2)) (q (w 0x19e61658a4717d6 0x18ac4f881dd1c6d 0x3c004819a8e53 0x291c4f887291c6e) (w 0x1cd63ee90528e53 0xaac14181dd1e41 0x1cd40958105054e 0x12e41658a470e52))) (q (q (w 0xaac0ed81108257 0x4ac06080e50026 0x1c5433c84b90266 0x13241658a470b86) (w 0x4ae4a8812a83b7 0x31f471b45c38972 0x6c40d586cf0d3e 0x25f238ac2cb148e)) (q (w 0x1ca60ab8739046e 0x19e439485ef0255 0x133c44084ab0e2a 0x4d408780db03b6) (w 0x291c010802304ce 0x287206dc6590596 0xeac0ab866d1522 0x4ba095c26700d6))))) (q (q (q (q (w 0x1a7409581db8952 0x216c4bb890e8257 0x124c33a905d0d26 0x33c2b5812f026e) (w 0x834772809300ae 0x28c08c82350422 0xcd40258ee70156 0x2fac315852f0d1a)) (q (w 0x291c0ab81350c76 0x99c03583ab0596 0x1a7409584a503b6 0x12a60cf9050894b) (w 0x129409581db0249 0x4cc2e141258d3a 0x4ae25587150cf2 0x4ac18a8313091d))) (q (q (w 0xeac26781250956 0x4d4087865901b6 0x8a06dc0210046 0x49606d80211a6e) (w 0x189c61585e11c6d 0x6c46fc84650c56 0x4ce1658a470c76 0x1e9464e8281099d)) (q (w 0x8c09a80db024a 0x48447040db8042 0x29ac48941258992 0x279c2ff812483b7) (w 0x49601080db0046 0x17fc3448bb31241 0x8c06d8125099e 0x8609a810f0042)))) (q (q (q (w 0x288206dcd790dbd 0x316c46041258c76 0x8446090570042 0x129612d86168503) (w 0x841408f7510a1 0x17be09588f08b87 0x3e7429a81330049 0x2782099c2cb0c76)) (q (w 0x133c62d87950bde 0x223409a810f0b86 0x8601082811182 0xa0631d84fd1df9) (w 0x14922e1ceed0c4d 0x17be31d81e503b2 0x185e26484cd0f75 0x185c3db84cb1155))) (q (q (w 0x196631d8fba8c2f 0x3372336c63b19a1 0x132c418469d8996 0x1a744e787298f5a) (w 0x57c39247cf8042 0xbac62f903c8fab 0x5436f48199686 0x20647bd48358016)) (q (w 0x18c240cc7cf08ee 0x25ca481ced90512 0x11dc7da48199032 0x25cc40c882f0f9e) (w 0x1f3c41280228f9f 0x9e43e347cf8b12 0x20663dc860505d6 0x2f344848d791df5)))))))) (q (q (q (q (q (q (q (w 0xb2c5238a490c0a 0x35e40d3495181d2 0x22144638efb1f3a 0x3a456f8a4512a2) (w 0xb2c5238a491032 0x11646ef88ce92a3 0x25464a88de292af 0x25424bec0e50d75)) (q (w 0x1f3c43089518042 0x217483a832092ff 0x25fc4f382cb0c0a 0x25443d784cb0046) (w 0x2c9a3e7c0210f9e 0xb6434849518e16 0xb442f186268d23 0x18ec2bd8b5292ff))) (q (q (w 0x26ee30688ca9347 0x74c772802d0141 0xb2c70d81330556 0x4524e2c63b1ce6) (w 0x2fac34686270876 0x1c2c649468d8596 0x231c305882e939f 0x282481948399072)) (q (w 0x3c00480130a26 0x37e06f8eb50fba 0x288654e8b0b0dd9 0x291446386051211) (w 0x1f047d787c694b3 0x37a46bd86090c0a 0x1f0257ec7b913d2 0x32408a4b538bfa)))) (q (q (q (w 0x12ac31a4b7988ca 0x2400986ec970b 0xb6406f4bb3801e 0x14d474b40df85a2) (w 0x12c05144eb89d6 0x175c05f8984979b 0x401c2eb4c2b8baa 0x2e3c25e4c2d8baa)) (q (w 0x18c431a8b9f086e 0x1a6455544bd8c76 0x183441c8bfb0e5e 0x175234cc63b1ce6) (w 0x27c458a8c19197a 0x3a416585df1e42 0x20f448b89071557 0x2d0c52c4c198996))) (q (q (w 0x3432634ce0118a3 0xc9c008883520ea 0x31a42c385850cf2 0x183460c86990596) (w 0xc9e26586050c12 0x179431984b70f45 0x1d3429b8125066a 0x24ac4ab88a31232)) (q (w 0xb8c31d8327145a 0x8dc11c82350bfe 0x19e47a889e88cf3 0x308c56d85228cf3) (w 0x29642818b950a6a 0x271241ac4cd0c76 0xaac3a281d30016 0x271631d8e1b0596))))) (q (q (q (q (w 0x3efc3158adb1fbd 0x2714611c5351f3a 0xa9c266863b106a 0x347a4e2c0e90596) (w 0x323e18b80110626 0x15ec4d18e010e89 0x3a44e28c8f0d1a 0x182431d8e730d32)) (q (w 0x2c547ce8a208af7 0x245c48380e90596 0x1824306857b107a 0x8dc11c82350c0a) (w 0x1f3c17180230cf2 0x271c087802104ce 0x1f3c17180230cf2 0x1c9a2bdc02104ce))) (q (q (w 0x27a43e087c50266 0x15ec3da87bf13a2 0x8d411c82370cf2 0x8c304802104ce) (w 0x37a099c7cf05c6 0x366c2ef8f21163a 0x18243068bfb106e 0x13fc2ea40df8b56)) (q (w 0x2c544f88fbf197a 0xb2c26588350bbe 0x9bc2008ffc8af7 0x1d2a33cca590e8a) (w 0x19e47428b630802 0x1814304832703ae 0x15e415382ab0b56 0x291c2bd8c8f0d1a)))) (q (q (q (w 0x2e32193c0e90596 0x2540af8da3171e 0x323c3468329064e 0x291c15581b90af6) (w 0xb8c06f80e90596 0x341438540df899a 0x14bc23285b50f02 0xc9e2ef8f2113e2)) (q (w 0x2d0c390857112a1 0xc9c61584f90aaa 0xf6c41d81eb06ea 0x1ca441685df2002) (w 0x1834171883917f6 0x16d2193c4cb099a 0x148c1cc852f0e26 0x100631d85031222))) (q (q (w 0x15fc31a8b8f0cfd 0x71417b8a470d3e 0x227c16582ab14b2 0xbdc1ed834b0802) (w 0xb8c52c88b9172a 0x1752200c0e9099a 0x27c46af8cbd0a36 0x132c2ef8b151e42)) (q (w 0x3a416582ab0802 0x183406f8c19064e 0x20d206fc6050c12 0x3a42668a5909d6) (w 0x182448643278596 0x18ec1938c230803 0xb2c15384cd05c6 0x146c3c0432781d2)))))) (q (q (q (q (q (w 0x13ae313862508ca 0x229c48a8c270669 0x194c1cc821903d2 0x1f8a1ccc63b0e26) (w 0xe6458586ed17c6 0x14bc30d8119009e 0x13ac2e785e10a46 0x7141a5891f162a)) (q (w 0xc9c48682f71f3a 0x291c15582a70372 0x37c2c480e90596 0x133430286090c76) (w 0x124c2dc404f8996 0x1a54097899f01bf 0x57c03287a3043a 0x6e43878b0b0e9a))) (q (q (w 0x22ec1558f9d162a 0x12f2193c0e9099a 0x161c4518255024a 0x267c06f8634824b) (w 0x1d340af8a570d5e 0xaf47508587024a 0x132c19382af058e 0x15c437340df899a)) (q (w 0x57c6a281258926 0x1d34132813f025e 0x714137870f1616 0xaac1538f9d162a) (w 0x246407484cd1176 0x11410880a0864f 0x173c387863100e6 0x18ec1568e7f04f6)))) (q (q (q (w 0x3fbc387439981d2 0x1d345858399039e 0xaf4750904502be 0x1e8c19382af058e) (w 0x24ac51680df1232 0x17fc26688bb12ae 0x4cc027897301d2 0x99c3e782e30046)) (q (w 0x13c4e3810f0042 0x8c087802104ce 0x13e09987cf05c6 0x1df4137871515f9) (w 0x1ed417184eb054a 0x27a46f485df13a2 0x37c095877c81bf 0x27444f487b505c6))) (q (q (w 0x13c3e087c70f96 0x8401186090c0a 0x13e3e782e3021e 0x23b206fc63b1715) (w 0x181441988e71556 0x132c4f0860d0c12 0x13c01087bd1182 0x1922010c04f11e2)) (q (w 0x21bc179404f8246 0x3da010c0210fae 0x263206fc63b01be 0x43e29a857918ea) (w 0xf742e282550e65 0x1892095c63b07a2 0xca464a41338bc6 0xc9e074813e85e7))))) (q (q (q (q (w 0x2eda1ccc1211089 0x2b7c42244bd8c76 0x16145b144eb8242 0x21dc2c3812a8af7) (w 0x12f406f412b87b6 0x260c6c0858101bf 0x83478c44bd89fa 0x19e63038f228b73)) (q (w 0x124c26d8cef05d9 0x23b430188e68d1b 0x1a7e09087ca8d33 0x218238acbfb1ab1) (w 0x3acc779469f8d3e 0xbfc16b82cd132a 0x181c3c247298602 0x8439481770f7f))) (q (q (w 0x14342dc47298e2a 0xb4c1668bd905da 0x5dc31d830105fe 0x1c5439480210f4a) (w 0x20fa38acf330a06 0x3f5238ac7151ef6 0x2162394c7dd0026 0x4843db47cf9ec2)) (q (w 0x2f523f1c84b0faf 0x844b9883582d6 0x4f467289d090b3 0x25460a5818110df) (w 0x21644a88bd512e5 0x75c29248598042 0x554392495183c6 0x27166be89949347)))) (q (q (q (w 0x41b2510c2ff0602 0x37bc555c25904a6 0x161c8338eb095fb 0x18ec57e82fd132a) (w 0x25bc4ba4afd937e 0x28840c08afd05fa 0x2e2e010871510b2 0x370413185cf12a1)) (q (w 0x2e2c6d7863b05d6 0x28840c08afd05fa 0x2546010871510b2 0x87a5c5cef50f89) (w 0x124c0f484dd13ea 0x6e462f86350426 0xbac40d85cf1cfe 0xb4c17d899512ea))) (q (q (w 0x2bf4548895105ae 0x52c0c0816b1aa2 0x1c54133863b1442 0x3f5217dc02110b2) (w 0x132c39449518fba 0x288617f80208e53 0x2bf642589771169 0x2ede42d81eb121d)) (q (w 0x52c0c0816b10dd 0x14342058a2a90df 0x1ca2198c32d0662 0x31b4401440b9d6a) (w 0x35f401082fb19a6 0x34e442c80210602 0x280a17dc02105f6 0xc0416981e31e42))))))) (q (q (q (q (q (q (w 0x2d0c50147299d32 0x334c3948f410422 0x844788e990602 0xbee17d88330e2a) (w 0x1cd238ac0e90555 0xbf2394c1b70026 0x8417d87358586 0x179c56c863290b3)) (q (w 0x28b43944a0392ae 0x94c12c8a2b9406 0xbec1618a3910b2 0x6c413148598042) (w 0x177c7464a2d835a 0x2b665168dc104c6 0x2d0c249868f1c6d 0x99c56c82110c6a))) (q (q (w 0x1e42347ca2d046a 0x267c09b84df0882 0x27a44bb86950ca2 0x2bfc3ce826713ce) (w 0x2a4417e868f046a 0x6040b58d5110b2 0x841618b1f0296 0x18d2347c26705f6)) (q (w 0x21664cf8397872e 0xc1256cc6950422 0x18ec19843058302 0x268e4d1877c8663) (w 0x2f56425806b0f5d 0x38ea60cc1d70555 0x345442d4c238586 0x31b65bf87a498bf)))) (q (q (q (w 0x1a3e01082fb0d1e 0x26fc555cbb91555 0x2aac39a4c7585fa 0xb0c1828c750662) (w 0xc16347802105f6 0x3ac67a8d791dfd 0xbac17f816b137e 0x3bca198c2c31492)) (q (w 0xbf4175833104f2 0x287444043318586 0x292419888851dba 0x5ac6a88a910296) (w 0xcc616182ff0302 0x75c39acdaf1d6d 0x28b419882a70556 0xbf44df82ff0302))) (q (q (w 0x8417d82c304ce 0x98a182c3050d1e 0x15dc46843319b5e 0xc1634783051557) (w 0x19d43498c8b12ed 0x841618f768d1f 0x1df217dc30505f6 0x82182c7871e52)) (q (w 0x16c2437ca2110de 0x21bc3ca45b18a5e 0x21be0108a2102ee 0x21bc510c2d712e5) (w 0x2f14836486f8042 0xb4c166863b1ce6 0x2e6481d4c7585fa 0x94c2bc8631137e))))) (q (q (q (q (w 0xbec4378c7504b2 0x8457f87a50042 0x19b47368f189917 0x1f9a649ceb50c76) (w 0x322c1668ce10c1a 0xbec63a825904a6 0x98a63ac86f0042 0xbfc17e8181178a)) (q (w 0x31d4437802105f6 0x322c5e289949917 0x265601082fb10de 0x844ca82d31c75) (w 0x7a42b8895c9917 0x1e943cf82ed2082 0x2bfc3ca8d511522 0xbf411a82ff0296))) (q (q (w 0x32443468a8c92bb 0x1f2439387b908a6 0x32b44ae468d8f8a 0x31d44ca82d31916) (w 0x21be010826710de 0x66a4aeca410f95 0xa9c1528b6501ca 0xaac7938cf4932b)) (q (w 0x21bc61184ce98eb 0x267c26e4c8b8042 0x6e410b83d10d2a 0x140415281e90086) (w 0x3dbc2f382890ad6 0x3ad4249848113ba 0x37c31a86310a16 0x52c133863b0af2)))) (q (q (q (w 0x94c647823505fe 0x6e44ae404385fa 0x52c15382a5019e 0x322c02182fd046a) (w 0x99c17f81811aa2 0xbec43782c31846 0x388c4ab40df8042 0x413c75a85bd04de)) (q (w 0x18ec10d81e90ade 0x1a4c1c58253046a 0x52c3e581370cea 0x33c08381811aa2) (w 0x60416182ab18ea 0x2fac28086dc842f 0x9bc1618fbf16ce 0xb0c52387dd0512))) (q (q (w 0x267c6c487908903 0x257434a821c92bb 0x6e424088f11aa2 0x94c02180df042e) (w 0x8d40a58aff191e 0xbfc0c08d5105fa 0xbec4378c230586 0x10e64582670042)) (q (w 0xec44ae84d3116d 0x52c54884dd09be 0x267c36581811aa2 0x1a5449c870b1d32) (w 0x265463a81b9043a 0x4084827836f0626 0x10c131820d0422 0x60411a8d511916)))))) (q (q (q (q (q (w 0x308c17f8aff05fa 0xb0c17d863b04ce 0x15da021c02110de 0x9ac75b87e7137e) (w 0x10c1758bc501bf 0x24aa021c86f05f6 0x38dc083828117f2 0xbf40f181d70556)) (q (w 0x6b416182fb05fe 0x8443780431622 0x137c6ec88ca842f 0x19bc52686e10b66) (w 0x354434681370cea 0x1fb217dc2671522 0x240c2b882fb11ca 0x33c0838bf91556))) (q (q (w 0x75c1758bcf0556 0x52c11a825903c6 0x85c52482ff05fa 0x6ac5888cad1846) (w 0x21bc1618043035a 0x14c44e840438042 0xbee3e788da842f 0x1df2240c96710a1)) (q (w 0x3e3c3e54531899a 0x2bfa346c8610aef 0xc845fd47cf9442 0x288402184c912e2) (w 0x843e7886f8042 0x1f3c3d2413d827a 0x8209ec021027a 0x3f5a3e7c7a50f9e)))) (q (q (q (w 0x1e4246dcaff138a 0x8409e88db10de 0x6c42f38dc0827b 0x4f609e87ce90df) (w 0x14c23e7caff0f49 0x28aa298c2c315fe 0xb0c51c82fd04a6 0x3f6a46dc021027a)) (q (w 0x2ba44f443218642 0x18c419085f31d9e 0x28b426682c315fe 0xbf41318211041a) (w 0x132417f818111b6 0x8409e82c30086 0x4f41618aff0f22 0xb0c53443218042))) (q (q (w 0x236e0108321027a 0x388c4aec1070555 0xbf417f81e303ae 0x2b7c47249958586) (w 0x265464e8a490e12 0x2c440d581ad0a62 0x4f419082c315fe 0x10e02188db0042)) (q (w 0x10c0108c6d0279 0x10e77b86328043 0x57443b413d8bda 0x5443af43218eea) (w 0x4843ae453182ae 0x55c0ae875291b7 0x1d74090875291cb 0x3bdc58349958ed2))))) (q (q (q (q (w 0x13ac50249c58bbe 0x13ae264886b0f62 0x1d2c4b58061127d 0x29a622a8605122e) (w 0x1b8426f84d309b9 0x4dc33a866f149a 0x1cec465806107ce 0x2b643f34a6994d2)) (q (w 0x71403083e7043a 0xaac39d88cb0372 0x296453480cf01ae 0x134410a8021138a) (w 0x18143bb4a69846a 0x5ec5348aab8ece 0x2f5c17f813d138a 0x85401082c50dea))) (q (q (w 0xaec47f4a6989a2 0xc0417f825104ae 0x2a2447f4ad982f6 0x18d431985870bce) (w 0x136c4b584931232 0x18409b89530dd6 0x35c2ff8ad90e9a 0x48456f884c97f3)) (q (w 0x38944ab8bf9117e 0x2fe626882150042 0x25460098eb512a1 0x4c00780090fd5) (w 0x308e2ff87788fd7 0x29a45fc8c6d8ece 0x132426882150042 0xb144e287c694d3)))) (q (q (q (w 0x2fe63dc89e90c0a 0x134410a802114d2 0x1c8c1288f0e94d3 0x2fe463ac15502a2) (w 0xc0417f81df0576 0x8540108a690296 0x3c8471b4a6989a2 0x1ca2645c1c50a7a)) (q (w 0x62c12b8251027a 0xb1409ecbd705fe 0x17fc3c84c8f89a2 0x35c3bc4c9d8f46) (w 0x323c64e4ca78bfe 0x134482482150042 0x1d42534c4c914d2 0x216a647c77d02a2))) (q (q (w 0x23dc5d94cad8242 0x13ae53484ea91ef 0x29a67ca83db1279 0x95c5154bb38f1e) (w 0xbfc17e818b04a2 0x332e26882150042 0x846658e450279 0x22da09ec4d1042a)) (q (w 0x29a43cf4bb39766 0x85401087511766 0x94c7e24bb389a2 0x17fc50e88ff07a2) (w 0x18ec5d9878f00d6 0x134410a80211c4a 0x4f415d82c50582 0x117c45d413d8f22))))))))) (q (q (q (q (q (q (q (q (w 0x13445fc4bb38eca 0x323c09e877c97f3 0x4f626882150042 0x332e45d85ff1151) (w 0x232c39d823b0b65 0x137c37285ff149a 0x17fc1724cd19522 0x15c4668817b19a7)) (q (w 0x29a448c4cd18c6a 0x13447128779119e 0x847128cd119b3 0x334666584d1042a) (w 0x336e47f85ff0fcd 0x40fc31a8cd10b0e 0x134410a84cf0956 0x33960bd8cd499a3))) (q (q (w 0x2372677d06f0e61 0x343642d8d058242 0x215409088d70fd5 0x161c1298a728fd7) (w 0x235e31d86cf19ca 0x3342539c45f10bd 0x4f415d82c50582 0x26fc6d7872899a3)) (q (w 0x254c5c8821c9a2b 0x2a441cb4b918ca6 0x134446b83978422 0x1fac25589c29a33) (w 0x28e45018d150e52 0x1bac68c821504c6 0x1fae17e82ff02f6 0x18ac31a8ce7125d)))) (q (q (q (w 0x137c26e844b0926 0x1fac12c81e31522 0x35445c886eb0e26 0xbfc17e817b046a) (w 0x134410a802119a2 0xb0463a413d827a 0x52c17f83010576 0x134410a8021027a)) (q (w 0x8540108bf8827b 0x324209ec13d09a2 0x197434147eb951a 0x199407e4a0380ba) (w 0x3e5443440fd92a6 0x1bac668c95317f3 0x137c22a886899cf 0x360468ac12b19ce))) (q (q (w 0x85401085310ebe 0xf6c54d4d1f89a2 0x137a54dc63b07a2 0x21ec22f8a9b19ce) (w 0x1d7c16481df03ca 0x134410a80210a62 0x21ac300839899cf 0xafc319887b0956)) (q (w 0x219c6738d1f051a 0xe66275813d0f62 0x14c43af8d1510cd 0x84275813d0f62) (w 0x27fa300c4d1042a 0x124c31985ed0bce 0x31c443d49ff89b6 0x1b844ff844b08be))))) (q (q (q (q (w 0x1d7c4338bf90cde 0x13ac09e87b10a62 0xe6426882150042 0x21cc2fe887a93ff) (w 0x96c54d85390a82 0xf6c1ee88770e66 0x1ec4298886709be 0x21e254dc4d10042)) (q (w 0x303c4f888730c06 0x2a6c225845f10f6 0x27fc6c08cd10dd6 0x1d7c43383990c02) (w 0x13ac09e87b10a62 0xe6626882150042 0x1e22300c2bf18e1 0x4f6275813d0732))) (q (q (w 0x2edc2da8c3f1255 0x3b3c19b836f2042 0x18c42f983b30762 0x339446b82111522) (w 0x1b84362863b09a2 0x8740dc86e5149a 0x194c11a821b03d2 0x1cea1ccccdb0dd6)) (q (w 0x33946fe44eb8bfe 0xb141cc806519b6 0x13340b28e870602 0x18d254dcc9d13ff) (w 0x2c741298eb31bfe 0x22fa5fcc63b0b0e 0xb1454d4a7b94f6 0x30fe1288f689537)))) (q (q (q (w 0xbf409d82352045 0x1bac3298a9b05fe 0x4c3028d6a9537 0x1c92668c7e70816) (w 0x334454d8c3f00ca 0x132c26889ff2092 0x59468c830093ff 0x137a54dcc3f099a)) (q (w 0x13447128bf91522 0x1bd41cb8bd697f3 0x30fc54d8bf9058a 0x255a1cbc4cd0996) (w 0x23dc4e18a390816 0x137c26d83db0926 0xe5c78787e708aa 0x134410a802113fe))) (q (q (w 0x3a1c1628ff6872f 0xe5c3c784cd1152 0x28e45154397899a 0x397c17f816f145a) (w 0x8541cb81b10576 0x27fe75b906a872f 0x4ec60c4a2b937e 0x2a6e16082ff05fa)) (q (w 0x2c625fcc3371b6d 0x2a6c1cb4b1982de 0xe640328dfc872f 0x1cea1ccc2bb058a) (w 0x26d260cc76702b6 0x2d7e1318a9116be 0x56c085c7430215 0xe645af88d71e1e)))))) (q (q (q (q (q (w 0x841628e250576 0x52c18084d1042a 0xe646698ad88733 0xe5c0a584cd058a) (w 0x56c67287388733 0x3ffc1cc87651e36 0x133426882150042 0xe6616282bb072e)) (q (w 0x235e3a8815b0e49 0x412446b8c3f1e7d 0x85401082bb0732 0xbfc1cb84cb09a2) (w 0x235a1ccc3970296 0xe641608e871632 0x134410a8021072e 0x21d425e8a04872f))) (q (q (w 0xcec1d8887306ea 0xf7426f86e10d8a 0x21ac266886700ca 0x843af84550996) (w 0xe5c43484d1042a 0x266c43a433b827a 0x28145a185710b02 0x137c37083998e42)) (q (w 0x12dc05b80ca897b 0x2114097812905d6 0x3604170812b097a 0x132c43584cd10ce) (w 0x854010875f08aa 0x2de0b1886909a2 0x2dc25ec2bf1e39 0xe5c19d873310d2)))) (q (q (q (w 0x4f41cb8789027a 0xe6482a8844816f 0x4bc24984d90dc2 0x219c6c082e10256) (w 0x1154265886b099a 0x2dc3c4814b10d2 0x134410a80210ebe 0x21a425e813d072e)) (q (w 0x3c7205bc13d072e 0x1344095ca05138a 0x3c74434433b90d2 0x8405b833a8733) (w 0x4f41cb84d1042a 0xe5c1648398816f 0x21a205bc0b7027a 0x85401080b70256))) (q (q (w 0x2de09e839709a2 0x385c6a88db30f85 0xeac6bd87c919ca 0x32841078ba68257) (w 0x18fc32d805c827b 0xec406880d306e2 0x1ac09b87d3108e 0x1bac4a9812b0242)) (q (w 0x1c9a095c6e10d8a 0xe5e6bd833b99ca 0x4846778ce510a9 0x11dc09583dd072e) (w 0x1d3c67288028257 0x26523e9c4df07ba 0x85401087d30256 0x27aa095c47709a2))))) (q (q (q (q (w 0x4ac4f387d70242 0x1dec22f89208257 0x134410a80210256 0x1d72095c2c50576) (w 0x4ac7a347d394e6 0x215618f805c8257 0xecc360865b0682 0x34c1ee8ca50c7e)) (q (w 0x17f409b873b023a 0x1f9c467806b19ca 0x1ee43b387e51106 0x254c26882150042) (w 0x47637086c50dd6 0xd063f38ce50e75 0xf7426f811d13cd 0x1de208ec8a90682))) (q (q (w 0xd062ff89e91f2a 0x254c3bd8f950f95 0x354409b465b8dd6 0x1d9478d80d719ca) (w 0x1bac4a9865b0c2e 0x200c6728e608d83 0x4ac08e86c109be 0x85401082bb058a)) (q (w 0x476095895909a2 0x1e92095c4d11c49 0x854010812b023a 0x1df208ec2c509a2) (w 0x31d43a9815b072e 0xaec08e814b0602 0x47626882150042 0x137a1cbc061026d)))) (q (q (q (w 0xa2439446c19cc2 0x388c52382530782 0x2e443dc499596ce 0x185c637876494e7) (w 0x254c6a88a730cb6 0x205c637465b8dd6 0x13244f58769117e 0x134410a80210cb6)) (q (w 0x196e11a86eb12a6 0x205e45483dd0e75 0x854010812b0d81 0xbfc0bd814b09a2) (w 0x112c4ca88ca93d7 0x1c4c26f84dd09a6 0x354411a8a73102e 0x14bc5488a0a89a7))) (q (q (w 0x112c22a8e43132a 0x845c887130d82 0x1b0611a84d1042a 0x1c9c3db845515d9) (w 0x27ac26986c10ea6 0x134410a80211aa2 0x52c0bd869f0cb6 0x256408e82fd05fe)) (q (w 0x4aa08ec7a50d3e 0x854010844b1c46 0x2b7448d44d389a2 0x15c4648465b8e9e) (w 0x2e4439387c50f56 0x194c31d82151aa2 0x3b9c1c98ee88d3f 0x173c2378e9b0652))))))) (q (q (q (q (q (q (w 0x24ac3128e230866 0x3b9401c82030a56 0x1a7c26480f1000a 0x196c37586e10d8a) (w 0xa9471b80bb09a6 0x9640eb81e30556 0xbf40a5823504ae 0x6b40d582c105fe)) (q (w 0x854010863b023a 0x5ec3d2411d89a2 0x94c5dc880289a7 0x1154468465b85fa) (w 0x196c198469f8ef6 0x134c10a811d05fa 0xb144e3433185fe 0x35c1cb43318662))) (q (q (w 0x2f3c7808956872f 0xb0417e81d703c6 0x47608e8331035a 0xcc60aa815b0ea5) (w 0xcc439381510e45 0x196e0b28ad089a7 0x271a360c2c11349 0x236208ec11d0cb6)) (q (w 0x234232dc8bf0c12 0x4743d247ab8802 0x205e22a8770823b 0x8724acc1eb1229) (w 0x17fc48c49958476 0x1e6479f49a59196 0x4bc21c80ca93d7 0x47443e44398252)))) (q (q (q (w 0x224466c40b7816e 0x4762ff87c91256 0x22f2505cd170fb9 0x165c2d1891b14d2) (w 0x544304890d0c7a 0x4746654a738f96 0x126a08ec2f5016e 0x282256ccd511522)) (q (w 0x29a448b4aed8fba 0x271422a81511172 0x134408e82c50dea 0x476302815101f6) (w 0x2964534c2c51389 0x18f408e85a31256 0x3ec17a80b709a2 0xbd405b845514e6))) (q (q (w 0x27c41b48e1e823b 0x2dd44954a739e42 0x32c42a1846e9633 0x62a5afcf2113e2) (w 0xbf41288211170a 0x6c47594b8585fe 0x31be0188aca9723 0x26fc51c8b911d91)) (q (w 0x32966028b2898eb 0x176c0e1841b01e1 0x33461608aeb054e 0x62c2558edb0c69) (w 0xbf46e082571c52 0x334666881ab05fe 0x2342669cf15026d 0x5ec1724cd9823a))))) (q (q (q (q (w 0x339e0988ae885cb 0x33be42b85fd10bd 0x34560d882631cbd 0x24262fd85fd1211) (w 0x3c02028c0510149 0x1d2a68cc2c51d2e 0x22aa68fc8b907ba 0x84a3ebc84b0fae)) (q (w 0xf6c3c74d3983d2 0x35960358a109a8b 0x242a4acc95910c1 0x35ae484891d0c06) (w 0x274a4e5c1ad1395 0x274e17e86eb046a 0x126e03583db0935 0x137a6c4c8cb1152))) (q (q (w 0x274e6a88a9113a6 0x363e16081ad1e05 0x366e37083dd1b59 0x24aa6d1c2010add) (w 0x36b631e85971472 0x3ae26d9c2f5016e 0x376600781b70012 0x31d26d9cdb319b1)) (q (w 0x35143cf4c759512 0x334c33786e109be 0x35160678ad9187a 0x377e17a80b716ea) (w 0x9bc6f1cb850fcd 0x37fe15581c5054e 0x22a445f83751ac9 0x37fc6b2c8cb1192)))) (q (q (q (w 0x2dd45de84d11bbe 0x36226efc2f5016e 0x6ec10f4dff819e 0x1bac32486530d16) (w 0x7ac03583db09be 0x232445480d101a6 0x220c4658d89109a 0x2ef45ba81510fca)) (q (w 0x36cc08e82930a26 0x378a069c2f5016e 0x3e9427f863919a2 0xbd405b84d1109a) (w 0x321e6438dc099a3 0x2dc6a286e919a1 0xb144954cd185ea 0x4740a880fb19a2))) (q (q (w 0x33460698cd91b66 0x13445c28d3b0fcd 0x40c4153826f0556 0x334466c811d01f6) (w 0x35162ef8d5e99a3 0x47446385fd119d 0x334666882c501a6 0x378e26889c51c49)) (q (w 0x378c70bc2c51c49 0x34ec5944de389a2 0x378c6684d3b854a 0x2a0a668ccd901f6) (w 0x18f471186270a3a 0x407c09b4a838896 0x1a541b986510d7a 0xbf411a89771352)))))) (q (q (q (q (q (w 0x76c489806b07b6 0x2ecc45087fd11fa 0x1344541892f0fa6 0x8545de815101f6) (w 0x385c22f845d08b6 0x34c5ba80fb09a2 0x36cc66c82f5016e 0xa2414140d399a2)) (q (w 0x1f4e53f828286e7 0x34e0698cd114b1 0x2e1477d492f95be 0x13446c48d65019e) (w 0xbd405b8bbd137e 0x3fd462e4a83858a 0x2ef45dc8a83170b 0x3ada541c2f5016e))) (q (q (w 0x388c28e8e1d1afa 0x2e144df8bd71906 0x18f45dc8a830896 0x2a0e17a80b7177a) (w 0xaac60281b913a5 0x2f5c6ff89d3854e 0x32925c2c9bf058a 0x274c0678ad904ae)) (q (w 0x274e4df821505fa 0x274c15d82c113fd 0x85431e85a91afe 0x2e144df82f5016e) (w 0x2f1475b49d39506 0x2f5c71181e31652 0x3ada4ffc9bf058a 0xbf415382ab03ae)))) (q (q (q (w 0x27fc6b54ad9937e 0x274c225863d0b52 0xbd405b82151506 0x36cc08e815101f6) (w 0x34e4978cd901a6 0x2dc08ecb7514b1 0x34e069892f05ea 0x35444bc492f8f96)) (q (w 0x1df24e9c2151716 0x194c4e989ff987a 0x38da5c2c4df0dd6 0x1c9c68a896b2086) (w 0x27fc3e282151716 0x2ef43e181eb0dea 0x29a44e580d30f5e 0xbd405b80fb125e))) (q (q (w 0x1ee24b5c2c509a2 0x25ae069896b08aa 0xb1437a896f17ad 0x27fc30187c693ff) (w 0x24bc069896b0f82 0x1f2422f8b84925f 0xf6c5de87c3125e 0x165c3e285a30f6e)) (q (w 0x34c17a80b70c7a 0x33943be496b986e 0x137c375865313a6 0x1f0c49787c908be) (w 0x168c3db83db177a 0x2dc31e85970f8a 0x34c1608d7b05ea 0xcea4e9c96b0576))))) (q (q (q (q (w 0x35ec4e98c8f0662 0x3ec4b582bb0582 0x24bc3e48b5301a6 0x18143dc433181a6) (w 0xcc2497c7c70677 0x1dec069c0d31032 0x2b7411d89f68663 0xf6c3b2496b80c2)) (q (w 0x27de108826293a7 0xcc24ffc18115a1 0x39457843318f9e 0x2bc629a8e228f9f) (w 0x38da5a9c03b03a5 0x1dea5c2cb291ce2 0xcc606983310586 0x18f42cb85fd0ee1))) (q (q (w 0xbd405b8a390ef2 0x25da5d9c33101a6 0x377c3b986110d2e 0x17f42ff8771177a) (w 0x52c3ae82f5016e 0x18417e823505fe 0x30f439183e70ea6 0x31f43bc8bb30eea)) (q (w 0x2dfc06987630ede 0x273c71146978662 0x25ac10e844b1272 0xf9c0308e370372) (w 0x25ac2fd877892d7 0x1c8c51686970eee 0xbf461e814b046a 0x1dd43a9821505fe)))) (q (q (q (w 0x1a5e0698b7f1766 0x2dfc34b82c518d9 0x34c3a8469781a6 0x25745f7496b8d2e) (w 0xb0c4f8896f1a8a 0x273e51c87a292bb 0x17543c08315204d 0x257429d851708ca)) (q (w 0xb0c79089f10bbe 0x345c4e787a30a2f 0x18f44b582c30d2e 0x257619882f5016e) (w 0x25742ff86970f21 0x25ae11d8c6492bb 0x1a5e34b895d0cfd 0xb0c37a85170c79))) (q (q (w 0x7140f185248deb 0x2eac4f98f1892bb 0x2f3c7678b410a42 0xbf44df863d04f2) (w 0x273e6be82628a43 0x148617e852118ea 0x2dc5ba86051505 0xcc417f814b05ea)) (q (w 0x27ce06987770d2e 0x1ddc4f986030ee1 0x14840eb8259179e 0x34c17a80b7042a) (w 0x148634b833105fa 0x273c4df8d1d1d91 0x1a5c19882fd042a 0x3bcc2ad82ec939f)))))))) (q (q (q (q (q (q (w 0x2b640838e231db2 0x6ac0d682ff0c7a 0x14840eb8bcf03c6 0x273c12c82f5016e) (w 0x3b2c198869705fa 0xcc434b89bf05fa 0x1de456f8f428663 0xcc41618697058a)) (q (w 0x206434b40d381a6 0x41c56c40d381a6 0xcc616182ff1c46 0x14863d28e8701a5) (w 0x156e48286091191 0x1a5e18983870951 0x232a40cc5ff1191 0x1e42482c77508aa))) (q (q (w 0xbf24e7c79b0c12 0x73c69949f3945a 0x3bc5b94a838952 0xb0c15d843896e7) (w 0xbd405b81651586 0x14863d2852101a6 0x10e25d5c0870291 0x28d40d34bb39586)) (q (w 0x22ea5f7c0ed0542 0x1d2a61bc74d00ca 0x22c74a4c3d9e5a 0x1cb610a872c98eb) (w 0x2c5a641c0e91e19 0x16746504b178b2e 0x36614980d89943 0x8a09ec59d0279)))) (q (q (q (w 0xcb45e342e585ca 0x29c62648a70978f 0x265a4c7c5a5131d 0x166c7664997898e) (w 0x14de2cb8536994b 0x3712668c4c72019 0x169c6764cd982c2 0x34562cc8f3899db)) (q (w 0x2b126b2ca391721 0xc943f94ac582c6 0x35f615f8e968fe7 0x1902410c59d1041) (w 0xc8c71e46418b3e 0x36262d290289aff 0x40e21e0c5410781 0x28e46c74db38c76))) (q (q (w 0x371625686329b1f 0x3fe25d6c5071759 0x14242ba4ddf8656 0x34c62888d308aeb) (w 0x12ca6f1c1751f99 0x54c7bc44b38366 0x322e1648c8a9bff 0x2fba619ca5d1865)) (q (w 0x6cc6fc4bef81de 0x385e1628f009bf3 0x40b25a6ca471699 0x53407e4e1f948e) (w 0x96739802481fb 0x29c271dc4fd0ba9 0x5940624a718b3e 0x5961968d7e818b))))) (q (q (q (q (w 0x377a6bfc5e51b89 0x6b46454dc58646 0x377e12a8df89917 0x37926fcc3dd0761) (w 0x3b40ce4de58656 0xcbc5e54e3d81de 0xe461c8841f0856 0x17c25e5c20f1e31)) (q (w 0x235a2f8c6330fbe 0x17ac23748d79766 0x3a1c33f4bb38c56 0x390e4ab82c501a6) (w 0x13aa730ca2d1cbd 0x13ae6658c3700ca 0x25da40cc8191225 0x23244658c378476))) (q (q (w 0x246461b89129cdb 0x13ac6fe8e6d0bfe 0x1bac3298c3793ce 0x24ac5ba8a9109be) (w 0x2b7c0b7814b1cdb 0x389472182f5016e 0x39c626880d302d6 0x2dc742c8911255)) (q (w 0x24aa738ce7105ea 0x2dc7388e8d977a 0x155c27f4e7185ea 0x5ac5348e708aaf) (w 0x148472180d309a2 0x36ec10682069ce3 0xbfa6ddcecf0602 0x36ec7364e958582)))) (q (q (q (w 0x2dc0698e431ce2 0x38926ddc21505ea 0x95c7134b1f963e 0xbfc16188d69c4f) (w 0x38842688b1f1b76 0xbd405b80d31ce2 0x235e17a80b71d0a 0x235c61f8e2719b5)) (q (w 0x3a347388e2101a6 0x271246bc2f5016e 0xb1451c8a470a2e 0x1344721863d11ae) (w 0x145e29082f5016e 0x34ba290cdaf15b1 0x149246bc51702e6 0x145c4784b1f8b46))) (q (q (w 0x390e24f87809b77 0x1e42736c17b0f29 0x332c34a86510682 0x2b7c4488f07186e) (w 0x2ef40bf8187030a 0x235c49589e112ae 0x29a20c2c14b0a2e 0x181447688f10dea)) (q (w 0xb1452385171182 0x2f745784341830a 0x235e0bf87a48deb 0xc542ea4a698682) (w 0x27c42768b069ce3 0x5fc33f4a6994d2 0x8ec3a34e858682 0x3a123a3c1eb176e)))))) (q (q (q (q (q (w 0x614162834114d2 0x13d45ad8472830b 0xe3a1a0cacf081a 0x15a62b685690b3e) (w 0x1c92534c0ef14dd 0xb044014a6f829a 0x29be5378750959f 0x118e27884631785)) (q (w 0x2d6e0d681e31c2d 0x385e0c28ad112ad 0x354a742c1851d29 0x66c6c84e9787be) (w 0x6dc004800f0026 0xec41ba88189d33 0xc041068a2a9033 0x2062515ce211d9e))) (q (q (w 0xf7c34a8a7b0d96 0x13ac61b8dfd093e 0x2dd412889b51996 0x24ac4f08cdb134a) (w 0x28ac71085170602 0x61470b89c71d0a 0x206624f84f289d7 0x270a275ce8d09d5)) (q (w 0x28ae28883331c86 0x1ffc7ea849f1785 0x6dc51587dd0026 0x288c3608dbd1e82) (w 0x271c31e8e2109d6 0x61670b81850a2e 0x39fa275c277033d 0x21425e1c1cb0b4a)))) (q (q (q (w 0x3622426c84d08a6 0x30de0e585a5146a 0x385e48f86031219 0x19024d1c9a30f29) (w 0x281c13346418106 0x3a1611082e69c87 0x208a746c0631171 0x6b45214ea19b76)) (q (w 0x272e16089ca9487 0x3ace16082451b11 0x1f0a75cc2c30605 0x2da4594497992f2) (w 0x29be537877c96d3 0x8b20c2c18504cd 0x92c17e4df19be2 0x3b3612283029d97))) (q (q (w 0x241a760c2c11d81 0x25da483c9190bfa 0x39240c24edb80ca 0x7bc78c41859256) (w 0x9dc1358d6e9dbb 0x3ba60e582a51b12 0x1e92779c1bd1c69 0x23943d84ef58252)) (q (w 0x56c3994eff8a62 0x21140ae875c9e03 0x3c360b18ac29e07 0x27ba78ac1570f95) (w 0x3c5443e4f2382d2 0x3c9e1ed8db09e2b 0x642795c16914f9 0x9dc1754f2d80f2))))) (q (q (q (q (w 0xe761ce84989e73 0x126617681f51d91 0xbb417582770339 0x3d0e13c8fd49e7f) (w 0x257a4bec0e912f9 0x201c2da4f4f8d62 0xe242cf83ca900f 0x184c7a74f5180e2)) (q (w 0x8e426f88070dd6 0x16d4327895e8c27 0x184611c86110c2a 0x1d7a30ac4ab0f35) (w 0x5d4088464f9e02 0x5843cf4f018182 0x3d86255879e9e9f 0x1df27b4c1ff1f31))) (q (q (w 0x1f027bac78902ae 0x1aea7bbc87302ae 0x1e8a35dc7d902ae 0x9ec6124f798956) (w 0x3e1e21d8130984b 0x23627ccc16114f9 0x16641e748d98bfa 0x3ea60c7812c9f4b)) (q (w 0x8b2779c2491de5 0x3ebe2cd8249037a 0x1647dac00d1a55 0x3ede52e82ed1e7e) (w 0xbaa7e6ca371e7d 0x2fc5954fdb833e 0x3f7e1f683c49657 0x3f9e0af815d0e45)))) (q (q (q (w 0xcd27f8c14b0251 0x1f543c44ff58852 0x1d340b187a28fab 0x3fe61bc8ab09fef) (w 0x72404485a71985 0x8cc0ef8edc9ffb 0x12843d24edd8462 0x127c3d24fff893e)) (q (w 0x40360a787caa007 0xb8280fc1670f49 0x67c25482ad01d2 0x408e0d481a50336) (w 0x409e286850f0b81 0x26f64af82391379 0x25227fcc3131ff1 0x3102814c3230622))) (q (q (w 0x6e42944c418102 0x3ed61c38fb4a057 0xfc206cc0d9201d 0x5643a8500f9afe) (w 0x1e64551502d8e4a 0xac4421502f8942 0x29b68138a6c8563 0x14d47b181d71c35)) (w 0xe1b9e5e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,252565762575990229080561827846),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1188999232510689289),(16,123160269013145),(17,12886425686),(18,5111783787106347393113879137878188),(23,9187577560622870315190),(33,9335174031759700852888),(39,14942272563558670942214),(40,62871485216827957081940110),(70,4827763193918320733557128191672454),(78,7711639835105849180297),(91,1004403328727646255),(98,869294244556415123),(105,869295344000442415),(106,100065758928919),(108,819742003801022487),(109,8929066399923296059506),(110,123709890469974),(111,842273747646120104),(113,716156463526002742),(121,100066162573463),(123,71939794188743398680805580),(126,1072082975572320985181528924174),(133,810742502202146832),(134,8117544775266906382489),(135,626472924513770034453660074178),(142,16242163919),(146,586850375942205011821372760096),(149,136349643186265),(153,1121529913448792245),(158,1094503917571096749),(178,8892344075503443116185),(194,136354341593271),(201,80273610948643),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,26911473698),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(221,1324114369164140550),(227,5111756551216299013700069774164103),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(237,9150639005139001606187),(246,91284894117785883143168038),(257,837765199746654346),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(267,981886985563258967),(306,1080969475564880016),(307,1425454),(312,12550840467),(319,837769598330101906),(320,601709892007997351097684795526),(321,1089973376486105234),(330,100616455241785),(331,8892389116998751461521),(332,9187564043222958579883),(344,1135007166018035737),(345,1103507265045233832),(366,1116998273120780461),(367,9150454355355659141272),(370,102265118662742),(372,102816284008587),(377,614091710584585833374241366214),(379,1121523314298642585),(381,1053962172055666794),(386,119859250970780),(400,8855301930079440609313),(403,824246703410585742),(408,626472924070831977511016300697),(413,10604142622),(415,12027736546106405347334),(416,5030631860934739883213973156462736),(421,113263121064070),(422,4665506392969185958954794556178566),(424,139102986395821),(441,1103514962096447634),(443,1486246157188956235),(448,76473524235187893671886987),(454,1053962173398221003),(455,981897982156300426),(456,73148646162831088764993674),(457,1053962173263995018),(458,704570),(459,86441406047601588206510097),(460,16644571200),(462,3689767698990916763714),(470,68917073752787108832157841),(480,75264524651099022461124785),(483,936862535504150670),(484,1085495067505451184),(500,8523328107792261324935),(502,8892357580805304344770),(504,8412728724089973891266),(507,1085491219147604103),(511,11142189240628413808657),(512,16913317975),(513,8892357587952331268290),(517,73450656261288018413158559),(526,119860996235410),(527,133055135768722),(528,133055538421906),(540,810735904394248338),(555,1117015863091470423),(556,16644980823),(561,596756016009306079610210091161),(568,136354476007576),(570,819754099772031030),(576,1008926175781961824),(579,1067475172176052429),(580,8191340772508183404746),(588,1026923531659968651),(589,279803768576604364068803043350),(590,616563056637872157411526312093),(594,1085494517682217105),(596,7158165463545855164550),(601,76473745654664121420308653),(606,7084382990852992720960),(617,711652313672720417),(629,7158178974346951868550),(637,123705729622155),(639,15705358563),(640,16242229475),(641,16242262243),(642,1013431973694398609),(651,106115153797167),(656,9334921798841802350742),(664,864774697848676383),(665,1621361843598311496),(667,1085494517279621265),(674,1080992019110232232),(675,74962293209714411527602344),(676,1117024664621220008),(680,13355929156955920621615),(683,131407546204387),(685,15705358442),(686,8781690634856899731625),(692,599234314308468964192217809034),(694,1090000867967975594),(698,4021867640762111950914),(699,138553096126523),(701,9335174030110903369933),(705,8781708637711677890730),(708,2064566),(710,76171182126831493394571434),(711,1080994218401956012),(712,623997044324487282064988283088),(713,1135039063399170220),(726,981890276178485279),(728,13577853039093062697008),(731,9335174030106943537182),(732,1026919682966642856),(735,1139534415615213598),(737,623997043402050974995499638963),(759,1040455773703315625),(760,76473450448210498046935221),(761,1117027414004564148),(762,1117027414004367540),(763,1135041812513849524),(764,1135043461982617780),(768,1139547609419407541),(776,36574175408367542557073440),(777,299615645240530850851462701088),(778,1139537164394782822),(779,122601586933790),(796,1139544311555612853),(799,1751936541212688390),(800,8671005664617468125323),(801,1769950939722170374),(802,130857454854339),(803,6711361570),(804,1823994135250616326),(805,26039058466),(806,27448344610),(807,7084234350619175419937),(808,3514655),(809,3547439),(810,71939277558301695017074823),(812,8523413698178970861711),(813,15436824666),(814,3318029),(815,3350797),(816,3481873),(817,1139547609419653304),(818,3547409),(820,3449113),(821,3547417),(822,71032730835103358228185226),(823,3383583),(827,9187573042176412975271),(828,15436529779),(829,26374602786),(830,26643038242),(831,1982620),(832,3186983),(833,27112800290),(834,12550791341),(835,3186987),(836,16644276311),(838,138553096355998),(839,86747548829283254440157198),(840,1121528812863299737),(841,3481903),(843,66196326490279354777616518),(844,133056343834720),(846,122607761612890),(847,138548666441817),(848,3178554),(849,1058448728514674830),(851,80273610948675),(856,3547457),(857,3318087),(858,14315123807345938333762),(859,14942313105852063088706),(860,80273610948709),(861,58034269170230913495998497),(862,15052993570294320398402),(863,1035908187906162790),(864,1085473625350676640),(866,3383631),(868,3481935),(869,3514703),(871,139101979648157),(872,3383639),(873,3449175),(874,3383643),(875,3416411),(878,1085496717980950733),(879,1089951383434608754),(883,279807093454708262015361998880),(884,15772401871),(886,1080944184179867760),(889,1008893187613794337),(890,41377110011421931281792250210439143607),(893,1053944579265749130),(894,3416427),(895,32342381650910976496230442),(899,626470506366937860168909824145),(900,85771705991302),(902,1094503914618151085),(903,1116972981198831736),(906,828762947891486873),(907,3449209),(908,1058442130840871051),(909,67103057766501668680491147),(910,8781663602815117344928),(911,139103120875733),(912,3383659),(916,8412544060560386654376),(917,129207717552333),(918,1080969473349263407),(922,68915893003520612515602600),(928,138553096355871),(931,594281947880267333963476230187),(939,684627416971264024),(960,1099011914909565140),(961,2974049),(980,837771247530205330),(981,2064614),(991,12215091315),(998,999912927401263243),(999,828762948898070675),(1000,819735405792378934),(1001,9335142493365619548306),(1002,864776900026572833),(1003,981897980947972174),(1004,864771402066083904),(1006,1026919683100868776),(1007,139104395952333),(1009,927843788423651406),(1011,98967590600790),(1013,626464154967882281907512410129),(1014,1008886590141939808),(1015,819738705199775887),(1016,64080595611984007657504902),(1017,8781686127410525364429),(1019,139104530170069),(1021,133605831188693),(1023,133605831123122),(1025,138550546104488),(1027,34155991763778153507848224),(1030,8412715217139382436040),(1033,34156139369260888915304480),(1034,1121530462130856089),(1035,8486186877131357364311),(1036,9335065933273680707744),(1037,139104597008557),(1038,120407261962382),(1040,8966176093294126809288),(1042,102266795909178),(1050,136902150971545),(1052,1884342),(1062,1008908579233275962),(1066,2195529),(1068,15828445955697402314784),(1079,1139544312495554741),(1096,16175128798),(1101,589330189051624734467613622470),(1131,138553566175393),(1132,126458467917914),(1133,837753099681783832),(1138,711652310518341665),(1147,1080962878159519856),(1151,1116991675178483832),(1153,1139547061408858291),(1154,1080947480969617497),(1155,136355549855856),(1156,16242229369),(1169,8264925050529462878257),(1170,200118431989836),(1171,12322934001327489499206),(1172,1026942225639678146),(1173,2031846),(1174,1445681871819456526),(1175,16241639454),(1176,1117012566838853752),(1177,1589806406348177440),(1178,19647110820264355939139598),(1179,1094503917638443206),(1180,3383599),(1181,12986944725439260139551),(1182,1292586425275514912),(1183,1589788262728384526),(1184,3689727158896883679266),(1185,1080983769819889776),(1186,102260688994335),(1187,130857723322563),(1188,614090803816416130059610947782),(1189,8412728727937257570461),(1190,34156139382775536758947882),(1191,8412670175645416308881),(1192,8966144560396730990760),(1193,3547423),(1194,111526358554691710335696904),(1195,2031858),(1196,1135035761440448555),(1197,828762948495417479),(1198,8781690634856765464745),(1199,11806425149669892284448),(1200,122056462155809),(1201,16308986003),(1202,8929215044004196466834),(1203,1008926173902405691),(1204,1117012564959494203),(1205,34155991763778151293124625),(1206,1884281),(1207,76473745663680668939780273),(1208,16644489303),(1209,2031798),(1210,16644882614),(1211,11142315338119512449038),(1212,747786512751789650465547075598),(1213,8855364996965891448886),(1214,6752197464743073595422),(1215,1121529912375025817),(1216,1094481374629412998),(1217,9335147005214604058805),(1218,837771247731761298),(1219,139104596893867),(1220,1013431426891644992),(1221,995401077208334400),(1222,1139543212648366288),(1223,1044962122311065775),(1224,9187564043226314105007),(1225,1139547611231568050),(1226,11142342353119535570958),(1227,1013424278857834649),(1228,1121530463808848073),(1229,109411771653779054783848495),(1230,80273610948694),(1231,3514721),(1232,2892097),(1233,1008893188419747873),(1234,16644964464),(1235,8892344075504450085024),(1236,24181431311148993462222862),(1237,29319845736440270149992480),(1238,138548264124550),(1239,68917073748282960456048834),(1240,76472970819346635487969433),(1241,9335079445721964413122),(1242,1139531664957218976),(1243,76473081513328474905501895),(1244,8781690611216795689130),(1245,16107044919),(1246,34154552733070276633559054),(1247,2072805),(1248,113812541137055),(1249,16980418780),(1250,9335174031209945039000),(1251,2064632),(1252,8486326530506415587462),(1253,8929264569304701395113),(1254,12886392896),(1255,1884316),(1256,12215107614),(1257,7600743167640612773912),(1258,8781442908839042203787),(1259,106114617548960),(1260,16912924759),(1261,1040432131183337622),(1262,9335079443522806939842),(1263,4427668968992734986264),(1264,16644833376),(1265,1135013221050490926),(1266,8781582520977380950175),(1267,16644522042),(1268,16644292638),(1269,98967590600860),(1270,999895335282401419),(1271,999887088878035091),(1272,1139547611231617208),(1273,8855306451275885166736),(1274,2892079),(1275,8855504605810728960144),(1276,100066162040862),(1277,7084265876919165763648),(1278,8929287105995609694383),(1279,1121502422369509521),(1280,136352328237120),(1281,6711509026),(1282,16241918016),(1283,132504104665263),(1284,1139547611231699122),(1285,6789212565475876470904),(1286,1094504467595583658),(1287,15973753039),(1288,34155733468823776722681870),(1289,29319698112943135964528654),(1290,626472924403017505269532344504),(1291,1135044010932306022),(1292,1139547611231748312),(1293,2744607),(1294,29319661219454985995280398),(1295,1121524407836917846),(1296,106115288711321),(1297,132504104575136),(1298,123708011618457),(1299,123708011634841),(1300,126457260597382),(1301,1139544311757291745),(1302,1080963428250927248),(1303,1044962120432017583),(1304,1040432130981970062),(1305,827030387648830269847115128846),(1306,130857387450534),(1307,12550791307),(1308,139104932995265),(1309,116560246309013),(1310,138555110088899),(1311,8781492448984833450123),(1312,14508844000472858901004302),(1313,8929061902373466005673),(1314,1982567),(1315,16711983288),(1316,842274297670213779),(1317,1085498366644265136),(1318,3481969),(1319,1080987070167130256),(1320,8855301943827295961232),(1321,8523395675534191083655),(1322,9150454355355390812312),(1323,11806208971939372072977),(1324,1982694),(1325,7084382987553988771984),(1326,14899962051),(1327,76171219038350535755694252),(1328,12550873269),(1329,450396248902615046),(1330,12550594707),(1331,1116998270905163831),(1332,932345738918355079),(1333,9150422825756194070571),(1334,41875732783975197918256952181849161922),(1335,711654513233231905),(1336,1058466322848465038),(1337,76473745663680117640462504),(1338,1071985919098216587),(1339,1139532216458133582),(1340,1072180898822108328753438646286),(1341,16644784218),(1342,999899733328912537),(1343,139102986346675),(1344,1071952929991499918),(1345,69822624248208381566926986),(1346,139104597278829),(1347,134706416476306),(1348,132504104657065),(1349,8892330556458223648903),(1350,16980344941),(1351,9187564045973885362352),(1352,1080977169931051089),(1353,123708011438230),(1354,1085491220020134095),(1355,8006823787225169526929),(1356,76473745596115677668245698),(1357,1004408832058007711),(1358,1080959577744744497),(1359,1080943079768596527),(1360,10551893420373096783894),(1361,8412728729038447247554),(1362,8412710712439907877058),(1363,936862535503962271),(1364,8191291231262544814215),(1365,16241590296),(1366,8855301946026721869968),(1367,8302034753246813479069),(1368,9187505493132019597506),(1369,1116998273120706712),(1370,7084387452663326171179),(1371,9298280542513911234761),(1372,1013431425078870080),(1373,7084382990303103352984),(1374,75264635363109006095352008),(1375,1121515066820534441),(1376,1058442130840731787),(1377,999899733328912531),(1378,999886538987937931),(1379,1022417731398590602),(1380,9298280542513307254996),(1381,1094477526070509718),(1382,1013431976446238880),(1383,9298028309594804486316),(1384,136902151168160),(1385,1013431976714641568),(1386,9335115473968959127704),(1387,616563056637872164009267445920),(1388,76471679376112044857458838),(1389,119310837670022),(1390,12987016787981636993041),(1391,16308986039),(1392,1013431975707648145),(1393,15772115083),(1394,70424098393610353373347857),(1395,136905573990569),(1396,119859250954271),(1397,869295345343209638),(1398,626472924476817994559859818664),(1399,1094498968359362743),(1400,9187564043225643098295),(1401,8302034753246612430993),(1402,1071983718934585510),(1403,139102986576077),(1404,9187564047074940551344),(1405,68917073730263064254103705),(1406,747786513489713412628992614414),(1407,106115221397657),(1408,8412728726838417309849),(1409,932341341543014542),(1410,4827763193918320733557128795766928),(1411,139104933011676),(1412,9187577559523492823249),(1413,716156463458951307),(1414,1589814654229102662),(1415,29319698112943136233275424),(1416,100616656593031),(1417,3689646084755191750662),(1418,1094475876803010707),(1419,1085494518957400233),(1420,16644817103),(1421,12987052816778589241376),(1422,139104597450925),(1423,1044962122311262374),(1424,8781650092566125297799),(1425,1049444827861950624),(1426,139102986543307),(1427,111225344855148633803726895),(1428,8486331036855090659496),(1429,116010826260627),(1430,6752197464743073595478),(1431,1067476821644869837),(1432,9187550532427432263849),(1433,1117027414004105365),(1434,9187550532427431993513),(1435,1121529913046130869),(1436,71939646596776409689555138),(1437,8781690634858376061063),(1438,1121530463808970968),(1439,71939277558301698171396231),(1440,73450729886136926427553966),(1441,139104933011692),(1442,1139547611231781084),(1443,1058472916629209118),(1444,1139544312226996437),(1445,581901340111485294469973606594),(1446,623997044361407791257462669479),(1447,1121529911972389045),(1448,9335174029561080512725),(1449,1035937327380496551),(1450,1121530461929537689),(1451,601710194387062244390360170690),(1452,1139544312227045589),(1453,76171514204247570341306537),(1454,589330491467565092710152233102),(1455,626472924476808986261361860760),(1456,999897534305656979),(1457,1121528814205984976),(1458,101167352135815),(1459,1121530462130938039),(1460,8486331036855090684078),(1461,616567590700032066023480500418),(1462,1094496770007458005),(1463,76171292834334579537576138),(1464,297137347494842347175700660290),(1465,8191178615430451437703),(1466,15503966415),(1467,15772426447),(1468,75263491412736369298186390),(1469,76473745654662473629475025),(1470,34155991687204313848217632),(1471,106115154288793),(1472,16980541533),(1473,8781713157805590683853),(1474,599232499111769452597506064552),(1475,76472970819354333076275345),(1476,71939757254709658328088714),(1477,8855148803289835233310),(1478,139104396075228),(1479,9335079443521531822237),(1480,1139547061408899245),(1481,24495554594),(1482,8929264565456209174663),(1483,8892402627248079315142),(1484,16443203765),(1485,132504104468625),(1486,1085498367919333575),(1487,1085498367919333552),(1488,8892402627796627103889),(1489,623996742166823858302160109778),(1490,1085496717980573866),(1491,1094504467595583690),(1492,10738704477),(1493,999912927401263239),(1494,540489686490611746),(1495,139104597450987),(1496,9187564047074940698790),(1497,626472924550622984155038154904),(1498,1139540463063883979),(1499,8855491099955487432747),(1500,12550856885),(1501,8191075032088863449223),(1502,15772475614),(1503,1071983720075436198),(1504,1139543212648243401),(1505,74962256293718160435437736),(1506,15772115117),(1507,9298244509318174744777),(1508,1067475172243235021),(1509,1067478468093370536),(1510,7674750846159474008206),(1511,1094477526137757862),(1512,534854176828936409132123234440),(1513,8412710713539151020189),(1514,7600896314764337471503),(1515,136902151168176),(1516,71939646596776408078729384),(1517,1139544862318362829),(1518,616566986015765833424005963970),(1519,8781690634858376126599),(1520,1950160347839463456),(1521,13577312602189237706800),(1522,8892357580805304238225),(1523,1121523315976560841),(1524,1121530463204548777),(1525,9187505488733100589209),(1526,16175161566),(1527,589329280992043316809592660106),(1528,76171514204269013838307544),(1529,623997044361412295409798979800),(1530,67707520608741791562473503),(1531,139103993299117),(1532,1058473471284396103),(1533,16241836119),(1534,139102986543277),(1535,616566986126441793166587314370),(1536,1139547610493149365),(1537,139104932823221),(1538,68915893003520062491336849),(1539,842273746773524627),(1540,1121529912375042229),(1541,1121515068766740661),(1542,1121523865061089449),(1543,1121523315305275561),(1544,9335174030111171870889),(1545,9187573052623585460403),(1546,7084346957107501006992),(1547,120960574972061),(1548,684626314707779617),(1549,14765236257),(1550,119310837670039),(1551,87971600719887),(1552,9335174031210683580598),(1553,136349643104280),(1554,1094498968963309715),(1555,1071985919098724522),(1556,626472924476854024459007885506),(1557,9003105606937009922230),(1558,9003105606937009897652),(1559,139104932954293),(1560,1589832798117167152),(1561,8412715217138912657565),(1562,1026942225639629000),(1563,1040432681274704047),(1564,10551929453568162258958),(1565,139104597270685),(1566,8929151952371149299727),(1567,106114483216529),(1568,71939757236698559762653323),(1569,1121529913046376658),(1570,1094496769940209811),(1571,76171219038350535755956427),(1572,75264598438093461590319316),(1573,1121529913046425813),(1574,76473450479740094625972418),(1575,106114684543133),(1576,139104932954342),(1577,8781695141206782566535),(1578,564568668182831995553506893969),(1579,1121523315305160857),(1580,1121530463137489065),(1581,123157516910679),(1582,76473708765688922161709228),(1583,8855274904080005603375),(1584,15973703887),(1585,1589832797848731696),(1586,34155991763778151360233489),(1587,71939277558301698372518023),(1588,1139547611097563312),(1589,120956816359457),(1590,16644243480),(1591,8965959893569615552647),(1592,1139547609419415733),(1593,74055303647563062036398239),(1594,932341339932188702),(1595,626472923923402159352547131552),(1596,1139544861915709645),(1597,139104530170037),(1598,76473745663674069454094493),(1599,4888650044064862661540323073261762),(1600,75264044999737504878420162),(1601,824246153117777944),(1602,626472924403076050965243756749),(1603,1139544862251368625),(1604,139104060121269),(1605,9335174024610325127337),(1606,1135041812513890484),(1607,711654513232846881),(1608,34156139337730741036646417),(1609,581899224122280501407271682186),(1610,614091710584585833374241325254),(1611,116009685147786),(1612,122606016217118),(1613,1116992773347090489),(1614,2031772),(1615,7158106907954941935754),(1616,1094503917571096746),(1617,71939277558301698439897227),(1618,1085463728873529489),(1619,1116976276310319127),(1620,8412728729037172129949),(1621,133603213615274),(1622,1080966172667240479),(1623,837769592356388895),(1624,133605831155925),(1625,8781442908838572466311),(1626,15772115119),(1627,1094503917571219669),(1628,8892402596458196713614),(1629,71939277553795349765021835),(1630,119861331779730),(1631,15200554014284406333471),(1632,981886985562406943),(1633,71939720181062681064751242),(1634,8892402596457726746766),(1635,8781695141208057569449),(1636,123705729720462),(1637,16644685902),(1638,119861331779735),(1639,4827792908710909820252891741536394),(1640,1085491220019667089),(1641,86445796863591736867545110),(1642,106114483224721),(1643,128106460790951),(1644,716158662683549838),(1645,136351522848936),(1646,14631223386),(1647,1040428282691272873),(1648,869296444452053046),(1649,1360178899908419598),(1650,106114483200145),(1651,990911777272397855),(1652,16175055055),(1653,999905782454812831),(1654,932341341542989959),(1655,136354878406714),(1656,34155991687194967395319822),(1657,1139533865859899488),(1658,873796744135131270),(1659,8966135548799832473746),(1660,1040432681274695830),(1661,71938244391981243870298246),(1662,8892402627794479456427),(1663,71939609680754869359984774),(1664,8043465016613079097377),(1665,65288783381671362860073107),(1666,1080983764853022751),(1667,8781690629910171271334),(1668,34155991763780352463994912),(1669,71939498968770178855747726),(1670,1080983769819512863),(1671,9335151502766045298844),(1672,1121523862913589427),(1673,75264561540079722029277330),(1674,1121528812259319953),(1675,15369437304),(1676,76171514204269011489185942),(1677,126456722808896),(1678,132504104665261),(1679,8929151952371149709393),(1680,12550529163),(1681,1053944579064422543),(1682,1071983720074961031),(1683,1139531115805270173),(1684,824246153117778006),(1685,1089993170312839314),(1686,100065759912075),(1687,1008912430208901216),(1688,626471715551038917278556504230),(1689,7158165463547197513866),(1690,8117522254519789093010),(1691,12215091287),(1692,129754184654891),(1693,8486371569801828384942),(1694,564568668182813988304104718493),(1695,1040445877024710791),(1696,1040450824827379878),(1697,1139534415615705178),(1698,76473745663680668939780263),(1699,126458401448070),(1700,9187564047075276095689),(1701,1008926175781453855),(1702,15436611648),(1703,16108011632),(1704,927828394320977935),(1705,12322888959833724805134),(1706,13577312602188029493265),(1707,1008911880251637793),(1708,12483739734),(1709,2064487),(1710,1135012666797334575),(1711,9187577558973266985127),(1712,594281647051044256415279153184),(1713,12322934001327489499150),(1714,1139543762806513837),(1715,7600923336362504347663),(1716,8929021365024385925136),(1717,16644980966),(1718,71939498851661743459262606),(1719,564559297937638673671957897362),(1720,9298276039463032750258),(1721,8191142586633432514695),(1722,55012618834602977764950150),(1723,71939498793112749145948328),(1724,12550774923),(1725,810742502202261534),(1726,1121523862846480534),(1727,139104530211029),(1728,864790096045736000),(1729,58035339234529919429312576),(1730,626472924366146514227314466984),(1731,7084337941660231131200),(1732,8523269561548874842287),(1733,72844938756707060769087634),(1734,6491118844266153468700924303376398),(1735,9187568552321285021865),(1736,8781690634858308878470),(1737,8966189605742276296870),(1738,8966189605742343676070),(1739,1071958427885191337),(1740,999886538719502471),(1741,13023838208638473871374),(1742,121510666330258),(1743,71937949244090909535092874),(1744,1139539913509036205),(1745,8781708649256550097035),(1746,460566591502090736751757869194),(1747,596759038582136557562832109744),(1748,1085494518353567920),(1749,869294794446463030),(1750,139104395968705),(1751,106115422945453),(1752,12322906976431257542726),(1753,67404772608979124358602918),(1754,101716973584541),(1755,1058473471284658342),(1756,549707643542602087922421284998),(1757,1135030264353185839),(1758,16175194339),(1759,123705796845710),(1760,1139544862251368620),(1761,1071983720075149417),(1762,75264524673636264870224048),(1763,99516541018265),(1764,1121502421899878560),(1765,1013432525933666450),(1766,36574175493945280184918033),(1767,8781690634856295686279),(1768,8781442908838773792903),(1769,8412728724089973784721),(1770,1071953480082710663),(1771,1004399485672153223),(1772,1026919682631073959),(1773,1139547611030438069),(1774,9335115476167445512386),(1775,75264524673627466696597649),(1776,1085496717980590253),(1777,68917073752772812697968785),(1778,1008923428546789520),(1779,1067475718978773158),(1780,101715430023198),(1781,279803768724178326555694850080),(1782,1013431425616298014),(1783,16308986037),(1784,71939720181063231424790694),(1785,8781704123665549222057),(1786,134705611301043),(1787,65289410570967669760229521),(1788,12322861933837510909966),(1789,1139543208487010334),(1790,16644177936),(1791,2398328957001978265617),(1792,1121528814205984944),(1793,131957033476281),(1794,1094503917571219657),(1795,136902151110825),(1796,596756016009306079611686912194),(1797,1139547609419653289),(1798,15436333086),(1799,9187550532427431927977),(1800,5030631864864080928426838770172072),(1801,8043735295270669844679),(1802,8043708269824413597895),(1803,16913416422),(1804,4888650044971741538728028323463344),(1805,5111783787106347402141422176354478),(1806,1121502422369714342),(1807,623997044361407791257462661287),(1808,106115154485408),(1809,1121523865061171383),(1810,136354475475033),(1811,869295344739156113),(1812,134704335896755),(1813,1080981022584717456),(1814,927825092632322126),(1815,1103483076057931942),(1816,8929233021562488823895),(1817,106115221545133),(1818,1071953480082833547),(1819,8929061902373466046630),(1820,15772401839),(1821,1099011915513651410),(1822,7158160953350030549130),(1823,1071984816164249742),(1824,616555801939071663091001532552),(1825,132504104665134),(1826,136904567423128),(1827,873801143792361606),(1828,15503966383),(1829,7121262966551994310710),(1830,106114617442449),(1831,7600878300365559554063),(1832,1139532216457936950),(1833,123159866613912),(1834,106115020071065),(1835,15772377295),(1836,5050916748231932654310808907808912),(1837,71939757263726204841115790),(1838,9187550532425552830630),(1839,106115154485424),(1840,8855306450726129352848),(1841,927827294809759825),(1842,71939831077705953421156518),(1843,4929100957977402469016370397888576),(1844,828762948898119827),(1845,981899631557959818),(1846,1008912430208786528),(1847,1071985919300157646),(1848,134156727894211),(1849,132507124932784),(1850,75264635363083714307678375),(1851,1094475325906346131),(1852,601696894284332867983982583872),(1853,589328980125755559897210118278),(1854,75264635363083714307678358),(1855,74962256325246109491724454),(1856,9298262516566905512115),(1857,1013410532211024019),(1858,842270998732857511),(1859,106115221414045),(1860,1103480874954039442),(1861,8929296117045168758982),(1862,8929151935872904601615),(1863,58639691477383589835980938),(1864,589318098354388868700751118474),(1865,8265069165717538734161),(1866,106115154387104),(1867,100949475365900790123339790),(1868,589329282578656980075942346920),(1869,76171182144862937689759914),(1870,39549157744366023161490262293113553030),(1871,1116998822809297016),(1872,1135030264353185966),(1873,1121529913717293120),(1874,15033327712),(1875,16242180192),(1876,13355924648408021327914),(1877,123709823869130),(1878,1121528811319910573),(1879,72846562340433964538658987),(1880,139104395952301),(1881,8523269566496677159081),(1882,124806650757288),(1883,8412557571359201657000),(1884,869295345208918169),(1885,8412526040113757872262),(1886,1135041812513841332),(1887,8929151952371149840465),(1888,106115154436265),(1889,136902151102633),(1890,15101190319),(1891,120410617798858),(1892,1026923531660001448),(1893,106115221545105),(1894,869295894897696928),(1895,133603213631658),(1896,896317493198766215),(1897,1094477526137757831),(1898,68915671629080378624761991),(1899,102816619511955),(1900,1139547061408858292),(1901,91277847339953085911261201),(1902,589328374371474593181169139854),(1903,1139547609755197624),(1904,1049461873043996824),(1905,594283158688024219005331275946),(1906,101167351849095),(1907,136903225057464),(1908,571997214079769719010428903599),(1909,75263934283211826116313222),(1910,9298262511619103187123),(1911,8781474434036232470663),(1912,1058470170803429546),(1913,8892402600856377434251),(1914,16912744596),(1915,9187577550176569983128),(1916,1040432681274720431),(1917,69823878640316744065187990),(1918,71939609680759267473563782),(1919,864778000075071521),(1920,55616380669045303061651592),(1921,7084387477404552478753),(1922,9298280542513306992820),(1923,15503990991),(1924,1121521114201645228),(1925,1004423126850265222),(1926,8191178614880561422481),(1927,810742502202212376),(1928,10551929462364255281166),(1929,8523413698176957669511),(1930,1135012669817626657),(1931,824254950418882710),(1932,1026919682631098536),(1933,927840490828922958),(1934,136352327458880),(1935,981890284366577728),(1936,1139547611231748280),(1937,999886538719518865),(1938,828762948898177171),(1939,100949475383920686996774982),(1940,119857236893727),(1941,999899733261754513),(1942,554655172496277458115187900559),(1943,75264524642109965081100456),(1944,1139543212648317098),(1945,16242229430),(1946,1089990964241981471),(1947,1089990969074270239),(1948,12550856851),(1949,15436316787),(1950,8633913996085943459883),(1951,873801144329126022),(1952,1008905284121591904),(1953,8966135553197946101906),(1954,86871888322619),(1955,102265185861723),(1956,837756402310529047),(1957,1139534415615557826),(1958,1008885483583037465),(1959,1080952431926517872),(1960,8670969628123867521163),(1961,1035926881885814886),(1962,9335079445721964413084),(1963,1089970077414260850),(1964,8781438404139701903502),(1965,70727990267133884027461647),(1966,1008912431752405088),(1967,8265010640911474581563),(1968,1139542661952921712),(1970,1085495067438088337),(1971,13023757126250176700438),(1972,8781708649257690849419),(1973,999887088877953159),(1974,1121528813870317752),(1975,134705208270944),(1976,8265069139324829949967),(1977,23878056036510077672480790),(1978,864778000343506977),(1979,8486367051903113371681),(1980,1139547059999432824),(1981,1982519),(1982,75263934179643328942039193),(1983,16711983320),(1984,8855301948225745174700),(1985,1013431426757107798),(1986,837769598330101899),(1987,134704940097693),(1988,8781492448434943303822),(1989,71938207552557735208149165),(1990,1099011913835569335),(1991,138553095315487),(1992,8744797145060078903469),(1993,14765260886),(1994,86441406191725022686732313),(1995,8781474434036165386382),(1996,999899733261787289),(1997,828762947891437703),(1998,1040432681274515591),(1999,1013406134097387665),(2000,614090803816416128956676489358),(2001,1139547609419391129),(2002,8892330556458291216526),(2003,120956816400531),(2004,554663635604190547126873391248),(2005,102816619053142),(2006,747746615026361894596247896098),(2007,1085468127255675049),(2008,2031803),(2009,8523395675534191108231),(2010,1089993170312880267),(2011,8929224051201773330566),(2012,8781582520977380950155),(2013,8781690634858308878479),(2014,589330188498078278923557355655),(2015,1121530463808970936),(2016,1121530462734844057),(2017,9187573052624927580329),(2018,9335137999663073198253),(2019,5111783787106347402141972267663531),(2020,9335174031210079535316),(2021,1013428677307007121),(2022,873801144329429126),(2023,999846400638591007),(2024,13577312602188029632529),(2025,1139547611231772845),(2026,1094498968896159890),(2027,106114684526745),(2028,869290945887281238),(2029,873801141846098054),(2030,564568668182813991052883787921),(2031,4888650042855715440461663555862722),(2032,15973605535),(2033,1085473625216540847),(2034,76473450448206100000424093),(2035,684626314707607585),(2036,589329584920792334981152489639),(2037,102265051111455),(2038,564568668182832007651624870082),(2039,87971467567251),(2040,10537304097),(2041,9335174032305966874710),(2042,8412692694742863511746),(2043,1116981228945211408),(2044,75264044999738604926918859),(2045,616566985757479887895810031776),(2046,70729798237272470224715911),(2047,15101305051),(2048,9335174031210683621558),(2049,123709890977948),(2050,122406174417886809864421391),(2051,950361788171845811),(2052,1581142),(2053,1139543212648169648),(2054,1134993971878305817),(2055,76473524235189542268297410),(2056,30225580672271335293075471),(2057,1121515067021918389),(2058,626466576952155204009168748704),(2059,1089998668676251814),(2060,1292559484488859662),(2061,73451025250240727960830086),(2062,1121498024323154006),(2063,138553565913247),(2064,1071985917487882413),(2065,614076899472173896322188918918),(2066,1085466478122246230),(2067,132507124932816),(2068,74962256325246109626417347),(2069,1044962122311188519),(2070,702645114417717281),(2071,1013431426891710658),(2083,133054732099662),(2092,7600923328665922953231),(2096,134702188167317),(2098,1139547057717436589),(2100,13023910258534722691104),(2102,1026923531458674856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db24c2c98505fd 0x5467b4f639546 0x200a818c317062a 0x6d40d790338366) (w 0x46414580cca06b 0x15e407b50378226 0x299e5338826a073 0x26a21c6c3a10719)) (q (w 0x1c9281dc37503d6 0x182c439503d82a6 0x3d343de460b904e 0x1ce2269c4d30ed6) (w 0x3d36456886702be 0x21aa81fc14f0ea1 0xb3c7434d019a02 0x32a40b389a6a083))) (q (q (w 0x410e2cd863c934f 0x2cf26cdcd9b09b9 0x56439f50458bc6 0x30327f3cfe70ed6) (w 0x2ec3d450498a82 0x2af67bf8abc8f53 0xb5616a8abf1b91 0x3ad455fc2d31d99)) (q (w 0x37260bb8e5513ae 0x3b36202818309e9 0x184a46cc8d911c1 0x3dd43ca46118c22) (w 0x3dd612785368c27 0x2e7e2bc8595173d 0x21b2825d02d0f11 0x343a327cfe70c9e)))) (q (q (q (w 0x7ac37f504d9366 0x52c72684d28dff 0x52c5cd84d2a09f 0xc861ed8320a0a3) (w 0x414e3c4903f0ef9 0x151e2a38b230b91 0x2c8e13981ef0fb9 0xbaa82aca371301)) (q (w 0x32ca591c2ed1646 0x2b143ab4cb3839a 0x16940e08e5c8eaf 0x383e2d28e0e9cbb) (w 0x86a82bcd79001d 0x5c427a505b9aa2 0x8f449a505d880a 0x55c3e4505f80c6))) (q (q (w 0x55c3d6506391de 0x13743ca50679066 0x50c7968148a0d7 0x41be0ef896e9e5b) (w 0x2d0a576ceb515d9 0x40f43be50718752 0x67c0188232a07b 0x3bba839c2770546)) (q (w 0xdd42a94eef8062 0x1941178266a0eb 0xc5c738507780be 0x177c2c283351ce3) (w 0x1eb283cc9c3168a 0x282a06ac0d501b2 0x142c20140d984de 0xec768507b862e))))) (q (q (q (q (w 0x178c0ef89509da3 0x14fc10886230c56 0x37167bf8dc51a92 0x10ac3138abb0bb1) (w 0x2ac46e24abb8bc2 0x142c6de907b1366 0x12b4258849f0f02 0x7526e2c5df1ce2)) (q (w 0x9345eb41d58066 0x41f62738626a0f7 0x16d283fc063026d 0x36dc4885081975a) (w 0x17ac48f4db78a9a 0x1af432f805ca107 0x421627d86de8cbf 0x2fe2843c9a109bd))) (q (q (w 0x1b1410e83b30372 0x56417c86a91272 0xf4440f874b187a 0x2d8c11a824304aa) (w 0x2ce4281857d1c02 0x3d5c54a87771172 0x21e4157828d0596 0x2cf48248ab717e6)) (q (w 0x227c47d8af10c56 0x14d42cb8f7b107e 0x2fce0bf87a0956f 0xf2c279809b04be) (w 0x2ffc58b8211098a 0x2d8c2c88c47131e 0x11841fe85031b4e 0x23ec55b8ab117ba)))) (q (q (q (w 0x165c7bd883f113e 0xff42bd409b8a6a 0x100c2c38b6287fb 0x2cf482485eb1eae) (w 0x26c60083fd1562 0x20fc44f88fb0a6a 0x2df204dca591ef6 0x189c31182af0a5e)) (q (w 0x13c425787a087fb 0x227c47d8c8107e2 0x3624133457b898a 0x15ec63b891e956f) (w 0x15ee262889f11f6 0x2ade11a823b156d 0x10404b83e300b9 0x1a0c340865d0376))) (q (q (w 0x290433a86610c96 0x3b1440f8061026e 0x1ddc3a580d7047a 0x5fc0bc817d10f2) (w 0x29142bd814b0f42 0x3dec3fc88f9119a 0x1063e3809b122e 0x420404b83550765)) (q (w 0x19d452686610d92 0x17611c806b1f2a 0x3f443898a790e15 0xb2c235862b0a5e) (w 0x1d2c75f805d0eee 0x183c7bd883f0ff2 0x22e4035809b122e 0x1e8202ec7c70082)))))) (q (q (q (q (q (w 0x23340a5805d02fa 0x1124209837686ab 0x1af42d7844f0a9a 0xed41ec83d50a66) (w 0x1a040dd833d0766 0x193432586c30df2 0x293434986c90436 0x3dcc33986750da6)) (q (w 0x8e403580d71f2a 0x1aa44ef82f886ef 0x13da1eac2390cde 0x374c19a85f70962) (w 0x33c08a843b051e 0x11ac7e083d51542 0xddc3bb82f70596 0x227447c889f11f6))) (q (q (w 0x183c7bd883f0ff2 0x10445c809b122e 0x144c1aa88cd0f8e 0x39406d8e3687b3) (w 0x302c5bc81b91eae 0x14bc1e88dd319e2 0x32a43158f9d09ee 0xbdc165846b18ae)) (q (w 0xf640a787770f42 0x3dec41f889f11f6 0x1f1c02088b900d6 0xd5404d89170472) (w 0x54c02e40db8a26 0x1f1c46680db0e96 0x38bc313405d8a26 0x7cc28140db857e)))) (q (q (q (w 0x904659822d1b22 0x1cac79a43558b4a 0x21740028eef0df6 0x11ac558826b01e2) (w 0x36c67c8d89054a 0x227c47d82bf1e4a 0x99c0e585a50f8e 0xf667bd883f00ba)) (q (w 0x3d5c16482471b11 0x20fc0e5889f06aa 0xe41a543e39ef6 0xb2472e846719f2) (w 0x27f46c8444f981e 0x28c4777907300ae 0xa9471b820d0422 0x72c2d28cf91b12))) (q (q (w 0x417c06b87768af7 0x3d5c2bd82af0596 0xf641f1874b089e 0x3dec41f889f119a) (w 0x22e43e3809b122e 0x10602e82670082 0x362406d82411ead 0x1d2c165846b18ae)) (q (w 0x1040a781530eee 0x227c02e82670396 0x1063e38f7b107e 0x10443c8bf315a1) (w 0x10652c8f7b107e 0x263c1d98c3d103d 0x2ef435485030d8a 0x2541ef823d05f2))))) (q (q (q (q (w 0x104263809b122e 0x388c43c88b914b2 0x3dec41f862b055e 0x41745b9834a80bb) (w 0x17204ac4c702e2 0xcdc04a874b02b2 0x1ddc71188790082 0x3dec41f862b0596)) (q (w 0x140c815821c80bb 0x1943548bbd1272 0x2fc204ac15914ae 0x5c482e84f11366) (w 0x207c11c80950e96 0xb2c3bb805d145e 0x388c3158879055e 0x26c48b889f11f6))) (q (q (w 0x1042638f7b107e 0x50a02ec8b914b2 0x25602084c702e2 0xb2c5be81590eed) (w 0x8f47bd883f055e 0x207c61e8cf087b3 0xf641558cf90372 0x1d2c7bd883f047a)) (q (w 0x31cc5b343d99d7e 0x2541ec887902e6 0x245c44f805d0a5e 0x3dec41f80410136) (w 0x2a4c43c405d94b2 0x26c48b852f07b2 0x2ff204aca590082 0x7146468f571366)))) (q (q (q (w 0x2ac423382ab0c4a 0x296404a8d7d11f6 0x17444f8f7b107e 0x207c61e821c8af7) (w 0x3dec41f81b90396 0xec419b8db68bef 0x22e461e821b0766 0x392413346618bee)) (q (w 0x1b1452685b30cc2 0xbe435486ad1272 0x8f40ac857b055e 0x245c3a58ebf012a) (w 0x11ac3bb84c70136 0x2964549887900ba 0x2b843d040958082 0x23ec02e8ab1012a))) (q (q (w 0x17602084c7113e 0x20fc07780ed2109 0x198204ac0411ef6 0x29347e885b30a5e) (w 0x1aa435689390d8a 0x1d2c11e8ebf1172 0xcd44d98af68af7 0x198663b8e2b1dce)) (q (w 0x14f46078adb0a51 0x1b0e0b387a08d03 0xbe4157891f0cc2 0x131c44f88fb0af6) (w 0x26c48b823d14b2 0x1ddc04a874b02b2 0x3dec41f805d01d2 0x294451846618082))))))) (q (q (q (q (q (q (w 0x72c227807f1c6a 0x25433082670b4a 0x1b7c52c809b05ea 0x20fc02e80ef01da) (w 0x2b4202ec0411ef6 0x20fc02e887902e6 0x10202ec0411ef6 0x2b0c36f40959b7e)) (q (w 0x131c04a8081010e 0x3dec41f804100ba 0x256281852c80bb 0x26e0e78349177a) (w 0x255c02086c300b9 0x17603883cc8083 0x20fc28b823910f1 0x198602088ed1ef6))) (q (q (w 0x255c71882cb1ed9 0x303c1a88f568d87 0x20fc249891f1f46 0x293484046f99ef6) (w 0x217437c84dd0dca 0x2adc0aa87f90242 0x3db448b83e7113e 0x23b47bd883f0596)) (q (w 0xe1c36f46f98082 0x13242d183cb14a6 0x13741cd8b708df7 0x293437085b30b6a) (w 0x55409b86750cde 0x1a5c244439b87ce 0x293c20f8af5081e 0x20fc2d184c90df6)))) (q (q (q (w 0x3a3452c80411ef6 0x99c0e58cf901d6 0x237c1cd805f00c2 0x227c3a58ab70df2) (w 0x104476889d11f2 0x20fc1658f6d122e 0x140a244ca591ef6 0x3ac67a8d9103fe)) (q (w 0x72c5188cf9054a 0x22e403582670b4a 0x29647bd883f113e 0x1be606d8e368d2f) (w 0x8428f8a3103f6 0x18ac2d183cb078e 0x420c19a43cb8596 0x227c47d837d0a3f))) (q (q (w 0xfbc28f472b8dbe 0x189c17b872b0796 0xb2c020889f11f6 0x3dec41f83e90dbe) (w 0x1134220848914b2 0x23b422884591c62 0x1f1c30485ff0082 0x2bfc3d043cb8896)) (q (w 0x104476815710f2 0xfbe7bd883f0596 0x147e7ab8fa3123d 0x227c6c48241048e) (w 0x1cae7bd883f0596 0x4dc39583d5103d 0x3db448b87f911f2 0x27fc43c83ef0596))))) (q (q (q (q (w 0x1a5a1eacf7b107e 0x12241ea805f0796 0x17fc30487c70896 0x23b4226845508a2) (w 0x38c41658a590882 0x11647bd883f0082 0x1e840ba8d028797 0x3dec41f82cb01ca)) (q (w 0x1d2c030839a87ab 0x33e440f866107aa 0x3db448b83cb01ca 0x11342208a590596) (w 0x17fc22884591c62 0x20fc44e88f90c12 0x112c02088ed1ef6 0x1ac1d9439b8f8e))) (q (q (w 0xf4c24b84dc8797 0xfbe1cd88cc87ab 0x29640e58ee90df1 0x52c572862488b3) (w 0x35a471b8ad10512 0x362477482a5046a 0x99c44f88fb0396 0xb1402088ed0a2e)) (q (w 0x29647bd883f10f2 0x23ec22c44898896 0x23b428b8267113e 0x20fc43c82c50082) (w 0x11664ab84891ef6 0xaec7ab8d65123d 0x227c6b58eb31b12 0x99c22c8917049a)))) (q (q (q (w 0x23b47bd883f0a2e 0x9345eb88790082 0x145c1338459122e 0x23b47bd883f10f2) (w 0x300448f44598082 0x227c6c48a588913 0x296234bcf7b107e 0x3dec41f86f999f2)) (q (w 0x9a404f81448e57 0x36445538535099a 0x83402c898f1c1e 0x1fc38c82330a06) (w 0x296436f85a50396 0xbd439580ed01de 0x1a5c7bd883f08b2 0x3efc6e0891e8e57))) (q (q (w 0x7ec0ff82830512 0x72c51882a5041a 0x3434b8f7b107e 0x3cda43cca590106) (w 0x8342818eb714e2 0xd247778e5d0a5a 0x72c1528cf51dca 0x23ec2d3887914b2)) (q (w 0x1a5c7bd883f113e 0x247a43cc72b0f8e 0xa2468484930c6e 0x140c00489170abe) (w 0x14b4106852f0a6a 0xe47778a2f1cba 0x16940e582a519ea 0x20fc44f88fb14b2)))))) (q (q (q (q (q (w 0x55c34b82351ef6 0x23b422c872b0f8e 0x18de43c88b90082 0x4dc68f866f197d) (w 0x7fc518805f00de 0x16940e58d910a06 0x20fc4668a590736 0x11643e381571ef6)) (q (w 0x18dc002804111da 0x1be439580cf10f2 0xf8a31bcf7b107e 0x20fc31b82bf00fa) (w 0x2b721f1ca591ef6 0xf8c3a5823d1266 0x296471885a51b3e 0xafc7ab82af119a))) (q (q (w 0xb2c3bb815d0592 0xa7422c804111da 0x1a5e31b8f7b107e 0x1be6121858718d1) (w 0x3d5c37c8697122d 0x20fc31b82c9057e 0xa6448b46979ef6 0x1d2c11a823d045a)) (q (w 0x1f1c02f83e3126a 0x29642d28bef1b3e 0x3d5c15782ad019e 0x1ddc0ae82c9057e) (w 0x3dec41f86370596 0xa6622c804111da 0x1a5c14c81cb14b1 0x3d5c3428f7b107e)))) (q (q (q (w 0x20fc31b82c9057e 0x10e43d042999ef6 0xbd4020806f031e 0x18dc16582bf08b2) (w 0x1fc0068f7b107e 0x1a5e2d28a5887c7 0x3dec41f8a3114b1 0x3d5c14c81f107c6)) (q (w 0x20fc31b82c9057e 0x166c65c42999ef6 0xa6614c891e87c7 0x255a31bc1df1485) (w 0x406409b42998532 0x3c2395c0610df3 0x1dda43cc005001a 0x55c0ae87c701d2))) (q (q (w 0x1044768f7b107e 0x2b143d0493388b2 0x1d2c1ed88b9099a 0x1044768add09be) (w 0x25ac42a8bac931f 0x277e1478ef690ab 0x58c21c812f0252 0x19743d088550e96)) (q (w 0x1ac417c82af0d06 0x23e4330898f0dd6 0x207c22c88ed0ff2 0x255c52289330532) (w 0x17fc07680ef0dbe 0x3a402088cd1c62 0x19767bd883f0f8e 0x4bc09482bf13bd))))) (q (q (q (q (w 0x20fc0b188558872 0x263e4ab80411ef6 0x310412f850312b9 0xf245b184cd0422) (w 0x3dec41f83d11a3e 0x116417a804111da 0x277e29a85970532 0x14ac10881c504bd)) (q (w 0x36a41b1835d1a92 0x3efc7b6843308de 0x1bac35882f9055e 0x1e844c789df09be) (w 0xa6422c82f511da 0x3b407786df1266 0x3a402088cd1c62 0x197448b85350b2e))) (q (q (w 0x20fc3e3895714b2 0x15f401243639ef6 0x14ac28182a10af2 0x101c1fd834b1672) (w 0x8dc70085c70e96 0x165c29a8363046a 0x29644ab865d122e 0x20fc44f87c701de)) (q (w 0xa6440f84591ef6 0x22e47b384de804b 0x23b42e38f6507a2 0x33c14c881f0082) (w 0x3d5a150c0251266 0xa8412a825b0912 0x3dec41f85970a6a 0x23341cd895714b2)))) (q (q (q (w 0x1122150c025026a 0x1a0c1a990050166 0x1122059c8072102 0x1adc802833f082a) (w 0xcfe34180670d66 0x4dc05983e507c2 0x1b944a986d1149a 0x227447c86eb0dc2)) (q (w 0x126c33085ff0ff2 0x24cc01281350736 0x23b414c881f019e 0x1bec46f43638082) (w 0x4044056c0ad023e 0x227447c813700be 0x33c24d88b90ff2 0x4d41cd8299103e))) (q (q (w 0x1044768933004a 0x227447c833e880f 0xf94067849b0ff2 0xe6c1b184df07c2) (w 0x1044768025026a 0x207c20386730da6 0xbc219fc9330532 0x1c142d7892503d6)) (q (w 0x68c33e8bad0d4a 0x19d4526833f0df2 0x137c1f283e1080e 0x23b43fc88f906c6) (w 0x17fc49980cf0082 0x198401281350736 0x4da0d1c299103e 0x254c3688a4d0166)))))))) (q (q (q (q (q (q (q (w 0x137c37586e10dca 0x245c33081a307a2 0x29642ff839b0542 0x227447c88cd148a) (w 0x207c02088ed0ff2 0x4d449980cf0532 0xd0c23740b3804a 0x14ac21980fb1a3e)) (q (w 0x3db47df82b909be 0x17fc1cd85970a6a 0x3dec4668a5912ae 0xabc09a804111da) (w 0x4dc33786e10372 0x184520867b0d36 0x1d2c49982371bfe 0x33c22c80250166))) (q (q (w 0x23e43fc8299103e 0x23b41f78adc8347 0x19bc37081350082 0x2cc3a58061026e) (w 0x24cc0678299103e 0x68c48b4025804a 0x745314025804a 0x18409b80970162)) (q (w 0x2c40138a62803b 0x254c3298137043a 0x18fc0568a588167 0x1ac45c83fb0c96) (w 0x1d2c059805f00ce 0x1fe444e88f9003a 0x19944a98299103e 0x10447684df0dd6)))) (q (q (q (w 0x255c29a8f64803b 0x8dc3a5823514b2 0x19e22c8299103e 0xf2c058802914c5) (w 0x7403388b91542 0x1bac37089530d8a 0x1fe444e88f909be 0xa6440f804111da)) (q (w 0x19e2cb8af8803b 0x2502056c23514b2 0x14dc2c283350846 0x35ac2cb891f0b8a) (w 0x23e444f88fb015a 0x347c1e887f9113a 0x7445c83d307ae 0x2b611a804111da))) (q (q (w 0x191c2a88a450331 0x2cc381864d0de2 0x22743fc8299103e 0xa6440f806b11f2) (w 0x247c2b885791222 0x247a0d1c0ad1172 0x68c24982a18c6a 0x136c05986ea8347)) (q (w 0x22e403580ad0346 0x23b43fc889d11f2 0x2b614c881f0082 0x30042818b351ead) (w 0x2d8c29a85790b0e 0x29644ab891f0347 0x741e88f7b107e 0xfbc3e380ad0b32))))) (q (q (q (q (w 0x2b62f58b3c803b 0x3dec41f86c31199 0x1e82178c44b0082 0xbc452c433f82c2) (w 0x1bac3588a5685e3 0x2f9415784df0e96 0x68c7b680ad07a2 0x23ec52c859712ae)) (q (w 0x23b47bd883f113e 0xa6440f84590082 0x844033436385e2 0xd8c48f43cb96c6) (w 0xf4e8438a5686c7 0xa52203c1630285 0x1ac432982f90bee 0x23b468f84df0dd6))) (q (q (w 0x3dec41f80250082 0x1d2c11b8a5905e2 0xa5622c8299103e 0x7452c84cd1121) (w 0xa5c7848efa882b 0x2ffc14a85030c7a 0x20fc44f88fb082a 0x165c1b180251ef6)) (q (w 0xa5e52c89570a6a 0x3d5c12a857d1c01 0x2b6c281852b038a 0x3dec41f889f17fe) (w 0x10564ab85350b2e 0x12947b282551ead 0x10564ab8535082a 0x10cc3758be11f7d)))) (q (q (q (w 0x108e1e883ed09be 0xf2c6468a5b1f7d 0x8dc21180670346 0x2e5420a874b052a) (w 0x255c29a8d7d052e 0xbc41b18a590b2e 0x20fc44f88fb003a 0xbd402088ed1ef6)) (q (w 0x9414c881f08b2 0x68e0f58924803b 0x3eb442e8705063e 0xabc77d867d175a) (w 0x1bac358865305f2 0x23ec56e896b1922 0x3dec41f87f911f2 0x9422c804111da))) (q (q (w 0x207c00e89170cc2 0x147a14ac5130532 0x38c416582ab038a 0x940208f7b107e) (w 0x183c14a88cd0896 0xa0c19f8ac2852f 0x3dec41f8025054e 0x29243e686de8507)) (q (w 0xb2c15581cf0506 0x20fc1cd8e31099a 0xa0e01280411ef6 0x15c43298d391f59) (w 0xbc656e8c910dd6 0x6c417882831199 0x3dec3fc88f9052e 0x245c330804111da)))))) (q (q (q (q (q (w 0x9943a58513103e 0xa6400e845905ea 0x24e438590808507 0xaac1ec85f706ae) (w 0x947bd883f0ff2 0x15ec17c82af0a26 0xf9c308891d0506 0x198402088ed0e96)) (q (w 0xa6440f801d122e 0xbc414a428388b2 0x9941f386110506 0x3dec3fc88f90e96) (w 0x116417a804111da 0x207c00e89170cc2 0x18c2141c5130532 0x15c4020891f1766))) (q (q (w 0xd3c34d82b901f6 0x16cc15790810cf6 0x1b943588a4d05f2 0x201c26f852f0dd6) (w 0x23b47bd87f911f2 0x245c33084590082 0x247414c881f003a 0x104c2a689aa852b)) (q (w 0x1a1c35e81ed092a 0x23e410c864b0c9a 0x10447687f9113a 0x207c00e89170cc2) (w 0xaac0dc82e30532 0x3dec41f8025055e 0xa5e5d685ae83db 0x1bec46688df03da)))) (q (q (q (w 0x6e413b821d00be 0x1fe415782ab054e 0xa6440f8661004a 0x22e41f083e507a2) (w 0x23b4289829507b6 0x20fc00e89170082 0x126436f41ed9ef6 0x23ec1558ed7039e)) (q (w 0xae67bd883f004a 0xa541f287f91759 0x23b400e89170a26 0x15c415042f18082) (w 0xbc42d742a18926 0x1abc4cf84db0542 0x198422c81ed12be 0x1044768299103e))) (q (q (w 0xae20f6c01d122e 0x6ac0dc821903d2 0xbe41578efb0556 0x23ec0f687130d62) (w 0x207c330802508b2 0x20fc00e89170532 0xa8414b40259ef6 0x24e44cf870b09b6)) (q (w 0x19843fc80250d2a 0xa541f28299103e 0x245c02088ed0a26 0x2a342d74025803a) (w 0x245c33087f9175a 0x144c14c881f003a 0x23b4289829507ca 0x247c00e89170082))))) (q (q (q (q (w 0x350460741ed8926 0x15fc7ab8335038a 0x18cc31a85ed0bd6 0x3eb40f5891117ee) (w 0x124c0f687130ca6 0x1fe447c889f11f6 0x207c3308f7b107e 0xa541ed88b90532)) (q (w 0x245c02088ed0a26 0x9442e891f003a 0x2e4c0d141ed923a 0x29345d68fad0b5e) (w 0x136c37586e50ca6 0x23e4012885d03da 0x207c3308f7b0ff2 0xa541f083e50532))) (q (q (w 0x245c02088ed0a26 0x183c4ab401d803a 0x84795401d803a 0x20fc1f788cd1c62) (w 0xa0c14c80411ef6 0x2bc07f401d803a 0x194c6c6402581a2 0x7452c40af8d62)) (q (w 0x1e840108f98803b 0x55c0ae87c70eee 0x23b422c8299003a 0x767bd883f0082) (w 0xf8a020c0b50251 0x1c405140d180fe 0x269c54b8ca88347 0x4da0f6c40919a2)))) (q (q (q (w 0x424065428392a6 0x4c40978435050e 0x4ba14ac00d05d6 0xf6c509429782c6) (w 0x29345428b268533 0xa861ed84df0dca 0x8c20b5c16b0285 0x2ed481042b98786)) (q (w 0x3e22178c63b0b02 0x3bbc078431f80de 0x1a14540800e867f 0x132c7db436383f6) (w 0xf0e1ee8d9a8737 0x1a021ecc1cb0a59 0x2dc43643e1838a 0xf9604f840e816f))) (q (q (w 0x18ec2a08be90b8d 0x104e25a878887df 0xe3a20ac5b70f91 0x2474e44238742) (w 0x33f41f14459801e 0x20c73d43e38486 0x12261028209000a 0xf262a081df0791)) (q (w 0x2ac2252c3871945 0x2774319451f964a 0x14d42cb86448af7 0x17de64d8a668b5f) (w 0x4052325c14f1f29 0x2a6232ec17120ba 0x14442014661865e 0x191459c467b96c6))))))) (q (q (q (q (q (q (w 0x1a1e29f85c68cfb 0x165c5988c110a05 0x19ea34dc5411432 0x1aba33dcb3d015a) (w 0x90c4078a5710b2 0xf4439c88ad1e9a 0xf2c6ef867b1c02 0x2b44338f1b0b0e)) (q (w 0x1a6c29a85970c8a 0x3db41578b3d0bda 0x16145f387f08cf7 0x3ad4009800f0012) (w 0x19ec1f683cb16c6 0x191434d85110bda 0x2cf405685350b2e 0x3d5c3018f52815b))) (q (q (w 0x188c2c383c90bda 0x166450c85c10c56 0x28243018f568793 0x161c75a87dd1ea6) (w 0xf242a08599204e 0xafc799467b98a2 0x1a6e33d85ed0c4e 0x2c1c55d8b8f2099)) (q (w 0x189c15f857b0d36 0x150433d85ed1f46 0x166481383c90a7e 0x182444a43c9815a) (w 0x2b41e4867b910a 0x1a6e79d87a08793 0x1a964f585871686 0xfcc1f68b8f16f5)))) (q (q (q (w 0xf2433d86a51efe 0x382c1f643f3815a 0xf241f9867b035e 0x2c2461740ad815a) (w 0x2b61e480ad0bda 0x37721e4c5991fc1 0x22521f9c579128e 0x1874594467b948a)) (q (w 0x1976263865c8d4b 0x1ace16481bd1b65 0x148a361c23916f9 0x1e02368cb3906b6) (w 0x13145ab84ad0c5a 0x16ca378c4fd0986 0x131c3f1423d847a 0x1bee26284c31156))) (q (q (w 0x1492382c4c51995 0x18ec73f86591c7e 0x1dde0f98f588e97 0x1e8631d8d6d0461) (w 0x22a23e3c6091165 0x1fe626287e3a08e 0x139c270812f0f1d 0x286445e480f898a)) (q (w 0x131438287f9101e 0x20b428d8bce8ff3 0x203e304860d1166 0x1fe240fc9f11179) (w 0x131445486fb101e 0x130c2308c48901f 0x1c14262880f103e 0x2ff478d480f8ff2))))) (q (q (q (q (w 0x14ec29e89b31532 0x1c1426288b11102 0x203c82347f98ff2 0x2ac2407c4c51152) (w 0x207e31384e118f2 0x22f242cc60d1059 0x216445447f98ff2 0x1fe4459485d898a)) (q (w 0x203c42e82bf0c12 0x1c1626288a90e0a 0x1fe625a817f1369 0x14ec5df829d0c55) (w 0x296430288851366 0x17d4270863b003a 0x206c28181b3095a 0x17d60d88adf05d6))) (q (q (w 0x41fa407c17f1c41 0x280a40dc75101ae 0xdc61b887e51186 0x21761558c1d0c55) (w 0x1ee244ec3851d8d 0x52c4428fcf19d6 0x1d402280a8913f 0x2a4138899c8153)) (q (w 0x3c02458c24f146e 0x267478c804903ca 0xbb445886851c8e 0x171c4628885146e) (w 0x52c12780a90b36 0x3ae46ac40498f22 0x327c09f40a98046 0x1e451f8cd90462)))) (q (q (q (w 0x55c3c887b9194a 0x10244608b9b10d2 0x52c44280a90092 0x1ee2024c24f0b36) (w 0x53c46087911f3e 0x2e6c43440a982ba 0x1243b3814b0152 0x2a617287908093)) (q (w 0x7b2172c14b1735 0x23043c887b9098e 0x2314442815d029e 0x7b617288690296) (w 0x2672458c4c71bc5 0x846cc8ac51e46 0x22c646288851162 0x24c45ccd21014d))) (q (q (w 0x8405384c51162 0x233402280aa919b 0x1ee47e780210812 0x7b43b387911162) (w 0x21a405480490296 0x371c3b341ed85ca 0x52c26387b9029e 0x7b481282e510d2)) (q (w 0x2a41728869113e 0x1d9c45887b88153 0x2a4460815d02ae 0x1e4417288690092) (w 0xbfc6da87908093 0x95c18040a98296 0x52c66a80a90fce 0x1cc020899c8153)))))) (q (q (q (q (q (w 0x131c66484fb080e 0x1e42020c7910296 0x3fbc4ce41ed9fe2 0x1043dc814f0ece) (w 0x52c3c880a910d2 0x78469080a284af 0x31c6e987e71172 0x95c6bc81ed0192)) (q (w 0x8c0a588c5110a 0x1ee40a787670f22 0x31e05488690082 0x3e020f0c14b1f25) (w 0x3e0c08c82ed041a 0x2ac03a803103c2 0x8c024814b0146 0x3246e980c7008a))) (q (q (w 0x1043dc814f0ece 0x22143c880a910d2 0x1e440a58129118a 0x4fc0738e468083) (w 0x1d9c3dc88b100f2 0x104460815d02ae 0x2a401188690f22 0x1ee2020c14b110a)) (q (w 0x3f64010815512c2 0x1cec0af88690f22 0x11602088c11832 0x1547cc82ed1ab1) (w 0x844f78045133a 0x1e440aa87b91fb2 0x306439d815f10d2 0x1160a580411182)))) (q (q (q (w 0x8402280e702d5 0x21a43c887b91fb2 0x23040af8c1902aa 0x50a022c0410e76) (w 0x2bfa024c14b01ce 0x1140a58f83021a 0x2a406e84f08153 0x1243dc815310d2)) (q (w 0x114020873b0296 0x2a62dc82ec8093 0x3564063caff05a6 0x21a472a8fd716fe) (w 0x12426387b902a6 0x114020873b118a 0x3dac66440498f22 0x1140a687b9098e))) (q (q (w 0x1243b387910296 0x612024c0410e76 0x3760a580c995a2 0x3746ac88c50151) (w 0x52c18082ff03be 0x50c06280f481cf 0x1d9c3c8814d0f72 0x52c17f80e7059a)) (q (w 0x37402480410e76 0x251446280c68093 0x1e443b38e551fae 0x130c3dc88bf029a) (w 0x10439d8049098e 0x32a42314049808a 0x131c67540c582ca 0x8c43481530f72))))) (q (q (q (q (w 0x10439d80450092 0xe52020c8850296 0x171a022cd5905c6 0x37aa024c5390b2e) (w 0x183441d40c7855e 0xb3c09940dd9192 0x43601a834a81cf 0x11ba099c5a318c1)) (q (w 0x70411841658042 0x257c035892c82d7 0x75411641e18472 0x2fac4f841d5845e) (w 0x95e263802083db 0xeb44d984691d99 0xb3e1ed84de859b 0x432172c5711025))) (q (q (w 0x124118852706b6 0x4362cd85390382 0x3db2062c1790189 0xec21cacfbf191a) (w 0x12d43c2440786de 0x3f7c25188428813 0x11a6302804488c7 0x149e41b832b1019)) (q (w 0x2bd439781b91329 0x194c2938335129e 0x124c41e84dd0dd6 0xe941e885a30992) (w 0x20dc41589af1066 0xf141e7805f08c6 0x20dc41584c90b46 0x22462287d088c7)))) (q (q (q (w 0x13241e788051976 0x1eb47438784900b 0x57c0aa81d9104e 0x2bd4397803303a2) (w 0x118c2938335129e 0xf3c1d28805042a 0x168c1e289af1066 0x74641b882b0992)) (q (w 0x112231c0e30285 0x11a441f452797f6 0x6e457a41d183a2 0x13743758653043a) (w 0x13240e8848c900b 0x87c3a38c5e83a3 0x18340224747843a 0x16e20e8c1d11027))) (q (q (w 0x20fe18082ff03be 0x404012801b14c5 0x13f4336401b826e 0x227e30288ca804b) (w 0x9860d381a504c1 0x3f2c4d8846b138d 0x22e6298886c9163 0x862462c63111e1)) (q (w 0x92466f48cd8472 0x18ec7c58e3291bf 0x23e61b4854491db 0x3bc247dc0691625) (w 0x3ea2488c38903fe 0xe2c75549178196 0x247e0238116923b 0x2632492c1751bed))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a496d00b03c6 0x75c351493382ce 0x1a8e0fe85a1045e 0x2a924a0c0eb1659) (w 0x446088811506d6 0x26608b80990229 0xed208acc3109b9 0x184520436b80d6)) (q (w 0x258615182ea928b 0x3c24b5c1810155 0xc47e6498d9f82 0xda42e1498f8022) (w 0x9e478285450656 0x90c3ee45c384d6 0x269e7758164932b 0x9e436f86051339))) (q (q (w 0x352413246df84ee 0x1cb482d49af8422 0x26d629e8a589363 0x22e24efcc050605) (w 0x3bfc3b587bd029e 0x52c26989df1173 0x27be13c8a5893bf 0x3ad24fece811ded)) (q (w 0x405c29e8503178a 0x9e431d89ef0a5a 0x1b7c01c82a304d6 0x280e302879093ff) (w 0x3af420f84290c4d 0x9dc13c89fd0916 0xa7c36f80eb04d6 0x156431749fd93fe)))) (q (q (q (w 0x1566245848d150e 0x107c17685630921 0xe4220fc5591dbe 0x27f420f8a590b46) (w 0xa7c13b82790c7a 0x181400e439193fe 0x156666783ce883f 0x232436483751ac5)) (q (w 0x2a8420f8675143e 0x1814454456380d6 0x24bc2b187e293fb 0x23741bb886a8ac7) (w 0x1da43dd88ab117e 0x158c46a88870fd2 0x224480b85a30b3a 0x183c1498a590a26))) (q (q (w 0x3ac52389df0c7a 0x3bc01c89ff0722 0x33c14f82a30dbe 0xdde13c8ea704f2) (w 0xddc13386970c79 0xbf21bbc27913fe 0x145c75343919ade 0xe4413c82670ac7)) (q (w 0x1b7c0058377148e 0xdde13b826b053e 0x32a4570817d15ad 0x1f8e0f180a88d2f) (w 0x235613c841f11a1 0x277e1f88c8116a1 0x287e24f84b10725 0xf1c50f851f09dd))))) (q (q (q (q (w 0x147e52385a913be 0x244d98bfd1531 0x2c80b853d0a76 0x287e2588bfc93bf) (w 0x186c0f3822505d9 0x12c46e08635165e 0x79e50f87dd143e 0xcd42a186850011)) (q (w 0x79c558862b16a2 0x235431e89df0a3e 0x2c151826b04f2 0x27fc01c802b1dca) (w 0x1b7c14f8377148e 0xac5de8a588057 0x1f7a015c9ff04f2 0x28542338ab11366))) (q (q (w 0xddc01588d5148e 0xa7c36f800b13fe 0x79e2cb8bb08057 0xa8c13c850313de) (w 0xe0c6268f6c844b 0x3cc42bc856d0a02 0x4413c82250402 0x89614f8a470056)) (q (w 0x1f721bbcbeb01e1 0xe5470b43839af2 0xa7c13c826b044a 0x3a047c38eec844b) (w 0x147e48288ea872b 0x149459a850d0931 0xac15189ef0b46 0x1cd236fc2790a06)))) (q (q (q (w 0x391c2d44735853e 0xf8411280110c7a 0x140c01580050e6a 0x1cd639a8a9b04f2) (w 0x186c0b28ef70cc1 0x140c6c88a588cc3 0x16a434083828fbf 0x1b7c28180050fbe)) (q (w 0x9ac151802b044a 0x440028fcd04f2 0x11bc31446818056 0xcb428883330a1a) (w 0xcce074829f0d02 0x405c31e8fcd0b51 0x131c008800510ba 0x8ac0f184988d03))) (q (q (w 0x291c01582a303f6 0x9e420f47df853e 0x1943ef881091ab 0x1c2c36283b100be) (w 0x1cec1ba8fd107be 0x232c43488a9117e 0x1a0429788d51192 0xccc27d8a470e6a)) (q (w 0xa8c14f82790dbe 0x274a199c02b044a 0x2b8c199468182ba 0x1413c839b0056) (w 0x1472343338056 0xe6e133802b0022 0x28c411581e30b85 0x9ac13c8f05131e)))))) (q (q (q (q (q (w 0x7ec11282a3053e 0x107c020422b8056 0x8406545c384f2 0x16a45c7863d0262) (w 0x291c3158c0f0a86 0xa5625c82948dbf 0x37042f586df06ee 0x1457184990356)) (q (w 0x15b236fca470022 0x186c80b85a90402 0x129c1d083a91a1e 0x405c2d44735865e) (w 0x18cc31a861b0afe 0xcbc4d3863d0e6a 0x141bb8c1d0652 0x303c34d47358022))) (q (q (w 0x9e436f87350932 0xac151826b04ee 0xccc10a829f148e 0x1f8a34dc2250736) (w 0xa7c13c8f05148e 0x7d410946df84d6 0x1f7429e8e1683eb 0xddc1d486df03ea)) (q (w 0x1413b8e810c4e 0xccc523802b0022 0x1a6c135829f1e0a 0x10d406541f584f2) (w 0x4c409786270212 0x7d41358277072a 0x1a6c3d2829f0d36 0x426646898c8197)))) (q (q (q (w 0x13dc07881830e9d 0x1e7c6aa85b507a2 0x334c33a8a4d0f1e 0x246a0fac005019e) (w 0x14bc0fa83959aba 0x7d600281091e0a 0x32c21aca2701e1 0x9dc01580050666)) (q (w 0xe6c0fa877c8d37 0x189c74085c3044a 0x1419980cb0212 0x9e413b826b0056) (w 0x3a047c3869b053e 0x9e408486271dda 0x1414f826b04ee 0x42606583330056))) (q (q (w 0x2f2c28183e114b1 0x291c00282790402 0xac0848635053e 0x18f20fac2ed04d6) (w 0x2b8c2d487dd0bea 0x119c315853b0a86 0x32c08481f51366 0x894015801104d6)) (q (w 0xe6c10a829f148e 0x42601080f08197 0xdaa0fac4610cc5 0x23aa100caa11436) (w 0x23c2112ca911d26 0x3c4513882301a6 0x291c1998391000a 0x9ac14f802b0022))))) (q (q (q (q (w 0x291c24c436b84ee 0xddc14a818a8723 0x6ac0f18e230662 0x291c00880050722) (w 0x301421a82ff05fa 0x1413b836b05fa 0xa7c52383330056 0x26cc2a18498852b)) (q (w 0x7d431583f109de 0x4400284c51dd6 0x28dc0844331948e 0xa7c198811d000a) (w 0xac19980cb04f2 0x9e470b433184ee 0xdae0658b750662 0x8ac1b587050211))) (q (q (w 0xccc06583ab0662 0xae13b802b000a 0x32e16485411e09 0x9e406590330705) (w 0xb24401422b84d6 0xcc6015826b0556 0x291c199cefb1c3d 0xac13c8331053a)) (q (w 0xaaa115c22b1af2 0x1f7416480cb0666 0x32e015826b04f2 0xcc652382cb1c89) (w 0xcce6d782c520c9 0xcce19988ed1d41 0xbb42af895d1ad5 0x2b6414a890318ba)))) (q (q (q (w 0x1f741608a8905fa 0x9ac13c863b137e 0x278c6dd82958666 0x2b3c17e829504d6) (w 0x9ae14a833304d6 0x183c68b8bb90e51 0x9ac1754295858a 0xa2477c890884d7)) (q (w 0xcce31885e71912 0x27a21b5ce330e51 0x275c067813b026e 0x14942e78cdb13b6) (w 0x1e8430c805f0a5e 0x1b8c0e589530e2e 0x18ec26d896d0dd6 0xe0e1b582af0bba))) (q (q (w 0x52c82789d70815 0xdac1618e250706 0x18d424983330be6 0xcce4df8ec10c62) (w 0x1fec2ea847f0f01 0x6f41608db286d7 0x251c1044383848a 0xb0471a822d1b66)) (q (w 0xe4631d8245037a 0x23dc0858dcd1e1d 0x8d4126824b0586 0xb0e31d8d770e52) (w 0xaec152826f12ad 0x45654881148737 0xc5c18983251dc5 0x18b409843258c76))))))) (q (q (q (q (q (q (w 0xa9c0c580b50522 0x12a41368e690f9e 0x15fc4378908816b 0xaec503839b0396) (w 0x143c2b88ec10586 0x2444267426d8666 0x18cc2f385011ed2 0xf86153813b0c76)) (q (w 0xa4409381030315 0xa9c09d83e10c5a 0x124c48881148207 0x40c1378a7f0a02) (w 0x8d40a5826d0b1e 0x88419280b50396 0x92c1cd81c9140e 0xb0c71082bb1cbe))) (q (q (w 0xccc28785711d82 0x281c1cd81cb120e 0x15c428782c30576 0x24aa05ac3331d82) (w 0xccc05a81039f22 0x13342648968816b 0x4547bc84ce822b 0x45462787a2822b)) (q (w 0x2d411f826b10be 0x1f22081c1030c6a 0xaec42f81211d3e 0x40c1358ec111fe) (w 0x4ac3f54115816a 0x23843d18e550956 0x92c48c874d022a 0x397c0a58a07046a)))) (q (q (q (w 0x3b0447f8e210576 0x248405ac0b50206 0x290c51e8db28207 0x200c12281bd0582) (w 0x40c2ff88d0822b 0x10fc1d9412b816a 0x147c1ed8e2c84db 0x8fe11f8bd68523)) (q (w 0x4ae11f89e10256 0xb0647386091181 0x41fc46984c91159 0xa2446242c38242) (w 0x3d0415d82c11df2 0xc96135812b0722 0x9ac428813b12cd 0x9bc2818bc28667))) (q (q (w 0x72c77c80db1582 0xaec50343918576 0x2adc2d88a2e8737 0x3a5c1d988e7066e) (w 0x18c1cd88eb1d26 0xccc26488ad1182 0xb0c33a8a4d0d92 0x15c413588510e7e)) (q (w 0xe0c7a082bb064a 0x52c067812b111a 0xaec765813b0f7a 0x4ac44683831e82) (w 0xe0c7108f40864b 0x1a62199c12b111a 0xc941538cf904de 0xe0c7a082bb0666))))) (q (q (q (q (w 0x35aa192c12b111a 0x3f8c144826f1cfa 0xcce15d82a719f2 0x40e192896d0205) (w 0x39c20b81071dc1 0x40c5228b4f1812 0x333460440e78666 0xccc5228b4f0707)) (q (w 0x10a073c10301ce 0xe6e30085ed020e 0x40c1cd80e71219 0x2592073c3330576) (w 0x15ac2c9832f0752 0x20c02b8503099e 0xe4405a8bc30446 0x256c08381a901b6))) (q (q (w 0x4ec0d683250256 0x36241268f250666 0x9bc0e5863b146a 0x40e15d80e71df2) (w 0x38943a78c651235 0x4c2083c52f064a 0x157c31881071dee 0xe46618a2f0a5a)) (q (w 0x3c443c833f1dca 0x93411a8f2504d6 0x62c77c82870512 0x52c199813b0206) (w 0x18ec51a8d890496 0xbfc15d80e70396 0xcc439440e78576 0x40e073812b058a)))) (q (q (q (w 0x4ac13580b50229 0x40a05ac0e7064a 0xb0205ac0b51d82 0x18942e780d312ba) (w 0x78c5ad8a9b15d6 0x99c31d8bd703ae 0x183c68b8729016a 0x41bc71b40d3858a)) (q (w 0xbf464580e783ae 0x9ac39480d31472 0x34e162860f1a2e 0x19d481086c9080d) (w 0x3a4c26982c317ae 0x23ac428863b0e7e 0x99c26488ad00d6 0x1ef446080d704d6))) (q (q (w 0x2d4010876b0996 0x21441628f5e8207 0x1a3c7ca410784d6 0x40c45688c111d2) (w 0x18408388d30992 0x94439f8d2f0f7a 0x99c17f8bd70296 0x9ac42880d3058a)) (q (w 0x347405a80210ed6 0x99c28b80d3058a 0x145c13340d3816a 0x99c28b89e08207) (w 0x1202083c0d3016a 0x9bc2b141038206 0x3884081813b054e 0xaec05a826b04ce)))))) (q (q (q (q (q (w 0x145c7b74103820e 0x2d40838267175e 0x1ac34788e911e2 0x1ef446088ad1f2a) (w 0x99c28b88510ed6 0x414426482bb04d6 0x8408381030996 0x3dfc7ee4103816a)) (q (w 0xafc6c18ece822b 0x4ae0e58bcf0592 0x4ee0d98b6b0795 0x3c620c5c3df0765) (w 0xaa2111c1d914c2 0x92e1378b4f0706 0xa0a161c08319e9 0xfe424e428380be))) (q (q (w 0xc961d5817d0df6 0xcce15f85e31f7d 0x36440028d251b3d 0x11ba19fc1cb0b4a) (w 0x19c2198a4b0806 0x165c7398fbf1eda 0x167c6338b4a8707 0x7fc518439187e2)) (q (w 0x13344e08e910c82 0x18aa1cdc5a70116 0x2d431e43e19562 0x282a203c5a71d8a) (w 0x39f40de82891c66 0xb1430782ab054e 0x8fc0c24435830a 0x3c6c2f688bc847f)))) (q (q (q (w 0x61416281bd1cea 0x39242a2423f847e 0x36c144862506d2 0xb1452382451ade) (w 0x61470e80bb1102 0x614162823f05fa 0x6f46f8423f886a 0x101c11f42459aee)) (q (w 0xf3c1cf83cc847f 0x3240c38e6c873f 0x168c69d40c98a2e 0x18f41518185058a) (w 0x12062ef8c86886b 0x7ac3958d2f0f79 0x145c428873f11d2 0x158e5eb82350296))) (q (q (w 0x25643a7872b0f95 0x12042b181730ad7 0x8d45168e370dd2 0x61406782c517ae) (w 0x52c13384350192 0x1d1a064c18515a2 0x251210cc2191eb6 0x10d639887af1e92)) (q (w 0x1c943a883970f21 0xe5e34a86510efa 0x5fc0b984350432 0x2b4411a814b030e) (w 0x6e41338a2717ae 0x3240c282c50556 0x10d60bf8ad08433 0x389c66a8e211415))))) (q (q (q (q (w 0x1ba410c4563830e 0x16c628b87948433 0x8640c282c51eb9 0x16c22e1c2670a2e) (w 0x8640c28ad102f6 0x35c46045b184ce 0x29043ca81770ed6 0x1cfc491814b00c2)) (q (w 0x170c3de85b105fe 0xaac0dc821911d6 0x145c0c282c50192 0x5fc3c740c984ce) (w 0x32428b88ad0433 0x614568823f04ce 0x8fe1288bd68193 0x9462d18a731709))) (q (q (w 0xb147198ddb1e35 0x170e67480c88b63 0x2cfa1cbc3970439 0x8620e9c1d316a6) (w 0x388478d42198b86 0x32410c86c11446 0x145c45642198b86 0x41ec13385c30432)) (q (w 0x40a064c0c9030a 0x27ca10cc0c90df6 0x1e5415d8e2102f6 0x2d408382670a2e) (w 0x32410c8705020f 0x61476185b08193 0x3241358e39080e 0x2dd45a0869882f7)))) (q (q (q (w 0x145c1628bd7115a 0x99c064826b030a 0x866750817b82f6 0x72475d8e851cbd) (w 0x38cc06582a5037a 0x6141628a470432 0x32e064826b02f6 0x5ee06587050309)) (q (w 0x32e06587050c79 0x387410cc02b0555 0x147468c42bb858a 0xac29082c51c3e) (w 0x5ec15d80cb058a 0x2b7c06482eb0192 0x166445e40cb8192 0x9aa0bdc0cb1472))) (q (q (w 0x19dc0bd863d09ce 0x3ab415d8ad1058a 0xa520bdc0c90196 0x324756817b1b1e) (w 0x3c6a0bdc1850196 0x32c6b28a891772 0x5ec064826b098a 0x32413584c5117a)) (q (w 0x3260648adf02f6 0x32e01d80391595 0x247a0bdc03318dd 0x1a92135c2cb17d6) (w 0x166c2e342958a86 0x114e22984da880f 0x101a10cc2190549 0xb2410c44078a82)))))))) (q (q (q (q (q (q (w 0x1dc54544e78386 0x16c62cc8fde8a43 0x4222e1ca650291 0x426755848d0996) (w 0x232287c50f1795 0x1544487405d80ba 0x130c77c8020811b 0x17ce4af82668bbb)) (q (w 0x25f22fad03d0f11 0x166c779460181d6 0x19062d08f688c33 0x2792331c5df0ba9) (w 0x16746ca468f8b4e 0x1a6e0fb8ba48d33 0x1f32352c5a71975 0x167c62046c18992))) (q (q (w 0x1b8e2d28cb28dbf 0x2aba37dc4cd0f99 0x7c40684717896a 0x1ca6261881881a3) (w 0x4ea39ac4c71265 0x13345d5413b8b5e 0x1d1e2d28cc68e7f 0x3ed23d0c50b1455)) (q (w 0x169c25247cd8992 0x1f3e0c188b0894b 0x1b42087c5af021d 0x6dc22c46d18c8a) (w 0xa5629d829488b3 0x43202ec00500b9 0xc8c135410d8492 0x1f7e2cc8a6c84d7)))) (q (q (q (w 0xe5a1c8c00b0721 0x3074606439794de 0x168c16482ab0a52 0x14a629e81c50a4a) (w 0x1b7a3f1c0391a8d 0x131c38b46df899a 0x129626484a48e2f 0x40e23f5c15320bd)) (q (w 0xafc6c248198b2a 0x22c62cb8e1a9047 0xd8a462c5af17fd 0x3ac135436380fe) (w 0xe46262839084d7 0x1caa464c1791295 0x130c72448d5846e 0x23de29e84fe91db))) (q (q (w 0x14ec19a90710c65 0x403c27749038bbe 0x40e0818184920b 0x40e08181070309) (w 0x41e08184c30309 0x5fe081817f1939 0x3a483c9bf20d9 0x200a484cc931cde)) (q (w 0x20fc176491f920e 0x5fc71089238366 0x24cc74a891e9267 0x242248fc17f1c42) (w 0x254459949098c76 0x26fc319812d03be 0x12d43fc830105fe 0x247c0bf81070d1a))))) (q (q (q (q (w 0x40c64e880f098e 0xb140734103830a 0x272a073c1ad0206 0x40c162853d1e42) (w 0x282c6ec82a4820f 0x40c162860f1a2e 0x39e08380e6825b 0x41e1818e21025a)) (q (w 0x41a0bfcbd70205 0x1d22083c103058a 0x27dc5a1418580ca 0x38cc11f8e3705fa) (w 0xaec16281b10356 0x169404a423f8206 0x31c4411826f183a 0x387406483ab035a))) (q (q (w 0x25608182c50556 0xaee46b8ad10205 0x208c0968e331709 0x40c162896f01ce) (w 0x75c2f680a885fb 0x5fc17e82191abe 0xaec162860f1a2e 0x147431543038206)) (q (w 0x1394276863d0a3b 0x72c0c389f70c6a 0xb1410c8ad103ae 0x13b618182bb0206) (w 0xe5a3fccb43083d 0xeac0b981871aa2 0x8d40818435144e 0x6e417f80c904ce)))) (q (q (q (w 0x98a1cbc103058a 0xe5c70e823f0ac6 0x39c08182c50c1e 0x2ef211fc2bb09da) (w 0x4b42f6809520fa 0x8fc71981cb020e 0x40c16284ed01ce 0x40c5eb83030576)) (q (w 0x38e404a812c820f 0xb1471981cb016a 0xbf407381070206 0x15ec4b3409582fe) (w 0x3884730853b02de 0x183c68b85ed1802 0x5fc17e8103058a 0x99c28b8851111a))) (q (q (w 0x3a9a073c107012a 0x39c0698bbd0902 0xbf404a82670a2e 0x2560bf81070206) (w 0x8640eb8bb90151 0x183c68b817f012a 0x3a8204ac103058a 0x2432069c095020e)) (q (w 0x25604a8d5b012a 0x238a073c1210cb5 0x39220b7c91506ea 0x25408380d3016a) (w 0x25451c88f0812b 0x307474540b58206 0xf042cb8af10666 0x3241d582a716d2)))))) (q (q (q (w 0x9640968103058a 0x2d2064c09504a6 0x96406c40b58a2e 0x40c162860f04a6) (w 0x2d472140d3812a 0x2d60818095058a 0xf0406485af0de9 0xb143078d1716d2)) (q (w 0x25412680b50206 0xa247df8a58816b 0x96409680b501a6 0x25408182c504a6) (w 0x176204ac10317ae 0x1a7c26f40b58f52 0x34e78188508193 0xab206cc5a71f71))) (w 0x18ec2ae81d90b9e 0x41e64787948207 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,252565762575990229080561827846),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,389329552765864932019075665589778470084630),(14,1982578),(15,1188999232510689289),(16,123160269013145),(17,12886425686),(18,601709892007997357696298074250),(21,1121499123834839191),(23,9187577560622870315190),(32,704545),(33,9335174031759700852888),(34,1491030),(36,1085494517749383337),(39,14942272563558670942214),(40,62871485216827957081940110),(46,589326561757607511420547874955),(51,1121528813870252208),(70,896341132625372885811989012527),(74,1581239),(76,65288783350142316842197135),(77,73148793777317724422594695),(78,7711639835105849180297),(84,1026923531458715816),(86,76473745654660274002067534),(87,1072111387911702669827462397966),(89,8782530966338077492384473463119886),(90,9003105598140916899991),(91,8265145753304180457519),(98,72846193360510994301034649),(99,458071970269077539887304269856),(100,12987642818567015628832),(101,1094484123408851079),(104,1085463729074856075),(105,8265006138415116664865),(106,100066162573335),(108,932341891634380939),(109,1121515066753458342),(110,15704965226),(111,842273747646120104),(113,716156463526002742),(115,126458467409951),(121,100066162573463),(123,71939794188743398680805580),(126,1072082975572320985181528924174),(129,606664070016778089910758613142),(131,1008893188419813409),(132,66499000662531681767538822),(133,810742502202146832),(134,8892371099300566261929),(135,76473745668184818658894052),(136,4624936620792319960538468557439124),(138,616562149832799962598647005329),(142,16242163919),(146,586850375942205011821372760096),(149,616567590330921521621014798400),(153,15503941839),(157,9187573055923462873261),(158,1094503917571096749),(178,8265145767050023076014),(181,8781690607368437833870),(183,1135035763588194379),(189,1094477526070321287),(194,8855085735304879267855),(197,12322933991431280402446),(201,80273610948643),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,7674777867756701311112),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(221,1324114369164140550),(227,5111756551216299013700069774164103),(232,8523382164185218072758),(233,589328980125760083290194509991),(234,71939572589096243238879400),(237,9150639005139001606187),(240,279798327561762288056119066655),(243,1121528813870399654),(246,626472924476817982466171535513),(250,1139547610023633080),(256,23879015370789649801011222),(257,837765199746654346),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(267,981886985563258967),(268,1121499123901980838),(273,8412557572458243514535),(274,1080987069696835665),(277,9298280512273448853643),(286,13577312604387119996945),(290,4827792910523117849955081175556268),(293,75264598370516375086473382),(296,42041886278487181299112847977292873896),(299,122607224742041),(304,594269858843580798572375916678),(306,1080969475564880016),(307,1425454),(309,616563055863014316976903454855),(310,12322825909438941618190),(312,12550840467),(319,837769598330101906),(320,601709892007997351097684795526),(321,1950137255880548374),(328,72543814246047864993816657),(330,75264672225056010184048814),(331,120956950651025),(332,34155733468823776454246414),(336,42041784819369028507202486142413168672),(344,1135007166018035737),(345,1103507265045233832),(348,71939314447281846440288422),(352,15436873824),(353,62569069307998209798430854),(358,76472970819354881825120401),(359,12987016787981637378080),(362,1121515067424448672),(366,1116998273120780461),(367,9150454355355659141272),(370,71633024244755130426712096),(372,102816284008587),(376,9335110969819709972653),(377,614091710584585833374241366214),(379,1121523314298642585),(381,1053962172055666794),(386,119859250970780),(399,8781492448434943303819),(400,72542633411202530060918817),(402,616563056637804595719997464721),(403,824246703410585742),(408,136904567423159),(409,9187573055923462529205),(413,10604142622),(415,69823804938909941658673325),(416,5030631860934739883213973156462736),(421,113263121064070),(422,4665506392969185958954794556178566),(424,139102986395821),(426,73148535410284860999516305),(433,71939498824640145560690827),(437,1099011914909606109),(440,50033551073355),(441,1103514962096447634),(443,5050884557558932928429125058838662),(448,76473524235187893671886987),(449,75264524642092373029290136),(454,1053963823470985419),(455,981897982156300426),(456,581901340111485294469973131399),(457,1053962173263995018),(458,1135039060378001455),(460,16644571200),(461,8670902060383414247575),(462,3689767698990916763714),(463,8781650092016235233422),(470,68917073752787108832157841),(481,29319845682389374684241934),(483,936862535504150670),(484,16174932127),(485,1121528813870252205),(489,240186966941167111731060932625),(490,12986944727088460570656),(492,8781690634857772146863),(496,75264192587205291147804856),(497,8892402627794412347534),(498,72543814259587258091184289),(500,8523328107792261324935),(502,8892357580805304344770),(503,9187577559522553233577),(504,8412728724089973891266),(505,76473450493254742537019592),(507,1085491219147604103),(510,616567892008618259864667684896),(511,11142189240628413808657),(512,16913317975),(513,8892357587952331268290),(515,9187564030578574876841),(516,1139534415615410230),(517,73450656261288018413158559),(521,1139534415615492160),(522,9335137963375833579550),(526,119860996235410),(527,1982551),(528,133055538421906),(529,995415378242396298),(540,810735904394248338),(551,75264155680195898076684457),(553,12987052816778924843040),(555,1117015863091470423),(556,71939498793112199188775054),(561,8191075032088863391798),(564,1491059),(568,136354476007576),(570,819754099772031030),(576,9335174031211019190449),(579,1067475172176052429),(580,589330189346790653494310568107),(588,1026923531659968651),(589,279803768576604364068803043350),(590,616563056637872157411526312093),(594,986402681496395915),(596,7158165463545855164550),(601,76473745654664121420308653),(606,7084382990852992720960),(617,1008893188151312417),(627,1121499123834757255),(629,7158178974346951868550),(637,123705729622155),(639,15705358563),(640,16242229475),(641,16242262243),(642,1013431973694398609),(647,130304208887976),(654,9187555036026388283559),(655,1080987066072694873),(656,8892330556458223673479),(659,1982646),(660,1121523315976364201),(664,864774697848676383),(665,1621361843598311496),(667,1085494517279621265),(674,1080992019110232232),(675,614091105973980459235259318432),(676,1117024664621220008),(680,13355929156955920621615),(683,131407546204387),(684,589330189051624733917253320842),(685,15705358442),(686,8781690634856899731625),(692,599234314308468964192217809034),(693,5111746632279486936555646731157526),(694,1090000867967975594),(698,4021867640762111950914),(699,138553096126523),(701,9335151504965135564994),(705,8781708637711677890730),(708,2064566),(710,76171182126831493394571434),(711,1080994218401956012),(712,623997044324487282064988283088),(713,1135039063399170220),(726,981890276178485279),(727,136905372786883),(728,596756015898580572025390678210),(731,9335174030106943537182),(732,1026919682966642856),(735,1139534415615213598),(737,999901932284960910),(750,69823694316991195045576857),(759,1040455773703315625),(760,76473450448210498046935221),(761,11806699895636045004832),(762,864778000343892001),(763,1116998272919207993),(764,1135043461982617780),(768,824242854582894622),(773,126456723587136),(776,36574175444396339576037408),(777,1008911880251736097),(778,1139537164394782822),(779,122601586933790),(780,1085468127255666827),(795,8929061901823307538601),(796,1139544311555612853),(799,1751936541212688390),(800,1058470171944280203),(801,1769950939722170374),(802,130857454854339),(803,6711361570),(804,1823994135250616326),(805,86441406191734919298015257),(806,27448344610),(807,1008911879848984609),(808,3514655),(809,3547439),(810,71939277558301695017074823),(812,8523413698178970861711),(813,15436824666),(814,76472970819351583290286225),(815,450406147326279746),(816,2821383227569967403403728482860693687297753240),(817,1139547611231699154),(818,3547409),(820,3449113),(821,3547417),(822,71032730835103358228185226),(823,3383583),(827,9187573042176412975271),(828,15436529779),(829,16242229443),(830,8781695141208057823432),(831,1982620),(832,62265288029311899844223009),(833,27112800290),(834,12550791341),(835,9187564047073396990128),(836,16644276311),(838,138553096355998),(839,932341891634380959),(840,1121528812863299737),(841,3481903),(843,616563056637872153013479776401),(844,1094503917638443174),(845,1085496717980688557),(846,122607761612890),(847,138548666441817),(848,3178554),(849,1058448728514699406),(850,8191286724913870004363),(851,80273610948675),(856,3547457),(857,75263860392666485421891753),(858,14315123807345938333762),(859,14942313105852063088706),(860,80273610948709),(861,58034269170230913495998497),(862,15052993570294320398402),(863,1035908187906162790),(864,986402128519151755),(865,34155991687204313848209440),(866,3383631),(868,3481935),(869,3514703),(871,139101979648157),(872,8781695141208057848014),(873,3449175),(874,3383643),(875,3416411),(878,1085496717980950733),(879,1058460275534192779),(881,1040428282691068039),(883,279807093454708262015361998880),(884,15772401871),(886,1080944184179867760),(888,626471110792954177688757313730),(889,1008893187613794337),(892,14508844018487257410486286),(893,113810125013131),(894,3416427),(895,264948790484262719457119920175),(898,15101321294),(899,626470506366937860168909824145),(900,85771705991302),(902,1094503914618151085),(903,1116972981198831736),(906,828762947891486873),(907,1139534414742806685),(908,1058442130840871051),(909,67103057766501668680491147),(910,8781663602815117344928),(911,139103120875733),(912,3383659),(916,1139534415481405600),(917,14508844018487257410486289),(918,1080969473349263407),(922,1013430875927601309),(927,113810125013127),(928,138553096355871),(931,1044962122311000233),(933,614090803558139192279418921126),(939,549693438037000790127145959448),(955,8781708621217057087630),(960,1099011914909565140),(961,2974049),(976,139104530243809),(981,2064614),(991,12215091315),(995,126457662333006),(998,133055605497995),(999,8412728721340187746449),(1000,819735405792378934),(1001,9335142493365619548306),(1002,864776900026572833),(1003,981897980947972174),(1004,864771402066083904),(1006,1026919683100868776),(1007,5111783787106199729096995039183042),(1009,126458401448087),(1011,98967590600790),(1013,34155069282441684479819793),(1014,1008886590141939808),(1015,819738705199775887),(1016,64080595611984007657504902),(1017,8781686127410525364429),(1019,139104530170069),(1020,139104932954199),(1021,133605831188693),(1023,133605831123122),(1025,138550546104488),(1026,323987199006632995041800252058075566178318),(1027,34155991763778153507848224),(1030,8412715217139382436040),(1033,1490999),(1034,1121530462130856089),(1035,8486186877131357364311),(1036,76473450479738995181469900),(1037,708148856186404542788254556177),(1038,120407261962382),(1039,5132066197616582729787002551025848),(1040,8966176093294126809288),(1042,102266795909178),(1050,136902150971545),(1052,1884342),(1055,1026926829993549984),(1062,1008908579233275962),(1066,75263897236602391280943250),(1068,113261912186958),(1070,75264192488111804352225446),(1079,1139544312495554741),(1084,86871620378763),(1096,16175128798),(1101,589330189051624734467613622470),(1102,129207314825423),(1103,16107069552),(1112,623997044324487282064853745838),(1116,1008911880251703329),(1122,75264524673637914204905678),(1124,8412728727937257545881),(1126,11142342363015744405542),(1130,19646778751849431402987537),(1132,136354878668890),(1133,837753099681783832),(1135,1085494515534741673),(1138,711652310518341665),(1142,127008694296751),(1147,1121524965713928361),(1148,1080992019110371496),(1149,30226060373199388758237199),(1151,1116991675178483832),(1153,626472924476840515309997293762),(1154,5132051337500039064859365858730178),(1155,1139513522142937256),(1156,71032620132114319019442344),(1160,1058470171138973835),(1163,37222846537035059546682126439174783120),(1166,1058469622255935627),(1169,869297544500715680),(1170,65289410557456870878118033),(1171,12322934001327489499206),(1172,1026942225639678146),(1173,2031846),(1174,1139543212648169641),(1175,16241639454),(1176,1117012566838853752),(1178,19647110820264355939139598),(1179,1094503917638443206),(1180,3383599),(1181,12986944725439260139551),(1182,1292586425275514912),(1183,1589788262728384526),(1184,824242854582894678),(1185,1080983769819889776),(1188,614090803816416130059610947782),(1189,8412728727937257570461),(1190,34156139382775536758947882),(1191,8412670175645416308881),(1192,8966144560396730990760),(1193,3547423),(1194,111526358554691710335696904),(1195,2031858),(1196,1135035761440448555),(1197,828762948495417479),(1199,11806425149669892284448),(1200,102816619487383),(1201,16308986003),(1205,7674714826158548066440),(1208,16644489303),(1209,2031798),(1210,16644882614),(1211,11142315338119512449038),(1212,747786512751789650465547075598),(1213,8855364996965891448886),(1215,1121529912375025817),(1216,1094481374629412998),(1217,9335147005214604058805),(1218,7121280982050149761170),(1219,139104596893867),(1220,1013431426891644992),(1221,995401077208334400),(1224,9187564043226314105007),(1225,1139547611231568050),(1226,72846193157825370428661928),(1227,1013424278857834649),(1228,1121530463808848073),(1229,109411771653779054783848495),(1230,80273610948694),(1231,3514721),(1232,2892097),(1233,1008893188419747873),(1234,16644964464),(1236,24181431311148993462222862),(1237,29319845736440270149992480),(1238,138548264124550),(1239,5050909313639524852440512790372496),(1240,747788326878469900157426458666),(1241,9335079445721964413122),(1242,136905439912105),(1243,76473081513328474905501895),(1244,8781690611216795689130),(1245,16107044919),(1246,34154552733070276633559054),(1247,2072805),(1249,16980418780),(1250,9335174031209945039000),(1251,2064632),(1252,8486326530506415587462),(1254,12886392896),(1255,1884316),(1256,12215107614),(1258,8781442908839042203787),(1259,106114617548960),(1260,16912924759),(1261,1040432131183337622),(1262,9335079443522806939842),(1263,42041886285922076639453975424397525127),(1264,16644833376),(1267,16644522042),(1268,16644292638),(1269,98967590600860),(1270,999895335282401419),(1272,1139547611231617208),(1274,2892079),(1276,100066162040862),(1277,7084265876919165763648),(1278,13825368142),(1280,136352328237120),(1281,1278067),(1282,16241918016),(1284,1139547611231699122),(1286,1094504467595583658),(1287,15973753039),(1288,34155733468823776722681870),(1289,29319698112943135964528654),(1290,626472924403017505269532344504),(1291,1135044010932306022),(1292,1139547611231748312),(1294,29319661219454985995280398),(1295,139103322087597),(1296,106115288711321),(1298,123708011618457),(1300,126457260597382),(1303,1044962120432017583),(1304,1040432130981970062),(1305,827030387648830269847115128846),(1306,130857387450534),(1308,139104932995265),(1309,116560246309013),(1315,16711983288),(1316,842274297670213779),(1318,3481969),(1319,1080987070167130256),(1321,8523395675534191083655),(1322,9150454355355390812312),(1323,11806208971939372072977),(1324,1982694),(1325,7084382987553988771984),(1326,14899962051),(1327,76171219038350535755694252),(1328,12550873269),(1332,932345738918355079),(1333,9150422825756194070571),(1336,1058466322848465038),(1338,1071985919098216587),(1339,1139532216458133582),(1341,16644784218),(1342,999899733328912537),(1343,139102986346675),(1345,69822624248208381566926986),(1349,8892330556458223648903),(1351,9187564045973885362352),(1352,1080977169931051089),(1354,1085491220020134095),(1356,76473745596115677668245698),(1358,1080959577744744497),(1359,1080943079768596527),(1360,10551893420373096783894),(1361,8412728729038447247554),(1364,8191291231262544814215),(1365,16241590296),(1366,8855301946026721869968),(1368,9187505493132019597506),(1369,1116998273120706712),(1370,7084387452663326171179),(1372,1013431425078870080),(1374,9187577558973267247304),(1375,869290946692645017),(1377,999899733328912531),(1378,999886538987937931),(1379,1022417731398590602),(1380,9298280542513307254996),(1381,1094477526070509718),(1382,1013431976446238880),(1385,1013431976714641568),(1386,9335115473968959127704),(1389,119310837670022),(1390,12987016787981636993041),(1391,16308986039),(1393,15772115083),(1395,136905573990569),(1396,119859250954271),(1398,76473745663674068514472104),(1399,1094498968359362743),(1401,8302034753246612430993),(1402,1071983718934585510),(1403,139102986576077),(1405,68917073730263064254103705),(1406,747786513489713412628992614414),(1408,8412728726838417309849),(1409,932341341543014542),(1410,4827763193918320733557128795766928),(1411,139104933011676),(1413,716156463458951307),(1414,1589814654229102662),(1415,29319698112943136233275424),(1416,100616656593031),(1417,3689646084755191750662),(1418,1094475876803010707),(1419,1085494518957400233),(1420,16644817103),(1421,12987052816778589241376),(1422,139104597450925),(1423,1044962122311262374),(1424,8781650092566125297799),(1425,1094500066327388328),(1427,111225344855148633803726895),(1429,116010826260627),(1432,9187550532427432263849),(1435,1121529913046130869),(1437,8781690634858376061063),(1438,1121530463808970968),(1441,139104933011692),(1442,1139547611231781084),(1443,1058472916629209118),(1444,1139544312226996437),(1445,581901340111485294469973606594),(1446,623997044361407791257462669479),(1447,1121529911972389045),(1448,9335174029561080512725),(1450,1121530461929537689),(1451,601710194387062244390360170690),(1452,1139544312227045589),(1454,589330491467565092710152233102),(1455,626472924476808986261361860760),(1456,999897534305656979),(1457,1121528814205984976),(1458,101167352135815),(1462,1094496770007458005),(1463,76171292834334579537576138),(1465,8191178615430451437703),(1466,15503966415),(1467,15772426447),(1470,34155991687204313848217632),(1472,16980541533),(1473,8781713157805590683853),(1475,76472970819354333076275345),(1476,71939757254709658328088714),(1477,8855148803289835233310),(1478,139104396075228),(1479,9335079443521531822237),(1480,1139547061408899245),(1483,8892402627248079315142),(1484,16443203765),(1485,132504104468625),(1486,1085498367919333575),(1487,1139543212648112304),(1488,8892402627796627103889),(1489,623996742166823858302160109778),(1490,1085496717980573866),(1491,1094504467595583690),(1492,10738704477),(1494,540489686490611746),(1499,8855491099955487432747),(1500,12550856885),(1501,8191075032088863449223),(1502,15772475614),(1503,1071983720075436198),(1504,1139543212648243401),(1505,74962256293718160435437736),(1506,15772115117),(1507,9298244509318174744777),(1508,1067475172243235021),(1510,7674750846159474008206),(1511,1094477526137757862),(1512,534854176828936409132123234440),(1513,8412710713539151020189),(1514,7600896314764337471503),(1516,71939646596776408078729384),(1517,1139544862318362829),(1519,8781690634858376126599),(1521,13577312602189237706800),(1522,8892357580805304238225),(1525,9187505488733100589209),(1526,16175161566),(1530,67707520608741791562473503),(1531,139103993299117),(1536,1139547610493149365),(1537,139104932823221),(1539,842273746773524627),(1540,1121529912375042229),(1542,1121523865061089449),(1543,1121523315305275561),(1545,9187573052623585460403),(1546,7084346957107501006992),(1547,120960574972061),(1549,14765236257),(1551,87971600719887),(1552,9335174031210683580598),(1553,136349643104280),(1554,1094498968963309715),(1555,1071985919098724522),(1556,626472924476854024459007885506),(1557,9003105606937009922230),(1558,9003105606937009897652),(1561,8412715217138912657565),(1562,1026942225639629000),(1563,1040432681274704047),(1564,10551929453568162258958),(1565,139104597270685),(1567,106114483216529),(1569,1121529913046376658),(1573,1121529913046425813),(1577,8781695141206782566535),(1578,564568668182831995553506893969),(1579,1121523315305160857),(1580,1121530463137489065),(1581,123157516910679),(1582,76473708765688922161709228),(1585,1589832797848731696),(1586,34155991763778151360233489),(1589,120956816359457),(1590,16644243480),(1594,932341339932188702),(1595,626472923923402159352547131552),(1597,139104530170037),(1598,76473745663674069454094493),(1599,4888650044064862661540323073261762),(1600,75264044999737504878420162),(1601,824246153117777944),(1602,626472924403076050965243756749),(1603,1139544862251368625),(1605,9335174024610325127337),(1610,614091710584585833374241325254),(1611,116009685147786),(1612,122606016217118),(1614,2031772),(1616,1094503917571096746),(1619,1116976276310319127),(1620,8412728729037172129949),(1621,133603213615274),(1622,1080966172667240479),(1623,837769592356388895),(1624,133605831155925),(1626,15772115119),(1627,1094503917571219669),(1630,119861331779730),(1632,981886985562406943),(1633,71939720181062681064751242),(1634,8892402596457726746766),(1636,123705729720462),(1637,16644685902),(1638,119861331779735),(1643,128106460790951),(1645,136351522848936),(1646,14631223386),(1647,1040428282691272873),(1648,869296444452053046),(1649,1360178899908419598),(1650,106114483200145),(1651,990911777272397855),(1652,16175055055),(1653,999905782454812831),(1654,932341341542989959),(1655,136354878406714),(1657,1139533865859899488),(1659,8966135548799832473746),(1660,1040432681274695830),(1661,71938244391981243870298246),(1663,71939609680754869359984774),(1664,8043645190835213647905),(1666,1080983764853022751),(1667,8781690629910171271334),(1669,71939498968770178855747726),(1670,1080983769819512863),(1671,9335151502766045298844),(1672,1121523862913589427),(1673,75264561540079722029277330),(1674,1121528812259319953),(1677,126456722808896),(1681,1053944579064422543),(1682,1071983720074961031),(1683,1139531115805270173),(1684,824246153117778006),(1685,1089993170312839314),(1686,100065759912075),(1688,626471715551038917278556504230),(1689,7158165463547197513866),(1690,8117522254519789093010),(1691,12215091287),(1694,564568668182813988304104718493),(1695,1040445877024710791),(1697,1139534415615705178),(1698,76473745663680668939780263),(1699,126458401448070),(1701,1008926175781453855),(1702,15436611648),(1703,16108011632),(1704,927828394320977935),(1705,12322888959833724805134),(1707,1008911880251637793),(1711,9187577558973266985127),(1712,594281647051044256415279153184),(1713,12322934001327489499150),(1715,7600923336362504347663),(1717,16644980966),(1720,9298276039463032750258),(1721,8191142586633432514695),(1722,55012618834602977764950150),(1723,71939498793112749145948328),(1725,810742502202261534),(1727,139104530211029),(1728,864790096045736000),(1731,7084337941660231131200),(1733,72844938756707060769087634),(1736,8781690634858308878470),(1737,8966189605742276296870),(1739,1071958427885191337),(1740,999886538719502471),(1742,121510666330258),(1743,71937949244090909535092874),(1744,1139539913509036205),(1745,8781708649256550097035),(1746,460566591502090736751757869194),(1747,596759038582136557562832109744),(1749,869294794446463030),(1750,139104395968705),(1751,106115422945453),(1752,12322906976431257542726),(1753,67404772608979124358602918),(1756,549707643542602087922421284998),(1758,16175194339),(1760,1139544862251368620),(1761,1071983720075149417),(1762,9335174031211086225629),(1763,99516541018265),(1764,1022423230030520473),(1765,1013432525933666450),(1767,8781690634856295686279),(1768,8781442908838773792903),(1769,8412728724089973784721),(1770,1071953480082710663),(1771,1004399485672153223),(1772,1026919682631073959),(1773,1139547611030438069),(1776,1085496717980590253),(1778,1008923428546789520),(1779,1067475718978773158),(1780,101715430023198),(1781,279803768724178326555694850080),(1782,1013431425616298014),(1783,16308986037),(1784,71939720181063231424790694),(1785,8781704123665549222057),(1786,134705611301043),(1788,12322861933837510909966),(1789,1139543208487010334),(1790,16644177936),(1792,1121528814205984944),(1793,131957033476281),(1794,1094503917571219657),(1795,136902151110825),(1796,596756016009306079611686912194),(1798,15436333086),(1799,1121523315976298665),(1800,5030631864864080928426838770172072),(1801,8043735295270669844679),(1802,8043708269824413597895),(1804,4888650044971741538728028323463344),(1810,136354475475033),(1812,134704335896755),(1813,1080981022584717456),(1814,927825092632322126),(1818,1071953480082833547),(1820,15772401839),(1821,1099011915513651410),(1822,7158160953350030549130),(1823,1071984816164249742),(1824,616555801939071663091001532552),(1826,136904567423128),(1828,15503966383),(1829,7121262966551994310710),(1830,106114617442449),(1831,7600878300365559554063),(1832,1139532216457936950),(1833,123159866613912),(1834,106115020071065),(1835,15772377295),(1836,5050916748231932654310808907808912),(1837,71939757263726204841115790),(1838,1121523314097250473),(1841,927827294809759825),(1842,71939831077705953421156518),(1843,4929100957977402469016370397888576),(1845,981899631557959818),(1847,1071985919300157646),(1848,16376553667),(1849,132507124932784),(1851,1094475325906346131),(1852,601696894284332867983982583872),(1854,75264635363083714307678358),(1855,74962256325246109491724454),(1857,1013410532211024019),(1859,106115221414045),(1860,1103480874954039442),(1863,58639691477383589835980938),(1864,589318098354388868700751118474),(1865,8265069165717538734161),(1868,589329282578656980075942346920),(1869,76171182144862937689759914),(1873,1121529913717293120),(1874,15033327712),(1876,13355924648408021327914),(1879,72846562340433964538658987),(1880,139104395952301),(1882,124806650757288),(1883,8412557571359201657000),(1890,15101190319),(1892,1026923531660001448),(1895,133603213631658),(1896,109413756493959),(1897,1094477526137757831),(1898,68915671629080378624761991),(1900,1139547061408858292),(1901,91277847339953085911261201),(1902,589328374371474593181169139854),(1906,101167351849095),(1907,136903225057464),(1909,75263934283211826116313222),(1914,16912744596),(1915,9187577550176569983128),(1916,1040432681274720431),(1917,69823878640316744065187990),(1918,71939609680759267473563782),(1922,9298280542513306992820),(1923,15503990991),(1924,1121521114201645228),(1925,1004423126850265222),(1926,8191178614880561422481),(1928,10551929462364255281166),(1929,8523413698176957669511),(1930,1135012669817626657),(1931,824254950418882710),(1932,1026919682631098536),(1934,136352327458880),(1935,981890284366577728),(1936,1139547611231748280),(1939,100949475383920686996774982),(1940,119857236893727),(1942,554664240067176916734906138774),(1943,75264524642109965081100456),(1948,12550856851),(1950,8633913996085943459883),(1951,873801144329126022),(1952,1008905284121591904),(1953,8966135553197946101906),(1954,86871888322619),(1955,102265185861723),(1956,837756402310529047),(1957,1139534415615557826),(1959,1080952431926517872),(1960,8670969628123867521163),(1962,9335079445721964413084),(1968,1139542661952921712),(1969,601707776166447600161326170306),(1973,999887088877953159),(1974,1121528813870317752),(1976,8265069139324829949967),(1978,1085494517279613073),(1979,8486367051903113371681),(1982,75263934179643328942039193),(1986,837769598330101899),(1988,8781492448434943303822),(1990,1099011913835569335),(1991,138553095315487),(1992,8744797145060078903469),(1994,86441406191725022686732313),(1995,8781474434036165386382),(1996,999899733261787289),(1997,828762947891437703),(1998,1040432681274515591),(2000,614090803816416128956676489358),(2001,1139547609419391129),(2002,8892330556458291216526),(2003,120956816400531),(2004,554663635604190547126873391248),(2005,102816619053142),(2006,747746615026361894596247896098),(2007,1085468127255675049),(2008,2031803),(2009,8523395675534191108231),(2013,8781690634858308878479),(2014,589330188498078278923557355655),(2015,1121530463808970936),(2016,1121530462734844057),(2017,9187573052624927580329),(2018,9335137999663073198253),(2019,5111783787106347402141972267663531),(2020,9335174031210079535316),(2022,873801144329429126),(2025,1139547611231772845),(2026,1094498968896159890),(2029,873801141846098054),(2032,15973605535),(2034,76473450448206100000424093),(2035,1008889889078911009),(2036,589329584920792334981152489639),(2037,102265051111455),(2038,564568668182832007651624870082),(2039,87971467567251),(2041,9335174032305966874710),(2042,8412692694742863511746),(2043,1116981228945211408),(2044,75264044999738604926918859),(2045,616566985757479887895810031776),(2046,70729798237272470224715911),(2047,15101305051),(2048,9335174031210683621558),(2049,123709890977948),(2051,950361788171845811),(2052,1581142),(2053,1139543212648169648),(2054,1134993971878305817),(2057,1121515067021918389),(2059,1089998668676251814),(2061,73451025250240727960830086),(2062,1121498024323154006),(2063,138553565913247),(2064,1071985917487882413),(2065,614076899472173896322188918918),(2067,132507124932816),(2068,74962256325246109626417347),(2070,702645114417717281),(2071,1013431426891710658),(2072,133603750527158),(2074,2064613),(2075,534854175943384603354314457224),(2077,264946674421302480245042307086),(2078,711654512695713825),(2079,702645109115854879),(2080,1121502422235340957),(2081,16175055023),(2082,9187573055923462799541),(2085,864776900563828769),(2089,864778000343957537),(2090,1094481374629716102),(2091,1026923531458642059),(2092,7600923328665922953231),(2096,134702188167317),(2097,9150593953745940783137),(2098,1139547057717436589),(2099,8264961087019841667105),(2100,13023910258534722691104),(2101,12987516719976136966176),(2102,1026923531458674856),(2103,76473745663680668939722921),(2106,13355929156955451023402),(2107,8781442906083953877007),(2108,76473745663681218024734920),(2111,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a096ca7f0fb9 0x5fe6f089090a72 0x36840128f851ae1 0x24245e181f3196a) (w 0x3da11fc4fd02fe 0x3a6c117424d8b26 0xadc42f425394ea 0x5dc4eb42598eba)) (q (w 0x1d1c0f18cde84c7 0xa9c01082e08577 0x92162c09513b6 0x7cc0ea42fd83e6) (w 0xc0e31d890903ab 0x94e31d82530cd9 0xe5e66181f10465 0xe5a1e0c63b07c5))) (q (q (w 0x3404743978c76 0x418c43d43e3800e 0x10ce21985f8886b 0x13b61d88d631d25) (w 0x3aa228bcf910c69 0x18ec6e8456383d6 0x78c2e046f5848e 0x1ef23a3c63b0b8a)) (q (w 0x2e7c1f947a99ee2 0x6060c08e4c87e7 0x2dca407c2491329 0x143c2b7482382c6) (w 0xe1c61945678ace 0x235e0268bd08adf 0x247e218892918fd 0x1362011d0090045)))) (q (q (q (w 0x1e52190c4db0642 0xf6c43347d58faa 0x924203493390ee 0x178c59b802e880f) (w 0x17624a3c567128b 0x179c53f8e711fea 0x6dc3ff87f092bb 0x1f740048eb50026)) (q (w 0x1a5a0dbc95d001e 0x1f2a202c49d080a 0x37b4233853b1432 0x3f0234bce0d13d2) (w 0x32d413347f18596 0x2c0446b89b292bb 0x12d40d681af05a6 0x2212169c4b1095a))) (q (q (w 0x8443fc4965883e 0x1fe417680228ff3 0x177c20f47f9841a 0x235e46b895092cf) (w 0x25a608d8a3b05d5 0x44a4b6c4c31a85 0xc12089c1190516 0x12d4145c4c3098e)) (q (w 0x2f4476782dc860b 0x25be0d887f9041a 0x235e83681df11ad 0x2a22dfc4c70b7d) (w 0x77c7a2878714c2 0x138c25a80ab0153 0xcb44b684c709ca 0x8c2ec841e92fb))))) (q (q (q (q (w 0x28ec0618969083a 0x25f408d8bd1051e 0x139425684b50986 0x89c055497d89c2) (w 0x26cc15280110126 0x30c01881b501f2 0x46c08c8bd11476 0x12b425a84c5098e)) (q (w 0x30e27084e509c6 0x2a626384b50151 0x1e644be80c312da 0x139427180ab096a) (w 0x30e27284e30146 0x6bc0d9902704d1 0x235c06781128237 0x107c182907f12de))) (q (q (w 0x139425684c30cde 0x1e4426385f509c2 0x138c08d878d1366 0x1e3c06187250c76) (w 0x2ba2089c4b5098a 0x1aa417c82af12d2 0x12b426187890226 0x131c2fa84e109ca)) (q (w 0x1df40618235096a 0x41b2089c4b5098e 0x171c2c38a6103ca 0x295c54f87430b8a) (w 0xabc2fa863b05f2 0x2b7c3c2411b84ce 0x4dc3c880e1083e 0x104c08d86a90cde)))) (q (q (q (w 0x138c26282671aa2 0x46e25a84c70bea 0x7bc4b489bf0445 0x25a408d8231045e) (w 0x18ec08985bf060a 0x30c27084e5095a 0xa7c1774113896a 0x23c02a8f4712d2)) (q (w 0xf8c81b803101f2 0x12d426280c30226 0x131c27084e5095a 0x1e647aa40c392da) (w 0x69c8364113896a 0x260476c42238352 0x305408d850f0c56 0x1384836868505da))) (q (q (w 0x134023804b06da 0xc140898323065a 0xc1411182710186 0x11c026832d0646) (w 0x44208dc0c30226 0x28ec75b828501f2 0x3482b81b105d6 0x12c425684b50236)) (q (w 0xc8c263830509ca 0x44c023804d065a 0x18ac4f440478186 0x131c27080471bd2) (w 0x11e061811306da 0x1367948f47109d 0xb4c0268923120d 0x139425a84c3098e)))))) (q (q (q (q (q (w 0x12d43c68047144a 0x131c023809513a2 0xc043fc82de808f 0x2a2061c0950362) (w 0x139417f8301036a 0x2a626184b50f26 0x2a404a82d505bd 0x27ac27284e1008e)) (q (w 0x139425a80c30152 0x12d433f40a9808e 0x2bbc7e489728187 0x25ca088c317062a) (w 0x30c1758fc904f2 0x25ca089c4c3095a 0x14ec50c411ba0ca 0x138408984ff0236))) (q (q (w 0x25445e281111366 0x30c3d084c3095a 0x46e29d89b28227 0x131c26181130099) (w 0x2b9a089c5bf096a 0x2f456542238bbe 0x25cc7c681c5083a 0x12b4261878109fe)) (q (w 0x30c0898223060a 0x1bd4392427189c2 0x78413381fb034a 0xbb40f48a010fd6) (w 0x17dc088879f12c6 0x1c1456f905301aa 0xc14138862d0e8e 0x12b425a84c3098e)))) (q (q (q (w 0x16fc054804709c6 0x138406181130446 0x130c1758ae88223 0x1320f0c5bf096a) (w 0x131c26181e104f2 0x13606185bf096a 0x18ec37884fd2051 0x138406182230f42)) (q (w 0x138c0898111125a 0x99c4af860a83c3 0x17dc357879f196a 0x1944550895c83f7) (w 0x35418281e103f6 0x4444968705009a 0x30c2df81130446 0x2a482984e109c6))) (q (q (w 0x11e25a8047098e 0x37bc0238bb90a4d 0x22d2023c305008e 0x2c1c4f4404d83d6) (w 0x5f409740a9925e 0x21ac0a7907f0e7a 0x1f5c0908831012a 0x131c02384c3098a)) (q (w 0x107c01140c38516 0x11c26380a88223 0x8c06b80c28153 0x40c15540a98152) (w 0x29ac83a40c3838a 0x15c45fb8f911226 0x76c27c82ba8207 0x8241ba85530a9e))))) (q (q (q (q (w 0x30c69888791226 0x228c0818951038a 0x25cc6658a7b1256 0x18d43198b070ae2) (w 0x8c2ff8c7b1386 0x131405486710dfa 0x130c0238111098e 0x2a458387788153)) (q (w 0x44402380230bfe 0x8a054c0230c1a 0x2c1c20f41038c1a 0x2a44f38023008e) (w 0x2a40bc812e8153 0x2bb2054c0470516 0x270c83641118446 0x26d460685268227))) (q (q (w 0x2a460181110226 0x18ca088c0471386 0x13fa0f0c0470c3e 0x39c4790881f1206) (w 0x270c26185df1f92 0x118452c81fb808e 0x15fc281427183c2 0x9c4322867d1562)) (q (w 0x11c4e184c50c76 0x11840fd89b508ce 0x71410c41e183c2 0x11c0f0863483f7) (w 0x11c60181130222 0x44e4ab81118152 0x22140f0c5ff1145 0x2b7c088897284e3)))) (q (q (q (w 0x8f2088c0a90226 0xd44088411387be 0x16ca023c0470152 0x11c08e40a98472) (w 0x140457185688223 0x11c5de858103ee 0x4761a8849f143e 0x11c31e86850b51)) (q (w 0x3b62088c111023a 0x83c0e7834713be 0xbb424c8f391fb6 0x26cc08881ab0362) (w 0x4464b283510366 0x12b44d98403151d 0x161c44887f90cf6 0x11c1a881111722))) (q (q (w 0x1e22088cadf0366 0xad415b8785012a 0x255c10c8022823b 0xb2c7ce423d883e) (w 0xa2e146863284f3 0x20fa08ec11d0ea1 0x9ce17582ed04e6 0x19a15ac59f1cb5)) (q (w 0x1a1a15dce01074e 0x16d2169c33507da 0xb561ab835912aa 0x1fda16fc55d1cfd) (w 0x5743c442ef896e 0x2412182c7510f2a 0x106c44e4323808e 0x27321a3c86713f6))))))) (q (q (q (q (q (q (w 0x1f646a684fd184a 0x1f621a8c07300da 0x34942ed814b16c2 0x3534399859d0786) (w 0x132c02f886d06a2 0x120c1b78493068e 0x14b21a3c4771572 0xcc01a8d1b0b3a)) (q (w 0x12441a8c41b0fb2 0xd1e43484cb068e 0x132c1a383510915 0x16746c9434790d2) (w 0x13f453a834686a3 0x35321a3cd4d0b3a 0xd6019803506a2 0x28346c0858110f9))) (q (q (w 0x24c14482290382 0x227471d85db1b22 0x13f453a87d90836 0xd430488730b3a) (w 0x206201ac869068e 0x24e2ca85791706 0x79c70081d71e5d 0x1f748378e068453)) (q (w 0x3bda1a3c2eb1956 0x177c0f689f11562 0xd661658f9a83db 0x104e65b8e050669) (w 0x12b62658f6b1039 0xf2258c5a318a5 0x29a469f8279013a 0x2541d589fb01de)))) (q (q (q (w 0x99a04ec349039e 0x2245ba8f07016e 0xd240e78095007a 0x375411a8c6489c3) (w 0x2dc436826708aa 0x21dc29785a3098a 0x9e43af84b10a6a 0x182443985ff10f6)) (q (w 0x534270863d012a 0x168c13c875f00a6 0x21cc258853d0a76 0x1ccc2ff887b0c12) (w 0x1e0c26f4053812a 0x21b445c855508aa 0xf441fc836f03d6 0xf3c4228cc304ce))) (q (q (w 0x14b427c8adf1f66 0xfa43af80770b46 0xd240e7835110ea 0x4ac66143e9812a) (w 0xfa426280b704ce 0x2743d8805300ee 0x12c41a8853b0a7a 0x21cc2d181cf0692)) (q (w 0x17fc502860910f6 0x14e04a87d910d2 0x1f4a04ec0ef0e7d 0x4ae10c82a51dee) (w 0x2540a58a691171 0x13862d18bde87d3 0xe4272caa90555 0x270c0964553878e))))) (q (q (q (q (w 0x2b7c0998a58825b 0x29642d1809a8abb 0xc4272409b95be 0x3d0c52c45538aa6) (w 0x140a2b4c00709fe 0x15742b484e115be 0xd241a889568abb 0x3c222b4c55d039e)) (q (w 0x13842b48219178a 0x222b4c55d039e 0x296476982bf0e1a 0x15a449584e70662) (w 0x26e04d84c50aba 0x26c6cf83310011 0x169c04481c9000a 0x63c21c87a48abb))) (q (q (w 0x18dc7cb8e8f1e42 0x2542ae81e303be 0x1404d80070016 0x169c04481c90462) (w 0xafc68882a4831f 0x4a22aec1c9031e 0x138447c409f813e 0x27c1e3856501b6)) (q (w 0x8c4676809504d2 0x3b440d685a70112 0x72415f82a5050e 0x331477b8fa8813f) (w 0xa246cf8095013e 0x169c66182a5050e 0xafc74780890392 0x14003800b031e)))) (q (q (q (w 0x4ac2ae87a50136 0xafc152826f0512 0xd640e48007031e 0xe84590409f8392) (w 0x4a6304885681b7 0x36a095c0230aee 0x49c08c40db874a 0xcd4260836d04d6)) (q (w 0x2c5f582cb01d6 0x189c21d83348233 0xcc45f581171dce 0x3ac00581d3073e) (w 0xcc04f80210596 0xb401d81c3039e 0xe9c109402d86b2 0x3b9c4a7833504ca))) (q (q (w 0x291c2cc800b012a 0xce002859f0416 0x82c04a82650425 0x1a3208bc09b000a) (w 0x8404d81171b32 0x154c2cf83a306f2 0x37645a685e10066 0x357c1448251148e)) (q (w 0x3ac15381cf0b32 0x26c1ac81c3005a 0x45e165809f0042 0xe4c31581190915) (w 0xcc2a9811717d6 0x9446ec8b4d0bc2 0x291c6af8e290512 0xb42cf8599054e)))))) (q (q (q (q (q (w 0x841ac81cf0386 0x1400580eb0596 0x8a016c09f0136 0x14d425840338802) (w 0xcbc0b28626822f 0x13245b283930b9e 0x201c1e88a53078e 0x138429d83510a5e)) (q (w 0x8e40e783490962 0x99c002800700a6 0x343208cc4d1013e 0x1562093c1170136) (w 0x49c3e284cd010e 0xd4408b85a3000a 0x8c20f81cf0692 0x1dc1e740878136))) (q (q (w 0xcbc1c9889b081e 0x168c002802d08de 0x4cc258853b0692 0x9bc69a4127822e) (w 0x62406d84610552 0x380c54180950e3a 0x1fc40038005022e 0x168c6408fb30c36)) (q (w 0x73c1a881271562 0x2c258850d0692 0x49c6408a530062 0xd44258850d0016) (w 0x21a093c349039e 0x3e741f4844b0232 0x49c7728133098a 0x23c425881171c06)))) (q (q (q (w 0x13147ce8fbd0cc2 0x168c0058e03024e 0x26c258850d0a76 0x73c1a88005022e) (w 0x32447841198692 0x8e42da8711133e 0x1c02984b10a5e 0x22e404f8267000a)) (q (w 0x27c44a1802d012a 0x2c00380051506 0x45c09981190136 0x3241578b7c8193) (w 0xb41f484b10a5e 0x1400380530472 0x189a064c09f04ce 0x13840e782a50b9e))) (q (q (w 0xfc01e41278232 0x35c22a829f0202 0x1dec47887cb0bb2 0xe841978b07083a) (w 0x26c01183c70726 0x34fc1a481cf06a2 0x1aac33484b10c3a 0xf4409382af12be)) (q (w 0x1400380530192 0xb41f4809f04ce 0x7ac7a4403d8266 0x86c4bc813705f6) (w 0x19bc49c803d00be 0x49c157895f0d52 0x8e406483d11a7e 0x1400380530136))))) (q (q (q (q (w 0x99c1a481cf06a2 0x4cc01683e9013e 0x226a01ec133010e 0xfe26284ef01b6) (w 0x22469182650b19 0xfac6bf8393079e 0x2401f83f907e2 0x46401e84c51812)) (q (w 0x168c04a800b06a2 0x143429e8349039e 0x4cc04d80050962 0x26c011841f022e) (w 0xb2c07582a6807b 0x5e41d084be807f 0xfc427284f509de 0x38a41b986631886))) (q (q (w 0x11ac523803f1bea 0x1c07582cb1f82 0xfe262803d0016 0x1002043c5df0d19) (w 0xe44064c4ff1f92 0x32206dc023007a 0x8c01e84671696 0x12d420040c98016)) (q (w 0x32427a84ef0312 0x2c1f880db00ee 0xfc262803d012a 0x2ddc1c9403f8046) (w 0xcbc2308abd07ee 0xf4002803f0656 0x1e84401403f810e 0xfc0da81af0366)))) (q (q (q (w 0x1de01e8a58807f 0x1dc201fc09d007e 0x235406b89cf1192 0x21e30488f302a6) (w 0x21c3a283250f35 0x23cc762826703d6 0x1824706855b10ae 0x1c029809d0046)) (q (w 0xfc72b800b000a 0x344a01fc09b007a 0x97c52d82a916be 0x14844d78b050062) (w 0xb4c1a2853f1516 0x2c00387df066a 0x27c04d9027012a 0x13fc3f9803f005a))) (q (q (w 0x16642648b21070a 0xc432a4087807a 0x21c625841e8193 0xe1427f809b0046) (w 0xf42cc84c91642 0xf40954087813a 0x27604d80870792 0x2404e85871685)) (q (w 0x2d942cc902704de 0xf40e18a59013b 0x12ec48b87a481b7 0x1d1c79085e10746) (w 0x27468a854107de 0xf1c06d80770496 0x1c04a8ed11dca 0xf24043803f005a)))))))) (q (q (q (q (q (q (q (w 0xf4019408799d2 0x18842e0409d8136 0x2404e80ad0b0e 0x2541d582bf0592) (w 0x21e0438599204e 0x1d1204ec60911cd 0x1ac452b80ad8c12 0x21c1fd803d0dd6)) (q (w 0x8c002800700a6 0xfa404f82670136 0x1dc206dc03f005a 0x137c22a81018c12) (w 0xf4401e809d01b6 0xfa404d8023010e 0x243206dc03f005a 0x3bdc31285bb168a))) (q (q (w 0xabc20f86090bc2 0xb472283ed01b6 0x2c043809b0046 0x205a043c03f007a) (w 0xfc01e8023005a 0x124c583890c81b7 0x1abc06d899f09b6 0x353c011895f0c12)) (q (w 0x1dc01e80870136 0x27140194077855e 0x1dc04d802d14b2 0x27a03bc03f007a) (w 0x1dc1604087807e 0xf40438267007e 0xf6002800700a6 0xfc01e802d07d1)))) (q (q (q (w 0xf60028ffc805b 0x18c201fc239100d 0x2f444e40778abe 0x5416687a4810f) (w 0x17d4309879920a6 0x2c3e7409f812a 0x1c2400887ce81b7 0x414c309809f01b6)) (q (w 0x27e04a87990bea 0x184c3d280470599 0x1e6417a903d207e 0x2ab206dc77d0f1a) (w 0x15f42b64117835a 0x34940e68fa08233 0x73c16f82aa824f 0x14940f28e7e8257))) (q (q (w 0x36e06d878882cb 0x63e4af89a1059d 0x6be2798afb09e1 0x204a0a0c06d0281) (w 0x3ad40f341b38526 0x1c8404641c39bb2 0x2d605a8628811b 0xf620e4c81711cd)) (q (w 0x21466141d38b4a 0x59c74141e78342 0x92e22a89aa8427 0x3f52128c16d14f9) (w 0x318c26e426b84de 0x12d40238c54850f 0xaa626180208527 0xb062788af31561))))) (q (q (q (q (w 0xf4a166c6430cad 0xade0ae82b708be 0x402a169c59b1989 0xb2c15342df87e6) (w 0x237c29c8eae85f7 0x1b42086c63b021a 0x432192c3cb0a6a 0xa144ed410d8492)) (q (w 0xd160748cf88663 0x301a1a4c5351f8d 0xaf443c43598396 0x276c04a90211b02) (w 0x3be46cb81cb045a 0x1f6451880570b4a 0xdb604a8a311b0e 0x90404780870b59))) (q (q (w 0x3602043c7b1001a 0x3b44348087097a 0x28c41168d9706da 0x32d442285a50396) (w 0x21e4ed8ef9012a 0x21b445c893f08a5 0x123c24884930986 0x3644784856510f6)) (q (w 0x33c77c85a5113a 0x2f40e5886903e6 0x38f43d887d901ca 0x276c043886503fe) (w 0x32d442285ad012a 0x7fc4328e3d0f62 0x17c04a89db010e 0x77c25e8f18811f)))) (q (q (q (w 0x7cc434808f0462 0x16940e58871010e 0x2812043cef9012a 0x276c043803906a2) (w 0x2812043c1cb012a 0x794733408f812a 0x25461b822d1b9e 0x28320f2c5a50396)) (q (w 0x78c2dc8d810422 0x1a6427e826f03ca 0x21c0e5809510e2 0x21e04a8809011e) (w 0x2aca0f2c63110f9 0x25410481a701ca 0xdb62878ea28413 0xdce04a85ff10f6))) (q (q (w 0xdcc116848110f9 0x17fc43d82c9057e 0x3be42d281cb0b56 0x1f6413d808710d2) (w 0x202404780890106 0xeec5174373812a 0x14d416481c30796 0xdcc43b8f1d0666)) (q (w 0x1f6413d8ef910d2 0x202443880890106 0x39e2044c08f012a 0x2541cc4373812a) (w 0x30dc137880e86f3 0x2bd472c43859df2 0x70c1e582430276 0xe141bc83330592)))))) (q (q (q (q (q (w 0x20242d281cb10e2 0xde604a8089011e 0x276c73285cf03c9 0x1f646ea8dcf02f6) (w 0x20242d281cb1c6a 0x5ee04a808f010e 0x21c43e84810731 0x5ec04a8379011e)) (q (w 0x72c047837307c6 0x22604a80891012 0x17fc43d8f2110f9 0x78c0ef8869012a) (w 0x28c4106808f04d2 0x16940e580890462 0xe620bdc0951012 0x5ec1248d810666))) (q (q (w 0x2241188a31041a 0x202404785a50396 0xafc1cc4089812a 0x91c6c0826f1df2) (w 0x23c04a88090482 0x2984170417b8112 0xdb20f2c0950412 0x21c61b81e5057e)) (q (w 0x1f6413d89db01ca 0x21941168e35011e 0x5ec37185a50396 0x21e04a88090112) (w 0x21a404382c91e39 0x254404817b186e 0x2262ce901a810f 0x23e583811b1431)))) (q (q (q (w 0x7208dc60d0eb5 0x46c3b3417b86a2 0x3b442a8c2283cb 0x52c3a8813f03ca) (w 0x23947f380790ece 0x3bc08d42698ed6 0x4fc3b588e50ece 0x23940a58fe700e6)) (q (w 0x2b7c08d42e18ed6 0xd463b3841f0ece 0xdb624a84970d69 0xdce1b789471845) (w 0xc842ff85350ef1 0xdcc23e86d50dc2 0x13f449b8cff1dfa 0x1d943b386ff0ee6))) (q (q (w 0xdb422183370eb2 0x13c31f86ef0332 0x1d843aa8339067a 0x1dc43b287670eda) (w 0x1362027c5cb0246 0x96c2054123961a 0x1d6c5a783cb00ce 0x1dd42ff860d0ef2)) (q (w 0x11e409183d10d02 0x34043b7841108f6 0x1d943b382f50996 0x1122091c8e5099a) (w 0x1b2436983b5183e 0x66623e86db0db2 0x3f5409f82a31a59 0x13f45c4800d00da))))) (q (q (q (q (w 0xdbc1ba87730112 0x2ea40cc433d8eca 0x1d943b3804f0246 0x34043b88aab067a) (w 0x18ec26584cd05ea 0x11f2027c14b11ca 0x48e36386d7087a 0x1354091843f075d)) (q (w 0x2aac19e804f09ae 0x1d443b8835101a6 0x340431d814b1fce 0x9a426687650ece) (w 0x1dac47284cb05c2 0x13e3b3860905ea 0x7945b98ac30ead 0x1d4402788e50296))) (q (q (w 0x20b2027cfe70ed6 0xeca069c72f00c6 0x25429341998d9a 0x8342ef8a5483cb) (w 0x9a61768095130e 0x9a46d780951441 0x157c1a3426983ca 0x2d0c6e090011842)) (q (w 0x9a44df80950bbe 0x25cc0f282699472 0x2544b941e5812a 0x1e740f5872a85c3) (w 0x127219ec7870e4a 0xaca1a3c4af0806 0x176c00e42b38a22 0xdb67b1801c86a3)))) (q (q (q (w 0x721b9c0950f09 0x3fa429243798902 0x8ec0a6872a8723 0x31dc5c382c08733) (w 0x4ba0c3c047030e 0x11c3d242c18942 0xe8e5ab801c8743 0x24821d3c9930039)) (q (w 0x41140e143d3808e 0x21c43943d98796 0x21a44e68609016e 0x3dc2de8d7487c7) (w 0xcbc0ff8a751292 0x9d43c081a90656 0x18ec737823f0512 0x22466b81c109fa))) (q (q (w 0x94e0f9825287d3 0x18ec73782f30499 0x14e44a8424d89fa 0xbce27e8def0d36) (w 0xfae2ef836b160d 0x1a140f6802105b5 0x3ad431986310b16 0x11c134850b062e)) (q (w 0xfb6027875e84d3 0x133a1f7c0950b11 0x116203ec02100fa 0xfce31d82470482) (w 0x13a4271812f0741 0xfee31d89b887ef 0x131c02384c30d19 0x1c9c0a78722881f))))))) (q (q (q (q (q (q (w 0x5640a98752829f 0x11c3a0414f829e 0x107e02387ca82a7 0x10f60118adf0089) (w 0x255a221c04711a1 0x38ea229c92b09fa 0x22da22fcba30bd2 0x283400e4185830a)) (q (w 0x11ee27e894488f3 0x72137c26f0039 0x178c00e427584ea 0x125e2f3801c8903) (w 0x72257c5d70039 0x176400e44b18baa 0x12f627e801c8977 0x7225fc5cb0a05))) (q (q (w 0x174c00e44d58b9e 0x13662e6801c89af 0x72270c5df0039 0x105c00e44e38bca) (w 0x106620c801c882f 0x72210c5cb0841 0x174400e441b8836 0x13a62f0801c89cb)) (q (w 0x7213ec27d0039 0x19dc00e427b84f6 0x140e2e58a0489fb 0x2b22280c5cb0a01) (w 0x2d1400e45118b96 0x149e5a7801c8a43 0x7229ccb590039 0x2e8c00e45539afe)))) (q (q (q (w 0x156e49b801c8ab3 0x722aecb150039 0x1ffc00e455f8ff6 0x15a65a4801c8acb) (w 0x722b6cba70039 0x1e0400e45779686 0x162e604801c8afb 0x722c6cc950039)) (q (w 0xbc00e459b9962 0x16ae5b7801c805f 0x722d6c9630039 0x208400e45bb9412) (w 0xe061c0801c8b7f 0x722e0cecf0039 0x172c62e45cd979e 0x1746790801c8b9f))) (q (q (w 0x722e9ccf70039 0x2c1c00e45d59852 0x17664f8801c8baf 0x722edcc7d0039) (w 0x18e400e45df9306 0x178e59b801c8bc3 0x722f2cfd50039 0x328400e45e7a002)) (q (w 0x17de7e1801c8bd3 0x2962305c5cb12ad 0x30ac00e461f8b96 0x18a6616801c8c43) (w 0x72140c2810039 0x102c00e413d827a 0x18de437801c8817 0x7231cc5cb1ad5))))) (q (q (q (q (w 0x2d7c00e46439c76 0x19466a2801c8c8b 0x1f3232acc250039 0x415400e46578b96) (w 0x19a65b6801c8cc3 0x72338cadf0039 0x3f4c00e46779646 0x19fe818801c8cf7)) (q (w 0x72340cc130039 0x41bc00e46879302 0x1a6e2e590168d33 0x72355c9510039) (w 0x198c00e46af9f92 0x1ad6738801c8cc7 0x7236aca190039 0x41e400e46d99b8a))) (q (q (w 0xd562e583548db7 0x72377cdef0039 0xccc00e4025804a 0xdae1b5801c8667) (w 0x3c12191c3230039 0x4ec00e46f18b96 0x1bfe481801c8277 0x72065c0cb0039)) (q (w 0x172c69547059886 0x8f62e5823c8e13 0x7234bc6970039 0x2bb400e42fd85fa) (w 0x1c4663d801c8e1b 0x7238ec9450039 0x9cc00e423f847e 0x30e061801c84e7)))) (q (q (q (w 0x72111c2230039 0xbbc00e41b7836e 0x7b60f6801c85df 0x72135c26b0039) (w 0xd400e44138826 0x2d605a801c806b 0x7208cc5cb0231 0xe1400e45cb9cee)) (q (w 0x226044801c870b 0x72047c08f0039 0x25fc00e43d987b2 0xfa61f4801c8e7b) (w 0x72126c24d0039 0xfac00e42f385e6 0x9a6134801c87d7 0x7221ec43d0039))) (q (q (w 0x11ec00e445f88be 0x13c41fb84f6803b 0xb7e2ca82de88f7 0xb2415f8da50025) (w 0x3b400682ab180e 0x91c120800e8027 0x6d60da85f0801f 0x13a2cac6050045)) (q (w 0x36047a0804f82ba 0x1cfe1ed8b0e8be3 0x20ec41e8f271059 0xb060b382c08e87) (w 0x169412380790461 0x102441947478382 0x3e5422a893c8813 0x392c82089728eab)))))) (q (q (q (q (q (w 0x209c39787850602 0x5440ae815b0f5a 0x56e3ad84090296 0xb5c42085ff105d) (w 0x57c3d688271d0e 0x12d4419815b02aa 0x3043e841558f0a 0x38a060c141124a)) (q (w 0x20dc5c780c1158a 0x118a060cbbb1056 0x30449480a300da 0x20dc4158b8f0096) (w 0x17fc7d188408183 0x1e441b80a107e6 0x8403c80a31252 0x12c25a80450182))) (q (q (w 0x28641b882b171e 0x209c17f8ce519c1 0x55439780a120ce 0x52c0ad8785096a) (w 0x210c050c7851836 0x38e02388428183 0x175a0a0c1671295 0x25c42348843096a)) (q (w 0x32d45ec4155808a 0xb5e2eb884282b7 0x15da17fc0471c91 0x2e745cb44098b0e) (w 0x3660f880d888c7 0x223236cc6d90bad 0x2e00580110d76 0x1d5e45c814b1fdd)))) (q (q (q (w 0x134a055c2550155 0x52c3ab8b9b1fde 0xcd4025896a89a7 0x3faa3abc25d17ca) (w 0x1d5c251879303ca 0xe942a344a3802a 0x97451c83290b0a 0x1e64251810684bb)) (q (w 0x184c0a589a304ba 0x41e269877d09a6 0x28604a81b30141 0x12c5fa425d8c26) (w 0x1021d2cd571172 0x390421a84a38bfe 0x55c1d2825b1b02 0x2ac083800b0972))) (q (q (w 0x9746ab88b90096 0x371c7a043a58296 0x12c0558bf504b6 0x2f941d2814b1172) (w 0x41c00583351aae 0x28412e84b70972 0x2ac2db89e8820f 0x12e419a88b90096)) (q (w 0x355c25b87b517ca 0x284083814b04ba 0x14ec36a404b937e 0x2ae55f8d7a8143) (w 0x102083c35d1a0d 0x2e41a8425d8c0a 0xa3c83080cd0173 0x5543c240cd8876))))) (q (q (q (q (w 0xe963048044851f 0x15e42b484630669 0x266221dc4bd0dba 0x15e42ea84e11782) (w 0x12e62cb88c4896f 0x116215dc24f0575 0x143433e44d39c7e 0x254234432d865a)) (q (w 0x19c25f86d08a1b 0x12fa16fc53505be 0x8c4116865903e6 0x39cc16f41f38c76) (w 0x72c0f98d7685bf 0x337c0fe84be83e7 0x3c622a3c1df0bde 0xbb40f78eb5065a))) (q (q (w 0x18ec010854714c2 0x4622b4c4c7099a 0x12fc57181f71cd6 0x132c31d83cb064a) (w 0x18143b34119899a 0x15a62ca856903ef 0x131c010834508d1 0x36422b4c56903ee)) (q (w 0x21403f82270342 0x12fa113c4cd0c76 0x28d467d8d9103fe 0xcb6285832c8af3) (w 0x144207dc0fb0ad1 0x14d40338de505be 0x142e71688ac85bf 0x7ca05bc0b7010d)))) (q (q (q (w 0xab20f9c63b065a 0xfec71a82851c7a 0xab631d81cb186e 0x144661b854703e5) (w 0x232c366837109d9 0x233c01582df015e 0x19411b82b705d6 0x2ee41ee85111022)) (q (w 0x1d9c011873b1152 0x132c31d88bf1182 0x2dc07d864f099a 0xab215bc4c70a1a) (w 0x18ec0e581f3146a 0x181415b41f3899a 0x7f425f8658855b 0x7f631d822d0462))) (q (q (w 0x892156c2ad08d1 0x7ca15bc3d100ce 0x37e20f9cc370592 0x1cec454806506e2) (w 0x1b143028811117e 0x193c26584df0dc2 0x11c40f982b70896 0x11a426682ad01f6)) (q (w 0x131c75284c70a1a 0x97c0eb823c83e7 0x8c305811914b6 0x143410a8265008a) (w 0x89a12fc60503e6 0x8f476e8d2906b2 0x11401181cb06c6 0x99c31d84cd065a))))))))) (q (q (q (q (q (q (q (q (w 0x7cc286811704be 0x3b2401142658c0a 0x9241218605008a 0xcb412f826704ca) (w 0x7ce0f9863b099a 0xf2c7b682bf0385 0x97e22583d10522 0x99624982971405)) (q (w 0x407411e89611df5 0x11a431d84cd065a 0xd3c56a42918046 0x14bc5d6862b0de2) (w 0x1b9c14382af0ae2 0x232c11c8deb07b6 0xa440d8811904ca 0x230402080231152))) (q (q (w 0x182c30785130fca 0x3ec0f98469016e 0x3ee26684c70a1a 0xb2415f8f091d31) (w 0x181407d4119865a 0x3a3c002857881f7 0x28d419680130232 0x72c11984cd06aa)) (q (w 0x7cc03c863b08d2 0x34cc74883308027 0x4c5e184bf03fe 0xd54662823308b2) (w 0x72c03c8747146a 0x7cc31d84cd065a 0x3ec133401388d2 0x169459d40138026)))) (q (q (q (w 0x7ce4df903481f7 0x355c03886bb0fd9 0x15ac2ed877c84cb 0x27a46f48671168e) (w 0x57c11b83150676 0x7cc04a87b10e4e 0xc405e80cf01e2 0x2f463a8e0d04ce)) (q (w 0x19c432b842082bf 0x10b431987ca846f 0x1324143cd9d083a 0x2f41434291817a) (w 0xa1c02c8d0a850f 0x31d451883150c02 0x7cc70685a3017a 0x3ec5ae803c852f))) (q (q (w 0xa5c078809b0072 0x168c05e8c751462 0x27a201ec2911c1a 0x3ee05e80f1005a) (w 0x1741e7894f02bd 0xa4470685a3062a 0x18041c3803d0f7a 0xcec07d8287082e)) (q (w 0x15bc3be403d83e6 0xa1c706803d0686 0x7cc14880fb0c02 0x1a5c2748fec807b) (w 0x27a401e8eeb0fe2 0xa4407d80eb0676 0xf60f980bd062a 0x13fc2ec829f0b75))))) (q (q (q (q (w 0x253c1e340fb9256 0x2af4495415f80e2 0x18ac2728294850f 0xb449542918c4e) (w 0x1afa14ac0bd01e2 0x3ac4a082978c12 0xcd2075c0bd052a 0xe7c25f8af5082e)) (q (w 0xc542648a710192 0x7cc01885a30a5a 0x29ec09089e68193 0xb404d80c9052b) (w 0x3ac2d1852d0342 0x26e64b803d017a 0x7cc26484a1035d 0xf1c1fa880c81d7))) (q (q (w 0x27c07582651aae 0x1404a84c9070e 0x36a075c1f30296 0x1074217809518d6) (w 0x3ae18a80eb1b3a 0x10bc6ce8ce70079 0x2f404d8237083a 0xf441f8906a835f)) (q (w 0x1a943cd85a300ba 0x7cc0af405d83e6 0x1bac14183ce82bf 0x18243cd805d0b46) (w 0xe1c264848d0926 0xb2c352829080bb 0x1742b78b1908da 0x3ac18a80cf082e)))) (q (q (q (w 0x8dc011803d10f2 0x6bc2648387017a 0x8c30281f30136 0x17605e809b046e) (w 0x21ec2f481db11a9 0x8c2ff892b1bfa 0x1cb45e9833c8137 0x17a40f985910686)) (q (w 0x26c16585d9121a 0x182436984490896 0x15409b82670ce6 0x17c03883bb0106) (w 0xcdc04a8411062a 0xa4202ac023070e 0x28a46a3892b0596 0x15468585a70b46))) (q (q (w 0x1560f98387062a 0xd6c1b081a31aad 0x52c04f856f0942 0x7cc264809500aa) (w 0x18141c384c9091a 0xf406782370046 0x17405e803901e2 0xfe40c184f680ab)) (q (w 0x19c440a82948137 0x32f420e8421085a 0xe4078803d00aa 0x336a01ec05d017a) (w 0x1560d481a7034a 0xc5402a82cb0951 0x17401c80f1007a 0x32441c803d817a)))))) (q (q (q (q (q (w 0x2f407c8039006e 0x7cc1394055807a 0x27e2d1883880bb 0xf1c1e784c5149d) (w 0x3c60bd88388193 0xcbc1c98183806e 0xc4002809f0192 0x108420e80f90072)) (q (w 0x32601e8055017a 0xf407c80390305 0x60e05e80550842 0x3ef412486ef0b71) (w 0x3e940108dd719da 0xe401b80050726 0x60c0f985990062 0x3e407980c9152a))) (q (q (w 0x10846ce8cbd007a 0x2f402a841d065e 0xf3c07883928193 0xc401c8037000a) (w 0x15420e832f0842 0xde01e80bd01f2 0x375c1f9873d12e5 0x26c04f80370042)) (q (w 0x32f46ce84210192 0x3e4079803100aa 0xc60f9803d017a 0xcd201bc5d70f49) (w 0x1c40af837d179a 0x13c202ac1f3129e 0x10ac0188429099a 0x407c0f9831507e2)))) (q (q (q (w 0x10a421583230062 0x11a40f9831507e2 0x13cc5518cbc8137 0x3d40b6899709ea) (w 0x27e0f980bd062a 0x133404f8d3f1071 0x367204dc09b0062 0x13d427781672006)) (q (w 0x27e01884cd017a 0x2541c38ff92045 0x1ca43d240c983e6 0x1f8c06483c70272) (w 0x27c65e8f070282 0x26c07780bd062a 0x1e9204dc1f30062 0x1e9204fc0811992))) (q (q (w 0x1e92064c4210aa6 0x13c40b380c90e3e 0x3262158429099a 0x2f401182371a51) (w 0x3241f840f18062 0x1222064c1f3062a 0x36611880d90396 0xc405e80c90135)) (q (w 0x133406c868e8137 0x342a064c08b0b4e 0x7cc18a841d070e 0xcbc1f2871a81b3) (w 0x51406480d90656 0x22c67d839b046e 0x133405e83150b4e 0x22e01880ef0136))))) (q (q (q (q (w 0xca064cfe10061 0x20341fa81911a4e 0x3660f984cd028a 0x1074195842d050d) (w 0x168c1dc80d9199a 0x26c05e82370192 0x32601880e9012a 0x14bc3048b1f0d7d)) (q (w 0x1bb422a815d007e 0x320c56380530fda 0x3bc04d80bd192e 0x22c13380f10062) (w 0x14c04080c880a7 0x2af2064c03107a2 0x333420e832b085a 0x3ec01940d9817a))) (q (q (w 0xe1c38483c70fc6 0x2042d1892b01b2 0x1b7c05e84cd046e 0x133431e80310192) (w 0x168c14b40818062 0x36402883cc81b3 0x14c1f3801700f6 0x1fb40d286ed04c2)) (q (w 0xc5404580c90102 0x25404d84cd017a 0x3c401880ef01d2 0x367200bc0310792) (w 0x184442040518906 0x1ee2d18fe080a7 0x5e01880171072 0xc6060860d0081)))) (q (q (q (w 0x2772040c1f30669 0x7cc201408b83e6 0x2f60f98ab08137 0x22064c1f30ab1) (w 0x7cc54c400983e6 0x3c60f9892881b3 0x31da079c1f317a5 0x7cc5f540f583e6)) (q (w 0x3ee0f9858c81f3 0x2e3a09cc1f31901 0x7cc685416d83e6 0x6460f987dc8307) (w 0x374a0d1c1f3136d 0x7cc70441a583e6 0x6be0f98c348353 0xe0211bc1f31b4d))) (q (q (w 0x7cc76a426183e6 0xa0e0f98efa84e7 0x176a143c1f30ba9 0x7cc383429183e6) (w 0xab60f983ac852f 0x3c6215bc1f30939 0x7cc20542df83e6 0x43e0f9810e8647)) (q (w 0x1262196c1f30b61 0x7cc33b433583e6 0xd560f99056867b 0x2f921acc1f31951) (w 0x7cc2bd436383e6 0xdf60f9845886e3 0x19721c0c1f30d55 0x7cc062439383e6))))))) (q (q (q (q (q (q (w 0xe6e0f985b8818b 0x9121cfc1f3129d 0x7cc6ec424583e6 0xee60f986fe875b) (w 0x252a1bbc1f306ed 0x7cc38643bb83e6 0xf260f98fe4878f 0xf821e6c1f3123d)) (q (w 0x7cc20243cf83e6 0xf960f9856e87c3 0x6da15ac1f30569 0x7cc0f641b783e6) (w 0xfc60f9841283db 0xa4a0e1c1f30385 0x7cc7fd429383e6 0x23e0f9808e87eb))) (q (q (w 0xdb20c3c1f3030d 0x7cc179436d83e6 0xfce0f983f285e7 0xe121fcc1f308bd) (w 0x7cc1ec438583e6 0xd1e0f9834687b3 0x502007c1f3001d 0x7cc69e414183e6)) (q (w 0x10160f9843a8807 0x134a205c1f3096d 0x7cc12f441383e6 0x97e1dc84fe83e7) (w 0x17c0a580a70c9d 0x1ac4329897705f2 0x154447587030472 0x21b413382110b0e)))) (q (q (q (w 0x20cc04a8a2f1e12 0x20427c835d0c1a 0x3c407c88c10d5e 0x174431182af0862) (w 0x15c447484e1111a 0x29e2eb85770752 0x29c29d816d0f29 0x29e2eb8851111a)) (q (w 0x2aa1aec4930bad 0x1df40bb82631caa 0xafc13982188157 0x15cc32f42738362) (w 0xb5421285b30a12 0xb3400f42d58476 0x25c0ca80270162 0x199407e821d026e))) (q (q (w 0xb54389865312a6 0x7e11d8add09ba 0x1a2c28a829b0375 0x65401380b10c92) (w 0x293410e81370b6a 0x1bac372865312a6 0x221a00fc23b003e 0x183444140278242)) (q (w 0x3f61e883d8812f 0x22920ddccc90f15 0x12ac3c5429b8daa 0x6ee0dd87b2859b) (w 0x122a16ac08f1149 0xdfc5c443a98986 0x5ec5df80cb0102 0x167418386a7039e))))) (q (q (q (q (w 0x25c41484bd0caa 0x32e1d48417123a 0x32c1d4c49f1149 0x17fc16a88a08197) (w 0x20a216ac883060e 0x22921dcc0970ce2 0x44a685710a42 0x15543818653119a)) (q (w 0x8e41dc884703d6 0xc6418d830f0616 0x20a404a8863063a 0x228444b880b012e) (w 0xb2426c86248003 0x2d8c0e18487162e 0x4ec04d85350666 0x2f423080011132))) (q (q (w 0xea416a85ff1142 0x25c41483070196 0x644185130986 0x600082ff1149) (w 0x175a065c5fd1125 0x32c45088a5093e 0x182444140018002 0x224c099887e8197)) (q (w 0x1482099c8830c12 0x153c4528571059a 0x249c36386fd061e 0xc2418580011116) (w 0x20420b87048277 0xe2c35381cf177e 0x14a42f1856706fe 0x225c2ce84bd0caa)))) (q (q (q (w 0x228444981330276 0xc1c44185ff0c12 0x4ce44c80971052 0x4ee30488911125) (w 0xb3609988830996 0x4ee099813b1105 0xaa43b080d70401 0x21fc18583091016)) (q (w 0x182444942018992 0xb5425e899085ab 0x218c0ab813b0402 0x222c04b8829012a) (w 0xb343d981330002 0xd241fd42d59106 0xe1408c84090486 0x80416a86091126))) (q (q (w 0x220c09d863b0992 0xb343d981570266 0x25c414809510c6 0x220a000c0011116) (w 0x445041338bfe 0x14d414d40018266 0x4ce09988a08277 0x175c099413b8276)) (q (w 0x4ec18380f10403 0x77c2e8413b914a 0xccc03383cb078e 0x229409d81330a6a) (w 0x15f2099c0971052 0x32c449413b8b36 0x115458740cb8266 0xc2444583db009e)))))) (q (q (q (q (q (w 0x20a404a88630616 0x1d840658899012e 0xe041df8d9e809f 0x74c2f185671222) (w 0x72c2d184bd0bee 0x4847f087b28197 0x444383b9108e 0x220c30488930b46)) (q (w 0x4013413390fe 0xc9a013c3b9108e 0x1e2c441804f02c2 0x20a401387b30266) (w 0x9c0dd404f812e 0x124c1004027809e 0x221c452830d08fa 0xed436386d70002))) (q (q (w 0xc24099802700be 0x181444140018616 0x35c49a40018002 0xabc16588b90ed6) (w 0xb7a013c7bd05ea 0x9fa027c27309ce 0x25e14482b3178a 0x3ec1c782f31711)) (q (w 0x25c2be832b065e 0x12f42ce8b770bca 0x7340e7855b03ba 0x3ee002800702f6) (w 0x3ec01780970bc9 0x1c2ad81dd097a 0x33fa017c17b039e 0xbc2ce84bd1c92)))) (q (q (q (w 0x179434083e8812f 0x3ee33f84bd0ba6 0x742b28e190499 0x19b4484822104ea) (w 0x19fc07d800d05fa 0xfdc2628047196a 0x12f42ce8cff012e 0xbc0bd855b03ba)) (q (w 0x9ec05c8130812f 0x19b41898423033a 0x305a05cc6711712 0x3a22028cdcb00a2) (w 0x3ee097813102f2 0x157c1ac853b0bf1 0x159c02884b101f6 0x2e4008800d04d6))) (q (q (w 0x167426280470742 0xbc2ad81dd097a 0x2ef40bd80970396 0xf3c2c080c8805f) (w 0x11e40e2829d0566 0x16746138081177e 0x18b42774051897a 0x2cc40ad4097808e)) (q (w 0x1442e980970192 0x15f400685e5083a 0xd0c1ad835f071e 0xfc42f484790102) (w 0xc4425e859d184e 0x4c41d04051805e 0x1674382842f0c7a 0x25e25e80510abe))))) (q (q (q (q (w 0xec0cd83890b7d 0x164c0d58e7f0a92 0x2e618884bd0b3a 0x106405c8a951c29) (w 0x309c1f885e908f2 0xcac01783110b3a 0x25c25e80510abe 0x2a540e3834a81f7)) (q (w 0x309c1f88479174a 0xcac01783110b3a 0xfe425e80510abe 0x11e405c809701f6) (w 0xbc2ce8c270bd2 0x25c25e80510656 0x8bc0d58e108173 0xefc54a85931d36))) (q (q (w 0x2e4006827b071e 0x309c1f885e908f2 0xcac01783110b3a 0x12f4028855f0aca) (w 0x138c3194097812e 0x1442af80970173 0x2e40404051897a 0x11c18884ef06b6)) (q (w 0x157c316857c812f 0x15fc1f884bd012e 0x20204bc02f0622 0x2e6188834306f6) (w 0x15b405c83a30c69 0xbc18880970a72 0x32430d85be812f 0xbc25e8e130962)))) (q (q (q (w 0xaac13f40fb812e 0x1c01d80390c3a 0xd2c2df8bc506a2 0x2cc41c0857d1c26) (w 0xbc25e859d0e3a 0x384c064403981f6 0x3dc19480398072 0xbc25e859d0172)) (q (w 0x13ba05cc56d012e 0x157c07b84c5076e 0x15b405c832f0b36 0x2e601784bd0b3a) (w 0x16f417982311711 0x16fc0028d250076 0xcac017859d0696 0x25c19785ab152a))) (q (q (w 0x157c02880b90ac2 0xba01dc4bd0b36 0xe601d80970072 0x1794338800d0405) (w 0x75c11082b317b2 0xd7c2d582370afa 0x12f42ce8329177e 0x158404b802f0622)) (q (w 0xec02880b9041e 0xbc5078038805f 0x2b143ec402f8b3a 0x1bc201ccf0d1046) (w 0xa01dc53d0592 0xa64058802906a6 0xe000806b0936 0x522014c4e70011)))))))) (q (q (q (q (q (q (w 0x6ac0ea405180e6 0x13dc2a1835880e7 0xb641d0846b0c56 0x1ccc0a687b0812f) (w 0x2a058c14f0ebe 0x17dc41c400b802a 0x6f438a40158042 0xb6401080150173)) (q (w 0x1ad412f857c802b 0x88c27085d108ca 0x542c480c985b2 0x5601082d90172) (w 0x20e405cc5cd0065 0x3be42c440f783ae 0x189407b8e0f09aa 0xae472e40f783c6))) (q (q (w 0x20e207dc63b0382 0x3ec098c0330ce2 0xb6406480f7099e 0x1e92064c0150042) (w 0xdec1a680f11f4e 0x19fc236819b01f2 0x18ac2e881bd037e 0x38fc11886a303fe)) (q (w 0x133c16c863b1606 0x8406485f7002a 0x3ee65a803281ef 0x4ce01080c90bee) (w 0x119411680770d5d 0x4cc11184e10ca2 0x18ec07b83bd080e 0x17dc00a84cf05b2)))) (q (q (q (w 0x3ea00ac0210192 0x17dc00a82490d32 0x25a00ac0210192 0xfdc1d08179114e) (w 0x4c200ac015008e 0x21742954077808e 0x14f431d82c9038a 0x1143068154812f)) (q (w 0x13141d08077012e 0x10e270804280ef 0x32632288f70ba1 0x11bc07bc4310bad) (w 0x764111863b020e 0x3ee00a80770192 0x13fa098c59b0d5d 0x3ee111813101f6))) (q (q (w 0x20e207bc0f70445 0x11bc1b485d10592 0x1ad407d83f101ee 0x5411184e11ca6) (w 0x3ee2c480f780ee 0xdda098c0f70f55 0x133401682a50176 0x25c62c81c50186)) (q (w 0x394c07b88a70262 0x3ec164801500ee 0x303c27e80b8802b 0x5407b81ab0592) (w 0x1de07b8589002b 0x3c346dc40b992e6 0x30e076800d000e 0x13e425e808d0dc1))))) (q (q (q (q (w 0x124c2b886af0642 0x26942eb857705de 0x232c3cf891b0c0a 0x23d4323847705ea) (w 0x1344475851f0fea 0xda40d78582811b 0x17644c381ed09fe 0x13842eb836b0ba2)) (q (w 0x24c5c640f78c76 0x3ee33d84fe8127 0x190a014c2730051 0xb5a098c3f9092e) (w 0x3741ba81230926 0x36c2091c0450c1a 0x37421f874301fa 0x48c022844b0c1a))) (q (q (w 0x25cc2658077099a 0xc8a07ec83908d2 0x12f400e817f04a6 0x132c03b84cd0bce) (w 0x8442bb890c8247 0x1dc439e83230606 0x25cc03b80fd0246 0x112c22a8469074a)) (q (w 0x3f602284cb099a 0x48e02284c718b5 0x11426380fd18b5 0x48c22a811a81fb) (w 0x3f602280fd04ae 0x3f402284cd10b1 0xe3409740fd8d3a 0x133c03f816100b6)))) (q (q (q (w 0x231a091c02103e2 0x130c3ca41338392 0x53e3448022829b 0x137a0adc4c90f1d) (w 0x3f120b0c6cd04da 0x18ec7d1810b0486 0x1e5c1ce410b8d22 0x113422884dd08ee)) (q (w 0x130c26589a309be 0x5ee0008023029a 0x11b407c808b1909 0x2a441ee810b0e6e) (w 0x18ec3d2817b07a2 0x53426180210992 0x398a085c15b029e 0x33e20a6c14d0992))) (q (q (w 0x1e6c06787850596 0x18c83f8c391aa6 0x1b140a687251932 0x42c37586e112a6) (w 0x11dc010814f02b6 0x130c26589a30046 0x1e3c40d8c988217 0x268c01184c908ee)) (q (w 0x53626584c30216 0x1d440a7c45509bd 0x19bc37087951cc6 0x268c01184c9029a) (w 0x1c9408584c30996 0x1e7420587a4829b 0x1ac37c81eb0c0a 0x19c11a824f04ce)))))) (q (q (q (q (q (w 0x1e7c06b86090f36 0x11dc64c87870f1a 0xf6c1e8814d0046 0x23ec09b40678ea2) (w 0x1e5c3c3877f01ae 0x254c01184771932 0x53600084df0dd6 0x862033c0670ea2)) (q (w 0x56e1648c0d03ba 0x246a0bdc39f1ea1 0x106c13d84bb09c2 0x26ec41e417f934a) (w 0x1e7a0bfc89f02fe 0x172a0d7cf4f1fde 0x1ec6a741bb8396 0xabc54e82f880f7))) (q (q (w 0x1bac2ae81bb0d62 0x232c6a7814f0c0a 0x58c0b388eb044a 0x1ec0d787750296) (w 0x26ec41e809510ee 0x6ec0468266837b 0x232c6a788eb0c0a 0x23740de8ac3098e)) (q (w 0x1ec45b81af02fe 0x26ec41e809510ee 0x16b4656407b8f3e 0x1ec3e2817f11ba) (w 0x1f140bf8d0c835f 0x6ba0bfcf3900f6 0x5fe0bf883d0c0e 0x1af20d7c0010d6d)))) (q (q (q (w 0x431f41bd8002 0x71e0008574837f 0x2c4a059c0010165 0x400d41c98002) (w 0x6000801e8037 0x1bac4a9866b0035 0x7e047891a8037 0x14120e6c4c704a1)) (q (w 0x25405b41d5898e 0x3d602380f4816f 0xe20eec5a10eed 0x2544c24039812a) (w 0x7fe1a383f483db 0x1d52100c59708c5 0x1684039415182a2 0x83e0238a1480e7))) (q (q (w 0x49a108c0952045 0x130c1b641278b4a 0x88e2cb83248443 0x1242116c00d0871) (w 0xe1c26486c1002e 0x21b40308000802f 0x639988750f62 0xd0c030c3e50f49)) (q (w 0x105c19681a3046f 0x441c384c90922 0x12ac33880328487 0xe1c2468243139e) (w 0xf9c00042438992 0x60c03880350e66 0x182443985a3010e 0x8c00b801110da))))) (q (q (q (q (w 0x25443b8671070e 0x262424640018486 0xd604a84c9070e 0xe7c1f283610145) (w 0x14c406d80eb04ca 0x21b4000814b1aae 0x4400287b1006a 0x105c00b8095001a)) (q (w 0x61c384c90922 0x22e4132839f1799 0x36c1f284a10de6 0x4400284c90296) (w 0x8341024035801a 0xd8402d84a5014a 0x1c41cf817b02be 0x28e1c380110992))) (q (q (w 0x440c185a30065 0x19c41c3848d0956 0xf4440240a58992 0xcc2d18343078a) (w 0x2a7413388f10ce2 0x28c052805f0106 0x90c24986710956 0x124420b8001006a)) (q (w 0x5c2648387091a 0x4743d140a3812a 0x40dc0dc879f137a 0xd941b38af50daa) (w 0x168c1a183c501e2 0x17c0418267139e 0x16a041c00d0022 0x27247148dc1130e)))) (q (q (w 0x60c15a85a30b4e 0xf43388011000a 0x5c1c384c90922 0x63404140118486) (w 0x28c260801100e2 0xd4121803d0652 0x123424884170002 0x25400b84c9070e)) (w 0x413080608003 0xe1c2468fff0992 0xc6570992 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120410416275595),(1,153825078034754829045910159355506726273055),(4,98967590600839),(5,1008913531800895521),(7,810745251450986635),(9,127008559587443),(10,9187482971283310059634),(13,7159938204695330955706438439346198),(14,1121525515335147634),(15,616566683636705445380493295728),(16,123160269013145),(17,1523798),(18,581901642158441228891761754226),(19,41376765086649853239747550622496718862),(20,1121499123834781831),(21,1121499123834839191),(22,136903090692231),(23,1058472921126355058),(24,1490977),(25,16913318074),(27,136903962886258),(28,8191178614880561406016),(29,76171514154702476680700019),(31,279805884528870633537433624608),(32,704545),(33,9335174020761899958386),(34,1491030),(35,16980386015),(36,1085494517749383337),(37,9335137991967364071457),(38,8634004010904221769771),(39,9187320822454533054599),(40,999886538518175879),(41,5030488226035647576346263380418592),(42,524949145873950733104911097995),(46,106115422748786),(51,41376744888421078880312927123663347744),(57,8671005642625155195053),(59,1121518917392867442),(61,131952066846832),(62,67708074128147698697773199),(64,116561924391106),(67,127005874454574),(68,8671010159418250674290),(69,1139532216458084546),(70,4868350279117864400361960218566703),(71,76473745609629226134683762),(73,9335137998015014060238),(74,1581239),(75,9187519002830651711657),(76,65288783350142316842197135),(77,1085491219483205826),(78,126458870366295),(79,1135030815048327307),(80,9335174024612338540658),(83,5132066194594120588779590653984864),(84,13577312604387119996975),(85,869290945954390046),(86,126453501583376),(87,1072111387911702669827462397966),(88,864778000075456545),(89,1072086298937728802744458010638),(90,616567892599378012461369319538),(91,1040454674191671360),(92,1004422575886246002),(94,1121520016837673154),(96,12214255649),(97,67102983871424687523471507),(98,8892344075502973329561),(99,458071970269077539887304269856),(100,626472924144758563744095862898),(101,5050901892951239859800430091821170),(102,1103506163989913714),(104,1085463729074856075),(105,7600878292668978028559),(106,100066162573335),(108,9335174018564219273410),(109,105563720744993),(110,15704965226),(111,842273747646120104),(113,123710024892470),(115,126458467409951),(121,995415927595483293),(122,9335174021313266729120),(123,626472923997180113053357023346),(124,1121515617918664857),(125,9335174024063320694898),(126,122607761612889),(128,126454038454296),(129,1523767),(131,1071983719471456422),(132,66499000662531681767538822),(133,8228234247457905778832),(134,72846451641950174560247977),(135,9335174031760842121447),(136,1139534413333717165),(137,13577312604387052888081),(138,616562149832799962598647005329),(139,1080969475833340048),(140,75264413961634527908913324),(141,100065759387672),(145,4746638511797748881335166994423947),(146,586850375942205011821372760096),(147,9150666051479267565703),(148,126456320155706),(149,614090803816416128957213229191),(150,1139531664017686696),(152,9150643533480057020530),(153,1035951069798907993),(156,9187491977934554128578),(157,1099002568523849842),(158,1058472919582482546),(160,1013430325702025373),(166,37056672690768575973207610106262585369),(167,12986944724889504055321),(168,29319661219454987001913369),(169,1013432526336114719),(170,123707273224246),(173,1121515067021910185),(176,1069686582993754852333218693134),(178,74962256325246109491863718),(181,8781690607368437833870),(182,1139532215182966941),(183,1135035763588194379),(191,16107331696),(192,106114617385105),(194,8855364976076176875535),(195,9335174021312327196817),(197,12322933991431280402446),(199,279803768576604373966018437152),(200,98968060395688),(201,80273610948643),(204,1945599024791339022),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,9335092953221707718855),(210,1013426478418247825),(211,873793445264703622),(212,72846082666534655126831298),(215,1824012830304206920),(217,55),(218,9335137989766931824821),(219,626464158805286995980201558130),(221,8523220017003560591474),(222,1837523629186318408),(223,213857293451270),(225,9187564043223227007144),(227,490950639741468744),(228,450392400612024326),(230,123707340349593),(232,8523382164185218072758),(233,1040455772025577647),(234,123706803478673),(237,9150639005139001606187),(238,1058442131310518414),(240,16644595799),(242,16980123835),(243,4827792910220886359014929140433034),(246,869296994677686418),(249,41376907160083354111824462408065949777),(250,1139547610023633080),(251,10201489432),(253,9187518983037966016681),(254,571995703365190030847307464819),(255,75264524615086169098813597),(256,1085497268072366281),(257,837765199746654346),(259,1053937981860438154),(260,41210814433556603670356409465697288326),(261,1053944579064422538),(263,76473745654665222408388792),(264,74960558977053760920043654),(265,1013410532143898771),(267,981886985563258967),(268,1121499123901980838),(272,8302021238599104086130),(273,9187564043226314293421),(274,1080987069696835665),(275,69823694127835061282816143),(276,75264524664630714949877934),(277,9298280512273448853643),(278,810735904394248331),(283,76170850031403219511992459),(286,101167352037491),(287,41210834807584954010565105681022910578),(290,589330187723301519778324537516),(293,240188176272914189469111025689),(297,5111761502371808764470017131929773),(300,9150422813657874776121),(302,942113),(305,869290946961055897),(307,1425454),(308,42041886290872627686137295575790714994),(309,8338910206652945940594),(311,100617462112370),(312,2031811),(313,1121499123834855559),(316,1121523313090437255),(317,100617327632498),(318,102816350888050),(320,581901642158387173051782447218),(321,8523238036351483216022),(323,76473745632143924662911090),(325,139102986379445),(327,15100985398),(328,9335174004269225582706),(329,9335065917876558078097),(330,136354073100319),(331,76473450484245341976895633),(336,42041784819369028507202486142413168672),(340,122610244763801),(342,8302034753245873905809),(344,1135007166018035737),(347,75263934305757314929655965),(349,9187564043224904753297),(352,123709756268701),(353,62569069307998209798430854),(354,5030609577711838081359729759944854),(359,12987016787981637378080),(361,1085463728604979342),(366,1116998273120780461),(367,98967590625448),(368,2031809),(370,71633024244755130426712096),(372,102816284008587),(375,139102516387954),(376,9335110969819709972653),(379,1121523314298642585),(381,1121496924475826326),(383,139103724904623),(386,1008911880117485601),(399,8781492448434943303819),(401,8228058599376662290546),(408,8523229028602338467990),(409,9187564043223428407410),(410,102816619495563),(413,10604142622),(414,102816082624626),(415,69823804938909941658673325),(416,5030631860934739883213973156462736),(418,8523224525002308313241),(424,124258908258418),(426,102816418168971),(428,1013431425616593053),(430,139104931954781),(433,1085484072456175761),(437,1099002568859426930),(440,1139544860841803970),(441,12953288758),(444,9335174029561348628594),(446,8781460923237484789902),(448,981883686357368946),(449,75264524642092373029290136),(450,8892371076209278574706),(456,71939646596776408078753966),(457,9335065929973467701393),(458,1135039060378001455),(459,70730388533078430749868174),(460,34153888587224431340994577),(461,98967926169768),(466,1491047),(467,1139547609016713330),(470,98967590600871),(477,1013430325702033565),(480,8892375601248845799566),(481,29319845682389374684241934),(483,9335173996571838972018),(484,9335137985368885313693),(485,1121528813870252205),(486,72846562326917117671702722),(489,136354543165560),(490,12986944727088460570656),(496,75263934305749616066535569),(497,123160269160512),(501,1139547610090823794),(502,1008911879848075288),(503,2064577),(505,8228058602125911007374),(509,8523400165387843002538),(510,616567892008618259864667684896),(511,11142189240628413808657),(512,16913317975),(513,68010268680582950104072349),(514,626470506440742852513202978930),(516,1139547611097047154),(517,76473745654670720167854194),(519,15101321402),(521,8781699616766715854990),(522,9335137963375833579550),(523,120410819158130),(525,120410684416114),(527,123710024695838),(537,1135043461982658740),(538,9150593972440189042721),(542,933974),(545,15101321302),(551,75264155680195898076684457),(553,16644923619),(555,1117015863091470423),(564,1491059),(570,819754099772031030),(572,1062978720179241074),(573,123709823844512),(576,136905640812658),(587,139104664068210),(589,279803768576604364068803043350),(593,991265),(596,7158165463545855164550),(598,120407261962375),(599,134155586650226),(601,76473745654664121420308653),(604,9187564043226314383566),(605,134154512908402),(606,129208120270962),(607,15705333875),(618,134705409581170),(619,124808731189362),(624,139104933027954),(628,136905641074802),(629,7158178974346951868550),(637,123705729622155),(639,15705358563),(640,15436898419),(641,12885844032),(645,1008919576429928526),(646,1581171),(647,130304208887976),(651,76473081490811024578044077),(654,9187555036026388283559),(655,1080987066072694873),(656,1139547610761887858),(659,1121511768218574962),(660,1121523315976364201),(664,864774697848676383),(665,1621361843598311496),(667,1085494517279621265),(674,1080992019110232232),(675,69823694172876556188590195),(683,131407546204387),(685,1058473471284658290),(686,828762947421626482),(687,124259646742642),(689,109411734719758510718410799),(691,8781708649256550039720),(699,139104932954226),(700,39549218621303883754475156163909435507),(708,2064566),(709,1121515066753458290),(711,1080994218401956012),(714,1523827),(717,124259378307186),(727,136905372786883),(731,9335174030106943537182),(733,1139547610090455154),(736,102816619511922),(737,999901932284960910),(743,76473708756678420748140659),(744,1139547610493157490),(745,8338874179505261527154),(747,139104932823154),(748,1139547609419415666),(750,69823694316991195045576857),(751,9335110974215340597362),(752,1139534962821079154),(753,1121520564311597170),(754,1017933374499733618),(755,9335174026812368273522),(756,1058472919582457970),(760,67706930258886040453578785),(761,11806699895636045004832),(762,864778000343892001),(763,9187537021625127215218),(773,2031731),(776,36574175444396339576037408),(777,1008911880251736097),(778,1139537164394782822),(779,122601586933790),(780,1085468127255666827),(783,1884275),(784,9003029023753044934770),(788,9003029023752843591794),(795,1139542662825025650),(796,16644882547),(800,1058470171944280203),(803,6711361570),(805,86441406191734919298015257),(806,27448344610),(807,1008911879848984609),(809,3547439),(810,1017933924591100018),(813,15436824666),(816,873801143792222322),(817,1139547610090717298),(820,999920078253891698),(823,3383583),(824,12550856818),(828,15436529779),(829,1139547610694393970),(831,107214867447922),(833,27112800290),(834,12550791341),(835,873801141309194354),(838,138553096355998),(841,3481903),(844,76473745650164368942637170),(845,1044962120431878259),(847,138548666441817),(848,3178554),(855,9335174021863693779058),(856,3547457),(857,75263860392666485421891753),(858,16376160370),(860,80273610948709),(863,1035908187906162790),(865,34155991687204313848209440),(866,3383631),(868,3481935),(869,3514703),(871,139101979648157),(874,1139547610493419634),(876,1139547611097473138),(877,76473745654662473360932978),(881,1040428282691068039),(884,15772401871),(886,1080944184179867760),(887,12550840434),(890,1004398935513636999),(892,14508844018487257410486286),(893,113810125013131),(903,1116972981198831736),(904,139102986346610),(907,1139534414742806685),(908,1058442130840871051),(912,3383659),(917,14508844018487257410486289),(918,1080969473349263407),(922,1013430875927601309),(926,1121515066619011186),(927,34155733468823776722993184),(928,138553096355871),(933,614090803558139192279418921126),(980,8265069173412978876431),(981,2064614),(991,12215091315),(995,126457662333006),(1002,1008911880117420065),(1003,981897980947972174),(1004,864771402066083904),(1011,98967590600790),(1014,1008886590141939808),(1015,819738705199775887),(1016,1121530462734835865),(1025,138550546104488),(1027,34155991763778153507848224),(1033,1490999),(1038,120407261962382),(1042,102266795909178),(1050,136902150971545),(1052,1884342),(1062,1008908579233275962),(1068,113261912186958),(1096,16175128798),(1103,16107069552),(1112,623997044324487282064853745838),(1116,1008911880251703329),(1126,11142342363015744405542),(1130,19646778751849431402987537),(1132,136354878668890),(1133,837753099681783832),(1142,127008694296751),(1151,1116991675178483832),(1173,2031846),(1176,1117012566838853752),(1177,8855365002463449587776),(1180,3383599),(1181,12986944725439260139551),(1185,1080983769819889776),(1193,3547423),(1196,1135035761440448555),(1197,828762948495417479),(1199,11806425149669892284448),(1203,139104933027927),(1208,16644489303),(1209,2031798),(1210,16644882614),(1211,11142315338119512449038),(1212,747786512751789650465547075598),(1213,8855364996965891448886),(1219,139104596893867),(1221,995401077208334400),(1229,109411771653779054783848495),(1230,80273610948694),(1231,3514721),(1234,16644964464),(1236,24181431311148993462222862),(1237,29319845736440270149992480),(1238,138548264124550),(1240,747788326878469900157426458666),(1251,2064632),(1254,12886392896),(1255,1884316),(1256,12215107614),(1258,8781442908839042203787),(1260,16912924759),(1261,1040432131183337622),(1264,16644833376),(1267,16644522042),(1268,16644292638),(1270,999895335282401419),(1274,2892079),(1276,100066162040862),(1278,13825368142),(1281,1278067),(1288,34155733468823776722681870),(1289,29319698112943135964528654),(1291,1135044010932306022),(1294,29319661219454985995280398),(1303,1044962120432017583),(1304,1040432130981970062),(1305,827030387648830269847115128846),(1306,130857387450534),(1308,139104932995265),(1316,842274297670213779),(1318,3481969),(1326,14899962051),(1327,76171219038350535755694252),(1328,12550873269),(1339,1139532216458133582),(1341,16644784218),(1342,999899733328912537),(1345,69822624248208381566926986),(1360,10551893420373096783894),(1369,1116998273120706712),(1370,7084387452663326171179),(1375,869290946692645017),(1377,999899733328912531),(1378,999886538987937931),(1382,1013431976446238880),(1385,1013431976714641568),(1389,119310837670022),(1393,15772115083),(1395,136905573990569),(1396,119859250954271),(1403,139102986576077),(1406,747786513489713412628992614414),(1413,716156463458951307),(1415,29319698112943136233275424),(1416,100616656593031),(1419,1085494518957400233),(1421,12987052816778589241376),(1422,139104597450925),(1427,111225344855148633803726895),(1429,116010826260627),(1438,1121530463808970968),(1448,9335174029561080512725),(1450,1121530461929537689),(1465,8191178615430451437703),(1466,15503966415),(1472,16980541533),(1476,71939757254709658328088714),(1477,8855148803289835233310),(1484,16443203765),(1488,8892402627796627103889),(1494,540489686490611746),(1499,8855491099955487432747),(1500,12550856885),(1502,15772475614),(1505,74962256293718160435437736),(1507,9298244509318174744777),(1508,1067475172243235021),(1514,7600896314764337471503),(1517,1139544862318362829),(1521,13577312602189237706800),(1526,16175161566),(1536,1139547610493149365),(1537,139104932823221),(1563,1040432681274704047),(1565,139104597270685),(1567,106114483216529),(1579,1121523315305160857),(1580,1121530463137489065),(1581,123157516910679),(1590,16644243480),(1603,1139544862251368625),(1605,9335174024610325127337),(1614,2031772),(1619,1116976276310319127),(1623,837769592356388895),(1626,15772115119),(1630,119861331779730),(1632,981886985562406943),(1633,71939720181062681064751242),(1637,16644685902),(1645,136351522848936),(1646,14631223386),(1649,1360178899908419598),(1653,999905782454812831),(1655,136354878406714),(1657,1139533865859899488),(1660,1040432681274695830),(1666,1080983764853022751),(1670,1080983769819512863),(1671,9335151502766045298844),(1677,126456722808896),(1686,100065759912075),(1691,12215091287),(1701,1008926175781453855),(1703,16108011632),(1704,927828394320977935),(1707,1008911880251637793),(1712,594281647051044256415279153184),(1715,7600923336362504347663),(1721,8191142586633432514695),(1725,810742502202261534),(1733,72844938756707060769087634),(1736,8781690634858308878470),(1742,121510666330258),(1744,1139539913509036205),(1745,8781708649256550097035),(1749,869294794446463030),(1750,139104395968705),(1753,67404772608979124358602918),(1758,16175194339),(1760,1139544862251368620),(1761,1071983720075149417),(1764,1022423230030520473),(1773,1139547611030438069),(1776,1085496717980590253),(1779,1067475718978773158),(1784,71939720181063231424790694),(1785,8781704123665549222057),(1789,1139543208487010334),(1790,16644177936),(1798,15436333086),(1810,136354475475033),(1813,1080981022584717456),(1818,1071953480082833547),(1820,15772401839),(1822,7158160953350030549130),(1828,15503966383),(1831,7600878300365559554063),(1832,1139532216457936950),(1833,123159866613912),(1834,106115020071065),(1838,1121523314097250473),(1854,75264635363083714307678358),(1874,15033327712),(1876,13355924648408021327914),(1880,139104395952301),(1882,124806650757288),(1901,91277847339953085911261201),(1907,136903225057464),(1914,16912744596),(1915,9187577550176569983128),(1916,1040432681274720431),(1918,71939609680759267473563782),(1924,1121521114201645228),(1925,1004423126850265222),(1926,8191178614880561422481),(1928,10551929462364255281166),(1929,8523413698176957669511),(1930,1135012669817626657),(1931,824254950418882710),(1934,136352327458880),(1935,981890284366577728),(1942,554664240067176916734906138774),(1943,75264524642109965081100456),(1948,12550856851),(1950,8633913996085943459883),(1951,873801144329126022),(1952,1008905284121591904),(1957,1139534415615557826),(1968,1139542661952921712),(1978,1085494517279613073),(1979,8486367051903113371681),(1982,75263934179643328942039193),(1988,8781492448434943303822),(1991,138553095315487),(1994,86441406191725022686732313),(1995,8781474434036165386382),(1996,999899733261787289),(2005,102816619053142),(2006,747746615026361894596247896098),(2007,1085468127255675049),(2008,2031803),(2013,8781690634858308878479),(2015,1121530463808970936),(2022,873801144329429126),(2029,873801141846098054),(2041,9335174032305966874710),(2043,1116981228945211408),(2051,950361788171845811),(2054,1134993971878305817),(2057,1121515067021918389),(2062,1121498024323154006),(2070,702645114417717281),(2071,1013431426891710658),(2077,264946674421302480245042307086),(2081,16175055023),(2085,864776900563828769),(2089,864778000343957537),(2092,7600923328665922953231),(2100,13023910258534722691104),(2107,8781442906083953877007),(2111,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1324000823703a1 0x441c4011870e 0x7440d18010802f 0x12342158001002e) (w 0x61c384c90922 0xb8c008c6090045 0x70c3028332802f 0x182448680970796)) (q (w 0xf441ed891b138e 0x72201ac023117a 0x1bac4a9813700d2 0x1a7c06b80351276) (w 0x22f440089010ef6 0x21f40ab82e30046 0x15e41374035812a 0x30dc2ee80e50736))) (q (q (w 0x72c04b827919f2 0xaa431d82cb1462 0x17c0678136807b 0xb2c154803d19f2) (w 0x5e00b890c80c3 0x29240cd822b05d1 0xaa4165895b0432 0x14bc5f18a1680d3)) (q (w 0x8d433a8a2f149a 0xbdc61b80611e16 0x1a443080170a26 0xb2c43e895b02ae) (w 0x1f2c45e88a7012a 0xaa426188f10996 0x8643428118802f 0x234431d84010396)))) (q (q (q (w 0x200c5cc8fbe80c3 0x1eac04b83cb0232 0x54424d83d11236 0x35c430806104ce) (w 0x14c43bd869f006a 0x18ec2c48095002e 0x22f426587cb11a2 0x271c26188f10992)) (q (w 0xd632681bc802f 0x149c15f8b2b1979 0x6bc37b40618b16 0x6fc35040698a66) (w 0x6440087cb023e 0x103c17184c7008e 0x66261804711c6 0x151c139839b05d9))) (q (q (w 0x73c0fe823d0c16 0x20e03a82d280e3 0x159a051cab510e9 0x6842e940a59d6a) (w 0x2e22075c19d062a 0x20ac0e9820b0b3a 0xc4c18881a10c0e 0x4f410140f1833a)) (q (w 0x3c407581d30416 0x67418983110342 0x1ae40c9864681d7 0x24aa078c0eb05c6) (w 0xc540d088a70cc6 0x3c435f819d0c06 0x4662618a5c81e3 0x1b8416783571759))))) (q (q (q (q (w 0x47e1988cf8823b 0x55e0e58de70c61 0x7ea0afcda104a5 0xec0bdcc8b0592) (w 0x47608e85b48077 0x71a0c1c24f0e99 0x1374593845b08ba 0x2cc3758713059e)) (q (w 0x6361ed806b0472 0x12ea0c9c23904cd 0x40ea0d1c28d050a 0x3ddc47341bd87be) (w 0x8cc0ef839a837f 0x3c5447841c78462 0x75c0f1852a8393 0x74e04a80dc83a3))) (q (q (w 0x77e12a825b0701 0x11401182bf2025 0x1d9c4b38e2483c7 0x99a0fdc76b0d3e) (w 0x7cc0ab851f0d86 0x188c2978ae7167a 0x7dc1b58f09055e 0x189c3b5869f0c66)) (q (w 0xfb42258e2503f6 0x4ca0fec0950ebe 0x1d4c26681fd0c12 0x46c3ae87670242) (w 0x143c2e041fd8ece 0x29841344203857e 0x80e1b586310406 0x7dc10181fd0ed1)))) (q (q (q (w 0x112c3138ae70c66 0x38943b5869f03f6 0x14ec07d819083fb 0x11fc04583a70346) (w 0x18cc0fb836b03fa 0x7ec311862715ce 0x1d8c712844b0d3e 0x8ac27541fb8ed6)) (q (w 0x7be0f7826683fb 0x2214102c3551e7d 0x133c01681e30046 0x3894022861f0026) (w 0x82e0fd84550896 0x221401182050089 0x370a106c4cf005a 0xabc2a586c3097e))) (q (q (w 0x73c13382ab031a 0x18ec30f81f300e2 0x25443488c30fca 0x132c3dc84c91152) (w 0x2214259851f0056 0xbac13b8335133a 0x56c10581e30fce 0x8c34f844b1c4a)) (q (w 0x3a940fd8455008a 0x1384101418d84ba 0x56c0e7c5d70bb2 0x115434f80450046) (w 0x6342258e2503f6 0x19ec05384fe82b7 0x3d042eb84e106d6 0x63403b844b0b16)))))) (q (q (q (q (q (w 0x56c478815b1c4a 0x48407e87bc83c7 0x56c469885103c6 0x3f40e788f081fb) (w 0x634712844b00ee 0x14ec04540fd82b6 0xe5a0e7c5d70daa 0x73c00b41e38396)) (q (w 0x389422586090266 0x230407e888d031a 0x7f417540fd82b6 0x56e20780fc8267) (w 0x636302844301f9 0x16220f9ce5d04cd 0x56c33881fb808e 0x1dea07ec18d01fa))) (q (q (w 0x1834060415b808e 0x6e00d814e831b 0x24c20fec60b0879 0x182c33881fd0bfe) (w 0x16040fc84788417 0x177c0448281075a 0x125401a41f9800a 0x53c26d83d507ae)) (q (w 0xa8c6c840358dc2 0x13e4036813f0bca 0xffc754874d1fee 0x76c01a89390e42) (w 0x23f4266863b04ce 0x2a0c00289130ffa 0x1645182af0aba 0xb7c39f833703a1)))) (q (q (q (w 0x8cc48c826f072e 0xe1461b8ef900fe 0x1574541863b0396 0xdd400280359146) (w 0x2482002c2af1226 0x1574541800503f2 0x332c4958a7b055e 0x162ff88a3099a)) (q (w 0xa04387827b0589 0x24c0128e3d0256 0x18ec22981f90bbe 0x96451892b099a) (w 0x23fc0d18d9d0e21 0x6ec01a8ab31be6 0xd604a80fd0c76 0xf543418427035d))) (q (q (w 0x199c37080ff09b6 0x1d342b882968127 0x24e439083ff1336 0xbbc1e4834f0126) (w 0x24643fe88fd1146 0xd413381db031e 0x24e489837501fa 0x1d3447f81df0091)) (q (w 0xf441ee87111d62 0x92c58789190926 0x99c2228447031e 0xdd43d180350126) (w 0x29ec2ff80251226 0x279c2668ccb1256 0x82c04a83e3000a 0x248407e860b03fa))))) (q (q (q (q (w 0x182c33881fd0bfe 0x6ec135823e800b 0x133408684bd099a 0x72c26684bd0e96) (w 0x126c0938266804b 0x101432a89190e1e 0x228c31d84bd03f2 0x132c3e484c91176)) (q (w 0x132c3e480d71256 0xf740c14035919e 0xabc559801b1be2 0x23f431d81cb070a) (w 0x182448580950ffa 0x24e46780fd01ae 0x161c66d808b0369 0x8d42e280490a6e))) (q (q (w 0x235437c83d10e9a 0x99c0ed806b02a2 0x21ec451863b0126 0xd4304890b012a) (w 0x1f2406b84c91176 0xd646780fd0996 0x30dc3a6805f07e5 0xabc83f81370e22)) (q (w 0x53400d89530956 0x126c1ed86eb04ce 0x242c01a8919059e 0x23f430580fd0c12) (w 0x35c26488bb0ffa 0x233c00284cb0f92 0x182c3388005002e 0x182c7d58022800b)))) (q (q (q (w 0x164f080050bfe 0x2dc43986090081 0x13e42b1401b812a 0x18ec517852304ce) (w 0x6c0ae89e0806b 0x3ac475a4005800a 0x126c13340498e22 0x144b94093996a)) (q (w 0x11c806887c800b 0x12086c4c701ff 0x1422185ff07a6 0x4ae37a8660800b) (w 0x18aa002c00518d9 0x64099413fa03a 0x8c4428047008a 0x4d41d584cf0033))) (q (q (w 0x2ee401d82048267 0x11dc09988a9005a 0x8c022861f000a 0x43a01dc605110a) (w 0x221401184b31fe6 0x43e02284c9012e 0x3f408780931195 0x132445480050046)) (q (w 0x4fa049c4c31182 0x11425985350972 0x43e26488850046 0x126c13380711f99) (w 0x24c25f810f1196 0x14442802301fa 0x132445480450c3e 0xec45f84c31182))))))) (q (q (q (q (q (q (w 0xec45f80170c0a 0x4074141403b8c0a 0x832049c023008a 0x1140bd81b1026a) (w 0xfa087c047000a 0xf6c03882670006 0xbac45488cb09d6 0x43c26483350966)) (q (w 0x3f4023817b1182 0x221401180450c06 0xec06780930fca 0x2344002861f0c0a) (w 0x3bda001c6050a06 0x1460185ed14c2 0xc21e403b8986 0x1c60308004808f))) (q (q (w 0x2c7411785f31285 0xbe409b823500be 0x4d431d86b112a6 0x12f40534093930e) (w 0x1bac26d88e7019f 0x3bdc1b582af0126 0x3f427085d70926 0x1c41c08741000a)) (q (w 0x11c30480d707c6 0x54c0028003002a 0x6da00ac0030ce2 0x3004729847f06d2) (w 0x141e3858b0a4e 0xb946a740938986 0x3bdc205852f0a42 0x32447388b30ba2)))) (q (q (q (w 0x132407e80970592 0x1427086b50986 0x13fc08381ce821f 0xdac1d3867b053a) (w 0x175c23f808b1dee 0x138435a810f0126 0x43e26180050c76 0x4ce02f81e304cd)) (q (w 0xc00a810f002d 0x32ba00ac0470c12 0x20ac38882910406 0x4fe24080771062) (w 0xb6c0a6cef70bad 0x1624270813f02a3 0x1403b860d0f0a 0x3f461d8066827f))) (q (q (w 0x1427084c9105a 0x764083837080cf 0x19c01d84750192 0x179c27088330c76) (w 0x1441c813f039e 0x183400a80e31056 0x54201dc003008e 0x138401d81b10356)) (q (w 0x183400a80e3000a 0x4fc00b8003008e 0xc306801501c6 0x10c0024003808e) (w 0xee20f84ce802b 0x187c00180130675 0x19e19f8266808f 0x26aa01dc0030075))))) (q (q (q (q (w 0x68c14584110926 0x14ec72981b68193 0x3242e885d91dee 0x1424081b101fa) (w 0x20cc41683750b12 0x1400e860d01ba 0x1403880770193 0xec2638047087a)) (q (w 0x376023807119ba 0xfec133895f0119 0x1ac417c8235163a 0x3bdc26d82af0dd6) (w 0x13842eb89870926 0x2eb2046c00501fa 0x1cfc40380e38672 0x200448d839507b6))) (q (q (w 0x88c1b78267027f 0x12f409e8671067e 0x11c002860f01fa 0x1c8401a413d8a26) (w 0x53c58786e1066e 0x3f429a83cb07a2 0x4cc5084035800a 0x218401a891b027e)) (q (w 0x4f4338891502de 0x144c30780fd011a 0x1dc06e8323087a 0x131c1f18005008e) (w 0x80c06740358076 0x13842eb83eb1dee 0x33e478800500ee 0xec2638047006a)))) (q (q (q (w 0xfec2f988b6806b 0x1ac417c8235163a 0x3bdc26d82af0dd6 0x13842eb89870926) (w 0x4ce456800501fa 0x3741918035117a 0xf8c002804700ee 0xfa01ac03b098e)) (q (w 0x542c4413d8a5e 0x374263803505b6 0xec002804700ee 0x23740c78266802b) (w 0xbe411a8b1d07f6 0x136c15786eb0d62 0x175c4c384931dee 0x234c00280fd09c2))) (q (q (w 0x3374263861711c6 0x374191801510d6 0xc00280770076 0x43c3e54015808e) (w 0x132c4e884cb0a26 0x560238003002a 0xd605b808d0265 0x13842eb80fb06d5)) (q (w 0x543d5803b800a 0x1403b80610702 0xec478408d808e 0x99c77b82a081bb) (w 0x1a6435982c90f8a 0x3f427080930b6e 0x1ef423b8617000a 0x1f2c26587b50986)))))) (q (q (q (q (q (w 0xec3e540938996 0x23426587b10126 0x20e400a80470006 0x1c44e84015802a) (w 0xfec0c987c4811b 0x1ac417c82351bf6 0x3bdc26d82af0dd6 0x13842eb89870926)) (q (w 0x1ef400280fd0f96 0x1dc046838113f2 0x132426280050f72 0x5426687b1008e) (w 0x2341c040938006 0x132403b87cb0076 0x13340498005008e 0x974001c003002a))) (q (q (w 0xc07f88b8802b 0x2dc0ae80ce8077 0xec0c68003098e 0xee0018041002a) (w 0x11e26184cb1171 0x37201dc0030076 0x18400d85f102ba 0x11c00a80770076)) (q (w 0x1040c680050006 0xe001810d0006 0x25402281e5042d 0xa00ac00307de) (w 0x12ac1b9401b8a1a 0x1427086330c1a 0x5c0018095008a 0x5a00ac0150036)))) (q (q (q (w 0x41dc1e1401b83ca 0x1cbc2498c8706ea 0x30fc2eb898703a6 0x18ec51c84e10bce) (w 0x133404a882d0026 0x32441984750b12 0x2540228cdd0c1a 0x132c0098077099a)) (q (w 0x20e40018015000a 0x7ea009c003012a 0x6340098003012a 0xe0018095008a) (w 0x7da009c3790601 0x1c406440158006 0x1dc3b483ed0ece 0xee0018005002a))) (q (q (w 0x236a01ac0350ef5 0x13842eb8ef70406 0x5403b80030ed2 0x1d4c001877b000a) (w 0xd43ad40478006 0x133401d83230c1a 0xfb43b58767008e 0x5403b80030ed2)) (q (w 0xc3b38101000a 0xfb4087877a800b 0x144c0018005002a 0x40400187670236) (w 0x46a002c0030ece 0xc3b38005012a 0x8f2001c00302b6 0xc01082cb0396))))) (q (q (q (q (w 0x300a002c4690c16 0x1430f401582da 0x1400c860a800b 0x65410f40058c0a) (w 0x6040854019832e 0x241d68d90806b 0x5dc6e48abf0013 0xc31d8e5504c6)) (q (w 0x2631d80088077 0xa92023ce5515d1 0xc0e582bd04de 0x12047df4071800a) (w 0x236002800305a2 0xf2c29a83bd0781 0x3ebc07280f08127 0xc78b8b110c32))) (q (q (w 0x3260e38cf8816f 0x33e41c082c3072d 0xb403b80cb1df2 0x1c451a82950596) (w 0x84002863b0396 0x48467740cb8006 0x33e26780cb11b2 0xb2c42480f710c1)) (q (w 0x18403b83810006 0x198c45340dd800a 0x33c09080dc81cb 0x238a06ec4cf0196) (w 0xb2c06e888901ee 0x18403b83810006 0x1426780cb019e 0x33e4b880228197)))) (q (q (q (w 0x209401140dd8196 0x234049838081e3 0x330a049c00500ee 0x45c0ba807d00aa) (w 0x189428c851b1be2 0xb4400e84650276 0x18ec0d8873d0902 0x8400284cf0126)) (q (w 0x3e405040558006 0xc2eb86cf02da 0xe047c7807d800a 0x3c403b867f00aa) (w 0x1457480cb01ba 0x19ec27f86208127 0x1433f80f709c2 0x32c04988388143))) (q (q (w 0x1df2065c9e90127 0x24c06587b500aa 0x1df403e87ca80ab 0x24c3da80551af6) (w 0x15600280cb00ee 0x18942a284150f95 0x1cf424082d108da 0x1dc30780030362)) (q (w 0x3dc3e540dd800a 0x3746bd87b50596 0x3c600280770006 0x35ec07880a10f95) (w 0x1dc049805501ba 0xa02ac0050196 0xe02023c055008e 0x2ba41318177157e)))))))) (q (q (q (q (q (q (q (w 0xc0108005008e 0xc01080ab00aa 0x362c1c0404780aa 0x1c405b81bb146a) (w 0x33c002863b0396 0x15602380030042 0x1424b836b0c65 0x8403880ce8127)) (q (w 0x89c0e340a18006 0x6ec0b281e71c6a 0x18ec01281cb068a 0x2844b880050006) (w 0x8c001802100aa 0x3bd2012c92b008e 0x330c58581051bb6 0x37c408b816900f2))) (q (q (w 0x234312813b0a36 0x1cf424082d1003a 0x84002863b0362 0x7601280470006) (w 0x1ad403e81571a6d 0x8c001802109c2 0x1dc023801d0646 0xd1200ec005004a)) (q (w 0x742c440558596 0x94001802100aa 0x54687401d808e 0xc39e846d08ca) (w 0x1401284e10d6a 0x3dc1658838802b 0x138435a80150646 0x9403b80470006)))) (q (q (q (w 0x1e9400ac01d000a 0x18400e883880ab 0x26b2030c005004a 0x14165895b0aba) (w 0x34441c80798006 0x5400e80030042 0x1dc02380610646 0x1e2050c005004a)) (q (w 0x39f426a815f0246 0x8416580e905f6 0x18419180150006 0x284002802500ee) (w 0x20e402a8047099a 0x11c0128835003a 0x1433840158006 0x9600286ee803b))) (q (q (w 0x84002833d0029 0x7405c40478006 0x560028015008e 0x3ac093824f1e25) (w 0x1904242841b0bd2 0x8400284bd0262 0x12ea023c0150006 0x125c1b1812d082e)) (q (w 0x18ec52f85c70116 0x1e9202ac1b1000a 0x37c402a851b0126 0x6c431d8f75049e) (w 0x1401080710cfe 0x54001810b008e 0x15431b87a480ab 0x540858005008e))))) (q (q (q (q (w 0xa1c3d240478006 0x11b43128d610ae2 0x120404682d10896 0x1c433f80470e7a) (w 0x36c00184c90042 0x11e00a84cb000a 0x66c1a880bb0131 0xb746d080cd0866)) (q (w 0x49c189848503ba 0x378431486410e96 0x12f42b38009067e 0x132401080050c76) (w 0x15600a80030216 0x69c104827b13b5 0x91471a83fb00c3 0x141c2824f0106))) (q (q (w 0x1c631d81cb146a 0x36cc1fd86e300c1 0x2f0c75a82411c6a 0x18ec0e58a3500e2) (w 0x3ad40044061800a 0x15403080ce8013 0x54001810b0042 0xb2c61b4055808e)) (q (w 0x175c25380f880c3 0x1e940028003039e 0x90402a80610cfe 0x132401080470012) (w 0x5400280030216 0x1bd40448df0808f 0x18ec0d581c1048e 0x13240018021000a)))) (q (q (q (w 0xc0858047002a 0x12ac3884047802a 0x540238017000a 0x84255851680ab) (w 0x2400b80150006 0x11c02a80150992 0x15c2474061819e 0x3cc13d819f09ae)) (q (w 0xcfc01e85dd146a 0xb2c13c81cb05ee 0xc01080050c76 0x5a01ec0150992) (w 0x18401e867f00fa 0x132400280550012 0x18ba01ec047002a 0xca42c780170956))) (q (q (w 0x22426a81d11e16 0x2dc77e85dd186e 0x1431d82c71622 0x7040d580150992) (w 0x11c06780030042 0x17444ec4047807a 0x11c04b82d90a7a 0x13240018005007a)) (q (w 0xd4201ec023002a 0x3ad40c880a5090a 0x24aa023c0050c76 0xbc40394055807a) (w 0x18600a80030042 0x11b407c857f050d 0xc27085d90d6a 0x1b840b04071800a)))))) (q (q (q (q (q (w 0x41fc031866f12a6 0x1de056807387ba 0xc1658071002d 0x11a03cc01500aa) (w 0x18403882d905a2 0x1e400b80150006 0x11e00a803d00aa 0x3c7cb89d506f9)) (q (w 0x284a007c63b00de 0x110422383dd00c6 0x1afc00780770e8a 0x132401186091166) (w 0x11c27f86550bc6 0x256c00a8005007a 0xc01080550596 0x5401e84cb1c1a))) (q (q (w 0x20e401e8023013a 0x3c2544061807a 0xb2c2f1865512b6 0x540018021000a) (w 0x13840498628801f 0x2c0078017000a 0x13fc02a80611aae 0x54265803d008e)) (q (w 0x1cba00bcfb1001f 0x74022860d00e6 0x1d4343403d801e 0x1431d831f1f12) (w 0x11d2023c0030042 0x14001873d18ae 0x11d41f9816a80ab 0x4dc030c05f004a)))) (q (q (q (w 0x20f416786eb12a6 0x15422580f90576 0x18ec306882b008e 0x7402280030042) (w 0xf600b800f007a 0x18e22084471425 0x38439780d307ba 0xf6c030806280df)) (q (w 0x15407c82bb107a 0x384415806f008e 0xc010863b007a 0x7402280150992) (w 0x132442c8017001e 0x3c00e8045002a 0x7400a84cb13a2 0x740228c5b001e))) (q (q (w 0x3c00e8839001e 0x13240958008802f 0x940058d57008e 0x1400a84cb002e) (w 0x160018021001e 0x6fc007801d0749 0x542658017000a 0xc01a8020800b)) (q (w 0xec00d8005002a 0x5426480030042 0x1404a8839000a 0x7ea002c40f0007) (w 0xe0018005003a 0x160e5811f0191 0x2242004c0031c71 0x5f4149400b8006))))) (q (q (q (q (w 0x560018b74801f 0x1200bc3db0239 0x2413340058b4a 0x5e38580168037) (w 0x167400ec0030c79 0x9678e80228043 0xd651880591985 0x8e400b89390435)) (q (w 0x23bc48c81db00d6 0xee13387fd1176 0x3ac201ec5a504cd 0x336c2c382010116) (w 0x11e58b88a30bc2 0x144c0058e490075 0xc0108135086a 0x1560018e488077))) (q (q (w 0x8a01dc0150075 0xee01d80598bfe 0x1fd2030c05504cd 0x2972037c195119a) (w 0xec01240718006 0x71408384728077 0x11c3d18049018a 0x19a40d480230bfe)) (q (w 0xec2cb8071093e 0x11e00182950c16 0x11cc2ff80c50f45 0x88481781a90046) (w 0xec0108047178e 0xc14a860b00e2 0x329c0bc83ba808f 0x8e40ed86f90f46)))) (q (q (q (w 0x332c4d285ff00d6 0x8402a82670046 0x11c14a80710076 0x52c1dd4047804a) (w 0xa5409a807101b6 0x25cc00a80470076 0x11e24f8cf28077 0x20201dc03b1255)) (q (w 0x6405940498bd6 0xf6c3eb40198ca6 0x1372039c1351a1a 0x8e400c86eb06ba) (w 0x4d4429885b17aa 0x19bc0318aa080eb 0x1fa4455801700d6 0x341411c80230242))) (q (q (w 0x99c6a5807300ea 0x1d04289860f00aa 0x18e01d800b0b2a 0x18c01181210251) (w 0x22f2031c0630cb6 0x31640e140738bae 0x1d619984e10812 0x16d448080190e25)) (q (w 0x36203bc06b0472 0xec143808b1792 0x31c7b040798006 0x14ec31985d10926) (w 0x138402a826700f2 0x1bac0b040798076 0x1dc283801900fb 0x1ac48d83db0472))))))) (q (q (q (q (q (q (w 0x1e4011805504ce 0x1de03185950016 0x1dc45e8a770bad 0x18c01d859500e2) (w 0x410a03bc61f00e3 0x2427f40798006 0x18542eb40098cc6 0x1c401186090f56)) (q (w 0x1c601d806300ee 0x23c203bc4ab0bad 0x14ec1b8407580ea 0x1ea411c80270ba2) (w 0x2234270805504ce 0x1d4475802311e2 0x444734027826a 0x1c42ca802700ab))) (q (q (w 0x175a013c0630076 0x1834038c8431ca2 0x165401380630046 0x40c66040638076) (w 0xe643ad4075812a 0x1cbc41e8f3d01aa 0x61c51c85e708d6 0x8c3068843011e)) (q (w 0x254476811904ce 0x11a403a82e1026a 0x2e843974075812a 0x25ec1ee85970a6a) (w 0x20e04a882d07a2 0x39241338e4f1439 0x20b401182e10106 0x25403a81031066)))) (q (q (q (w 0x2d5203ac003026a 0x2dd403a408389d2 0xcdc34d40758006 0x13cc569840c8113) (w 0xc403a408b8006 0x25441c4075812a 0xc0a2407580ea 0x198c05f81ec811b)) (q (w 0xc0a140938b76 0x26600189ec812f 0x24e04985570aed 0x19e204ec00317d9) (w 0x28604a8003177a 0x2544ba80930c79 0x2845de88430006 0x24e00180950366))) (q (q (w 0x25400980591081 0xc6d680951086 0x6cc049850d1086 0x401c3314013812a) (w 0xc27a40938b76 0x29600184ee8143 0x51a055c0030919 0xc0a440ad8006)) (q (w 0x2de0018acc8167 0x33aa05cc0031585 0xc15640bb8006 0x31e00182b6818b) (w 0x2b12064c0030681 0xc5b940cb8006 0x33e0018a7c819b 0x3e62068c0031e19))))) (q (q (q (q (w 0xc79640d38006 0x376001811481b3 0xf82070c0030b85 0xc0ff40eb8006) (w 0x3ce00186e881e3 0x30a01cc0030071 0xc02840c38006 0x3de001840280a3)) (q (w 0x25e2001c0031ae5 0x3ee1338b8b1aa2 0x242042c08504cd 0x8c41334091842a) (w 0x3fe10a820681fb 0x99a080c1cb04cd 0x8542d4407f80fe 0x4160f882668207))) (q (q (w 0x99a083c71904cd 0x39f4133410b9c6a 0x43e5188266821b 0x99a08ac2151e5d) (w 0x8544bc41198bee 0x26604c82668237 0x22c208ecfcd04cd 0x364133411f842a)) (q (w 0x1e603c826681b3 0x99a090c44f04cd 0x276c133412386fa 0x4a677c8266824f) (w 0x8a2084c2150211 0x79c133412b842a 0x4c60ea8266825b 0x99a099c2150721)))) (q (q (q (w 0xbfc13341358826 0x30e10a80c28277 0x99a09fc1bb04cd 0xd413340038006) (w 0x160028266806b 0x3ea004c00904cd 0x14fc04040fb842a 0x24e31b80928287)) (q (w 0x12629d80490c4d 0x52c04b87ef0119 0x1eb46d58012828b 0x4e03a80950366) (w 0xa3a03ac0951025 0x4c43e41478366 0x5460be80ea8293 0x59c07b8139018d))) (q (q (w 0x20c0a1862a81ef 0x4c78f413981f2 0x54e0b48d2c8287 0x55e42d818f1095) (w 0x12607c80490c55 0x4ba044c1b90111 0x65c037412f86b2 0x175c092857680df)) (q (w 0x56e0b380c6824b 0x1941ef854d0761 0x3b6a089c3ff0226 0x4943db415f8476) (w 0x5863d887bd0f8a 0x175a0b2c08f0d19 0x44c3a7416b9e96 0x12d439a4113922a)))))) (q (q (q (q (q (w 0x3260a5902d0192 0x5663a781590ef5 0x12d438b8af70115 0x76402483828117) (w 0x4ac08a81330b0a 0x12629a85970a4a 0x45619483cd17b5 0x27a2095c16701e1)) (q (w 0x1f2a099c0130076 0x4c051416d8276 0x1fb406587948147 0xe43c4416f8c9e) (w 0x5e600a892a82eb 0x5e427f86790125 0x72049c1b31086 0x166c5a8417b8b32))) (q (q (w 0x606008885682fb 0x136a0bec17d0d5d 0x36742eb418386ba 0x9ec20d83a6830f) (w 0x6840cf84ae831b 0x1ad40168001031a 0xa42000c17d09c2 0x6460e4817d8596)) (q (w 0x5e2049c0f30125 0x13fc04987ab0002 0x600a861f01e6 0x2049c9591199) (w 0xb2c7be400182f6 0x209c03187ac81e7 0x18e00081b30026 0x22610e80890765)))) (q (q (q (w 0x24cc6b38a1d0045 0x21ca0bcc86710da 0x4c04381938022 0x18c0008013004e) (w 0x6540308e0c832b 0x4c0138178832b 0x18e0ca80630002 0x18443e581610f91)) (q (w 0x1edc3e287bd07b6 0x16540ca80630f62 0x212a031c0010026 0x1e3a026c001009a) (w 0x2bc0cc41618002 0x656065879e82f3 0x24aa0cbc0611071 0x12ac06c419980c2))) (q (q (w 0x138408682cb0bae 0x3a414f814c81b3 0x12bc05f818701b2 0x6c270800909fe) (w 0x65c0cc87ab0013 0x6e00980630b2a 0x19c2f18fbb0245 0xf400084bd0232)) (q (w 0x1fc0cf40678202 0x160028127010a 0x4d405a8adb03e5 0x9bc26b84d50736) (w 0x43c0828f090252 0x3644096807f0216 0x28d4033800501de 0x6c01e8101027e))))) (q (q (q (q (w 0x18c00081970332 0x4c68d401b8b2a 0x43e340678046 0x2d409287aa816b) (w 0x1654011892b00ce 0x5d439940678036 0x2d6375865302be 0x40d9897b00a5)) (q (w 0x1cb482c903a80a7 0x162205fc7890072 0x40d9882d024a 0x1ce000807281b3) (w 0x2ca012c0130049 0x1443ec810580da 0x1bac329815f0e66 0x6340e7844b059e))) (q (q (w 0x21f4432802110ea 0x19c00d859500c6 0x6cc4138867108a 0x43601280130002) (w 0x443380bf1089 0x2fe0d98013104e 0x6c05f802110e9 0x4c000893300ce)) (q (w 0x2d40a7410f80c6 0x43443a80e90ebe 0x24cc087886b0042 0x4c4228867104e) (w 0x6c03180010366 0x14c05ac02300ce 0x466540538036 0x2b40b48730821b)))) (q (q (q (w 0x1bac057805f00ca 0x21340ab82591636 0x8e4011800110be 0x14c08683db00c6) (w 0x2ca056c01b016a 0x24e44bb805f80be 0x17fc3fe8913002e 0x8c28980210472)) (q (w 0x19c05a810d00c6 0x244a056c0ad0036 0x7a40f584790bfe 0x1bc59385711f5a) (w 0x1b942838653149a 0xb3c01f82590dd6 0x2b40748457031e 0x6cc029810d07b6))) (q (q (w 0x19c289859500c6 0x6c05a82390046 0x2d42ca80d8807f 0x41a2029c03f0036) (w 0x3bdc28584db055e 0x584039817d0926 0x444088bd09c2 0xfc00d80b50b2a)) (q (w 0x1bc00b407380a6 0x8e436686c50ca6 0x10fc09e855a802f 0x159c1b783af066e) (w 0x12f42ce85290bc6 0x17c0bc406f87b6 0x18c1ed8239087e 0x8c05a805300e6))))))))) (q (q (q (q (q (q (q (w 0x6e4049405f8036 0xabc37582ab0ca6 0x17e02f818f059e 0x293408980cb0f49) (w 0xb3c37586e50ca6 0x3b407489ad0d3e 0x5c037812501de 0x1cc307851300c6)) (q (w 0x8c05a803f00a6 0x17c2ca801b00ce 0x1cc092801700de 0x2d401f860f00a6) (w 0x6c03385130046 0x16448c40178b2a 0x246a01fc0170037 0x20f403180130012))) (q (q (w 0x5c01f85950366 0x5c6a7400980c2 0x614057807c807f 0x4c43b82250e5a) (w 0x40d9883d116e 0x14e00b80090046 0x1ec08280510dd9 0x1460298063002e)) (q (w 0x1d240a789f507fd 0x2edc0ca88b7044a 0x3a437687750042 0xfc011805101de) (w 0x20f443b807b0012 0x40d98013002e 0x5e02a800980c6 0x175a01fc00913c1)))) (q (q (q (w 0x23c2023c8f1008e 0x16540238021014e 0x2601f8009002e 0x42c07e80850dd9) (w 0xabc315401780f6 0x12842eb403f8a5e 0x1f0401d879b121a 0x2430f80130022)) (q (w 0x1460a38008808f 0x26410880ef0005 0x602001c1670426 0x11e706804701ce) (w 0x25c08480570121 0x59c250881d095a 0x156773812e80a7 0x244958151139d))) (q (q (w 0x59c045890c80af 0x24023801100ae 0x46008879b0002 0x18142fe86631145) (w 0xc5444a8023114e 0x460088047862e 0xec008816d0011 0x4ec3d2403b8026)) (q (w 0xec02880110006 0x84008403b8012 0x15e0a8879e80a3 0x244e3800f1939) (w 0x23841608c9c801f 0xf7c03289132076 0x8c6658dfd0bfe 0x8e44f38051001e))))) (q (q (q (q (w 0xec0048001004a 0x42007c9a50266 0xfc2da402580c2 0xee354870b12be) (w 0x3c2ca808f0f49 0xda01fc0090022 0x14601f8467205e 0x1654004800f02a2)) (q (w 0x262c1b780aa80b3 0x1ccc05183df1352 0x11dc00484d110ce 0x46a880130e5a) (w 0x3ec5198afc80bf 0xec33789390d8a 0x3544009872d0046 0x8402c805f0002))) (q (q (w 0x18e0128011001e 0x128481782f70311 0x18c1e880a1014a 0x51c00780110026) (w 0x1caa031c0590012 0x1343b2873901ae 0x1b340c5404d8002 0x3e543b687230032)) (q (w 0x175c08940679e22 0x19d452686930d92 0x46a8804d00ce 0xecc07185b4809b) (w 0x24e41ef86cb0e16 0x1edc08d87270d2a 0x11ac817804d0f4e 0x354402f806308ce)))) (q (q (q (w 0x400980590e5a 0x84011860f0a26 0x4400780250b2a 0x3d2c01b40598012) (w 0xfc01bc4670f4a 0x1654004800f02a2 0x3c02c8164807f 0x17e00885950012)) (q (w 0x1eec39381bd0f85 0x46a887af0f6e 0x1347a5874080c7 0x17c233846b00c6) (w 0x1640a18239007e 0x942ca80230042 0x13600780110012 0x440048595003d))) (q (q (w 0x26c200fc04d001e 0x19d45db869300ae 0x8c3ba864b0042 0x3c008800908d6) (w 0x1f1445b801310ee 0x7c000804d004a 0xf4411c83fc803f 0x374050878909d2)) (q (w 0x54409881710026 0x242ca800f003e 0x240078151006e 0x50402840258b2a) (w 0x165400f8009001e 0x293408988bc806f 0x1b14157895f0d5a 0xd6401d8ee71272)))))) (q (q (q (q (q (w 0x59c063847b07a2 0x524009872d0002 0xdc030802f011e 0x44007801f0b2a) (w 0x23c3d280250012 0x240088595001e 0x21d41ef80be804b 0x4c433873310d6)) (q (w 0x59c097403b8002 0x94233816b0f4a 0x7c00780090b2a 0xe6c01a805a804b) (w 0x1bb4090807f020e 0x1400b80ef022e 0x4009803d0202 0x240bf800f0022))) (q (q (w 0x7c0d98025107a 0x56c3cf4017807e 0x84487903b07a2 0x1cb40c2803711ba) (w 0x216c45b803f002e 0x4c007801f004a 0x2600880090002 0x1814072400f84e2)) (q (w 0xc5400780230023 0x193a004c009062e 0x4c007c7d501a6 0x5e0d980090182) (w 0x33405c84fb0421 0x960648158803f 0xd606880cb0421 0xd400980cf0609)))) (q (q (q (w 0x304099814b019a 0x52c00f81b30012 0x6cc00480c10266 0x7c00b8132803f) (w 0x40b40748004802f 0x52c04380030172 0x4cc0e680168007 0x1600481b30182)) (q (w 0xba01ac25d0011 0xb0401d402f80a6 0x4c8258213005e 0x6cc00480c10002) (w 0xc0028035004a 0x4cc495801f002e 0x6cc00480c10002 0x10dc06e40038036))) (q (q (w 0x414c23587f1018a 0x2dc040400581d6 0x11ac1658e2b1dce 0x355c2fa80b1018e) (w 0xc0a580010026 0x5e0d980090182 0x22e430980350321 0x2400181b30182)) (q (w 0x4c00b80050026 0x2406080030296 0x5740b740058366 0xfb418280d10072) (w 0x3c0a580cd019e 0x3e0d980c10026 0xe4c07a84610349 0x3c0a580eb0f4a))))) (q (q (q (q (w 0x5e0048003000a 0x69a00dc055018d 0xafc1648381045a 0x3cc01a82130036) (w 0x1400782c10296 0x6cc00480c10006 0x6c07780968037 0x24060814b000a)) (q (w 0x5c079904b0366 0x4c0018005001e 0x6cc00480c10296 0x228c25180088007) (w 0xc5c00840058006 0x240208005062a 0x9c41c40038006 0x4c0c980010026))) (q (q (w 0x187c36c8032800b 0x38340998003000a 0x140058002800b 0x1b6a004c25d000b) (w 0x20c19481c90096 0x3c445c82cb0272 0x52c060800901b6 0x6cc0098133000a)) (q (w 0x2c49540058006 0x1dc42140098006 0x3e0d985950012 0x60a008c09d0005) (w 0x112c7548701133e 0x210c02486d509f2 0x20ec79e88390a6a 0x3c41881970022)))) (q (q (q (w 0x30400485950006 0x6cc4198001105a 0x1e12007c1b30f0a 0xc0d9800f0256) (w 0x1eaa007c009000a 0x165400589cf00ee 0x198a008c0090006 0x157c3574013830e)) (q (w 0x138400e86331b7a 0x1e9400180090b2a 0x6e03c8002802f 0xc00e8dbd0025) (w 0x30c3d580090b2a 0x3c00280010036 0x5c001800b0022 0x1602380018022))) (q (q (w 0x8c00285af03c1 0xb8c000c0010006 0x1617680008007 0x2004c2eb0001) (w 0x7bc000400f85ce 0x4e13e80008023 0x200bc2770001 0x2ec000401b95c6)) (q (w 0x8e06f8000803f 0x2001c0030c8d 0x4740004025866a 0xbe7ed8000804f) (w 0x2019cf3f0001 0x1a1c00040358ce2 0xe66d18000806f 0x201dcf390001))))))) (q (q (q (q (q (q (w 0xac000403d8432 0xfe07080008057 0x2020c1110001 0x794000404780ba) (w 0x13627580008097 0x2027c04f0001 0x13c01340018052 0x1441c892b0022)) (q (w 0x460118008800b 0x16ec3318013030d 0x1603080048027 0x14bc49c86c50111) (w 0x8e44af86c30d52 0xb240e2803c8047 0xa6010861e804f 0xf2027c0950a05))) (q (q (w 0x8c22582af0a3a 0x1baa028c3db059e 0x230446180510032 0x27f411c806b0c0a) (w 0xa4027801d0206 0x1a2029c00508d2 0x16d4212857306ae 0x1c4c26f84dd0152)) (q (w 0x23bc00c83db0dd6 0x1ac2fd891311fa 0xa00cc5130472 0x18e400c87e1115e) (w 0x14234804f00a6 0x234200cc89f0052 0x104008404f8c0a 0x64013804f0023)))) (q (q (q (w 0x173a029c61f08d2 0x24840208011035a 0x6401484690bf6 0x338c01e401180a6) (w 0x8c37582af0ca6 0xcea00cc23900a2 0x4630f800b0022 0x42011c5850b91)) (q (w 0xe2008c61f002a 0x42014c59f0712 0x58c00f401184ba 0x6201cc0110f22) (w 0x21a4460873b00ca 0x11411288a91196 0x187c01c8005003a 0x54c04640198c0a))) (q (q (w 0x2201cc06d0166 0xec01786fb0056 0x4400c8469005a 0x47a004c60b04ba) (w 0xba00cc0050092 0x2c30f402b8036 0x2acc07f800e805b 0x143401680088093)) (q (w 0x240b8801e8013 0x24401f402d8022 0x14015801b005a 0x244059401b8022) (w 0xa401085008057 0x6e00d84690066 0x243df860702a9 0xae0b8802a8053))))) (q (q (q (q (w 0xa4026819d001d 0x26c01180bc801f 0x7d4107854103ae 0x9c1648103007a) (w 0x943058005003a 0xa4007804f0012 0x3b4015400f8036 0xa4007800d0172)) (q (w 0x3e0048011000a 0x2400880f71405 0x6b40bd85ce803b 0x10401d802f004a) (w 0x3c234801d0012 0x27c01740238036 0x44004800f0046 0x3b402482a68047))) (q (q (w 0x74011800d002e 0x1400d800f08d2 0x104027400d8022 0x34234860b0002) (w 0x73423440018012 0x600080110012 0x240088173003d 0x2601a80018002)) (q (w 0x19bc3708b8109b5 0x1d6c419813708aa 0x25cc30684e11c9e 0x14000804501aa) (w 0x51c4e885891172 0x1c01b400d8012 0x43278039028a 0x3e00489cc800f)))) (q (q (q (w 0x3702008c0211071 0x376c02182db0356 0x46008800109c2 0x1dec22a82b1031d) (w 0x4448d88f1117a 0x14007800d000e 0x20e2003c973008a 0x240a380070016)) (q (w 0x401a8839002a 0x1a005c04b000f 0x2c04a884300ea 0x2441c4007800e) (w 0x45407c400b8042 0x204c0008070801b 0x460008012801f 0x409280151059))) (q (q (w 0x209c4218005107a 0x138400686d4800b 0x14d442180070002 0x2c00280191b7a) (w 0x13fc0088842800b 0x3c4098833000a 0xc400489730016 0x23a002c001006a)) (q (w 0x26003800108d6 0x25ca006c0010bad 0x42004c0050012 0x13fc4ba800d093e) (w 0x1624002800b0012 0x12c002c001006a 0x5dc02340098f4a 0x1400380010012)))))) (w 0x2002c7db0003 0x140014001911e 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4015 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1069,Z2053,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,Z1285,Z2304,Z3493⟩,⟨⟨Z590,(R Z4151 u62 62),Z590,Z590⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2538,Z3808⟩,⟨Z820,Z1887,Z2788,(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1156,(R Z2116 u107 107),Z3117⟩,⟨⟨(R Z400 u70 70),Z4099,(R Z400 u70 70),(R Z400 u70 70)⟩,Z1375,Z2359,Z3598⟩,⟨⟨(R u13 Z634 13),(R Z4167 u62 62),(R u13 Z634 13),(R u13 Z634 13)⟩,(R u34 (R Z1729 u2 2) 34),Z2633,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R u127 Z2847 127),(R Z3958 u14 14)⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,Z1211,(R u59 Z2180 59),Z3318⟩,⟨⟨Z486,(R Z4115 u107 107),Z486,Z486⟩,Z1425,Z2381,Z3651⟩,⟨(R Z772 u77 77),Z1770,Z2691,Z3910⟩,⟨Z950,Z1999,(R Z2906 u128 128),Z3975⟩⟩,⟨⟨⟨Z308,(R Z4064 u62 62),Z308,Z308⟩,Z1230,Z2261,Z3395⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,Z1446,Z2462,Z3758⟩,⟨Z804,(R u98 Z1829 98),Z2736,Z3926⟩,⟨(R u82 Z1008 82),Z2025,Z2994,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,Z2057,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z345,Z4084,Z345,Z345⟩,(R u82 Z1323 82),(R Z2324 u77 77),Z3500⟩,⟨⟨Z604,Z4155,Z604,Z604⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z824,Z1894,Z2795,(R Z3946 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨⟨Z404,(R Z4103 u107 107),Z404,Z404⟩,(R Z1391 u123 123),Z2364,Z3614⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1735 98),(R Z2644 u123 123),Z3898⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z2855,Z3962⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,Z1215,(R Z2192 u47 47),Z3325⟩,⟨⟨Z498,(R Z4119 u107 107),Z498,Z498⟩,Z1429,(R u127 Z2422 127),Z3684⟩,⟨(R (R Z776 u77 77) u95 95),Z1791,Z2699,Z3914⟩,⟨Z960,Z2007,(R Z2911 u128 128),Z3979⟩⟩,⟨⟨⟨Z318,(R Z4068 u107 107),Z318,Z318⟩,Z1234,Z2267,Z3434⟩,⟨⟨Z544,Z4136,Z544,Z544⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2470,Z3763⟩,⟨Z808,(R u98 Z1839 98),(R Z2748 u125 125),Z3930⟩,⟨Z1023,Z2034,Z3001,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4023 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),Z2064,(R u59 Z3079 59)⟩,⟨⟨Z349,Z4090,Z349,Z349⟩,(R Z1337 u94 94),(R (R Z2328 u77 77) u125 125),Z3538⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z829,Z1901,Z2804,(R (R Z3950 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1180 u95 95),(R u98 Z2154 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4107,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,Z1400,Z2369,Z3619⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1740 98),Z2652,Z3902⟩,⟨(R u82 Z910 82),(R (R Z1982 u47 47) u55 55),(R Z2882 u55 55),Z3966⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4056,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1222,Z2228,Z3337⟩,⟨⟨Z513,(R (R Z4123 u62 62) u107 107),Z513,Z513⟩,Z1436,Z2435,Z3716⟩,⟨Z784,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),(R Z3918 u14 14)⟩,⟨Z964,Z2011,Z2948,Z3984⟩⟩,⟨⟨⟨Z330,Z4072,Z330,Z330⟩,Z1267,(R Z2272 u107 107),Z3462⟩,⟨⟨(R Z560 u107 107),(R Z4140 u62 62),(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2484 u128 128),Z3774⟩,⟨Z812,Z1854,Z2753,Z3934⟩,⟨Z1052,Z2042,Z3010,Z4004⟩⟩⟩,⟨⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2100,(R Z3097 u64 64)⟩,⟨⟨Z384,Z4095,Z384,Z384⟩,(R u59 Z1351 59),(R (R Z2354 u14 14) u62 62),Z3581⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u34 Z1714 34),Z2623,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u127 Z2840 127),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u98 Z2161 98),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1418 u20 20) u26 26),Z2375,Z3635⟩,⟨Z755,Z1751,Z2680,Z3906⟩,⟨Z917,Z1987,Z2891,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1226,Z2235,Z3355⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,Z1440,(R (R Z2456 u47 47) u64 64),Z3737⟩,⟨Z794,(R u34 Z1814 34),Z2729,Z3922⟩,⟨(R u82 Z998 82),Z2017,(R (R Z2961 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨Z334,Z4076,Z334,Z334⟩,Z1274,(R u13 Z2283 13),Z3467⟩,⟨⟨(R Z564 u107 107),Z4147,(R Z564 u107 107),(R Z564 u107 107)⟩,(R (R Z1631 u31 31) u64 64),Z2488,Z3800⟩,⟨Z816,Z1880,Z2781,Z3938⟩,⟨Z1059,Z2046,Z3017,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4016 u62 62),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1070,Z2054,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z342,(R Z4081 u107 107),Z342,Z342⟩,Z1286,Z2307,Z3495⟩,⟨⟨Z592,(R Z4152 u62 62),Z592,Z592⟩,(R (R Z1657 u95 95) u128 128),Z2539,Z3809⟩,⟨Z821,Z1888,Z2789,(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4033 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,Z2117,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z401 u70 70),Z4100,(R Z401 u70 70),(R Z401 u70 70)⟩,Z1381,Z2361,Z3601⟩,⟨(R u13 Z637 13),(R u98 Z1730 98),(R Z2641 u123 123),Z3895⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u98 Z1937 98),(R u127 Z2849 127),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R Z4049 u62 62),(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1212,(R u59 Z2184 59),Z3319⟩,⟨⟨Z488,(R Z4116 u107 107),Z488,Z488⟩,Z1426,(R u127 Z2411 127),Z3670⟩,⟨(R (R Z773 u77 77) u95 95),Z1778,Z2693,Z3911⟩,⟨Z951,Z2002,(R Z2907 u128 128),Z3976⟩⟩,⟨⟨⟨Z309,Z4065,Z309,Z309⟩,Z1231,Z2262,Z3397⟩,⟨⟨Z539,(R Z4132 u62 62),Z539,Z539⟩,Z1447,Z2463,Z3760⟩,⟨Z805,(R u98 Z1836 98),Z2742,Z3927⟩,⟨(R u82 Z1009 82),Z2027,Z2995,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1075,Z2059,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z346,Z4085,Z346,Z346⟩,(R u82 Z1328 82),(R (R Z2325 u77 77) u125 125),Z3505⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z825,Z1898,Z2799,(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z405 u70 70),Z4104,(R Z405 u70 70),(R Z405 u70 70)⟩,(R (R Z1392 u95 95) u123 123),Z2365,Z3616⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1736 98),(R Z2645 u123 123),Z3899⟩,⟨(R u82 Z906 82),Z1958,Z2859,Z3963⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z1216,Z2223,Z3327⟩,⟨⟨(R Z509 u66 66),(R Z4120 u107 107),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1430,(R u127 Z2424 127),Z3686⟩,⟨Z777,(R Z1794 u107 107),Z2700,Z3915⟩,⟨Z961,Z2008,Z2912,(R Z3980 u62 62)⟩⟩,⟨⟨⟨Z320,Z4069,Z320,Z320⟩,Z1262,Z2268,Z3439⟩,⟨⟨Z546,Z4137,Z546,Z546⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2472,Z3764⟩,⟨Z809,(R u98 Z1840 98),(R Z2750 u125 125),Z3931⟩,⟨Z1038,Z2039,Z3003,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1126 u70 70) u94 94),Z2065,(R u59 Z3080 59)⟩,⟨⟨Z352,Z4091,Z352,Z352⟩,Z1341,Z2329,Z3540⟩,⟨⟨Z613,Z4160,Z613,Z613⟩,(R u98 (R u65 Z1692 65) 98),Z2594,Z3832⟩,⟨Z830,Z1903,Z2805,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1181 u95 95),(R u98 Z2157 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4108,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,Z1401,Z2370,Z3620⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1742 98),(R Z2671 u20 20),Z3903⟩,⟨(R u82 Z912 82),(R (R Z1983 u47 47) u55 55),(R (R Z2883 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4057,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1223,Z2229,Z3339⟩,⟨⟨Z517,Z4124,Z517,Z517⟩,Z1437,Z2446,Z3719⟩,⟨Z785,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨Z966,Z2013,Z2958,Z3985⟩⟩,⟨⟨⟨Z331,Z4073,Z331,Z331⟩,Z1268,(R Z2273 u107 107),Z3463⟩,⟨⟨(R Z561 u107 107),Z4142,(R Z561 u107 107),(R Z561 u107 107)⟩,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R Z2485 u128 128),Z3793⟩,⟨Z813,Z1855,Z2756,Z3935⟩,⟨Z1053,Z2043,Z3013,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4029,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z3111⟩,⟨⟨Z387,Z4096,Z387,Z387⟩,(R u59 Z1361 59),Z2356,Z3582⟩,⟨⟨Z617,(R Z4164 u62 62),Z617,Z617⟩,(R u34 Z1715 34),Z2624,Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),(R u127 Z2841 127),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u98 Z2163 98),(R u127 Z3260 127)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1421,Z2376,Z3639⟩,⟨Z757,Z1763,Z2681,(R Z3907 u107 107)⟩,⟨(R Z941 u20 20),Z1991,Z2897,Z3971⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4061,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1227,Z2236,Z3372⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,Z1441,(R (R Z2458 u47 47) u64 64),Z3738⟩,⟨Z795,(R u98 Z1826 98),Z2730,Z3923⟩,⟨(R u82 Z999 82),Z2019,(R (R Z2964 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨Z335,Z4077,Z335,Z335⟩,Z1277,(R u13 Z2294 13),Z3488⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1649,Z2512,Z3801⟩,⟨Z817,Z1881,Z2782,(R Z3939 u62 62)⟩,⟨Z1063,Z2047,(R u63 (R u59 Z3019 59) 63),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4017,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1071,Z2055,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z343,(R Z4082 u107 107),Z343,Z343⟩,(R u82 Z1316 82),Z2313,Z3496⟩,⟨⟨Z595,Z4153,Z595,Z595⟩,(R (R Z1658 u94 94) u128 128),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z822,Z1892,Z2793,(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1159,(R u34 Z2128 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z402 u70 70),(R Z4101 u62 62),(R Z402 u70 70),(R Z402 u70 70)⟩,(R (R Z1389 u95 95) u123 123),Z2362,Z3602⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u98 Z1731 98),(R Z2642 u123 123),(R Z3896 u14 14)⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),(R u127 Z2850 127),(R (R Z3960 u14 14) u62 62)⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,Z1213,(R u59 Z2186 59),Z3320⟩,⟨⟨Z491,(R Z4117 u107 107),Z491,Z491⟩,Z1427,(R u127 Z2416 127),Z3680⟩,⟨(R (R Z774 u77 77) u95 95),Z1779,Z2696,Z3912⟩,⟨Z952,Z2005,(R Z2909 u128 128),Z3977⟩⟩,⟨⟨⟨Z310,Z4066,Z310,Z310⟩,Z1232,Z2265,Z3399⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,(R u30 (R u13 Z1455 13) 30),Z2465,Z3761⟩,⟨Z806,(R u98 Z1837 98),Z2745,Z3928⟩,⟨(R u82 Z1011 82),Z2028,Z2997,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4021,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2060,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z347,Z4086,Z347,Z347⟩,(R u82 Z1329 82),(R (R Z2326 u77 77) u125 125),Z3517⟩,⟨⟨Z607,(R Z4157 u62 62),Z607,Z607⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z827,Z1899,Z2800,(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1177 u95 95),(R u98 Z2151 98),Z3220⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,(R (R Z1393 u95 95) u123 123),Z2367,Z3617⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1737 98),(R Z2646 u123 123),Z3900⟩,⟨(R u82 Z907 82),Z1962,(R (R Z2880 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨Z187,(R Z4054 u107 107),Z187,Z187⟩,Z1217,Z2224,Z3328⟩,⟨⟨(R Z510 u66 66),(R Z4121 u107 107),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1432,(R u127 Z2428 127),Z3688⟩,⟨Z782,(R Z1796 u107 107),Z2710,Z3916⟩,⟨Z962,Z2009,Z2946,Z3982⟩⟩,⟨⟨⟨Z328,Z4070,Z328,Z328⟩,Z1264,Z2269,Z3441⟩,⟨⟨Z550,Z4138,Z550,Z550⟩,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2474,Z3765⟩,⟨Z810,(R u98 Z1841 98),(R Z2751 u125 125),Z3932⟩,⟨(R (R Z1048 u5 5) u22 22),Z2040,Z3004,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2068,(R u59 Z3081 59)⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,Z1349,Z2330,Z3542⟩,⟨⟨Z614,(R Z4161 u62 62),Z614,Z614⟩,(R u98 (R u65 Z1694 65) 98),(R u59 Z2603 59),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R u127 Z2834 127),(R Z3952 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u98 Z2158 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,Z2371,Z3632⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),Z2678,Z3904⟩,⟨(R u82 Z914 82),(R (R Z1984 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2230,Z3341⟩,⟨⟨Z518,Z4125,Z518,Z518⟩,Z1438,Z2448,Z3733⟩,⟨Z786,(R u34 Z1803 34),(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨Z967,Z2014,(R (R Z2959 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z332,Z4074,Z332,Z332⟩,Z1271,(R Z2274 u107 107),Z3464⟩,⟨⟨(R Z562 u107 107),Z4145,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1606,(R Z2486 u128 128),Z3794⟩,⟨Z814,Z1866,(R (R Z2778 u22 22) u62 62),Z3936⟩,⟨Z1057,Z2044,Z3015,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u107 107),Z3112⟩,⟨⟨Z397,Z4097,Z397,Z397⟩,Z1369,Z2357,Z3585⟩,⟨⟨(R u13 Z630 13),Z4165,(R u13 Z630 13),(R u13 Z630 13)⟩,(R u34 Z1716 34),Z2627,Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u6 Z1923 6) 34),(R u127 Z2843 127),(R Z3956 u14 14)⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z1202,(R u59 Z2173 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4113 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,Z2377,Z3641⟩,⟨Z759,Z1764,Z2682,Z3908⟩,⟨Z948,Z1993,Z2898,Z3972⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),Z4062,(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22)⟩,Z1228,Z2241,Z3378⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,Z1442,(R (R Z2459 u47 47) u64 64),Z3745⟩,⟨Z796,(R u98 Z1827 98),Z2732,Z3924⟩,⟨(R u82 Z1000 82),Z2020,Z2965,Z3991⟩⟩,⟨⟨⟨Z336,(R Z4078 u62 62),Z336,Z336⟩,Z1280,(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨⟨Z574,Z4149,Z574,Z574⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2525,Z3803⟩,⟨Z818,Z1882,Z2783,(R Z3940 u14 14)⟩,⟨Z1064,Z2051,(R u63 (R u59 Z3023 59) 63),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,Z2056,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,(R u82 Z1322 82),(R Z2323 u125 125),Z3498⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,Z1659,(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z823,Z1893,Z2794,(R Z3945 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u34 Z2135 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z403 u70 70),(R Z4102 u62 62),(R Z403 u70 70),(R Z403 u70 70)⟩,(R (R Z1390 u95 95) u123 123),Z2363,Z3613⟩,⟨Z710,(R u98 Z1732 98),Z2643,Z3897⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R u127 Z2852 127),Z3961⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,Z1214,(R u59 Z2190 59),Z3322⟩,⟨⟨Z497,(R Z4118 u107 107),Z497,Z497⟩,Z1428,(R u127 Z2418 127),Z3682⟩,⟨(R Z775 u95 95),Z1782,Z2697,Z3913⟩,⟨Z953,Z2006,(R Z2910 u128 128),Z3978⟩⟩,⟨⟨⟨Z317,Z4067,Z317,Z317⟩,Z1233,Z2266,Z3432⟩,⟨⟨Z543,Z4135,Z543,Z543⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),Z2468,Z3762⟩,⟨Z807,(R u98 Z1838 98),(R Z2747 u125 125),(R Z3929 u107 107)⟩,⟨Z1021,Z2031,Z2998,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2063,Z3071⟩,⟨⟨Z348,Z4089,Z348,Z348⟩,(R u82 Z1334 82),(R (R Z2327 u77 77) u125 125),Z3536⟩,⟨⟨Z610,Z4158,Z610,Z610⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z828,Z1900,Z2802,(R Z3949 u14 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4039 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1179 u95 95),(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4106,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,Z1394,Z2368,Z3618⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1739 98),Z2647,Z3901⟩,⟨(R u82 Z909 82),(R (R Z1979 u47 47) u55 55),(R (R Z2881 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4055,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1218,Z2227,Z3335⟩,⟨⟨Z512,(R Z4122 u107 107),Z512,Z512⟩,Z1433,(R Z2430 u107 107),Z3690⟩,⟨Z783,Z1799,(R (R Z2721 u55 55) u61 61),(R Z3917 u62 62)⟩,⟨Z963,Z2010,Z2947,Z3983⟩⟩,⟨⟨⟨Z329,Z4071,Z329,Z329⟩,Z1265,(R Z2271 u107 107),Z3460⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2482 u128 128),Z3773⟩,⟨Z811,Z1852,(R Z2752 u125 125),Z3933⟩,⟨Z1051,Z2041,Z3007,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4027,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1150 u31 31),Z2096,Z3091⟩,⟨⟨Z378,Z4093,Z378,Z378⟩,(R u59 Z1350 59),Z2331,Z3543⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R u98 (R u65 Z1695 65) 98),Z2621,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R u127 Z2837 127),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u98 Z2160 98),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1413,Z2374,Z3633⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,Z2679,Z3905⟩,⟨(R u82 (R Z916 u66 66) 82),Z1985,Z2888,Z3969⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1225,Z2233,Z3352⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,Z1439,Z2453,Z3735⟩,⟨Z787,(R u34 Z1813 34),Z2727,Z3921⟩,⟨(R u82 Z997 82),Z2016,(R (R Z2960 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨Z333,Z4075,Z333,Z333⟩,Z1273,Z2276,Z3465⟩,⟨⟨(R Z563 u107 107),Z4146,(R Z563 u107 107),(R Z563 u107 107)⟩,(R u30 Z1620 30),(R Z2487 u128 128),Z3799⟩,⟨Z815,(R Z1877 u5 5),(R (R Z2779 u22 22) u62 62),Z3937⟩,⟨Z1058,Z2045,Z3016,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u107 107),Z3113⟩,⟨⟨Z399,Z4098,Z399,Z399⟩,Z1370,Z2358,Z3586⟩,⟨⟨(R u13 Z631 13),(R Z4166 u62 62),(R u13 Z631 13),(R u13 Z631 13)⟩,(R u34 Z1719 34),Z2630,Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R u127 Z2846 127),(R Z3957 u14 14)⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,Z1210,(R u59 Z2178 59),Z3317⟩,⟨⟨(R u65 Z452 65),(R Z4114 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1424,Z2380,Z3649⟩,⟨(R (R Z771 u77 77) u95 95),Z1769,Z2690,Z3909⟩,⟨Z949,Z1997,Z2901,Z3974⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,Z1229,Z2242,Z3380⟩,⟨⟨Z530,Z4130,Z530,Z530⟩,Z1444,(R (R Z2460 u47 47) u64 64),Z3756⟩,⟨Z797,(R u98 Z1828 98),Z2733,Z3925⟩,⟨(R u82 Z1007 82),Z2021,Z2992,Z3992⟩⟩,⟨⟨⟨Z340,Z4079,Z340,Z340⟩,Z1282,Z2303,Z3491⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2537,Z3806⟩,⟨Z819,Z1886,Z2787,(R Z3941 u14 14)⟩,⟨Z1065,Z2052,(R u63 (R u59 Z3024 59) 63),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
