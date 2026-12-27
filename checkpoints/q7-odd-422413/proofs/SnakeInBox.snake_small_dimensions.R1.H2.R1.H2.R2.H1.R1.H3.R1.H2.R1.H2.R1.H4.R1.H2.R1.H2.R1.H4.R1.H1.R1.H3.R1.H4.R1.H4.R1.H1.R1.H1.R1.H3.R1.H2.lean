import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2404612 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644874360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685058227) (lf 123709622509721) (lf 3547567)) (node (lf 113259295359110) (lf 4228341815) (lf 6376054815) (lf 3424633)) (node (lf 84628054252200188107210760) (lf 50033081278475) (lf 15839592656) (lf 136349911810076)) (node (lf 18143888220177) (lf 133605092925651) (lf 1056831) (lf 128655075131446))) (node (node (lf 11208302727) (lf 93696104730989123407855654) (lf 1794139) (lf 3457359)) (node (lf 12013723795) (lf 696393) (lf 8929278099347788546210) (lf 3539327)) (node (lf 50029859659787) (lf 7315496973) (lf 136905641320661) (lf 16241639454)) (node (lf 1876149) (lf 7852433429) (lf 3326211) (lf 13825065027))) (node (node (lf 5033287691) (lf 66524279136281) (lf 53332555817037) (lf 3473755)) (node (lf 954862087519248530) (lf 12027628456416746422278) (lf 15168225446) (lf 1982480)) (node (lf 8043618171440365453450) (lf 61028197556295) (lf 113643749955258445950812216) (lf 15033720928)) (node (lf 128654337392778) (lf 65426915254295) (lf 3359007) (lf 123159127523406))) (node (node (lf 17043571204107) (lf 11584834534455804051482) (lf 123709890928797) (lf 3211625)) (node (lf 118207768879239) (lf 7047028745) (lf 15906726115) (lf 16241590296)) (node (lf 86441664369572614550798358) (lf 53331750363153) (lf 1925307) (lf 15033172014)) (node (lf 11289668610479358230546) (lf 66526426882133) (lf 3457327) (lf 14630559834)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (lf 12416622741) (lf 136904298930389) (lf 3260741)) (node (lf 1204243) (lf 4228309023) (lf 106389051217826615441096736) (lf 3219847)) (node (lf 972878684850667656) (lf 120410416455883) (lf 134706483716307) (lf 10603577374)) (node (lf 10625473221738958618640) (lf 120410953375891) (lf 909407) (lf 12482797626))) (node (node (lf 11208417415) (lf 101717107957927) (lf 12765570287955625001034) (lf 3162451)) (node (lf 14161436819) (lf 1745091) (lf 958565) (lf 1335312)) (node (lf 87421711769747) (lf 13758980237) (lf 136905641074869) (lf 1335342)) (node (lf 30239724199943) (lf 14295916693) (lf 3547567) (lf 14630469699))) (node (node (lf 10403029131) (lf 136901614297269) (lf 68725718605901) (lf 3375457)) (node (lf 47832447000599) (lf 113812943986823) (lf 2040041) (lf 86871619387416)) (node (lf 85837127663781805736280076) (lf 100949364644899552838074382) (lf 136905574121688) (lf 1982499)) (node (lf 7315365933) (lf 103367511432038939215052822) (lf 3490079) (lf 16242032718))) (node (node (lf 25840603766799) (lf 12685107379) (lf 9298167940976811344076) (lf 3457387)) (node (lf 118209782145171) (lf 15638012103) (lf 68726792478797) (lf 10940022812)) (node (lf 87421577519247) (lf 123709085573321) (lf 14020102025498824900700) (lf 1982510)) (node (lf 133603213631667) (lf 66526426882121) (lf 3277107) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3211591)) (node (lf 5570224147) (lf 581699) (lf 123709890961617) (lf 3441021)) (node (lf 50029859676187) (lf 120410416439435) (lf 16309182643) (lf 13087522846)) (node (lf 811043) (lf 8929206032956583854226) (lf 8658067577) (lf 119859250413626))) (node (node (lf 40133315338247) (lf 828762948696850582) (lf 121510733439179) (lf 3359063)) (node (lf 46731190542357) (lf 1745101) (lf 2007269) (lf 1597456)) (node (lf 102814874558611) (lf 14832738445) (lf 8121147447) (lf 12483584058)) (node (lf 1400875) (lf 16443482325) (lf 3293461) (lf 15704342595))) (node (node (lf 11476885643) (lf 12416622745) (lf 68725987057693) (lf 3490145)) (node (lf 47832447049751) (lf 13893165191) (lf 61030211084363) (lf 102264782405656)) (node (lf 846763051944411276) (lf 114363102445710) (lf 2072819) (lf 16912769148)) (node (lf 11142328850567594852390) (lf 118211661586583) (lf 3195173) (lf 123159664394326))) (node (node (lf 43432789794827) (lf 68723570860077) (lf 6510338139) (lf 3309933)) (node (lf 118209782145159) (lf 14027399305) (lf 15906726093) (lf 13087506460)) (node (lf 10671538318) (lf 15101206729) (lf 16980484317) (lf 12214362166)) (node (lf 8929061900174174208146) (lf 66526963769417) (lf 3424567) (lf 16242180192)))) (node (node (node (lf 1543626759) (lf 30239992635415) (lf 9150593986187843240088) (lf 3293515)) (node (lf 10134659219) (lf 1630403) (lf 15101264080) (lf 3408255)) (node (lf 50031738724379) (lf 5436448843) (lf 68727597867061) (lf 123155906297886)) (node (lf 1859747) (lf 6241820755) (lf 3187075) (lf 128655343566906))) (node (node (lf 13422895238) (lf 100617260679318) (lf 14698569931) (lf 3539287)) (node (lf 99516339658901) (lf 1630279) (lf 15235342503) (lf 15033171984)) (node (lf 120407194820755) (lf 61028331806795) (lf 66528440393785) (lf 14362001443)) (node (lf 58827831894059) (lf 1761367) (lf 3522841) (lf 16644595832))) (node (node (lf 42333143965709) (lf 1531963) (lf 123709890977949) (lf 3260771)) (node (lf 87421443301511) (lf 5436416071) (lf 13355938164705535475786) (lf 119856968712216)) (node (lf 990895282651824268) (lf 44535523155985) (lf 1990891) (lf 1597486)) (node (lf 1466419) (lf 118761685827734) (lf 3375405) (lf 16242098262))) (node (node (lf 43433863667727) (lf 12685058205) (lf 6376087639) (lf 3342709)) (node (lf 1253401) (lf 1663051) (lf 7449960495) (lf 123155772080156)) (node (lf 53328528793629) (lf 50033618214931) (lf 1139544861982818492) (lf 119858981978166)) (node (lf 7852171315) (lf 136903762043093) (lf 3473723) (lf 15705350250))))) (node (node (node (node (node (lf 1138823) (lf 16912449637) (lf 1138823) (lf 1138823)) (lf 12148170901) (lf 136903762043081) (lf 3178821)) (node (lf 44532435656719) (lf 4228341807) (lf 6375989279) (lf 3449251)) (node (lf 828746454143238280) (lf 58829979607051) (lf 16443662563) (lf 138548935098396)) (node (lf 53328528777241) (lf 118211795902611) (lf 974959) (lf 16241836086))) (node (node (lf 10134610055) (lf 93696104730989123407855638) (lf 51133398278219) (lf 3490127)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 827491) (lf 10200743952)) (node (lf 50031738740763) (lf 14027432139) (lf 136905641320629) (lf 136350046027806)) (node (lf 15302295714) (lf 14564368595) (lf 3449251) (lf 13826023502))) (node (node (lf 2885902347) (lf 66524279021593) (lf 68725987057755) (lf 3490139)) (node (lf 1237015) (lf 12027664485213765386246) (lf 1908841) (lf 16643981328)) (node (lf 1286173) (lf 100949364644900102929465414) (lf 113643749955258445145505848) (lf 1876131)) (node (lf 4094009387) (lf 65426781003799) (lf 3408159) (lf 13825253454))) (node (node (lf 25839664226315) (lf 11584834534455803985946) (lf 139103322218701) (lf 3342697)) (node (lf 118209782161559) (lf 99135754527527676485877768) (lf 15772442827) (lf 136349643374616)) (node (lf 86441664369572614550798350) (lf 12396576851988690042896) (lf 1794235) (lf 827438)) (node (lf 102816619602099) (lf 53332287348809) (lf 3506479) (lf 15369715802)))) (node (node (node (node (lf 1204363) (lf 138554169589866) (lf 1204363) (lf 1204363)) (lf 16443187381) (lf 123709622493337) (lf 3293509)) (node (lf 1543675923) (lf 4228243487) (lf 106390194929471084095537184) (lf 3375485)) (node (lf 972878684850651272) (lf 129206509478091) (lf 134706483585203) (lf 100066161770526)) (node (lf 319523) (lf 133605092909203) (lf 909375) (lf 13087752250))) (node (node (lf 13355901063) (lf 101717107957911) (lf 12765570287955625000986) (lf 3277139)) (node (lf 1220629) (lf 1679561) (lf 1876195) (lf 376848)) (node (lf 87421711769739) (lf 14832771277) (lf 9298262528114529304756) (lf 12214255651)) (node (lf 12282290311) (lf 14832836821) (lf 3383707) (lf 14631329882))) (node (node (lf 10403045515) (lf 12416639129) (lf 68725718605853) (lf 3408225)) (node (lf 30238650327059) (lf 14430052551) (lf 1908937) (lf 10939990040)) (node (lf 103914386186389) (lf 114912858267791) (lf 136905574121656) (lf 1982627)) (node (lf 11068532865973856059404) (lf 103367511432038389123694614) (lf 3522847) (lf 136353267253326))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 9298167940976811344028) (lf 3506539)) (node (lf 100615985488007) (lf 13490512009) (lf 68726792478765) (lf 10469359644)) (node (lf 87421510402190) (lf 14027448521) (lf 14020102025498824900668) (lf 16643981358)) (node (lf 133602945163411) (lf 66526426882073) (lf 3309875) (lf 138553095848026)))) (node (node (node (lf 1597587) (lf 1499191) (lf 136904298930329) (lf 3424585)) (node (lf 3422773267) (lf 614467) (lf 123709823844560) (lf 3539325)) (node (lf 32437539397651) (lf 129206509461643) (lf 1099011914909499570) (lf 113260301500446)) (node (lf 1368227) (lf 8929206034056095482002) (lf 8658067553) (lf 123157785346106))) (node (node (lf 22541666230281) (lf 101167352135846) (lf 121510733439131) (lf 3408215)) (node (lf 10182981059645553156114) (lf 1876173) (lf 15638225095) (lf 13825064976)) (node (lf 102814874558603) (lf 15906480269) (lf 7986667575) (lf 1597603)) (node (lf 32438747504683) (lf 14832803989) (lf 3375385) (lf 15705071722))) (node (node (lf 13624369291) (lf 16711622837) (lf 123709890978005) (lf 3514795)) (node (lf 87421443301523) (lf 14430036103) (lf 61030211084331) (lf 13087473688)) (node (lf 990878240020267148) (lf 113813011087502) (lf 2072811) (lf 12214255662)) (node (lf 11142328850567594852366) (lf 118761685926086) (lf 3227941) (lf 14362124374))) (node (node (lf 25840603750407) (lf 68723570860061) (lf 6510338135) (lf 3285391)) (node (lf 6715326495144419672198) (lf 15638143177) (lf 16980484301) (lf 113260167282716)) (node (lf 87421510402190) (lf 1008921229322191048) (lf 16980484285) (lf 13087719478)) (node (lf 1482805) (lf 53332287234073) (lf 3522871) (lf 136354475212896)))) (node (node (node (lf 2617368583) (lf 65424633258023) (lf 9150562459341049888920) (lf 3342667)) (node (lf 10403094675) (lf 1663171) (lf 1859683) (lf 3441023)) (node (lf 32437673615379) (lf 7315497035) (lf 13724918087123332661300) (lf 10604027934)) (node (lf 434217) (lf 7852433491) (lf 3195139) (lf 16241868858))) (node (node (lf 1138699) (lf 1515577) (lf 990912328639266970) (lf 3359067)) (node (lf 117108525703317) (lf 47834058006599) (lf 15571108038) (lf 827408)) (node (lf 102815008776331) (lf 44535523139599) (lf 66528306077753) (lf 14362632278)) (node (lf 58827026554891) (lf 48934106587207) (lf 3391773) (lf 16913031292))) (node (node (lf 112710479093899) (lf 33539064487979) (lf 121510733455517) (lf 3309923)) (node (lf 100615985504407) (lf 5973286983) (lf 13355938164705535475754) (lf 123155503644696)) (node (lf 1302559) (lf 53331750412361) (lf 1990875) (lf 13825065006)) (node (lf 32439284441139) (lf 118211594469526) (lf 3359023) (lf 136353804124246))) (node (node (lf 113810124955787) (lf 16980091061) (lf 6376087631) (lf 3252619)) (node (lf 13745439023113) (lf 50033081294923) (lf 7449731119) (lf 15369207836)) (node (lf 18144022437905) (lf 12470386349580669698066) (lf 1056887) (lf 123157516910646)) (node (lf 7852236853) (lf 119311441764505) (lf 3506491) (lf 1982565))))) (node (node (node (node (node (lf 1204359) (lf 16913309820) (lf 1204359) (lf 1204359)) (lf 16443154611) (lf 119311441666201) (lf 3195205)) (node (lf 10035389081661512728588) (lf 4228341791) (lf 1843297) (lf 3539321)) (node (lf 972878684850667668) (lf 99739700883462732043010058) (lf 16443662547) (lf 10603487262)) (node (lf 53328528777233) (lf 133605361361107) (lf 974943) (lf 136351656640566))) (node (node (lf 11208351879) (lf 93696104730989123407757334) (lf 51133398278171) (lf 3539279)) (node (lf 12013756563) (lf 1646787) (lf 860261) (lf 10469212176)) (node (lf 50031738707987) (lf 14832738507) (lf 134706483601589) (lf 138549069316126)) (node (lf 1368103) (lf 14832804051) (lf 3482023) (lf 14362001475))) (node (node (lf 5033385995) (lf 12416639157) (lf 53332555816989) (lf 3539291)) (node (lf 30238650343447) (lf 118211393167559) (lf 66527500509225) (lf 16912449552)) (node (lf 33537319477275) (lf 100949364644900102929465358) (lf 136905641238745) (lf 15704342563)) (node (lf 3020251149) (lf 103367511432038939215151174) (lf 3440927) (lf 15369617486))) (node (node (lf 43431850270731) (lf 11584834533905444192282) (lf 123709890863261) (lf 3359083)) (node (lf 100615985488019) (lf 14027399367) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 86441664369572614550765582) (lf 123709085573325) (lf 1135040162709586106) (lf 1876014)) (node (lf 100617462112403) (lf 66526963769431) (lf 3522863) (lf 128657491050586)))) (node (node (node (node (lf 1335435) (lf 16644980856) (lf 1335435) (lf 1335435)) (lf 12685058197) (lf 136903762026649) (lf 3342661)) (node (lf 3422724115) (lf 1548473) (lf 106390194929471084095471648) (lf 3391869)) (node (lf 1269787) (lf 113813212455051) (lf 16309313747) (lf 102265185058846)) (node (lf 352291) (lf 8043744303020015894674) (lf 778303) (lf 113262180548666))) (node (node (lf 13356032135) (lf 101717107859607) (lf 12765570287955624935450) (lf 3293523)) (node (lf 15944596496403) (lf 1745097) (lf 1908965) (lf 12214255632)) (node (lf 102815008792731) (lf 14027432077) (lf 9298276040562678857908) (lf 12215148598)) (node (lf 100066766635142) (lf 16443449557) (lf 3522833) (lf 15033983072))) (node (node (lf 11476787339) (lf 16711622839) (lf 68725987057749) (lf 3440993)) (node (lf 30238650327047) (lf 14430101703) (lf 16712016073) (lf 10200924184)) (node (lf 121508719730843) (lf 114363102478534) (lf 136905573990584) (lf 16644333688)) (node (lf 61026049810471) (lf 119311441748119) (lf 3244321) (lf 138552290541646))) (node (node (lf 43433863553039) (lf 1548349) (lf 9298167940976811278492) (lf 3244397)) (node (lf 118208171532423) (lf 14564335817) (lf 13429720636300764741676) (lf 100066027552796)) (node (lf 10671571094) (lf 15101206735) (lf 14020102025498824769596) (lf 16912449582)) (node (lf 6863008549520194945170) (lf 66526963769429) (lf 3326259) (lf 15369764960)))) (node (node (node (lf 873787397950750854) (lf 31339772796951) (lf 9150593986187843240136) (lf 3457353)) (node (lf 5570256915) (lf 680003) (lf 15101296856) (lf 3359103)) (node (lf 50029725442067) (lf 8634058123378647646346) (lf 2007157) (lf 117658348077086)) (node (lf 1400995) (lf 1744981) (lf 8658034785) (lf 12483076154))) (node (node (lf 40133852274697) (lf 101167352135830) (lf 14832853195) (lf 3424599)) (node (lf 99516071190675) (lf 1876181) (lf 15638225063) (lf 14362001424)) (node (lf 120407060603019) (lf 1695823) (lf 2039929) (lf 13825064995)) (node (lf 58827026571307) (lf 16443416725) (lf 3424537) (lf 1982531))) (node (node (lf 15944059559947) (lf 16711622809) (lf 123709890977997) (lf 3539297)) (node (lf 100615582834835) (lf 7896134315035445444742) (lf 59930564976683) (lf 113259898847256)) (node (lf 990895282651873428) (lf 1712209) (lf 2072795) (lf 12482723886)) (node (lf 11142328850567594819598) (lf 118761685926038) (lf 3309861) (lf 15369683030))) (node (node (lf 43432789794823) (lf 12685107381) (lf 6510338127) (lf 3482023)) (node (lf 7896026202252887867526) (lf 14564270217) (lf 1135037413930598604) (lf 117658213859356)) (node (lf 18144022470681) (lf 1728595) (lf 16980353213) (lf 113261912113206)) (node (lf 4094074931) (lf 66526963769369) (lf 3359035) (lf 138553498501216)))) (node (node (node (lf 4764852231) (lf 65424633258007) (lf 9150593986187843141784) (lf 3359055)) (node (lf 12013707411) (lf 1728707) (lf 1594329250314862626) (lf 3473791)) (node (lf 50029859659795) (lf 7315529805) (lf 13724936101521842143284) (lf 15369224222)) (node (lf 10773348927599370633250) (lf 5704933397) (lf 3260675) (lf 136351925076026))) (node (node (lf 1006739467) (lf 31339772813337) (lf 1810525) (lf 3391835)) (node (lf 117110136348821) (lf 47833655336967) (lf 15571108006) (lf 1875984)) (node (lf 120407194820747) (lf 61028331806791) (lf 113643749955258445950943320) (lf 14630469667)) (node (lf 58827831861259) (lf 65426915254355) (lf 3490077) (lf 117661569302606))) (node (node (lf 13691363466) (lf 32439015923739) (lf 121510733389981) (lf 3342691)) (node (lf 118208171548823) (lf 7047028807) (lf 13355938164705535279146) (lf 15369175064)) (node (lf 18144022454287) (lf 44535523123217) (lf 1990843) (lf 14362001454)) (node (lf 32439284424723) (lf 1777753) (lf 3408175) (lf 138552827412566))) (node (node (lf 113810124955783) (lf 16980091037) (lf 6376087583) (lf 3375481)) (node (lf 84628054144109948558278664) (lf 58829979623499) (lf 1941713) (lf 128653330300956)) (node (lf 53328528793625) (lf 12470404363979179180050) (lf 1056879) (lf 12214640694)) (node (lf 7852171285) (lf 123709622509769) (lf 3522875) (lf 1982693))))) (node (node (node (node (node (lf 1335431) (lf 16242262122) (lf 1335431) (lf 1335431)) (lf 12685090997) (lf 136903762043033) (lf 3227973)) (node (lf 10035389081661512728584) (lf 4228309039) (lf 106390194929471084095537232) (lf 3187075)) (node (lf 7969822186296669536392) (lf 99740291179273090748661770) (lf 16443662515) (lf 10940039198)) (node (lf 53328528744465) (lf 133605361377491) (lf 974911) (lf 138550679928886))) (node (node (lf 13355835527) (lf 93696104730988573316399126) (lf 51133398212635) (lf 3244369)) (node (lf 14161240211) (lf 1679555) (lf 893029) (lf 10603446288)) (node (lf 50031738707979) (lf 15906480331) (lf 139104933028021) (lf 376867)) (node (lf 30239724216359) (lf 16443416787) (lf 3514795) (lf 14362894422))) (node (node (lf 9597722763) (lf 101717107974297) (lf 68725718605909) (lf 3318163)) (node (lf 47830836387863) (lf 13893181639) (lf 1621353596925313064) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 100949364644900102929432590) (lf 136904835801273) (lf 15704809578)) (node (lf 7315234859) (lf 103367511432038939215151126) (lf 3473695) (lf 128656685744206))) (node (node (lf 25839664226311) (lf 103916399648923) (lf 139103322218653) (lf 3391851)) (node (lf 118208171532435) (lf 14564270279) (lf 1941613) (lf 86871887822876)) (node (lf 86441664369572064459407374) (lf 14027448525) (lf 68726792364093) (lf 15704342574)) (node (lf 133602945179827) (lf 53332287348761) (lf 3162419) (lf 16242131034)))) (node (node (node (node (lf 1597579) (lf 16913416316) (lf 1597579) (lf 1597579)) (lf 16443220149) (lf 136904298930377) (lf 3162439)) (node (lf 3422740499) (lf 1540280) (lf 106390194929471083827036192) (lf 3416479)) (node (lf 32437673631771) (lf 129207314800843) (lf 16309313715) (lf 10603749406)) (node (lf 417827) (lf 8929188018558074372242) (lf 14093888997944969642046) (lf 117660227125306))) (node (node (lf 13745036271623) (lf 100617327796375) (lf 12765570287405265141786) (lf 3342675)) (node (lf 29139004497941) (lf 1876169) (lf 1941733) (lf 12482723856)) (node (lf 120407194837147) (lf 15906611405) (lf 8121147479) (lf 12482723875)) (node (lf 10920940896786378440712) (lf 14564368533) (lf 3178773) (lf 1876163))) (node (node (lf 13624270987) (lf 136901614297241) (lf 68725987057741) (lf 3473761)) (node (lf 47830836371463) (lf 118211393151111) (lf 1925227) (lf 100065759117336)) (node (lf 121508719730837) (lf 114363102478478) (lf 136904768684216) (lf 16912449571)) (node (lf 61026049810447) (lf 119311441649815) (lf 3178789) (lf 119861129461846))) (node (node (lf 25840603750411) (lf 68723570860085) (lf 9298154428528259072156) (lf 3260781)) (node (lf 118209782210711) (lf 15638077641) (lf 16980484331) (lf 102265050841116)) (node (lf 10671571086) (lf 15101206733) (lf 14020102025498287898684) (lf 102266795671606)) (node (lf 8929043885775664726162) (lf 53332287332377) (lf 3359031) (lf 128657893703776)))) (node (node (node (lf 4764803079) (lf 31339772698647) (lf 8265118743802991411352) (lf 3162443)) (node (lf 5570453523) (lf 811075) (lf 15101296848) (lf 3383707)) (node (lf 50029725442059) (lf 1679437) (lf 68727597867093) (lf 119857371365406)) (node (lf 1466531) (lf 5973385299) (lf 3162371) (lf 15369453626))) (node (node (lf 40134926016521) (lf 101167352037526) (lf 14832853147) (lf 3490135)) (node (lf 99516339626131) (lf 1026937276964864194) (lf 15637995687) (lf 14630469648)) (node (lf 102815008776339) (lf 44535523139655) (lf 66528440393817) (lf 13825761358)) (node (lf 32438747488267) (lf 9003002018649834406036) (lf 3490073) (lf 1982659))) (node (node (lf 24740957921293) (lf 1116994424628740248) (lf 139103322218715) (lf 3162467)) (node (lf 118207768879251) (lf 1646665) (lf 61030076604459) (lf 117657945423896)) (node (lf 990895282651873420) (lf 53331750412365) (lf 2072763) (lf 548910)) (node (lf 91277957943849737030778894) (lf 972895731106496662) (lf 3375401) (lf 128657222615126))) (node (node (lf 43433863536647) (lf 12685107357) (lf 6510338079) (lf 3309941)) (node (lf 7896026205551422750854) (lf 15638012041) (lf 7449960527) (lf 119857237147676)) (node (lf 18144022470673) (lf 50033618231379) (lf 139104664395965) (lf 117659958689846)) (node (lf 3557187605) (lf 123709622509781) (lf 3391803) (lf 15704342629)))) (node (node (node (lf 9597689991) (lf 65424633159703) (lf 9150593986187708924056) (lf 3408207)) (node (lf 10403111059) (lf 1859779) (lf 16309379299) (lf 3506559)) (node (lf 32437673615371) (lf 5436448781) (lf 139104933028083) (lf 128653464518686)) (node (lf 1482915) (lf 7852466261) (lf 3293443) (lf 138550948364346))) (node (node (lf 1812062219) (lf 66524279136297) (lf 53332555817045) (lf 3440987)) (node (lf 954862087250813074) (lf 47834057990151) (lf 15570878630) (lf 15704342544)) (node (lf 120409073901723) (lf 44535523106831) (lf 113643749955258445950943288) (lf 14631067738)) (node (lf 102266058326154) (lf 48934106587159) (lf 3522845) (lf 119860592590926))) (node (node (lf 1171471) (lf 11584834534455804051498) (lf 139103322218709) (lf 3178857)) (node (lf 100615582834823) (lf 5973352521) (lf 13355938164155175485482) (lf 128653061865496)) (node (lf 17044242358287) (lf 53331750412305) (lf 1925339) (lf 14630469678)) (node (lf 11289650596080848748562) (lf 53332287348821) (lf 3440943) (lf 123159932829786))) (node (node (lf 86871016292486) (lf 1135011022429913244) (lf 6376054863) (lf 3408249)) (node (lf 84628054252200188107210772) (lf 58829979639883) (lf 1908945) (lf 16241623068)) (node (lf 53328528793617) (lf 120410953392339) (lf 1056863) (lf 15369420854)) (node (lf 12416622771) (lf 136904298930391) (lf 3350935) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada409c38707a5 0xd541a7481585da 0x170634b85c0902f 0x1a0240cc6830bbd) (w 0x48c3c9481b8d06 0x207e24f84ba903b 0x176a410c405056d 0x1a0c32645db8d2e)) (q (w 0x170432446818d02 0x163a412c1651047 0x19f22d5c5ab0d2a 0x1a5c34a48278d2e) (w 0x20a62c786490d2b 0x1a5c2fa482b891e 0x19f2416c6490beb 0x209c2f746958d2a))) (q (q (w 0x20be0118350904f 0xd44418c3231029 0x20d618682b69067 0x163a41bc5a90b95) (w 0x16a435048398d3e 0x171a2e5c5cb0b1e 0xd4241dc5e10cea 0x11cc3e7483d8572)) (q (w 0x11e43ef483f88e2 0x58a41fc83f0fa2 0x14bc3ae48418246 0x14cc3c248438ed6) (w 0x14c43bb48458a5e 0xd4a423c8450fb6 0x11dc38b48339066 0x11f438c484988e2)))) (q (q (q (w 0x74a424c8490fbe 0x1c24386884b8372 0x179e34385e6909b 0x213e0ce81df0b9e) (w 0x21461b3830d0699 0x15aa429c20b0a59 0x15ae2c8851904de 0x215617282ed07b1)) (q (w 0x59242bc83b02c5 0x2166144817d018a 0x140242dc1ff03d9 0x104424c44ef89de) (w 0x1a34347864a90bb 0x21861b6849890bf 0x5b2431c0dd02e1 0x1c243ae886581ba))) (q (q (w 0x1e9c39d801490cf 0x21ae329865090d3 0x1a74310c6750c41 0x21be1b8849890db) (w 0x178c311c6530c45 0x168e2d185f090e3 0x1c5a439c8230919 0xa04386487588f2)) (q (w 0x18ee34b863a90ef 0x169c2fd48798c92 0x21f634785f690f7 0x21ec321487f8b86) (w 0x1eac39f801490f7 0x220631d868a8e7f 0x220e3a887bb0029 0x22163a087ad0029))))) (q (q (q (q (w 0x1cc63c587310029 0xada443c27f051d 0x118c22f888986d2 0xd32445c4950932) (w 0x1154444488d859a 0x1a6e34d858e9113 0xadc2318365092d 0x223e44584110816)) (q (w 0x117e231845f056d 0x1f3a410c3fb1041 0x1efa448c47b08fe 0x1782449c73f00f6) (w 0x1ec3e045a58b4a 0xd9415b45e1910a 0x1c4c24087bc912b 0x120c23f8714912f))) (q (q (w 0x11e43f14897912e 0x1d0c00a48998faa 0x17ba44dc2b70e87 0x1a0c31a45ef8d2e) (w 0xf2444ec5c50c6b 0x18c634b8630913f 0x22863ee852f1021 0x1dd2451c5a30b89)) (q (w 0x1c52452c7cb0a62 0x52453c70b0a66 0x40a396c7730e5a 0x1792454c24b01b6) (w 0x22ae0ea85e58b52 0x1dec3bb83e50f09 0x22be3188648915b 0x1722346c68f0d19)))) (q (q (q (w 0x194424645c98b4e 0x1ec0b745a78b4e 0x68a458c13b0ca3 0xa8a39dc7d50e76) (w 0x1d440d148b38c06 0x14bc3ce4751900a 0x14bc39148058f1e 0x104c42348b58e2a)) (q (w 0x14c439148b78802 0x34c0b648b98e16 0x1c6245ec1371177 0x192245fc48108e6) (w 0x65c11c48c18bb6 0xa741ed48c38326 0x14c43f948c58532 0x4e40b648c78ef6))) (q (q (w 0x187634b861c9193 0xdc422f48cb8c92 0x233e347863c919b 0x1c92468c5910e49) (w 0xd42469c71d119a 0x1f1422f48d5859a 0x235e1b683710f46 0x1dcc3bf88cd0f0d)) (q (w 0x236631085c6919b 0x16443f948db868e 0x20642f848dd8b26 0xecc0a780c08be3) (w 0x13c03f414f841a 0x1f5240cc351069a 0xada46fc71d0902 0x125c1a6829b064a)))))) (q (q (q (q (q (w 0x238e44f816491c3 0x53a472c36511c1 0x42424a814f8132 0xa143aa48e78216) (w 0xa0c38648e98e12 0x302474c8e90516 0xebc106809b0296 0x36c45488e702da)) (q (w 0x1c22473c24b051e 0x1c52475c75b0906 0x11f43e7487590ea 0x1e9a43ac8750902) (w 0x1c7a476c7110902 0x1c82477c71309ee 0x1d6400a48f18aba 0x230c00a47298e52))) (q (q (w 0x1cdc00a48c3918a 0x11dc38a47378f46 0x30245fc8bf0fa2 0x11dc3f640c18406) (w 0x11dc38348f38e3a 0x20ec0b247418e82 0x7c247ac28b03aa 0x1a7a47bc2050a0e)) (q (w 0x172c0b2469f8ca6 0x12b4258854a8b97 0x1d741f2876a91f3 0x1d8427c87ee91f7) (w 0x1fd422587de91fb 0x1a5c33248ff8df2 0x1a5e16883508ccb 0x240613981b904c5)))) (q (q (q (w 0xd42481c67d0a85 0x12bc27a490586aa 0x15a4346867e920f 0x11ec3ef453f8a7e) (w 0x1a1c2cb49098f82 0x67400085cf1217 0x6d60da81bb121b 0xe20ddc3f50a81)) (q (w 0x165c00042f585ea 0xac1a845978b32 0x89441385428b33 0x243e34785dc904f) (w 0x6e43b545f78bee 0x11d43e449118f3a 0x11d43df49138fe2 0xada484c90908e2))) (q (q (w 0x16a42fe491586d6 0x6ee12081ba8b53 0x150a2fec07d02e1 0x11dc38946818d02) (w 0x120c38c491788ea 0x1b6a48bc9170f82 0x1c2a48cc6c908ee 0x5ba48dc77b08ee)) (q (w 0xd32028c051009a 0x28c0b6491d86d6 0x221423b8710923f 0x19a23a0c741002a) (w 0x1a3c33349218cea 0x24961b583509247 0x1402493c5a904bd 0x243c33349298996))))) (q (q (q (q (w 0x162426f81d30ccf 0x11c4449490f8b1a 0x242419a807d0bc2 0x24ae27385008bc3) (w 0x18a630186870c51 0x222230bc6870c2d 0xdb4249488988a6 0x24be03e8728925b)) (q (w 0x892498c4c30a85 0xb341a94933834a 0x24de22a82b6926b 0xf5449cc3ab056d) (w 0xd3249dc32b10aa 0xff415b493d858a 0xb3c1ed493f87ee 0x8942f881d09283))) (q (q (w 0x250e20782b68be3 0x14aa4a2c3a5056d 0x251e2a4854f0416 0x22524a4c453126d) (w 0xdb41a6489586d2 0x17e42d281d29297 0x1cfc23c8868929b 0x1b4c3658014929f)) (q (w 0x1f1423d87e28d97 0x4485860292a3 0xd401786038546 0x3fc08080b1015a) (w 0x80414740b18302 0x76c0ee890c9217 0x15dc107852c92a7 0x1f2c23d87e88aef)))) (q (q (q (w 0x1cfc23d873692ab 0x95e12b828e92af 0x1dd24acc371056d 0x1b624adc77908f6) (w 0x12524aec6d508f6 0x106c4afc4990656 0x1ef24b0c2ab0562 0x258e44887bf08f2)) (q (w 0x25960b7809f02e1 0x259e3ea847f0f89 0x25a639b847f10d1 0x25ae24b82ed0929) (w 0x25b63d3847f0f45 0x25be3c784790f21 0x25c63e781190de9 0x1d744b9c4790ebd))) (q (q (w 0x1b5c23c86d892eb 0x25e617382d492ef 0x11ae23582b108d9 0xd32236c38707a9) (w 0xb3407b497b861e 0x208c245497d8056 0x6ee29881ba92ff 0x260624080c702c1)) (q (w 0x170a4c1c1e50469 0x1a542a049858d1e 0x20a424546958b1e 0x261e46786989053) (w 0x4024c4c58f0852 0x12fa019c0330486 0x592121c2ef05ca 0x13d2451c2231146))))))) (q (q (q (q (q (q (w 0xa140b044f5865e 0x261431e498b8246 0x48c216898b0c7b 0xde41bb8602930b) (w 0x104420582b6931b 0x250e2048942931f 0x10b24c8c36f12b1 0x14024c9c2ff0222)) (q (w 0x19d432044f589ea 0x15641c846698cd2 0x208c24749958abe 0xa140878160932f) (w 0x31c1f3889e9333 0x5dc363499b9302 0xb341ed499d8d46 0x2686221842c933f))) (q (q (w 0x268e1a880251031 0x2696029804b069d 0x269e21588790915 0xc1c2d085ff0c35) (w 0x4bc0b7461b8002 0xf1c44e81649353 0x26ae4cb8160913b 0xa24068889f02c1)) (q (w 0x26b61ad848e913f 0xa3a4d7c3f50915 0x1a7c31b49b184fa 0x163a34fc3c90b1e) (w 0x114441446998d32 0x26d622188289367 0xa8a4dbc277051d 0x194c31b460d8c1a)))) (q (q (q (w 0x344144869e8c6f 0x26e61aa83428d3f 0x9944ddc5a90d41 0x208c0b049bd8b1e) (w 0x17ce30085f29047 0x26fe2c782230d42 0x1baa4e0c0c90482 0xac1ea49c384e6)) (q (w 0xd541a649c587a6 0xd3c013834c938f 0xb3c01183529393 0x9cc13049419282) (w 0x21e643c848c9397 0x4340a281550dd5 0x3440b0414584da 0x182c3238676939b))) (q (q (w 0x1aaa28ec2a30a3a 0x18d41e349cf82fe 0x181c15149d18c9a 0x12f401682d48c0f) (w 0xb4426049d38976 0x275e264854893ab 0x9924ecc6490919 0x48c21649db8246)) (q (w 0xf24457848693bb 0xf6c071841e93bf 0x182c15149e187a6 0x18a631482a28c17) (w 0x163a321c6530c85 0x5142b649bb9376 0x18fc348848b1342 0x9820a2c4430c9a))))) (q (q (q (q (w 0x261c21546919376 0xeac24c49878b1e 0x130c29e49e3892e 0x279e16683d293cb) (w 0x163a4f4c4c90a01 0x1ac0b1486d90da 0x1ac46d816293d7 0x27b6126854c91b7)) (q (w 0x7c2060c09d0181 0x64c0d641f1832e 0xe3614e838c835b 0x1282295c4b10a55) (w 0xa6416a44a18332 0x7be0cb81ee85ab 0x6fa1c8c29d0721 0x6540e041bf832a))) (q (q (w 0xe3e14e838e8383 0x7b21c9c29d0725 0x12c442941ed832e 0x14b6258852c90a7) (w 0x20c218ac29b0629 0x65c42d48318536 0x23de0cb88f690b7 0x24ba2f0c5e11091)) (q (w 0xa644bc492f80f6 0x15de1d8857692f3 0x131a4cac29d1329 0xa4416144c7894a) (w 0xc1e14983068587 0x146a182c2930609 0x63c0f0451b8952 0x77e0c781de83c3)))) (q (q (q (w 0xdf2276c4a709d9 0xa541bd437d852a 0xb0614882c086f7 0x216224ec1910939) (w 0x16540dd485988ee 0x262e23e898a8377 0x234a4d0c4711341 0xa244e648d38e22)) (q (w 0x213e0c7884e939b 0x186a49dc8c51275 0x23a4426461b8526 0x6d60c681b4909b) (w 0x26d2451c2891145 0x11dc4cd49b588e2 0x263614a898c9337 0x26aa4efc47313bd))) (q (q (w 0x11c44d349ab88ee 0x1a7e299869e934f 0x239246dc48311b5 0x14cc4e048e58556) (w 0x51623881449383 0x22cfc59f0001 0x166c00045a18b42 0x62ce80008b37)) (q (w 0x6722cec5cf0339 0x174c0ce45cf8ba2 0x6762ea819c8ba3 0x72a0d7c5d7035d) (w 0x181415141cb8bb2 0xa8e30482a28ba7 0xb8a2eac61505c5 0x1a842c742e38c26)))))) (q (q (q (q (q (w 0x163e34e858e8baf 0x16d22ddc68f0b75 0x1a0c17145b58d06 0x175633a85d485c7) (w 0x16f22dbc6530b6d 0x18042d645bd8ca6 0x16e630085b88b5b 0x195a2dfc6010b7d)) (q (w 0x1a1c30745d98d0e 0x166e344859a8c03 0x174a2e7c6890b9d 0x19ec2e845d38d12) (w 0x181633d86068ba3 0x19ba303c6730cb1 0x19cc00046098ce6 0xa8e33982a28003))) (q (q (w 0x18622d8c6470b61 0x191c316460f8c8e 0x167e323859e8c27 0x17b2305c6470c15) (w 0x17fc2d045ed8bfe 0x64e0c980148b43 0x520cfc19f0029 0x65400a41998332)) (q (w 0x65e0cb8014832b 0x522ffc7070029 0x1ba400a46158e96 0x18b63a680148c33) (w 0x52323c7470029 0x1c0d140158d52 0x3600681a2800f 0x68a008c0110345)))) (q (q (q (w 0xa5c24e41a38e66 0x1ebc3a1449d8946 0x128625584a08947 0x6622bbc4b10aed) (w 0x1ebc0d14199853e 0x17fe38885fe8347 0x186230ac7b70c29 0x1ee431646198de2)) (q (w 0x191e3d986468c5b 0x273200ac6b10029 0xa0c48046538902 0x196623e89848caf) (w 0x266a337c5931369 0x120434f467382fa 0x19ee15988e48ceb 0xd320a2c5930289))) (q (q (w 0x233c30f46838572 0xa0412687528c3f 0x1a2608c89ca8d0f 0x1a3e14080ef0ea5) (w 0x65a34ec5510ed9 0x125a34fc00d000e 0x184c2f546a1887a 0x15b2354c1df06f6)) (q (w 0x1ba621e84651386 0x194a2f5c59f0bd5 0x23640b146538222 0x13c18a47078692) (w 0x1d0e1a8834d0e67 0x14023a3c9e70eb5 0xe044ba474b920e 0xfac366474d870a))))) (q (q (q (q (w 0x263406180db078e 0xaec02f806502e2 0xd0c1a286ab057e 0xa0424c875306aa) (w 0x1d74421869911d2 0x1dac3aa87270ec6 0xd0c1aa84988f5f 0x275c3d783d30572)) (q (w 0x18d4345856f09d2 0x18fc467863b0c42 0x9cc08c842d0c82 0x11841d283b10dd6) (w 0x13dc3aa843d0756 0x220421647af85fe 0x9cc22581190ade 0x236629089d69103))) (q (q (w 0x239615f82bb0c05 0xd0c1a280ad007a 0x16fc31081470292 0x60421686450c82) (w 0x2406139844b0232 0x12c09481ab0325 0x241e0b8816d0472 0x4ac0b7804702a5)) (q (w 0x3ac0728198930b 0x274a483c50f120e 0x125c4c2890709fe 0x22042748900920f) (w 0xd5435589070dd6 0x23a414084970ea6 0x1c9c3ab87630eb2 0x15743aa85510eda)))) (q (q (q (w 0x1d7c3ad82ff09ee 0x1d742ac87670ab6 0x10bc224898c9203 0x1c240b7810d085a) (w 0xaec02f806b00ca 0xd0c1a286ab057e 0x1c9c3b1849706aa 0x1a6441c88cf0c46)) (q (w 0x1d7442186cd1202 0xfdc1d7840b1286 0x13dc17f87af092a 0xe542ac87670eb6) (w 0x1db43ac8765056e 0x156c3af855d0aa2 0x10be1b6849680cb 0xadc03288610756))) (q (q (w 0x1d1a032c7590eca 0x1d344ba847b07ee 0xadc2ad875f00ca 0x264a032c7590eca) (w 0x28c1c644498896 0x26410680be8e8f 0x1d360b6815302ae 0x1d6a3d7c04d0381)) (q (w 0x240617c82ff111a 0x241e00880070e51 0xa3c128899b801a 0x69425f49b58eca) (w 0x272e15c89c38986 0x5024e6c2bb1319 0xdbc03249ef800a 0x272401c88e693e3)))))))) (q (q (q (q (q (q (q (w 0xbfc480875b12c2 0xcac19285590ece 0x3bc06d896093e7 0x8ec49884f493eb) (w 0x7ac31f82351036 0xcac4f98141085a 0x10843b2843d08ca 0x161c3b585510ab2)) (q (w 0x5c4025895f07ba 0x1d4c4fa816d021a 0x23a403287550502 0xdbc24b49318aba) (w 0x40a498c0651262 0x80410685130e8e 0x15dc146803904fe 0x272427a89b50966))) (q (q (w 0x24043ad8961069a 0x1084158876505fe 0xcac19285590ece 0x15442ae806508ca) (w 0x213c0d281ae9203 0x30c04780fb0472 0x1b340c080b1028e 0x210c29c87530802)) (q (w 0x146435586990a62 0x130c26981bd03b2 0x13d413182610dd2 0x16e42df85a90d16) (w 0x13ac32288cf0c76 0x1d944808881085a 0xc5c39387570ec6 0x24c43b585590ece)))) (q (q (q (w 0x9cc08c832b087a 0x15743aa84650dd6 0x257c1ee85510eda 0x27c424b40fb80ca) (w 0x39411a40fb81f6 0x132427a41af83d6 0x1d94269c497037b 0x15642a880fb13e2)) (q (w 0x14e61ba83c681f7 0x3ec374c55b0ebd 0x39c1c583da81f7 0xd941668351125e) (w 0x11ec23e875b0e12 0xf6a427c75f12ea 0x156c427488185a6 0x2362032c06501f6))) (q (q (w 0x16443b580fb8812 0x1d643b282b70d3a 0x6f43b5469d80ca 0x1d6422f876d0b22) (w 0x1a741b785590eca 0x1a741b7849700ca 0x20e42e4816080cb 0x213e0bb88da8d3b)) (q (w 0x1da2480c23b051d 0x94c4cd493180ca 0x18f421549758eca 0x1d5434788e88c7b) (w 0x1a1e34387548d1f 0x272607580e50e51 0xfac063817b1139 0x198e2d08662913b))))) (q (q (q (q (w 0x27c6276860b0ce1 0x173c330c661098d 0x27ce02787288b9f 0x20f61e4805f1079) (w 0x241a4fac31b0c35 0x241e3b2828f04f2 0x10aa4fbc37507a9 0xa3a4fcc1110896)) (q (w 0x9c1ed49fb8496 0x14f4261850093fb 0x266e3b2899a93ff 0x18a41bd4a0184f6) (w 0x13dc17f89888c53 0x10a419b84869313 0x18d4467886b078a 0xcde34d86991072))) (q (q (w 0x192c1e2833d090d 0xcf631f88cf0c6a 0xd0424388af0789 0xcdc19e84290672) (w 0xb0e00e82c2866f 0xf5219cc35f0d55 0x574384433d81ba 0x10b41a2848d067a)) (q (w 0x233c311886b06ea 0xbfc34c88391312 0xd1416183428683 0x280e2a887688587) (w 0xdd41e94a058eda 0x13b2503c4290572 0x132c25d466d8cda 0x130c4954a098596)))) (q (q (q (w 0xdea505c53d0ad2 0xa8c384811d0c56 0x233c1ab833d085a 0x262434c834106ea) (w 0x1d5c3b184f705fe 0x283604a837a8683 0x1402507c5590ed1 0x1d9a508c2e905ca)) (q (w 0xf741a08a138ab2 0x23ec1f683e507e2 0x1dac1fa86cd0ed2 0xdec309865a8683) (w 0x10a426c8095093a 0x1a2c31d86651342 0x28342144a158ad2 0xce41614a0d9342))) (q (q (w 0x18ac50686410c42 0x13a42e982a30c22 0xbfc3ab8763142a 0x190612582348547) (w 0x15643b382a31409 0xfc41a085830a6e 0x1dac3b483ed07ca 0x15a4279876c8683)) (q (w 0x1d641ca839b056e 0x18a450484e70eca 0x25424d835b06ae 0x21ac21684d9090e) (w 0x20e446789230d1a 0x13dc17f89890d32 0x1d8c2738a0f0ece 0x27fa26cc3b90eae)))))) (q (q (q (q (q (w 0xd6c1ab86290736 0x10b4243809506aa 0x20e440d88cf10d6 0xbfc4c4869b0d32) (w 0x1364507876709ee 0x1dac3ab87630772 0x641a444d98682 0x137a279c2bf0792)) (q (w 0x165c0218537893a 0x182c459865b09e6 0x10b4243835b06ae 0x233c491862310d6) (w 0x1a6c34c88390c6a 0x283c3b384f705fe 0x1d7419b837906ee 0x1c9c3ab876309b2))) (q (q (w 0xa8416144d98682 0x166c315861106f6 0xfc00e80950002 0xd0c1a2842d0852) (w 0x121c324861d0c76 0x1d9c17f801d8672 0x13642c1852f0ab2 0x1dac39387570682)) (q (w 0x110c50242a18ed2 0x15543af42a18542 0xce62ad87688587 0xa8615083418ebe) (w 0x3226cc1e71335 0x3c4440459b84f2 0x220616583d28c23 0x27fe2b6885f0915)))) (q (q (q (w 0x12f2083c0c1020d 0x122a502c4c105d2 0x83c29649d193a2 0x285616983d8941b) (w 0x13ba50bc20103dd 0x582277c2ed05e6 0x35c394487390e6 0x29411a40e181c2)) (q (w 0x286e4c884969433 0x283c50ec4cb0e95 0xaac3b287591322 0x1d843b48065055a) (w 0x9b42b642a18542 0x4240a7810a943f 0xfdc24a414f851e 0xdc44984a219436))) (q (q (w 0x28761558a1c9447 0x282a512c0c313ed 0x2632505c68d1036 0x18f40b04a27822e) (w 0xa8650182a08c7b 0x117622e845b056d 0x1aaa514c1850d55 0x28b63668a2b830e)) (q (w 0x169c41c486790ce 0x217e42f856e8b4f 0x28be2288273091a 0x5ba3a6c3a90e99) (w 0xb40d64a3180be 0x7c2519c4bd0976 0x28d611c823703fe 0x20c251bc0eb0356))))) (q (q (q (q (w 0xfe415b4a398746 0x3c450a44038806 0x12ec17389d29477 0x275c1d8894693a7) (w 0xcac40a49478992 0x13c428048158756 0x28fe12a854e947b 0x290629382490a95)) (q (w 0x24c2521c2490a99 0x264451e4a45855a 0x290e2918a42947b 0x28ca523c4c90541) (w 0x29262a7824d093e 0x292e17382f3103d 0x72526c3cd0469 0x762c187270eae))) (q (q (w 0xf743b382ff0772 0x9342a54a4f8886 0x294615087690a06 0x1d4a529c2ed1439) (w 0x291c4e9853314a2 0x283c3b68a4f0eba 0x280c3ac83350ec2 0x1d9c17f801c949f)) (q (w 0xa8a00ec76d0886 0xa8e22183f307de 0x7415182550d99 0x14542a783b90b06) (w 0x1d9c3b68a470a92 0x9342a7401d8542 0x1d4c26482a10547 0xa8400e875d0a66)))) (q (q (q (w 0x294628f89d6803b 0xa843b48a4f003a 0x1da43748a0f0ec2 0x26840868866803b) (w 0x20e4337864302fa 0x15643b384f705fe 0xa841dc84070d9a 0xf7400e87610ed2)) (q (w 0x10c32d853690cf 0xd6c1ab898d0c16 0x248c24384f31342 0x192431186370c86) (w 0xbfc2d588390d32 0xddc507876709ee 0x110c433875d066e 0x1d8439387570ec6))) (q (q (w 0x1db437483dd003a 0x10e3b485510ed2 0x121c2b483551255 0xcde22186490d16) (w 0x16ac279c4f71425 0x13244eb8515066e 0x10c00e87690542 0xb6c1a145378ec2)) (q (w 0xe5c04a862906b6 0xbfc4c484e91342 0x14542b485590ece 0x1a2c31186430a92) (w 0x1d5c3b185ab1072 0x10c00e82a10ed2 0x291c29b87610886 0x2563b6876909e6))))))) (q (q (q (q (q (q (w 0xb6e02185490541 0xcdc28083bb1371 0x110c345856909ce 0x283c3b382ff1312) (w 0x20e431182db0a2a 0x1d84221801d0b56 0x29243b3401d948e 0x254523801d09ee)) (q (w 0x1db402182a10ed2 0x10c52887690dd2 0x266a00ec2a10ed2 0x13342a480438a46) (w 0x743b48065081e 0xbe4341401d8542 0x18c431d83c50852 0xa865168760812b))) (q (q (w 0x12ea16dc129125d 0x14a42a643bb859a 0xb3c41783d889e7 0x22cc30b8306859f) (w 0xb3c4f983508a6f 0xf62341c2cd111a 0x279c16686830146 0x206c4f283368d07)) (q (w 0x193219bc69b0b56 0x6b2374c64b1416 0x934147482f804a 0x182c33b851a90cf) (w 0x19de19289388c17 0x150a495c4c3097d 0x30c29c49399386 0x20e4321842c8a73)))) (q (q (q (w 0x26e602f834e931b 0x7ee0fd839f0c15 0xf521cfc313069d 0x15a24e1c38b01d2) (w 0x14020fdc56f03f6 0xd9c264888d064e 0x1ec420870893cb 0xc36186834f00be)) (q (w 0x1d943ac89e50805 0x26d24f9c01d0eb6 0x14842b6841704da 0x1a34126854b0a2a) (w 0x13243b0848b0c96 0x93c021854a9417 0x15645298a0b0542 0x1d7429987530992))) (q (q (w 0x93e3b4876d13e6 0xae411d8933097d 0x32429083c90a96 0x24ce3ae86cd082e) (w 0x152c4da8515143d 0x18c4346893304aa 0x192432587530be6 0x1d842458a0b0caa)) (q (w 0x25d448349338992 0xc9c384834f00f6 0xadc1b38501139e 0x28a437582a1081a) (w 0x1d642ac8a531266 0x27cc00e875b0eca 0x1d843b4876d049e 0x34c366424f8992))))) (q (q (q (q (w 0xd32150c187125e 0xd9c48a440d8616 0x24ce1b5893c922b 0x275a49ec38b07a9) (w 0x1da412780438086 0x1dac1ee8042849f 0x15443b58769049e 0x9426040438ed2)) (q (w 0x267c1c5850d0e52 0xb34419885101c2 0x107c15887650eb2 0x743ad82ab0562) (w 0x3863b480430a6a 0xb34446873306a1 0x156c2ac80e1049f 0x38600e875b0ed2))) (q (q (w 0x14c412089390449 0x262c38480ef0ea6 0x1d7c166899f0186 0x1d6c2ae855b0eaa) (w 0x17cc40d8a2b003a 0x19343668381106e 0x121c41082b70caa 0x3841aa836706d6)) (q (w 0x1da43b087650eb2 0xf74021801d0eb6 0xaac158841481c3 0x5c416d816c8e67) (w 0x13643a980d10e12 0x1a241e486eb0186 0xb6e0ec85f50c62 0x1bac26c898512f9)))) (q (q (q (w 0x1ca431c85a90d12 0xae406180a10792 0x40a26cc1d905a2 0x8ec26c86398072) (w 0x144c16d867d0a86 0x1d0c15c82d10966 0x743ad874b0986 0x15743aa85590eda)) (q (w 0x5ba16dc55b0ebe 0x24e61a984d980a6 0x364069892f0e52 0x25f6061898b0e12) (w 0x8ec11b81ab0c71 0x19024f9c4c30a86 0x19064f984bb0a1e 0x28ba4f9c0d11315))) (q (q (w 0x4a421686eb09a2 0x5c40b6892f021a 0x1d4c4f98a0b8e12 0x1db44be86411427) (w 0x1d7c2ae875514a6 0x1d6c2ac87670ab6 0x18ec32a8837003a 0x193440d86490b56)) (q (w 0x19061ee8355090e 0x17a4132856b03bd 0x10b400084d709a2 0x210409180cf00c2) (w 0x1d5c1098a0b00c3 0x1db400e875b0e4e 0x18ec32a85a9106e 0x121c325868d0c92)))))) (q (q (q (q (q (w 0x24450980c307ba 0xae44ef83c50186 0x15743aa876d0c82 0x15643b3855b0ebe) (w 0x20dc00e875b0d56 0x16ac31d86310caa 0xf741aa84870c92 0x241c103899a819f)) (q (w 0x1c243758985136a 0x1aac067817f030a 0xeac1d183af05b6 0x294c20a841d075a) (w 0xf743b487610ab2 0x38439988430eba 0x2452067c0430a6a 0x1d644f386830702))) (q (q (w 0xb143a140e18eca 0x74070875a85b7 0x150c11d890681c3 0x140408c84c30dd6) (w 0xd3417c8327085a 0x135e00e875b061a 0x32413689b50d99 0x8e427387530ade)) (q (w 0x144c25984b90a02 0x5b4384456b8186 0x7ac052875313e6 0x156c3af855d0eaa) (w 0x1ca42b586418186 0x135c15c82d10792 0x1d5400e875b061a 0xc362ad875f0aba)))) (q (q (q (w 0x7b426bc279051d 0x30c34482370dd6 0xf2411d81d90c82 0x12dc15c85430a26) (w 0x1d2c3a184c30966 0x1a3440d8515061a 0x20dc2d486310c76 0x1924325864d0dd2)) (q (w 0x743ad848b0caa 0x1d7c2ae87550eda 0x2dc0a8430d8ab6 0x1bac4cd892f04f2) (w 0x43409181190e12 0xd3417c8329085a 0x241c375432986a2 0x150c355823b030a))) (q (q (w 0x18fc280881b0986 0xd344288329064e 0xca629a88fb1086 0x214c2b5c20f051d) (w 0x4a4375452d8a5a 0xd3c0c2892f02da 0x273c19386ab0e12 0xa841a7463f8a02)) (q (w 0x140431f83270d56 0xa3c100899a8543 0xc9c0ff899a864f 0xa8425983278a26) (w 0x273c38482b10a5a 0x15743aa85350652 0x15a2150c55b0ebe 0x206c346814509a2))))) (q (q (q (q (w 0xed419b853d0cfe 0x12cc19385150762 0xadc3a587430986 0x1d943ac830d0542) (w 0x210c3ae801d0eb6 0x15643b3853511f6 0x5162ad875f0eda 0xa863af83290e85)) (q (w 0xd3c384891f125d 0x10ac17c810d0246 0xf1431988cf0852 0x192424582a10572) (w 0x1d7c0a28375012a 0x1d6c2ae855b0eaa 0x23ec421875d003a 0x269a04ac5590a6a))) (q (q (w 0x48c4c580610122 0x9140d7406193e6 0x9449781ad1336 0xd4c26c83148123) (w 0xd9c27f84bf0122 0x156c3af80610e12 0x192c346855d0eaa 0x192431d88430b56)) (q (w 0x121c32a88370b52 0x1d6c04a86ab06aa 0x23ec2ac8767003a 0x1c9c3b6875d0a6a) (w 0x30c0b840918eae 0x24415c834b0792 0x1c9c3ab80610e12 0x743ad86ab0eba)))) (q (q (q (w 0x18c432a85a9106e 0x1d9c32485ab0c76 0x1a34421876d0ab2 0x2541aa84870c96) (w 0x15743aa853511f6 0x266a030c55b0ebe 0x1b3437589b504f2 0x1aac0308187030a)) (q (w 0x1d0c174874a80c3 0xdac155855b0ab2 0x33c07080610123 0x743ad87690ec2) (w 0x10e3b485510086 0xeea030c3e5091d 0x6ac4ea40958992 0x1db42218340819f))) (q (q (w 0xe42021c0430ec2 0x28c4f340e18746 0x267a0a2c2cd07b2 0x10a150c0a7013e) (w 0x225424b40439406 0x743ad8043148a 0x5b2174c7590eca 0x207c3b4430d81ca)) (q (w 0xb9c22c874305e6 0xba423289310932 0x1d6c0218a45112a 0xba63ac8765003a) (w 0x1d0a193c87b04c5 0xca617982e7103e 0x291444a846f0926 0x1d643b2801d0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x1da403282ab05d2 0x763b4855b0086 0x8ca021c2e70e85 0x13bc3a142e983b2) (w 0x7219bc2ab05ce 0x2804147401d9406 0xd2e28085470683 0xd9e2b98975051d)) (q (w 0x1dac2c9876d0696 0x149c2a6434b8b2a 0x1dac4cd834b12ea 0xd2e2c9876d0b2a) (w 0x28044cd85270af1 0xd9c3b28759102a 0xdae062865886cf 0xd9c27f89750a9d))) (q (q (w 0xed61d882b686cf 0x16543b583670695 0xd2e3b085930eda 0x16443b5840f1261) (w 0x743b6834b0932 0x7600e834b1446 0x126424b840f08bd 0xd9e06288a28697)) (q (w 0x98a00eca030039 0xcbc28043c58b52 0xcbc4f444d1856e 0x13be4d184c089b3) (w 0x250a296c4c90975 0x217c245463f86ca 0xeb4295464188a2 0x6144ff46838a96)))) (q (q (q (w 0x46421546e988a2 0xa405181928e13 0x1cce094872c8e53 0x1cca421c2730add) (w 0x47c2d047338256 0x118415b485f8236 0x34396487b88ca 0x267a451c77f0022)) (q (w 0x1c45148fb8716 0x241e2ac87829147 0x1e0a48fc55b0941 0xe32498c7790ab6) (w 0x241c3c049758746 0x24de1d5893692fb 0x1d4a471c0c711c5 0x241e483878109f2))) (q (q (w 0x273e2048a3d1285 0x1d1a4eac12d02dd 0x4dc39647478746 0x232c1a249ff8276) (w 0x1064156841c9403 0x10763bf88a28833 0x9e4451c251051d 0x282e13c841c9407)) (q (w 0x195a509c05d02a5 0x6f420d4a1f8232 0x1072511c3ab14a6 0x11f40b14a2984a2) (w 0x6143734a2b8222 0x10ec04f8740945b 0x3a40788740945f 0x25045174741917e))))) (q (q (q (q (w 0x25064248917117e 0xd4c40a804b0875 0x2502517c311069a 0x1ca41ec4941902a) (w 0x156c3904a4787a6 0xada527c8491493 0x6944134a5190a2 0x209e25d84c10986)) (q (w 0x24643f98241123e 0x16342bf83fb07f2 0xf74061855f0b0a 0x279c51787411236) (w 0x293c23b87ad059a 0x22fc4cf88f31092 0x156c42443f9922e 0xc244a0888c8e83))) (q (q (w 0x128425d82f3056e 0x157c51783f90e82 0x23cc166899f13ce 0x1eb44248917117e) (w 0x74a1fcca4f08ee 0xe1c3f847418bca 0x11dc45f884907f2 0x3841ec43f9949e)) (q (w 0x2126076888481c3 0x1fc245fc0a1032d 0x28e41ec48f38ab6 0x15643f8491786a2) (w 0x246e095816e9233 0x247e3fa85510fe1 0x1f62464c0e71191 0x1ec49c447388e6)))) (q (q (q (w 0x3b4073873e9273 0x5b415085e09283 0xfe449c894102e2 0x250641f8909059a) (w 0x98a0d6c1ad0981 0xa840b64a2f8bee 0x3b40b84a3981ce 0x28e42f08885149f)) (q (w 0x24241fc82cd1272 0x17864a08471107e 0x16142c4858d0be1 0x20fe24d84de8be3) (w 0x17de0e985f704bd 0x1782333c66709b9 0x39c0b648f391e6 0x250617984be9213))) (q (q (w 0x28e636b80e70d95 0xd4a52ac2cd0981 0xada52bc2990536 0x11cc4794a598596) (w 0x6b2239c5e10ab6 0x1f430a48f3859a 0x11cc464855b00f6 0x156c48983f90bc2)) (q (w 0x3b430a49138bc2 0x244c0b78171027a 0x17842ad84731192 0x23e440043f987f2) (w 0x17862f281d088e7 0x232625584ad0775 0xb3449a8917133d 0x245e16684be9227)))))) (q (q (q (q (q (w 0x296e25684af0a01 0x140450882f307b1 0x9401384c09423 0x16242c685f694bb) (w 0xe0c1d583d48bef 0xaac42a82da8707 0x297e1c4899e85b7 0x298607580e510d1)) (q (w 0x298e001800b01e9 0x74412f81a505d1 0x22fa174c5e50b52 0x299611b823301d6) (w 0x12f2164c2c91249 0x6940e849258992 0x76c137825e94cf 0x118444a4a698502))) (q (q (w 0x36439f4a6b8932 0x27c4a74a6d81a6 0x5c40b783510056 0x1f92537c87512c6) (w 0x25bc2ac810d0cae 0x29b445e87e702da 0x119437b89e912c2 0x1eac44c82e7056e)) (q (w 0x224444984990756 0x139c4b18a6f00fa 0x15d43f5826d0ade 0x10f42bf8875051e) (w 0x1f9a4b7c3f9092e 0x19ec3a18a718ab2 0x177443e868d12de 0xeac537805f03aa)))) (q (q (q (w 0x16242c68499092e 0xfe41b683f912c6 0xc522c4c47912c6 0xdb41fc496f89c6) (w 0x250a53ac96314e7 0x136624c849709b2 0x18e234bc07d0d2d 0x29b443a816d0136)) (q (w 0x21d44b18697129e 0x106a04dc47914ea 0xadc197809b13d2 0xeac23c88990f56) (w 0x26e53a83f9092e 0x26c31cc2c71281 0x12644b18589034a 0xd2a04dc3f914ea))) (q (q (w 0xfe41a5c88b0c7e 0x3ac072894e8b13 0x25bc260494190ea 0xa40158353129f) (w 0x29bc04f83650e7e 0x11e44b1817102de 0x29c24b7c87507f2 0x9440084a6d88f2)) (q (w 0x13d42a382f30836 0x1f444888931132 0x125c53683ab12c6 0x11e44b78a750932) (w 0x26e04d887507f2 0x26c231804308bd 0x29d424c849714da 0x1eac4b1889907f2))))) (q (q (q (q (w 0x18fc24b409b88f2 0x20d2231c3f9092a 0x125c1a783ab05ce 0xfe41b683510932) (w 0x226443a809b00f6 0x25cc23c87ab12c6 0x15402b890c8137 0x454056814688f3)) (q (w 0x1b403c86a6906b 0x1c4c03486b29123 0x23ac00e48919122 0x23ae03c85ca9127) (w 0x10b2486c9270bad 0x16342c0844510f2 0x34003861490f3 0x1c39849278ffa))) (q (q (w 0x1c2a4b7c797001a 0x4e445d487790ee 0x29b630f834492e7 0x15743c14a6f885a) (w 0xa24142876e94eb 0x29de008896e8513 0x29e6135855d03dd 0xa344da82871451)) (q (w 0xa2443b49b58496 0x10cc1d283908513 0x1c00685fe8867 0x21de38e80110e3a) (w 0x21e617f835f10f1 0x1302502ca0505a9 0xae42604a7b893e 0x296052823894fb)))) (q (q (q (w 0x29fe22184450e05 0x1e4c09d81371109 0x2a0e1c381409503 0x1b62542c3a3083d) (w 0x1d9a543c7e907ea 0x1114377487990f2 0x18741a24a898f26 0x2a3601784789517)) (q (w 0xd0a547c65d0939 0xbfc1a2434385fe 0x2a4e09489089523 0x119424b832d02b1) (w 0x242609b8908952b 0x230c01380e10c21 0x1d8254bc13b027e 0x1d7c3ad86eb10f2))) (q (q (w 0x2a44cf48798d56 0x2a6e2ae87689533 0x29fc37b84510fd5 0x12544af846e94ff) (w 0x1da41438782953b 0x2c2550c55d153f 0x16044e844e989d2 0x27324e8c58d0b0e)) (q (w 0xcc402e49cd857e 0x11ba198c15102aa 0x23fa551c2ab055a 0x2a8c4b548ff94fe) (w 0x157425084bc954b 0xac41b94aa78ac2 0xa944c88a1c86e7 0x26442494aa9855a))))))) (q (q (q (q (q (q (w 0x2ab62a887209557 0x136a557c2ff0859 0x110c38b44db8372 0x13c426582b69563) (w 0x1fd42ca881089e3 0x4644c648dd91ba 0x26d4082498d8506 0x1e741f586d09567)) (q (w 0x1e141f586ce956b 0xadc1d889d6956f 0xa0414187529573 0xf941f586da9577) (w 0x1b8c1f387f2957b 0xfd436b4abd957a 0x2941864abf8fa2 0x2a40f840a581ca))) (q (q (w 0x64a285c2050a16 0x1f6a560c139027a 0x8d255ecabd157e 0x21a2285c3d50a16) (w 0xf9c3f84abf9186 0x2840f84ac38dc2 0xa8a562c2370466 0x13f42bc4ac78992)) (q (w 0x1d74077885489fb 0xbbc151876b07d6 0x29144af8499056e 0x1d663b2875907ba) (w 0x1a1c4f680ef0a15 0xfd41f3876b0eba 0x23a436687590ec2 0xa0c12c83dd1576)))) (q (q (q (w 0xa3c106899a8a17 0xf743a980db1566 0x142c1408283136a 0x142e17880388503) (w 0xa0612c828111d1 0x21ba343c27910ed 0x22e23acc2ab131e 0xdb444849b58992)) (q (w 0x2b262ac87209567 0x9a656282690465 0x26da565c255051d 0xbac01c4acd84aa) (w 0xb61ec8109005a 0x2252567c36f1285 0x1262568c49707ee 0x2e40854ad3927e))) (q (q (w 0x212e27c884a95ab 0x1ddc56bc3fd126d 0x1dcc19a847f12b6 0x1cb256cc3f90efe) (w 0x128256dc0d301b2 0xee404d44a1853e 0x1ca614e87288137 0x10ca3a3c3cd0e8d)) (q (w 0x3bc5304433814e 0x28a61258a2894c3 0x2b6a33bc29b0ced 0x11f44ee4adb81b6) (w 0x1a7e008869e93bb 0x27e24c9c47b1325 0x120c4f549f988fa 0x112623d844893d7))))) (q (q (q (q (w 0xcda420c47d1081 0x12bc278433785da 0x19ee158867a89e3 0x28da314c2950c51) (w 0x12a43054a37800a 0x14de14985368c17 0x1ba244ec4811139 0x120447146e98b26)) (q (w 0xba614182e891c7 0x1a7a413c531104d 0xa14420469f8346 0x136e27c84da850b) (w 0x2272420c47b1311 0x1e5c53b489d8a5e 0x27f601189fc9313 0x9e405b81290661))) (q (q (w 0xc4f740b78016 0x27be435848a8663 0x19062c685810c81 0x29de3e6835f0d89) (w 0x2b76352835f0de5 0x1daa4c1c0e51305 0x2b7e11d824d0a86 0x266a570c2010469)) (q (w 0x143c52e4ae3848a 0x8c11b4ae58472 0x2ba6264854a95cf 0x4a41864aeb841e) (w 0x2bbe141876895db 0x2bc60728a190619 0xa3a579c0db02d9 0x128425d4af595c6)))) (q (q (q (w 0x1d2c2af846e95ef 0x3c4b089911436 0x8d434789c901b6 0x83c10082790a96) (w 0x23a45228341051e 0x2b8c261876504b2 0x2be6141899b1576 0x15642dc84e90ecd)) (q (w 0x122c32087690caa 0x61401d86cd0a76 0x272406d84510dd2 0x8d4375876b0186) (w 0x83c10082790a96 0xd04147876d04da 0x23a4140858d0b02 0x1d5c3b1872704b2))) (q (q (w 0x2aec57186ab0986 0xa0c57c87611336 0x14ee2a88aee89d3 0x114422282c30ed9) (w 0x16040c2848b0587 0xa0c35582810b1a 0x12645078a228c83 0x36c00789911436)) (q (w 0x80411a868f1392 0x2914347c341051e 0x96447486410ec2 0x192455d82830eca) (w 0x1b36141899a8c83 0xa042c3858115bd 0x1b32393c2831576 0x13a433e87270c82)))))) (q (q (q (q (q (w 0xd4a274c2830dd6 0x21e411984b9125e 0x260c2ac81e70a26 0x16044d383750d9a) (w 0xbe435581850502 0x18ec2c68119085a 0x1d84161875f09d2 0x9644748abb0dd6)) (q (w 0x1ba428a87690506 0x1d8435582730b1a 0xce414082830dd6 0x14ec3b642818506) (w 0x2aea140c2830502 0x1b343b28a450d1e 0x96447482830502 0xa061418abb15c6))) (q (q (w 0xa0457184d71335 0xb22140c2831576 0x81411a428380fa 0x4431642c38a96) (w 0xb264008007001a 0x286219cca050981 0x298446244e981ca 0x137a29dc00910d2)) (q (w 0xccc3a5464185fe 0xa2c3b443338a02 0x1a3e474855d0e42 0x137a355c0e30469) (w 0x119449f46698cd2 0x1bae21883d28d9b 0x1ff4393c011124d 0x3400881988eaf)))) (q (q (q (w 0x1a7a3b0c4ab000e 0x440c9476383c6 0x68c3b3c00d0ecb 0x1c0422587e88ed7) (w 0x1bfc22587e690f3 0x24be55b877691d3 0x51c05680af08f1 0x1540a440ad8292)) (q (w 0x12c2ff40af808a 0x16342c089ae9393 0x283e0128ae6940b 0x286617782ed0a9d) (w 0x78e0f481e30a55 0x8d20f4c0231391 0x1a0c151452b8ec6 0x27262ac871e8d07))) (q (q (w 0x288e2a582530ec1 0xd3449f843113cd 0x1b6416684551112 0x1b74240847d0dae) (w 0x25da218c3f90da6 0x222440a83a513ce 0xfe436986dd112a 0x24fc0a286ca948b)) (q (w 0x22341a8832500f6 0xfe436986dd059a 0x10c43648a450d2e 0xb1c4bd8aa88863) (w 0x114c22a8457056e 0x1b74522843112ee 0x2562218c3f90da6 0x1b824acc45508a6))))) (q (q (q (q (w 0x11fc36b895d070e 0x24fc44084310daa 0x114c22a86d7056e 0x10c436a895d08fe) (w 0x10c636986dd07f2 0x22061dc80ed1471 0x1b7400680110d95 0x191a4bbc6dd000e)) (q (w 0x1fe4008800d000e 0x4400381949473 0x340038736832b 0x6b239bc7c50022) (w 0x1222522c0090532 0x122603682ff1402 0x280600e82810ea9 0xa1455bc10f0ded))) (q (q (w 0x199c4254abb82c6 0x199e14084f90372 0x1c9a56fc4c91465 0x2ba4258851f0a4e) (w 0x149e2f2884a8a3f 0x1abc3c684450911 0x1e6437787930f22 0xbfc3ef448987f2)) (q (w 0xa1c3b74ae78f82 0x48c55b4aef8502 0x1d841268ade95f3 0x271257dc51f04a6) (w 0x1f224a2c009128a 0x31436b4afd80da 0x6e43c04aff81a2 0x82c3934b018ede)))) (q (q (q (w 0x15442bc820b8962 0x16541fa88288af3 0x2c0e1fc87f10dc2 0x1c9a582c4a11465) (w 0x2212583cb05048a 0x2c260068011000e 0x2c2e30c81850029 0x2c360c281830d45)) (q (w 0x5640aa804900b9 0x1762578b068093 0x1b9a0aac5951055 0x1c4a257c1190246) (w 0xd0a583c47b08fa 0x444377434389ee 0x1c34063878e961f 0x31c3bb4b118da2))) (q (q (w 0x1dd257fcaff0d9e 0x15e2548c7811522 0x1762a8855300ba 0x1bec2ee88cf1325) (w 0x2acc22f81d30fc6 0x10f41b8846711ae 0x5f435c457989f2 0x20ec142499382f6)) (q (w 0x1c9a41dc28103a6 0x1f9c41d80690d7a 0x155443b85791326 0x13e44bb81a30aa2) (w 0xa042a98a390372 0x522bcc5571312 0x8b425e4b13801a 0x2c2258ac05f02e2)))))))) (q (q (q (q (q (q (q (w 0x23040e94b098fda 0x16541fc8b15090e 0xd5421e848507ea 0x29ba460ca3909f2) (w 0x1af417f811900da 0x117c4a887e30df6 0xdb41b8846711ae 0x15e416488c11612)) (q (w 0x25dc27c81b90502 0x2b8c51c81a31312 0x155c57d824b048a 0x15442a984a10aaa) (w 0x15c42808355087a 0x1284519828d00ba 0xa3a02ec5510aa6 0x2534131457984f6))) (q (q (w 0x23060dc84af1566 0x21c60e988710689 0x235e2a885531609 0x14024a6c5791311) (w 0x9ec2b98a391182 0x2534147826d04fa 0x155c02e83410aa6 0xdb41e789d29183)) (q (w 0x7c42808495046a 0x2bc413d85730aea 0xa6402e8557051e 0x15442a984a10976) (w 0x201a2bac8c10ae7 0x154c2ba88c189f2 0x15d602e83410aa2 0x98a4a6c2811299)))) (q (q (q (w 0xa3c136827d156e 0x1a442585dd10fa 0x1adc0dc85730e2e 0x25342ba87e50f22) (w 0x154c2aa85570682 0x1a441d434180ba 0x235c1a087f08ae7 0x69425e43418aa2)) (q (w 0xa042fc85a503a2 0xa3a2bac1b909f2 0x15d413188d784da 0x1bfa2bac1b90502) (w 0x175a2bac5750232 0x15d440345e18bc2 0x28042a885530942 0x155c1a0848507f2))) (q (q (w 0x122202ec05d1362 0x13e4242878d06be 0x1bbc35781850f32 0x154402e879a8683) (w 0x15442aa87e70aae 0x122629385d680bb 0x6e4293c17f0ae5 0xbb4409457589f2)) (q (w 0x120c38342ed85ca 0x1a4614086908e0f 0x5b24a6c3ad10a5 0x9341194a6f8046) (w 0x13ec03c88f4956f 0x98c0e6822495c7 0x172443e85a31072 0x19e20e6c5c30b8a))))) (q (q (q (q (w 0x7e40ef851b0bda 0x12c425685488a37 0x13ec27c87c68bdb 0xc9e193842c8cf3) (w 0x48c58ac06902c5 0x5bc0958868962f 0x113c226860c9633 0x26b61f889ac9637)) (q (w 0x165a098c13110d1 0x104c2a64b1d823e 0x19b62e8866c8a9b 0x175a58fc10f0de9) (w 0xc3c43a43c5878a 0x4a40b5430f912e 0xd7c2d3416b81a6 0x10b2590c6f508a2))) (q (q (w 0x1cea26ac56f09aa 0x21fc0b34b2384f2 0x2c9e0668596964b 0x180a594c365131d) (w 0xe84045801905be 0x12342b6831f007a 0x51c0b181610916 0x1724435868b0292)) (q (w 0x9842fd85f50b7a 0xa04139810f08a2 0x21ca00cc59308ee 0x11dc14081230886) (w 0x156c43a403d8b26 0x48c2ad87ce8117 0xc7e4c7849485bf 0x414081802105e9)))) (q (q (q (w 0x1c22010c207041a 0x102424a43a1888a 0x13f424b46039436 0x2cae41b89ea89fb) (w 0x13ac26dc49d09b5 0x2cbe2ac87d6965b 0x1f643ae8b3189f2 0x8fc0d382209667)) (q (w 0xa0416f82628443 0x122259ac7d70372 0x74259bc2810b26 0x26f259cc1b90502) (w 0x2cee140811b03ba 0x167459ec1a71671 0x2cdc03780730b2e 0x29a459a82711676))) (q (q (w 0x1e942ac87d70372 0x1d743bb87390fa6 0x211c2eb85a90bca 0xfe43ee87d10b26) (w 0x89a59bc78f0502 0x1f620afc1d702be 0x89e5998715166e 0x75c59bc21902cd)) (q (w 0x1bc59b89bc967f 0x69c2ce8597023e 0x2cd413881d10352 0x17942d48a690ab2) (w 0x20e42eb8b3b0b92 0xa0439c87d30f4a 0x164c3c7875d0eee 0x5fc35a411f8fba)))))) (q (q (q (q (q (w 0x172412f821d02ca 0xa042ee85e310fa 0x1ad210ec28103a6 0x1d7410e8b3580d2) (w 0x8763bb811f0f1e 0x99208dc11b1639 0x69c2ce811b164a 0xa040d4821f0436)) (q (w 0x216456586d68437 0x86c0eb85e30b92 0xa0439c87d30f4a 0x9c413687770eba) (w 0x47c10e8b3504de 0x47e3c787dd0eba 0x47c10dc1b9165d 0x1f441fc875d0f1e))) (q (q (w 0x69c08d859c823f 0x29a40af82710352 0x17cc2f289bd04be 0x57e14085d70b52) (w 0x2ccc113811f0fb1 0x22c34c411f8e2a 0x2ccc140826310fa 0x211c3c7871505be)) (q (w 0x22e3ee87db0b22 0x1bc0398b3d12a5 0x17942ac87d7167e 0x20e42eb89bd0b92) (w 0xa0439c87d30f4a 0xb7c599875d0eee 0x1f6c2c888470e2a 0x1e3c3ee808b04e2)))) (q (q (q (w 0x21d422c842e843b 0x9cc37a821d112e 0x47c3ee878f0116 0x8760658b268117) (w 0x1e3c3ae821b0115 0x1534291873a8117 0x17240b38aff04aa 0xa0459a81d30bc6)) (q (w 0x118a10fc71505be 0x9cc517422788b2 0x89c03486f503a6 0x87c44b88750d6a) (w 0xb7c14087a70faa 0x69c4a9421f8e2a 0x89e0d981b70352 0x104c16fc4c9147d))) (q (q (w 0x22c10d821e885f 0x1e3c3ee811f1666 0x74a045c7d90eba 0x121a08fcb310502) (w 0x4340b7421f87e2 0x1044a9446380be 0x1f3c0d481a71342 0x9c437a89a903a2)) (q (w 0x118c132826304e6 0x1f4c3d2811f00be 0x21f441c86430e72 0x2cc42eb85e50d32) (w 0xa043e8859307f2 0x1d7410d878e823f 0x1e3c3ae8777023e 0x1f6442387dd0116))))) (q (q (q (q (w 0x996129828e823f 0x153659184638e76 0x118a2f1c55b12e2 0x178c3c7446384da) (w 0x110c2b64859823e 0x13245118a32947f 0x74a565c56d0a2a 0x1f3c37a89a900be)) (q (w 0x1a2c565844308a2 0x98c2fc85f50b4a 0x1d7459885930502 0x2164231875d0436) (w 0x1f4404587dd0f1e 0x6e4486411f823e 0x1f62231c28109f2 0x1974596411f823e))) (q (q (w 0x69c2d089530beb 0x6e423181d70352 0x248c2f285590fae 0x1f4c3d286990bae) (w 0x49c59882810e72 0xca424c465d824a 0x284c2308895056e 0x21a404c80d312c2)) (q (w 0x25c432e896300f6 0x16443d387d50f9e 0x5b4011805f0fb6 0x2662ad810d02de) (w 0x1a6443e821b04c5 0x1f6c2c88b310502 0x22c08f88470132 0x1e3c3bb875d0fba)))) (q (q (q (w 0x125c33b89b88437 0x2aa41b688611096 0x17e42d287d512c6 0xa043eb81b904c6) (w 0x26410d85590ab6 0x22c08f878f0eee 0x2663ee88470eba 0x4a44b185fd10d1)) (q (w 0x5b40b8804b025e 0x168c2c782250186 0x137a10dc5df0b4a 0x88c24e89530082) (w 0x5c42ce80c30bb2 0x74402f81a9034e 0x248c2f285f31096 0x6e414086990bae))) (q (q (w 0x86e10d81d08083 0x4ac434836d0d2d 0x165a111c16f12ca 0x243c43483030112) (w 0x88c02f807b00fa 0x17643e78963093a 0x6a40d3859d0ab6 0x1f5c0dc80410436)) (q (w 0x9bc48086f50ab2 0x264136827304e2 0x1e943ed88470b22 0x1ddc14087390fa6) (w 0x2cc408f878f0fba 0x21ba020c75d0116 0x178c13140899286 0x22e14085dd10fa))))))) (q (q (q (q (q (q (w 0x12f404cc5031445 0x22c59c81a50992 0x15643eb81b91662 0x9cc2a686f48117) (w 0x1e3c02087dd0116 0x11944a140418eba 0x1f62045c4970932 0x1063ec85510082)) (q (w 0x1cea08fcaff0e29 0x6e412f421b9146 0x97e03683448447 0xc0e10082070465) (w 0xdea194c0790509 0x28bc425454d8c5e 0x8411845d98372 0x25fc58b40218402))) (q (q (w 0x8062c982810886 0x8c640384f70f91 0x7822efc52f1019 0x110c3f441e18bd6) (w 0xd7c3e545e39022 0x17ae245848d07ca 0xf2a317c4f91051 0x78232ec291052a)) (q (w 0x208a049c18f0126 0x7864d3848b0786 0x7841de83c10c79 0xef62ac88ee83c3) (w 0xf0628a83dd0dd1 0x2ba21e1c4fb11d5 0xf943614205840a 0x1822f5c5eb0916)))) (q (q (q (w 0x18231ec70115ba 0x18f4228881114ee 0xbdc01c40618bd6 0x17ae22886fe85ef) (w 0x18f603584f70b95 0x123c221835f0f7d 0x32436446e98916 0x78a39cc3b915fe)) (q (w 0x1324574854f075a 0x1d7603c816483c7 0x13ec3e44777818e 0x1f5600e88290f4b) (w 0x6560d1800d0329 0x194e329844512fd 0x1a7432183bf0855 0x7860f088291072))) (q (q (w 0x1a7431b8425078d 0x8ca1dfc8391052 0x110c35b48238326 0x2ac439248598d8a) (w 0x1ea442087b091d7 0x20dc5154295852a 0x23be09181e08f53 0x1bca486c1230d39)) (q (w 0x14f2487c7bf0232 0x1c02252c4a9094a 0x4c229ec6ed0a62 0x4458941318266) (w 0x48c3b74133800e 0x116c05d815292e3 0x116e0cb882282a7 0x1104302862706c5))))) (q (q (q (q (w 0xf24245839905b2 0x1924252865d078e 0x17142e0881b0c6a 0x48c1f2898b1356) (w 0xd8e22188ee85b3 0x20221ccc7e91022 0xc1426e46059222 0x137614f8a44860b)) (q (w 0x91e12381e70d55 0xa4614882930e0d 0x189e00480130c29 0x87a2efc5df0fb1) (w 0x4430c421f86b6 0x173a32ec00d000e 0x110c3f245cf834e 0x148c57448239016))) (q (q (w 0x26e6093859e9357 0x26e2509c2b90359 0x148c2a549b9824a 0x29160d28a7c945f) (w 0x27724edc1b913b5 0x19a627c81b90cd2 0x29f635a8b210fb9 0x20223d4c7a90c89)) (q (w 0x1afa558c80b15f6 0x2b2e3cc871f162e 0x2b763898b170d65 0x1bdc03c81791575) (w 0x2c4e3c887bf0e2e 0x94451485310591 0x1fa42988778963b 0x5e40bf86a49643)))) (q (q (q (w 0x1c0450f87e8964b 0x2c9e3ce88091022 0x2cb6041833f0d65 0x1c8c599c10f0cad) (w 0x2cd63ce88110e02 0x1f1a589ca2b1625 0x204259bc78d1096 0x112259cc7870a62)) (q (w 0x41c35547a98f52 0x28b4353410781c6 0x1e43864a2d964a 0x2bbc5004b3b8f1a) (w 0xd7c3604b3d9542 0x2d060bc8998967f 0x2aec589cb130ddd 0x1dbc298879c9687))) (q (q (w 0x2d1e0bb86f8968b 0x1f9258fcb1f0f1d 0x5e43294acb9596 0x23bc58781e08ca7) (w 0x111458b86a483c3 0x20e40f085c91512 0x14bc22287009693 0x2d020f0cb4903c2)) (q (w 0x5fc1004b418186 0x2341ce851a8403 0x51c34489f90ada 0x16ec43e88cf0d1a) (w 0x1a40bb8a2b0b86 0x31c1df408d84e6 0x93428f43bf87ce 0x34003873e8a37)))))) (q (q (q (q (q (w 0x5e43634b498022 0x60c3734b4b82fa 0x1f2a0c1cb4b0d92 0x2d0a5a6c6d507ea) (w 0x1f8c5a44b438d1e 0x2d3e1fa879c9693 0xd7c36183f50d45 0x2d46245848d169a)) (q (w 0x2d4e36b81870d69 0x1a925aac6bd0265 0x2c3658686c7030e 0x160c29783991009) (w 0x110c3a843998772 0x2d5e2e086490916 0x2d660b280690d5d 0x2d6e37283f51021))) (q (q (w 0x2c4e3868b3b1625 0x1b8a5a7cb4f0da1 0xee429788b50eee 0x20dc32484fb0b56) (w 0x26043514b5d8caa 0x2d624c0c123162e 0x26061dc89811622 0x123c245844314ed)) (q (w 0x2d442218b5a9623 0x2c5438a4b119622 0x14bc39d4b158d6a 0x5fc0c386c896b3) (w 0x1a9c0be86a296bf 0x177c3ea4b6196be 0x1fa429787ce8fab 0x1bd450f87d696c7)))) (q (q (q (w 0x1efc03686b696cb 0x2c9c2978b6496cf 0x2d8e5b188a1100a 0x61c36c84430dc9) (w 0x2d9c1a24b6590b2 0x24a25b4c42d0f7e 0x15a420b84e71432 0x2ba42a78515075a)) (q (w 0xecc05f454f8992 0x262a05fc15102ae 0x1f222b4c44312fe 0x156c360497f8ab6) (w 0x123c4bf835f16d7 0xee42ad85de96db 0x25fc3bb8a4896df 0x2db432a88370d1e))) (q (q (w 0xa8c294841692ff 0x287457484c90d06 0x2db62ad855f0bbe 0x1d5a5b8c4730d3d) (w 0x12145b64b7384f2 0x2db61aa80f90772 0x1a6c2e586351079 0x238c15c84ee907b)) (q (w 0x128434786bf00d2 0x2dd627c855f09df 0x2dde063868f107a 0xba403185670609) (w 0x157c38f81b9109a 0x179438683350842 0x1a3c2eb86991246 0x13e42af871e860b))))) (q (q (q (q (w 0xd844598617060a 0x2ddc387871b0d4e 0x2db41aa844f089a 0x20f2182c55b12fe) (w 0x1a45b5444d818e 0x185e34780c702ca 0x13e435f471b9492 0x594034855f1072)) (q (w 0x195441b886b018e 0x20dc38d484d891e 0xc16182848f0caa 0x113238dc24d16dd) (w 0xd54347855b16ea 0x25fc182871b109a 0x1a9a182ca490d1e 0xc14226cb5f02fa))) (q (q (w 0x20dc30b430581f2 0x2924182848b0caa 0x203a182c0f9089a 0xf0c3e6444d8ab6) (w 0x20f230bc0c702fa 0x113238dc82b06aa 0x274c1514305860a 0x113657484c90a06)) (q (w 0x20f612687ab0fce 0x1e3432a88370eed 0x5f422188ef0916 0x1dde2c183b9107a) (w 0x24429084170545 0x9343f38ae90992 0x195441b8980907b 0x121441e84430916)))) (q (q (w 0x20f634783990772 0x1dda426c2791691 0xc141cc80f9107a 0x8ca3bbc68f02fa) (w 0x6e44ed81d914ce 0x171c411887d0b4a 0x23bc4c585590b86 0x1ddc3cf87eb101e)) (q (w 0x1a3c2c18399049a 0xe66063817d060a 0x1dde3c685690f7d 0x1c6c27c8a710fc9) (w 0x110c063817d0d1e 0x1a3c1cc83c30eee 0x20f6182817d018e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(6,15302295691),(8,15302295699),(10,80273610948624),(12,20771215915279992755492794126762762269),(14,6308741166),(16,6973698022811108581526),(22,7969961814928689143958),(25,693282995252667918627511648273),(30,309514329630138465305336471574),(32,117660227911766),(33,70730204205267426326708425),(36,990904080825294996),(40,11476918411),(46,2072808),(48,58491143595836943549933780194428641312),(50,133605763907630),(68,9187505493131147157698),(69,9187505493131415535773),(70,11693407058572955599430609969902205123538729517073),(72,138554774249673),(73,19949416080169151672434694),(74,136904366022863),(76,136905507012835),(77,14630510679),(82,100616455315603),(86,25942769225118331704186684376394212782683042488326),(87,703177750375228977241928114187),(88,3122240455364105195389349438561857214248787978),(91,99516473909395),(95,56826155056903920744022156),(96,116560246309013),(103,124258706972807),(112,73148055835491134084399250),(125,136905506955477),(131,534855084556336815274632355976),(141,117570471193471488694116358),(143,7896026205551489368087),(152,7896048723000072126550),(153,15302295568),(162,118761685901459),(167,995414277253963912),(169,8080633257327412322444),(170,2454463749140162602181844410023968),(175,95792390601553408898453790999291722044790856873164831),(181,716158662683549838),(193,711654513232846881),(201,873790146729820294),(202,15302295723),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,873797843311214726),(209,1597620),(214,124258102984838),(215,1094475876803010707),(218,2170465435547780508135207559380998),(221,13872496542762679066649),(222,9298280538114992349392),(223,12483649674),(224,15704875146),(229,15200603538484795621388),(230,3200331180169027579156622137924456163884351510),(239,1378131176279400466),(240,185596094998833022512871792474500111808974865949786143),(241,9298280512273515995315),(244,5829869268257387700254),(246,837769598330101906),(247,1089971177462849682),(248,1089973376486105234),(253,517250467903357361828870051258463081267266),(256,2535541389237194631481143540834321),(258,136901547172019),(261,16443654329),(269,117660361891926),(270,117570471175457090184601610),(271,871548477747684348347361648713),(272,767559398716689967782268624937),(273,94904624722236330264117295),(275,2028404386284037923464322595741730),(280,133056612122735),(289,14027399334),(291,1094492919233421465),(295,8634058129426297249996),(299,1116996073896181912),(303,826977195171021643198180483089),(306,16711647413),(308,8929075413172348158118),(320,516155),(321,113812943659143),(322,10551947470165694996494),(324,102266796490815),(328,272370687399863996052251295758),(330,579421829565624924151323582526),(336,118211392790675),(337,136904768684215),(352,1468216364308684806),(353,9187523484988258820246),(356,16644472952),(359,972895730972352647),(362,963883583378350214),(364,95792025226126380492662559209709893729404569826541584),(365,8634058129426230091926),(367,16711876761),(369,127243279833567804797796360),(372,1072111691360845350930693349418),(374,1094495120404390089),(378,14563745926),(379,15637487750),(385,103916131229862),(386,2810192013276544232111998338710472327900291097),(387,12175328513094859710474),(390,100615985512595),(391,1058463573800632415),(394,1053962173263995018),(399,8412728728487684751513),(403,1906774311216278323433512003518490),(404,86441553765684210439553055),(408,981886983818403975),(409,1135035764528775309),(411,1139530567056482505),(412,1017931177355690118),(414,972895731106177177),(416,4746623651378161906567209359458351),(417,100949253964441708053258310),(421,9335174022963675128002),(433,174245343282259877786181491610367421579295),(435,2393557082885273603167948818817038),(437,227808473021290068920909422617),(441,1008923428546789576),(445,1522263958689046546),(446,1522266157712302098),(449,995413729444282515),(454,981902380739747986),(455,1089988771796639890),(456,1089990970819895442),(457,1089990970954113170),(460,23020725006378131745146994597444121362584018608153),(463,1058460275534053515),(464,104575662488404121520398365),(474,9039931538342447481026),(477,127558517186767),(478,1094487969752801310),(479,174244180207763565984792700779187864330265),(480,606656208087673347605614796817),(481,2596440611529356789766573640638486),(482,2596440616365613470554450263621658),(508,1835103),(513,9187505488733838868674),(518,1058460275534569670),(524,1117015867454570648),(526,12215287862),(535,16711950489),(536,121506236194840),(537,133055739748507),(548,104576695564619044209549341),(550,75264598352514071943119031),(557,7158165463545855164550),(558,8412710713539151020189),(559,9335079445721964413122),(561,316948317316762585062955171887),(565,1135030266232520860),(566,1094495120471548054),(569,15369437304),(572,16616688715103144019930474951534026758),(580,2596440616366093230016654299488270),(590,2900067),(592,16242262243),(593,125903880405126),(594,13872528070710259392600),(599,711654509138894875),(611,197919140020264),(616,70126110248358183530201282),(617,9298280538114992382160),(618,517286689427102108695301729244003095109658),(619,12349513885),(620,1121521666642018498),(621,13357037043014613557295),(622,1597622),(628,828762947421692051),(630,1639370194860736556),(631,22107821734967460978262932339627255233704244797465),(632,1067482319941173442),(633,1121515068766748853),(634,9298212983021070164176),(638,1139544861244620988),(645,14026875014),(653,16980582583),(654,307044494512725194975226642484),(655,16980582584),(659,272376128451482474869789286417),(661,1026923531727200406),(662,16711958726),(667,262473514573395310948597170186),(668,103370942783158321096097879),(669,7195054434899507363926),(670,1116992773615968284),(671,2596457950851595156754838317662264),(678,1837515932604981266),(679,7707932211234940814105539635028060),(692,21270183473947891161092394107019714582),(693,16443179189),(697,272374313882107386263637319697),(698,32342344752901634914508817),(699,136355885326525),(700,16980050101),(708,9335174022962467061855),(711,15643415500136571977790),(715,14351864145614343323654),(716,936862532081139847),(717,125357010428043),(718,14315123789751604543522),(719,14942159955973048975366),(720,15089733908562725388294),(721,3449143),(722,3481903),(723,2596440616365724295151674192281632),(724,3547451),(725,15237587130514961842238),(726,3547409),(728,3318037),(730,3449113),(731,3514649),(732,3547417),(733,3416349),(734,3514653),(735,3547421),(736,3383583),(740,3514655),(741,2596440616365613470539055221620750),(743,2129900618153976599693896504893474),(744,14647165183078376472610),(745,14499591248083033849922),(746,128452205653182433972502536),(747,15938563405315924803646),(748,32341053341204886797369358),(749,3383599),(751,136355683942519),(752,316948317427443050603918737446),(753,9298276025712023183453),(754,3547439),(755,3186995),(757,1089956880120029277),(758,16711983320),(759,3383607),(760,28714054498907519216566294),(761,3547447),(762,123323789606410322788605997),(763,28714202090876157005479950),(766,113810125013127),(767,711649014735487006),(768,3187015),(769,1121521666642116802),(770,1117021362931564587),(771,3285347),(772,3285357),(773,36272091504896278249619508),(774,15052993570294320398402),(775,3318091),(776,118211594346631),(777,3318099),(778,133050705985670),(779,2810174308955364612660070287478832497076461593),(780,702641815480746012),(781,262466865186225991416331452422),(782,3383631),(783,2842959),(784,3481935),(785,3514703),(787,16241942666),(788,30226318708694410943070226),(790,1116972981198831736),(791,21270041521840373190170237731823018016),(792,3383639),(794,3449175),(795,3514711),(796,119310904795302),(797,3383643),(798,21270041521839465942268065771428167697),(799,75264044999737504878420162),(800,109411845440759198718222378),(801,3514715),(803,1053922586415644778),(808,113810125045899),(809,2596388618048149642768378994352157),(811,94905289007684416478355482),(812,27808651491856696322809878),(814,125356406439964),(816,215511326064680),(817,13318846477486608433158),(818,3383659),(819,3984978645767281827854),(820,264948790484262715057731133471),(822,269902968788123804504984715298),(823,309520677191744295699076333600),(825,292183168932524154519998906393),(826,38689684907728950354436127),(827,1026942225639629000),(828,128656685785135),(829,123708951339206),(832,106692426492474327390945336),(833,76171514204269010885206196),(835,103914453311518),(836,94905288935628472513347613),(838,3416445),(839,1294399),(840,316948317427443049505212481562),(842,2596448046424512694996076985827384),(843,114363102126215),(844,15348267594957219151934),(845,15495841547546895564862),(846,2596440616365613470539055221653526),(847,15302295731),(848,15101198429),(852,25995004548547369836634130),(853,968375087236792473),(869,684627416971264024),(870,68917073748281861346967709),(884,58490453889899880895847191819340480529),(885,8154447287659701821638),(899,2231260673295601322999361935982606),(900,104575551798932480008347677),(909,2308301372228127258714931523239420161475993622),(915,16242213044),(916,116009685147786),(918,819735405792378934),(920,837749804301860922),(921,6715331001493094449206),(923,13825900622),(924,6715326495140123959319),(925,14362771542),(927,981864992377716826),(928,15975375797879497375758),(929,8634058125577939419334),(931,119861331779735),(933,1135035764528775372),(934,544757393989323757898312097932),(936,16912908412),(939,1982644),(940,1026944423589068953),(942,708130115142863273691581767702),(944,1859764),(945,125356876423347),(946,8412589094906520223878),(947,1026927379749331078),(949,125356406530182),(955,2431061650217328135664178312077943570813935638),(978,133054732296239),(980,2535566147130843135409465820684302),(983,15704875151),(1002,337600321473389174627671317541239417978912),(1026,1117010367815278650),(1033,1094495120471548102),(1034,1026942225639678146),(1035,113813010628689),(1036,936862535235387526),(1037,3449209),(1038,8264979067335235330075),(1039,133606435258566),(1040,8412692696941886718105),(1041,9298212975316300472413),(1042,106691171848117653227094030),(1043,4584314833370925262485765973532694),(1044,2596440616365724295151674729152544),(1045,2596440616365724295149475169026080),(1046,2892091),(1047,12215181455),(1048,1026940026280878283),(1049,68916778559838786648817806),(1050,703177750965524787600633831443),(1051,3547423),(1052,15790989452726248390718),(1053,272374313882107386263637319694),(1054,188585779252249655256365874199884336696798291974938649),(1055,13356465086961449254954),(1056,316948317316753594907674402878),(1057,114852675792881974466011165),(1058,136351656632407),(1059,136353804632183),(1060,67707778714526292569571424),(1061,11142315339769518088206),(1062,119859452289114),(1063,2231263150686837168277648312582161),(1064,113813212414091),(1065,1135043461982617785),(1066,118211527385238),(1067,91579599102934788543299598),(1068,1135026959375114256),(1069,837771247731761298),(1070,123709018415257),(1071,123615100291544634567647238),(1072,15101264079),(1073,118208171548814),(1074,118208171557017),(1075,16711647415),(1076,963850593868234838),(1077,3514721),(1078,12359895055016271790142),(1079,15101264073),(1080,2231297813310500709282568720433166),(1081,21269615559050743809752956564605714454),(1082,119861130018911),(1083,12080889886),(1084,9150566931049000927325),(1085,8412728729037172129949),(1086,3416379),(1087,2580767),(1088,7932816107608877383704),(1089,1134987379708313724),(1090,1008886590141939808),(1091,1135009373028253852),(1092,68917073748282960456048834),(1093,9335079445721628926146),(1094,118211460325578),(1095,9335079445721024839833),(1096,113260301246479),(1097,113260301369390),(1098,8412728724089973891266),(1099,117661569892447),(1100,125908712865887),(1101,64080595611984007657504902),(1102,299607786669183913019509448718),(1103,2393557092557860841790336626057242),(1104,1135043459901522039),(1105,12617949337),(1106,1117005969500332110),(1107,963870386419589150),(1108,824246153252077704),(1109,15975375797879497342990),(1110,9150593984536427307062),(1111,2892119),(1112,113812004135051),(1113,14315123807345938333762),(1114,1117010365936230430),(1115,1013429225385042039),(1116,1116992773750186014),(1117,87421510426771),(1118,102815008759955),(1119,873796744135131270),(1120,133056611344431),(1121,7932924192900087103622),(1122,14430003350),(1123,1117015865104982112),(1124,15369691343),(1125,2892111),(1126,8302030243598127038518),(1127,3416411),(1128,1134993976173994014),(1129,8302030243596516425758),(1130,118211460325518),(1131,1507389),(1132,136905506881749),(1133,2231263150686837168278198202613777),(1134,138555109933185),(1135,125908443971679),(1136,68917073707744516361486534),(1137,2393542236974530736983432948293646),(1138,16617114724944771795730637837180223498),(1139,1013410532143865992),(1140,1089990967061094493),(1141,9298140884736309698590),(1142,117660831694943),(1143,174242850716089027976749459371851147116575),(1144,12550651934),(1145,1017931727178743942),(1146,272375220133709701572217454606),(1147,134702658117778),(1148,16711983288),(1149,1094492920843780243),(1150,128657893744736),(1151,1135030266030686301),(1152,1540153),(1153,124524082331790107717861432),(1154,113812742193233),(1155,12214722614),(1156,118210050646163),(1157,12349513907),(1158,21270041529267106620702220033326309398),(1159,8043708243427744768027),(1160,1116994970223206443),(1161,1026938926433222798),(1162,1026937277300465858),(1163,127557778923686),(1164,15772418144),(1165,87421711663243),(1166,113813011112134),(1167,15033401440),(1168,3481963),(1169,3416427),(1170,16711958694),(1171,16241819794),(1172,15839396041),(1173,13288915049),(1174,123709823844559),(1175,9150548930945954291766),(1176,12214550582),(1177,118211393175753),(1178,118211393175694),(1179,68917073748282960992862402),(1180,113812742332555),(1181,8412710711340798976150),(1182,1094493471136465043),(1183,8412728726839155589314),(1184,8043744287073070301279),(1185,9187505493132019597506),(1186,68916926151810173283926151),(1187,9298280542513038860504),(1188,8412728729038447247554),(1189,123708951314630),(1190,1135043461982658745),(1191,8043699262075067220106),(1192,125908712800351),(1193,16616688732438838669006218255830958086),(1194,1117012568180719711),(1195,8043708237934213775455),(1196,8412728729038447321282),(1197,981897980679020598),(1198,981897978665754648),(1199,15101264077),(1200,1117016417008984216),(1201,119861130412127),(1202,10671513742),(1203,125908444364895),(1204,7896134285344537362527),(1205,15101296841),(1206,117661570195551),(1207,102266662174778),(1208,6863008500583537827867),(1209,120407194804371),(1210,981904030141407378),(1211,12080840728),(1212,977398780709625990),(1213,1058466322915647686),(1214,12214681654),(1216,389313935513452681058166707215785728933919),(1217,828762948898119827),(1218,990879339733221515),(1219,2596440616365613605679483058634778),(1220,12483723322),(1221,10551947470165694996502),(1222,21270041529267106657726320818088435741),(1223,8412728726838417309849),(1224,1026944424327389378),(1225,123147517157401),(1226,129206845071506),(1227,86745150360733359738060832),(1228,86441664356061815668711446),(1229,1474606),(1230,702645106968354840),(1231,118211594543254),(1232,12765709902292852490266),(1233,936862535235461278),(1234,114363102093451),(1235,316941969902793790644325449754),(1236,120407194837134),(1237,136905506619573),(1238,871548477747684348346489184288),(1239,871548477747684348347361263641),(1240,16980050077),(1241,21270183525946208735744790596692475933),(1242,1049438779339628574),(1243,12550865053),(1244,122407096840672632358789126),(1245,11622025292067889725502),(1246,2596440616365613470553899903827994),(1247,2596440616365613470552250971996182),(1248,2596448044005849295427189585887257),(1249,1094493471136735379),(1250,118761685926023),(1251,113813011087441),(1252,133601266843678),(1253,7047012391),(1254,2028466291749516073565333873770506),(1255,75264303285685782591512770),(1256,240188176162233725026115518486),(1257,8560307183028392280258),(1258,102815008792718),(1259,16712106200),(1260,124524082223690521716064288),(1261,777458686794480180998057615391),(1262,12765561280205473407007),(1263,2596440612436530886939045735743510),(1264,614085967264501865862003212471),(1265,15101239504),(1266,136903627759821),(1267,118761685926095),(1268,16712040656),(1269,86441110967250403264249873),(1270,136905573990583),(1271,129662016957052695708631072),(1272,269902968788159846498022473772),(1273,86441553801713007995387935),(1274,269902967976462551764787347462),(1275,118761685434451),(1276,12765709898993713274909),(1277,12617965721),(1278,118211594018951),(1279,6899902026121131114550),(1280,12483018798),(1281,12147990681),(1282,106389936675052950703570969),(1283,856719797112265680849350508615),(1284,15168364745),(1285,103916063924278),(1286,1135043461982617789),(1287,101167351849095),(1288,1062967723519713430),(1289,124257028849735),(1290,118761685434503),(1291,1089975025887764626),(1292,136903225057464),(1293,1026944424864284866),(1294,138554170278089),(1295,94905289007702009469853725),(1296,1026944424864309442),(1297,136905574121699),(1298,118761684885527),(1299,16617195862012035563948715911860674566),(1300,12416393270),(1301,86441553689108172293513230),(1302,86871888371745),(1303,1121529913448792245),(1304,10671570959),(1305,15571108022),(1306,8929061901822569136274),(1307,1089973376687267975),(1308,15704948842),(1309,118761685704839),(1310,71032952218554089573294274),(1311,114852675792886372848328764),(1312,1139547610493149365),(1313,1121529912375042229),(1314,15167184935),(1315,7969961822627082592394),(1317,133606435135689),(1318,8006855317920656318642),(1319,118208171458695),(1320,68916594069876203125751947),(1321,138554170351817),(1322,124259244040358),(1323,13893132430),(1324,8412683688093364576450),(1325,1876176),(1326,15167774855),(1327,986406529786888339),(1328,824246153117778006),(1329,963870386017198219),(1330,7158165463547197513866),(1332,11585118260682304167978),(1333,68917073748281311054282909),(1334,104878373558647647747260430),(1335,87421510344839),(1337,14027448415),(1338,12550848566),(1339,1135020364117319761),(1340,56826413423925238221193362),(1341,133606434980006),(1342,2810185202643485197580450396937041194399547424),(1343,1135026963334570077),(1344,8264857502583775559738),(1345,601703846640862854327546560650),(1346,9150593986187641815192),(1347,9150566928848098377817),(1348,8264979100320718872634),(1349,124825649582289029129912334),(1350,136123913954124955811270482328714163101705),(1351,3342435),(1352,55500015417953798553689371923616022542),(1353,118208171581587),(1354,1013422628717961364),(1355,4908875494824631247585896018624655),(1356,968387731351847059),(1357,1531950),(1358,9298172442927037055132),(1359,16241836095),(1360,12550848575),(1361,1135028616763613340),(1362,1135030815786868892),(1363,127556369473702),(1364,1135035764260479177),(1365,8412728728488490205378),(1366,16979836958),(1367,104576031423286146071388186),(1368,128651182932074),(1369,1013424825727049743),(1370,9150422813659485626426),(1371,136901480038566),(1372,75264044981722556277522626),(1373,5801308935653081399160779732934670),(1374,1117015867252736089),(1375,6752183951195412414550),(1376,8080547694432385982598),(1377,1089994265327247447),(1378,8929061902373466046630),(1379,16711876791),(1380,15771877406),(1381,47524647472956074955876746708392468512),(1382,136901748301977),(1383,9187505493132019638466),(1384,68917073743778261719703746),(1385,8412728725739174199490),(1386,7969822201690302128264),(1387,68917073748282960992985282),(1388,8154438261760695328822),(1389,716156463526002742),(1390,47524079416906560229018282467409649696),(1391,16711958710),(1392,851281496925184150),(1393,28412671558197507069829142),(1394,8965941869824183492743),(1395,8265123242997524987979),(1396,16712106168),(1397,136901882740917),(1398,100615985537171),(1399,102266795712559),(1400,101167351980179),(1401,100615985512601),(1402,12617965614),(1403,133056612335814),(1404,981870484633411611),(1405,2072825),(1406,1089984362675576847),(1407,963870386016215063),(1408,8633913996085943459883),(1409,4908897767164949881865371312963616),(1410,133056612335798),(1411,113260301639771),(1412,15033860192),(1413,5756041752418271895585),(1414,85772108308513),(1415,6862891406993494630427),(1416,58491143595836943402359827604752261152),(1417,3189303323845227978463814813855142347509456928),(1418,5801299032737230134013936458268698),(1419,5801001906877113450976767297970193),(1420,64683398121143515860746326),(1421,123315045737123898500644930),(1422,136351858237559),(1423,7896044218846057586715),(1424,1117012566570098778),(1425,117660429033558),(1426,85768416796703),(1427,6369300612288459218998474782474287),(1428,68917073730263064254103705),(1429,130869134838088025434701841),(1430,927786058224246799),(1431,133605024940118),(1432,1094492364644991023),(1433,94905289007684416478371869),(1434,6369300612286688061334925932847151),(1435,747786513489713412629932138510),(1436,1135043457754038391),(1437,7600896314764337471503),(1438,12214583359),(1439,133047417184335),(1440,86443767456057091137200157),(1441,3189303323845227978463814813855134099427287054),(1442,1116994974384054330),(1443,8264843959342521901073),(1444,14631207002),(1445,702645111263338527),(1446,9150512885652569923662),(1447,9150422813660022513722),(1448,7140022261010161634711677545709600),(1449,963853889651261473),(1450,1474576),(1451,5821675532434213929373439793758240),(1452,117659824758903),(1453,9298275989428407902297),(1454,480519911365231532640346253710353880178720),(1455,711652310518079505),(1456,86871619936289),(1457,52177310615867057922161622702686658607),(1458,9298140881437774815265),(1459,981897974504611855),(1460,471006295509478211812182361387403978334234),(1464,101167150817400),(1465,16241893533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404612,get4 s2404612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146e1f3851b0731 0xee428d85510bbd 0x177a1ccc3e70732 0x1a342a7451b8aba) (w 0x110c2a7c48b0c96 0x157440785630fce 0x5f407c8485049a 0x25fe1cc83e70772)) (q (w 0xe644bf83b90a35 0x1dda1ccc3990aae 0x1a3c18286170786 0xe6406383e702fa) (w 0x185e126851f0a37 0x13e4411854f1015 0x153e1dc84850e36 0xefc414883d0fd5))) (q (q (w 0x1564182854e877f 0x5f407c868f0aa2 0x9341cc80c707ce 0x15ac341454f8c2e) (w 0x93430bcae90992 0x93428f854f12ff 0x1e6410082d88a3f 0x13e440587e51012)) (q (w 0x5f434783be85b3 0xefe1f383050732 0xcd41df855905b1 0x5f434783050a36) (w 0x147c1cc80c707ce 0x260435b42d98aa2 0x195441b816500d2 0x20f440743bf8d1e)))) (q (q (q (w 0x5f407c83bf0916 0xf9c18282d9018e 0x147e1e187c88a37 0xe64063817d0d1e) (w 0x154c277454f85b2 0x1c6c24784f906aa 0xf9c0be80f9077e 0x1a3c1cc8555018e)) (q (w 0xb6616c851b0a9e 0x5f428f43bf8aba 0x158440344ef818e 0x13bc38d851b89f2) (w 0xf9c0be868f077e 0xb6616c8399018e 0x170c4678aaf165d 0x1ef409184430652))) (q (q (w 0xe663e787dd0f1e 0x2d3c5ad803d150d 0x13be17c8658877f 0x21643f58a870dd1) (w 0x2c9a28fcb511622 0x170443e8649135e 0x153e24288ff0b86 0x110c09183f5134d)) (q (w 0x2d243a889890592 0x209428f46e982fa 0x1dda38dc68f1122 0x69457187cd169a) (w 0x1dde11a82330186 0x14142888a4d13d9 0x152c25a8512904b 0xf4c2a284ba896b))))) (q (q (q (q (w 0xf3c25b82a2907b 0x2adc25a8503107a 0x130241ec825046a 0xf6a4c0c22f079e) (w 0x152c4c08237096e 0x20f4287850713da 0x3e43bb4507904a 0x30c38d454b82fa)) (q (w 0x20960be80f90eef 0x20f620f82b50d3d 0x26061ed83d50596 0x152c0f38511104a) (w 0xe6407c84850a0e 0x152e0be82d90ab6 0x156c374c3750dd1 0x20962a5824d048a))) (q (q (w 0x1c6e0be80f90e35 0x12e420f83ad0a25 0x8e41ed83d50596 0xe6407c8485104a) (w 0x1c6c061817d05b2 0xb2e2ad854b049a 0x8a425e84ad0d3d 0x152c12282cb0a1e)) (q (w 0xfbc1f986288453 0x276c215848b012e 0xc6443e88cf0c92 0x196401e85c30b82) (w 0x48c221817d1316 0x8d40f3873a8597 0x15643eb82cb0186 0x1f3c3ee87d30f1e)))) (q (q (q (w 0x1e7c09187ea8733 0x245405e821087df 0x13fc1dd829f0a06 0x1d841dd40bd84f2) (w 0x1aba108c0bd09fe 0x1a41a986b709de 0x23fc2a7816500be 0x2324108817d090a)) (q (w 0xe6411982cd1346 0x156434782d90ab6 0x143c52a42118452 0xe642838211045e) (w 0x156c114868f05b2 0x14444cf42118186 0x844277c23507e7 0x156c16c868f0732))) (q (q (w 0xb2c3eb42118452 0x1f3c3ee87d30f1e 0x9143b08a548597 0x30c1658211045a) (w 0xb642ad82290ab2 0xcac23442cb8d1e 0x8a4374899e8733 0x914126873b0596)) (q (w 0x84616c855b0422 0x1aba114c68f1595 0x58403486b70246 0x157410842cb82ca) (w 0xa8c14f84028423 0x143e264809513ca 0xa6c01e83551119 0x1cc40c988830e7e)))))) (q (q (q (q (q (w 0x14b41e782a28a97 0x8444bf454f8992 0x157c2b487ce8dd3 0x12143ee878f157a) (w 0x5941df89968ad3 0x24d4446805f06aa 0x157c38d854b0626 0x15a407880e90466)) (q (w 0x5f416c80c30dd2 0x1d5a074c68f01f2 0x84407483bf848a 0x152e44888f481d3) (w 0x203a2b4cb351011 0x19e42a546e98bd6 0x20622a5c0c302fa 0x1f6416683bb09fe))) (q (q (w 0xa410884a105b2 0x152e0d2854b0e37 0x1ad43e9c0690b95 0x152c11948258bbe) (w 0x8443ab40e981d2 0x3a6074854b848a 0x23d62508a550fb1 0xa3a4cbc1350875)) (q (w 0x7c411783030456 0x3a607482110142 0x8be12682c30d05 0x8ba161cb3f0f91) (w 0x2b743df46838992 0x7524d3c68f0f1a 0x179441b89a709f6 0x1a3c448851f0caa)))) (q (q (q (w 0x8d24d3c17d01f2 0x2a6439d49af9216 0x269c11a89af03e2 0x69416c82110d06) (w 0x27b62af80e9046e 0xe241ea8a091079 0x269c4d781f10e76 0x3e416c8683090a)) (q (w 0x3a411b81a5046a 0x20f610889ed0942 0x177c0dc84f90bc1 0xeea4d3c78f0fae) (w 0x2afc188888d09fe 0x6940f289a70356 0x297c39d41e58942 0x8dc2b281e503e2))) (q (q (w 0x1a3c4f6883d046a 0xb6410880e90d06 0xf641d1891481d3 0x267c16688c91346) (w 0x152c0744683918a 0x1e7c0dc880a81d3 0x28d40d58abe8a97 0xb9c2a78416907b)) (q (w 0x14b411a82a3075a 0x9340f184c915d2 0x153e13a875683c7 0x84425081e30eed) (w 0x15842b1848501f2 0x19523bbc17d01d2 0x224428f88ab9156 0x158c3478237034a))))) (q (q (q (q (w 0x12142b084a103c6 0x8440be8777077e 0x23d20f1c0f901d2 0x8442b082d90e36) (w 0x1a0c52a477781d2 0x78c3bb87d911eb 0x8442b084a105b2 0x1c6c34141e381d2)) (q (w 0x13e433c87d714aa 0xb642b084a103c6 0x2a2a074c0e90422 0xf620f1c64906be) (w 0x1c3b24211859a 0x9a438dc00d0346 0x174256828f04f6 0xbfc091870684d3))) (q (q (w 0x1f2440387e700f2 0x16ac48147078cf2 0x1c1e383879a8ecb 0x29543eb84f91049) (w 0x8b426082b90e0e 0x2bec34780c304d2 0x15542a885530942 0x8d42bc869e845b)) (q (w 0x8b41df805d095a 0x5f416c80e90aa2 0x1efa074c0e90aae 0x58403c8b3b0246) (w 0x20ca116c68f02ca 0xb3449a82698536 0x1c1e4f785fa85b3 0x11323bbca890f21)))) (q (q (q (w 0xee40748711049a 0x141a226c0e90e42 0x113438a8507849a 0x1136074872101d2) (w 0x2d74245830511d5 0xc1607480f90d1e 0xe541a482b913c1 0x184c2cf837b00ee)) (q (w 0x126c24e8a090cb6 0x137c093812506ea 0x18ec3328aaf0852 0xbfc24586490c3a) (w 0x12142ad871711d6 0x1c5427d87050e1e 0x1c342ac871f0372 0x3a4389844d060a))) (q (q (w 0x1a9a03bc0e90e42 0x3e403b830596be 0x2b1c391407781d2 0x3a403b83dd07ea) (w 0x105c048897e80ef 0x2ba428782a3075a 0x3e4242824d0992 0xa8e03b80e90e3a)) (q (w 0x21dc40c81e70179 0xb3438e84ef01e2 0x2f41228876817b 0x19542d48a1f0dce) (w 0x13e4337848b116a 0x156c38f871711d6 0x1c94386868f0ab2 0x3a4151872307ea))))))) (q (q (q (q (q (q (w 0xc14074872100ee 0x1c842a880e901f2 0x1de07488f101d2 0x1d444c483630e75) (w 0x2ba42ad85231692 0x280c51c40bd8a0e 0x8d441b8b4081d3 0x6424581d90caa)) (q (w 0x1fdc07486fd08a2 0x1e6440587b10e8a 0x440c98ab681e3 0x68c34f80070547) (w 0x25d2182ca03001a 0x8d425a80d50ab6 0x290c0f385230606 0x1a3c05e40d5848e))) (q (q (w 0xac1e78978817b 0x25dc13c8182848f 0xc1406a827e8307 0x35647c88670306) (w 0x8a43f2852316ad 0x2f427c855b15d2 0x2f603b855901aa 0x156c35182010db1)) (q (w 0x122c416826281ab 0x1b920c1c4430246 0x35603b86d101aa 0x26243a881b90305) (w 0x60e1368a03109a 0x7641f982231625 0x16a45b180e30d56 0x122c4148655106e)))) (q (q (q (w 0x1a3c242818311fe 0xa3c078826d017a 0x2f62ad855901aa 0x2c9435e8a030265) (w 0x5fc35180d582fe 0x1afa05ec077017a 0x1e6440587e50402 0x156405e84f90ab6)) (q (w 0x3c60ec8018817b 0x4ce3478b1f1629 0x1d5a0c1c26906a5 0x22445a142239406) (w 0x1bbc08887908453 0x1a40b18abb04d3 0x122c32a88370d82 0x1a3c242822311fe))) (q (q (w 0x1dc05e855f0dc2 0x2f403b86e101aa 0x1e6c07886fe86c7 0x1aac3da87490ff6) (w 0x17ac41440f18bbe 0x28b4111880f01e2 0x1b8430b82231182 0xd8c05e80770d1e)) (q (w 0xc1647c8304817b 0x1a8a078c0f1101d 0x1b4436f86d90aea 0x1af434f86aa86c7) (w 0x110c47785751646 0x13e406a89890ea2 0x280c14780e9109a 0x1aac28883d486f7))))) (q (q (q (q (w 0x7843f4444d81c6 0x1e3a0f0c48507ca 0x1f5c35a87cf0aea 0x78427c8808896b) (w 0x28b422684b507ca 0x15642ad836306f6 0xf7456380770d1e 0x38c0164363817a)) (q (w 0x2b1416483e51646 0xb61ee8a03051e 0x38c1148683046d 0x78441c87d90b92) (w 0x2b1c0168a2d0d1e 0x43c04641e187ba 0x1e7436187010fd2 0x1cd400c408d9022))) (q (q (w 0x1bcc3c687a10f86 0x8dc34181d90f9a 0xf943ec80e30d56 0x3c40f084fb011a) (w 0x1b8401688ff145a 0x1a3c24282130abe 0x2f41ee8ac700ee 0x1dc370401986c6)) (q (w 0xdfc083402d86c6 0x28ec50483d50072 0x13e44dd410781c6 0x78634788090ad2) (w 0x1e3c2e1887d0cad 0x1f5c37a87dd163e 0x41c0f083e50266 0xb41118a2d01e2)))) (q (q (q (w 0xd8c00c84a10aca 0x6605e83dd158e 0xf5408283a90181 0x21da016c0e30d56) (w 0x6403b86c91406 0x2b1c1e08ae8817b 0x1c3437382730d4e 0xfcc35540c18e4a)) (q (w 0xbfc45a871301c6 0x1c5c2578327078a 0x3042ac871f0ab6 0x2f4373845104e6) (w 0x156438f84f90372 0x1c9403b86c90d1e 0x6439080190e1a 0x92c12289768033))) (q (q (w 0x154400cc0770032 0x26644c586f6817b 0x1f9c2ba86c08183 0x154c2aa879b100e) (w 0x6205ec0bd0032 0x1b8200cc0bd155a 0x2f603b80190aba 0x13e403485df0b95)) (q (w 0x202436186ab0186 0x11cc30b87630a56 0x1a3c125855d0ac2 0x219a078c019017a) (w 0x41e5a586e304ee 0x23e443382750cb9 0x1c02099c24b159a 0x41c1258133136e)))))) (q (q (q (q (q (w 0x6403b80f102f2 0x1ff4071852a80ef 0x2f4125855d0bbe 0x3c600c80770a6a) (w 0xf741f2802d0fb1 0x1dc2ae868f1052 0x26dc242856311fe 0x3c400c80bd0496)) (q (w 0x642b0855d1182 0x18453e87bc80ef 0x74a030c5ab0c92 0x1bec32e40f190ae) (w 0x1bfc12589b6820f 0x2f403b855d02f2 0x23c400c85570032 0x1a7c11a40198032))) (q (q (w 0x2d4c0c380ef0d7a 0xb241fa852f0916 0x175c2b6851515d2 0x6e417486550d26) (w 0x25dc3a88a390886 0xa3c136884d1312 0x15642ad801909ae 0x294c290841680ef)) (q (w 0x15645638ae90a0e 0x2d8c55e8706817b 0x2602099c48511fe 0x3bc11a81e70a22) (w 0x2af4099882882f3 0x28e20f0c48511fe 0x156426b807709f2 0xd41b0808680ef)))) (q (q (q (w 0x71419089f1039e 0x5242b7837704c6 0x1a3413987090232 0x16b42df85a90c76) (w 0x1fdc37e86bf0fca 0x1b7c3cc880b0f62 0x2cc432a86490c96 0x23fc0f0848b09f2)) (q (w 0x2af42ad8077161a 0x2f400c855902f2 0x135c4b74077890a 0x3f401781b4838b) (w 0xedc24d80ab09be 0xadc17c85250a26 0xae403d885106a6 0xf2422d837506f2))) (q (q (w 0x30c07589d10066 0x6bc0f981e7046a 0x19542dc858b0b0e 0x281432486650c62) (w 0xd04048896f030e 0x1e7422181c508d6 0x1abc3cc87910f1e 0x1e543c4878b0f3e)) (q (w 0x1dc14087970da2 0x2f40bc8abd0832 0x640d784850ab6 0x135c49340778ab2) (w 0x1384296409195da 0x105c50c82e71252 0x2ba411783ad01de 0x116a055cac70992))))) (q (q (q (q (w 0x116a05ec29b0626 0xae41a9807b0c4e 0x30c07280bd0792 0x1ec48a834e81fb) (w 0x80c1db8615001e 0x2f40f888f70342 0x1d5a05ec55f0726 0x3f411a80bd1306)) (q (w 0x1f5432486310fb2 0x177c55e84190916 0x157c23588ff146e 0x2f624280190156) (w 0x1abc36286890d49 0x16a40ea806d16ce 0x2d443e486550bca 0x76424288ff161a))) (q (q (w 0x160c11b81a5046a 0xe8c054899481fb 0x2a6166899f07b2 0x3f432487a50b55) (w 0x3bc11a80a916a2 0x24447f8b0d017a 0x6403b80ab0abe 0xa043cd40a9890a)) (q (w 0x2a603b80a90157 0x8bc1d683cf082d 0x1324574852d14a6 0x116a05ec4a1158e) (w 0x116a07ec29b0622 0xd3c1a6807b0532 0x17c0ea40fd81fa 0x3945328173034a)))) (q (q (q (w 0x3f4009800b0272 0x18441585e506aa 0x177c55e88c10bae 0x15940488b0d146e) (w 0x1dc05480bd0032 0x22ac5a84061890a 0xe240f840fd80be 0x5e61dc899f03ca)) (q (w 0x5e433c86e901f9 0x23140d28ac102e6 0x1840778235046e 0x15940488b0d146e) (w 0x1dc05480bd0032 0x18603b80ab090a 0x194203bc52f0fad 0x1440df40918256))) (q (q (w 0x4ac507845a80a3 0x3bc462816d02e2 0xe408440a995da 0x219c182827e8157) (w 0xa9415480ab082a 0x283c22d81e71186 0x5c402581af046a 0x412055c0db02da)) (q (w 0x80c15282a9082a 0x283c22d80a903e2 0x5b40b8804b046a 0x2a61828aed01b6) (w 0x2a4147802104fd 0x121403080db0156 0x110c31740618032 0x15642ad86470e7e)))))))) (q (q (q (q (q (q (q (w 0x220c3168a610a5e 0x18bc2ac86468153 0x4bc297873f0886 0xa04054816d157e) (w 0x1cc444183f5030e 0x92c365862d002a 0x645768061049a 0x11c14680be8153)) (q (w 0x92c122812b02de 0x9457240ab95da 0x2ac05480eb02e2 0x18ba054c01900c2) (w 0x4cc4c48a390502 0x2ae24288ff157a 0x50415080050101 0x3bc0b681710096))) (q (q (w 0x642ac855b0156 0x2a4586824d048a 0x230a054c0610496 0x2ae02580810542) (w 0xc3205ec04b0281 0x2a41df40fd8272 0x2ac0b8406180c2 0x1f2a054c0ef02da)) (q (w 0x1b02055c6c300da 0x7c285413395fa 0x5ce0b481e88273 0x1ce20bcc0dd1101) (w 0x95458e41af8426 0x6fe1408260836b 0x1a220e2c28104c5 0xabc55441cf8502)))) (q (q (q (w 0x796007853a83c3 0xd0a0f4c2811095 0x11c41d041f188f6 0x8be1598a3c8453) (w 0x26b2130c2a50eb1 0x14c4110426388ea 0xa8614085d88443 0x2b8210fc595043d)) (q (w 0x129c4f84305840e 0xc461408aba861b 0x2c5a189c281064d 0x129c33643278516) (w 0x80623882008683 0x89a010c2070041 0x120444f4227831e 0xd8e23886528687))) (q (q (w 0x21ca1bdc2811379 0x13ec438437f88ee 0xe4e0c789528713 0xf121d0c4830785) (w 0x60405643a98502 0x73614381cc815b 0x2cf204fc09f02e5 0x4c0f241738b1a)) (q (w 0x8be153822e83cb 0x98a130c2af04c1 0xa1c11042638b2a 0x87e23a821e8443) (w 0x2aba1d6c593147d 0x11f419343b788f6 0xd0e2998342864f 0xe821e0c28113b5))))) (q (q (q (q (w 0x15741df43a18516 0xf162a7828e8787 0xfce2ae83c38786 0xd7c1a2406180c2) (w 0xdce1568372882b 0x24240b68a9702e1 0x9c070441781de 0x155c03040e193fa)) (q (w 0x1abc0c386d08833 0x43451881e8889b 0x6e42eb83a90bca 0x262451c828109f2) (w 0xefc147826d04f6 0x18400c85df0aa6 0x10660308afb0832 0x15e222dcb590591))) (q (q (w 0x154420c4471848a 0x46437e441980c2 0x11de231869108eb 0x12c5788a0f1185) (w 0x12d6077816d02e2 0x20f402e84ad0021 0x5c402584710772 0x155c2a880ef02da)) (q (w 0x6600c80610832 0x138c26040618fe2 0x201c1b6894b1346 0x175c1d084f90f92) (w 0x238c0b282b9106e 0x1b043708069018e 0xe862ef868f0e42 0x1f641d083eb0dc1)))) (q (q (q (w 0x10662ac88fc8743 0x156c3868a1f0e2d 0x273c56344ef8aba 0x12644f1841a8a0f) (w 0x148608c87028a1f 0x14963c8844b0ddd 0x239c0b8801f0071 0xa3a295c0db04c2)) (q (w 0x12c040453b877e 0x3ac50781708af3 0xcc1a088428bb3 0x6cc2d9868b05f6) (w 0x13ec1d485ab131a 0xdb409987c90542 0x143c08c844b0302 0xc1455286ff0186))) (q (q (w 0xfac14081f309ae 0x1e6c40787570fce 0x1b843ec880d0d82 0xf0c29585df0e92) (w 0xefc29d826d00c2 0xebc4c28080860b 0x12544b5836d0836 0x17ae4d48459092e)) (q (w 0x143c179855f09e9 0x184e0d08499092e 0x4f40b7804f0875 0xe8c154819f0c2f) (w 0x2642313c4950836 0xdc431384530f6e 0x17ac13f81a10c26 0x3f4295828f0bb2)))))) (q (q (q (q (q (w 0x1841e18305077e 0x1adc0bd86d8860b 0x5ec35243bf8e2e 0x1a40bb8a2a8bb3) (w 0x1c8436087e70dfe 0x267436445eb8d1e 0x189e13a82c88c27 0xe82317c98f0931)) (q (w 0x1a9c34386e70302 0x1762329c3050d92 0xe842ecc61302ea 0x194c5b983a1860a) (w 0x31c0bd87d28cbb 0x1f6c37187230d86 0x177c00c87f10cba 0x31e182868f0a76))) (q (q (w 0x26621d0c3a10ca5 0x102c50d465382ee 0x194c37f465d892a 0x84061879b0d82) (w 0x153c41c85c904fe 0x92c14785df0e42 0x88c182868f018e 0x1c40c40c7818e)) (q (w 0xdb428782af05ce 0x177e13c873710c2 0x1fc42ef83a11019 0x13ec18280190a76) (w 0x158451c4305818e 0xe86125828f04ea 0x19ec11784b70605 0x1edc3e48807056e)))) (q (q (q (w 0x37c01c810b0816 0x9fc0d0820d0042 0xa3c3f883a104c2 0x13e418280190496) (w 0xc1411180c709f6 0x1c00682a28043 0x14d413a81a316e2 0x2baa063c24d11f2)) (q (w 0x25fc01040df849a 0x5c42bc816c8043 0x84238875684ff 0x1264021850e8043) (w 0x14e411c404392c2 0x1a443b42a38a26 0x1a7c11586bd02e2 0x6940f4805f0546))) (q (q (w 0x178428a86350b4a 0x6e434a869b0b1e 0x28e41f5828109f2 0x116c3b0873b1312) (w 0x91412589770592 0x15642ae828f0476 0x6e403b422b8042 0x17e42d281d10c0a)) (q (w 0x20d4546407796c6 0x16fc04380850066 0xd1431285ad0b72 0xdb43c6806d05fe) (w 0x2ad4287818106aa 0x1e543ce878f0da2 0x1a72042c72f0f12 0x1a3c38681770222))))) (q (q (q (q (w 0x1e4429280850a56 0x1bbc2ad80c303c2 0x7cc0f38279046a 0x8ac13689890d5e) (w 0x1e7c00c8793100a 0x842ae85590f32 0x27d2042c22b051a 0x1c244c6884306f2)) (q (w 0x754225806d00ce 0x1bf42ad81a50fca 0x28e435f82790606 0x152c0dc81b70fae) (w 0x233c2d282e9031a 0x1a642c785d70d16 0xa0413680210b56 0x156c0d2807680cf))) (q (q (w 0x19c22d82790606 0x842ae85590456 0x1b7a033c0850502 0x19a03bc7d707d6) (w 0x28e2033c22b051a 0x13d447084b70606 0x7841b6849713c6 0x13e420c86790ff2)) (q (w 0x64115855900ce 0x11dc3f240678042 0x115c24b408588c6 0x842a88066810f) (w 0x1e3c1f287928043 0x280413a899a80cf 0x8ae122828e83a3 0x28b435c8b470e31)))) (q (q (q (w 0x1264285810a851b 0x7460e88af48547 0xf943ee42e98042 0x6c40e243058fea) (w 0x9cc08781be8363 0xe8651b80a8837f 0x12c0028a8313f9 0x12e44a685128833)) (q (w 0x2944e181eb07b6 0x12c20c8abf0716 0xee4077816d02e2 0x10662f281e883d7) (w 0x116e343822b10ed 0xb612584010059 0x92e3b680190fe9 0x201a23bc24509ad))) (q (q (w 0x12e637f879b1666 0x142e313822b0591 0x17c55988d51121 0x14e6166894a8a2b) (w 0x184500453b85f2 0x145c28c86a880c3 0x112c41a89f90ada 0x12e40df855f0fce)) (q (w 0x16ec43e88cf0d1a 0x9cc08781630b86 0x1b8437f879b0e42 0x105c1d044b9901e) (w 0x14542ec84b88743 0x1c8401683b90426 0xf0c030868f0786 0x1d5a030c2e90742))))))) (q (q (q (q (q (q (w 0xada030c06108ee 0x157c229845503c2 0x142c109808c8787 0xba451083c3087a) (w 0x643f988010f72 0x23423b82c8811b 0x1a3c00e80610e46 0x28aa030c2e90742)) (q (w 0x1e4437786af00d2 0xbfc29c8adc811b 0x17ec18985c905f2 0x9cc27784af0896) (w 0x1c9438f87170372 0x1e321d0c70d0dce 0x233c224842d0a76 0x1e6404681110b86))) (q (q (w 0x1e7c3c885250dde 0x13b430485e8811b 0x6cc19081fd03be 0x51c41a856f0ada) (w 0x6fc22581c50292 0x202c37e86df04e6 0x1bda0fec1e9028f 0x7f43f587e50cae)) (q (w 0x21f434685a515f2 0xc442e185c70b76 0x16940f441fd811a 0x1d8452e43218b8e) (w 0x7ac094804b157e 0x12d40b68171048a 0xc9a224c3b901de 0x17ec2e486b9051a)))) (q (q (q (w 0x1be43f787df143e 0x643c9824b0e32 0x6041d0424b9402 0x12e637386c90d4e) (w 0x145425c85d903f9 0x1564109824b005a 0xb6347855b1402 0x199c24e85670cd1)) (q (w 0x7d40ef85e90c0e 0x6e41e081c5011e 0x29141a4408f8246 0x17e42d2862103ae) (w 0x23d439b82ff011e 0x48c19081670186 0x2d2427c81b90a2a 0x1d443b08a391612))) (q (q (w 0xb423b898908b6 0x280400c84490d1e 0x1842ac855d0ab6 0xd4a016c2e90426) (w 0xa64007829b00fe 0x60435340618012 0x1fe2ec86130dce 0x1cec16483e51611)) (q (w 0x7d6033879c811f 0x7f603c83210651 0x2882125c2ff0711 0x11c458481a308be) (w 0x155c50080190042 0xb402e84cb095a 0x1e3448687be8043 0x10ac1cd8536805b))))) (q (q (q (q (w 0xbd4081405d885a 0x187c0f842e9820a 0x144c2a8894c85eb 0x4dc09d862c8737) (w 0x63c1bd872e8783 0xbe44e3445b831a 0x12e648a834c893b 0x1efa067c4a1019d)) (q (w 0x13be58387170906 0x5b2285c55b146d 0x142e075850b027e 0x225c2af855b019d) (w 0x128426040cf8a16 0x6ac30882d3070e 0x17f2067c55f019e 0xc43a89631282))) (q (q (w 0x11f43f1450b819e 0x1407045178e3a 0x149623d86b681c3 0x14de3e4847b0fcd) (w 0xfdc1c8850d0981 0x6ac3088a3b05a6 0xfe400280cf0a16 0x17fc23e873e819f)) (q (w 0xe4602783508357 0x120e39084830f91 0x11f63f3847d0e41 0x142e14c829b0699) (w 0x143614e829907a5 0x6ae00780130355 0xadc49982c50dd5 0x3c00989688a73)))) (q (q (q (w 0x3f430b89688a77 0x114c44b80cf0746 0x1e422b3c3f912c6 0x1f322bcc78d08f6) (w 0x28422d6c7eb08f6 0x17661fc845f0ae2 0x24722efc49707f1 0xadc0f082c7061e)) (q (w 0x177c22b845508a6 0x225c43a88ed11be 0xa644a5430f87f2 0x177c52d84350786) (w 0xe7a21ac3f90aaa 0x14ac1fc439f80f6 0x247427184ba8bd3 0x106c02184cb058e))) (q (q (w 0xc3c43089e30bd2 0x251a187c43507f2 0x15c44a1874b0ab2 0xc3c4f484c9065e) (w 0x26c44c87a70bbe 0x125a187c3f9086a 0x259c29d85550786 0x33c1fc830f12c6)) (q (w 0x291c0cc8a54861f 0x28820a2c2cd028a 0x13c0a283fd0cee 0x223416683510536) (w 0xc3c06783f91192 0x1d6c23d875e8837 0x12ee29286b2886b 0x132e379847b0ded)))))) (q (q (q (q (q (w 0xee40f28a5b1441 0x292292c3f9061e 0xf6c461822f096e 0x24fc219804b0aca) (w 0x278c0b68171082e 0x17641e180cf0932 0xfe452d852501de 0x29618783b903ca)) (q (w 0xf6428884b70471 0x11940f5423987aa 0x6f411c893f096a 0x2942ac855d09ea) (w 0x3bc0f285250bb2 0xfe452d830f0772 0x156c20d8483014b 0x29620d80a509de))) (q (q (w 0x7961fc836d0905 0xdb4277855b014a 0x2a20f5c0a507f2 0x10ea054c1eb019e) (w 0x20c41c78969027a 0x294067856701fa 0x2a44b1896703d6 0x3f424a83f881fb)) (q (w 0x259c29d896312b2 0x2a405280cf07f2 0x156c05283f906da 0x33c0548962819f) (w 0x29605283f906da 0x223414d8309127d 0x2a61fc848314b6 0x2a402084810e41)))) (q (q (q (w 0x120c5398563014a 0x2a624183f9125a 0x223414d830b127d 0x2a6054847c819f) (w 0x2a207ec0090355 0x6bc08f40a98ab6 0xfe41b685de823f 0x2382054c0a909de)) (q (w 0x11541fe893f0532 0x14e20d5ca5b08a6 0x115452d81ab0a1a 0x120c05483f908a6) (w 0x20043dc82b68357 0x6aa0d7c3ff07fa 0x6ae2ad81e50ab6 0x115c163897b03c1))) (q (q (w 0xadc44b888903cb 0x2a4229845511be 0x6ae0d588ed07f2 0x7ae4468325049d) (w 0x14fa127c3251119 0x2182163c5850afe 0x2a41fc824f127e 0x13bc43a80fd0a2e)) (q (w 0x13bc1fc836d0356 0x4c4ab40a98356 0x1dd207ec009001e 0x209a0d5c0a515b2) (w 0x12840b680c3079e 0x16342bf855b086e 0x10c412083dd0152 0xfdc22a81af0802))))) (q (q (q (q (w 0x14dc127c55f07f2 0x1f92187c5df0356 0x1e24058441788f6 0xb1c2b684a704e6) (w 0x19fc34686850b72 0xb1e2c2857f0a86 0x16342bf82950f41 0x12a405842958b0a)) (q (w 0x30c112818b058e 0x1634001803b04fe 0x1a142f985b90152 0x1614120857f0a86) (w 0x14073827e8163 0x3b40b642c78152 0xb1c0a089570837 0x140426184bb0162))) (q (q (w 0x1004218843d07ba 0x132c19783170356 0x254407e893f08ca 0x157414a80a907f2) (w 0x16b44aa843d061e 0xfe44a880fd08be 0x2c62ef81ab049e 0x93c05885590a6d)) (q (w 0x1f1a058c5df0356 0x12641fc41ab882e 0x125a058c0b1049f 0x259c4b682c79292) (w 0x2c44b183f9061f 0xfe424b81eb0163 0x10c6073893c882f 0x296c1fc80cf0161)))) (q (q (q (w 0x125a067c417049e 0x2c428583f9126e 0x1ff220bc24f019e 0x33e06784170ab6) (w 0x33c04d855d0081 0x33c04d87d9014a 0xfe428582c6819f 0x2c652d80cf0162)) (q (w 0x93a067c0d90bf9 0xfe44b1824f87fa 0x93c1fc42c78162 0x1584021424f8162) (w 0xfe442e824f0082 0xb1c04d80b1014a 0x1f6423f87c8858f 0x105c2ad82c6882f))) (q (q (w 0x79450d424f849e 0xabc15682a507f2 0x2c612782c70162 0x7962bb8853051d) (w 0x93e409850d14b1 0x1e0437686570edd 0xabe26489d2854b 0x29404d85610081)) (q (w 0x258c2c481bc858f 0x26c24b88990f4e 0x2c41fc849907fe 0x103c1ff830e8137) (w 0xc3e1fc80b10932 0x10ce25584ad1465 0x103c24b80a51292 0x26c05883f90932))))))))) (q (q (q (q (q (q (q (q (w 0x26e04d830f0a16 0x2c424c83ff058d 0x26c2af809b07f2 0x16f43e180ac8137) (w 0x195c15085fb00da 0x13ac0e540ad84e6 0x176c0ed839308f2 0x1b43f081e90bee)) (q (w 0x2b448781190226 0x17c40c581a9034e 0x132c13980a512b6 0x10f414a81ab0372) (w 0x2944ad82410b5a 0x2b64ae84bb12aa 0x157425084ff1465 0x21ec22f80ad0af2))) (q (q (w 0xec052833d0186 0xe9449d80e712ae 0x251405480fd056e 0x25441fc849112c6) (w 0x29621a809b0656 0x29404d837107f1 0x3f44a88ab8814b 0x26c19583f90922)) (q (w 0x26c1fc8371014a 0x258c51083f8814b 0x29605280fd12a2 0x7b2054c3ff11b1) (w 0x144a056c85b1216 0x292058c3a50762 0x29604d83f906da 0xfe41b889491441)))) (q (q (q (w 0x2942ad87b70136 0x3f6052855b0ffa 0x3f4052855b082d 0x3f606c8170814b) (w 0x26c1fc836d0149 0x157c29b8559014b 0x26c1fc836d014a 0x50407383828137)) (q (w 0x9c44d40a5953a 0x6ae29887808227 0x3bc076819f04ad 0xf620e5c17110c6) (w 0x72c04f88550226 0x2942308129029a 0xa8204fc32b02b6 0x89a052c8090156))) (q (q (w 0x6e411287b10fee 0x1a6c1d480850b46 0xa82042c09b0a62 0x1e04356811380da) (w 0x44c3e6414d8eea 0x2142c8880b0d8a 0x21633c80a5029a 0x2d9c2d0854d0855)) (q (w 0x2da40e981a90526 0x188412d81dd044a 0x26fc2d188cf0b4a 0x116c34d86990b1e) (w 0x9cc59c41138136 0xa9446641cb8a7a 0x10f434c811310fa 0x44e04d867906aa))))) (q (q (q (q (w 0x1fac2a5806d0495 0x26c40586c50f9a 0x1644139870083db 0x7b404281cb0226) (w 0xbd41db408586aa 0x44e3c8878d0f32 0xec08680850039 0x92e04d82810256)) (q (w 0x9041d481b90dbd 0x19e40f685310b22 0x9b400e80a5029a 0x434125823b051e) (w 0x92e04d828106aa 0x202c3e683b70fd5 0xae4125811284b7 0xe9406180ef07a6))) (q (q (w 0x2a740b88863072a 0xee404f812b0096 0x15742ac8551087a 0x27e24c8355021a) (w 0xb942a4850507a5 0x2a415b424b85de 0xcac04f85ed0496 0x664058409f8932)) (q (w 0x2a7407380ed117e 0x92e04f855102da 0x39c07684a31321 0x92c230849902da) (w 0x14843f5424b813e 0x7a423a87e4852b 0x243c1a386250bca 0x1b7a163c09b0cf2)))) (q (q (q (w 0x29415082e58482 0x8ec147826d029a 0x2bbc1aa82c7010a 0x14c42c8886c810b) (w 0x1dbc3c6879d068e 0x19e415c81ed010a 0x19405483d315de 0x37402f8395074a)) (q (w 0x2a741aa80c301de 0x2a8c24c816d02de 0x15742ac85510772 0x26c04f824b0076) (w 0xbfc0dc838880cb 0x1f8c3e287f90f2e 0x2bbc04d83551322 0x5b402f80ef1402))) (q (q (w 0x194230891b0932 0x15742ac809f0496 0x8c1ec40658136 0xedc37e4027804e) (w 0x71413986f30dee 0x3042e1887d119e 0x73a042c09b15f2 0x1fdc3f286fd0726)) (q (w 0x69c0d981b70522 0x3c459b81e90352 0x170c43e8af903aa 0x26c18885c70b4a) (w 0x15642a881bc813f 0x51c3f240a594b6 0x224c30281b90b22 0x1f1a054caf90502)))))) (q (q (q (q (q (w 0x171c0dc8621068e 0x19e41d082cb010a 0x15742ac85511566 0x216500809b06aa) (w 0xa241ea80c3087a 0xe941e982b90aba 0x19424c8551153a 0x9443b041478136)) (q (w 0x35c05680b10546 0x1942ae814700fe 0x257c15a89450766 0x2a7455183a507aa) (w 0x13dc42741478aa2 0x1f3438182950d8a 0x15640a388d31016 0xf4c15c849906aa))) (q (q (w 0xa242a88a9d074a 0x44a0a3c55d00ca 0x1c343c886ef0222 0x44c14080848227) (w 0x26c2ac855d06aa 0x1b1427b88da810b 0x1c9440587cd052a 0xa042a8807f010a)) (q (w 0x15642ae83550226 0x30c089814701c6 0xe941e983d50572 0x10f424c8a9d06aa) (w 0x1942ae85590aa2 0x172c03586b6810b 0x26c016809b121a 0x1e5c0f0887a805b)))) (q (q (q (w 0x44e298884081c7 0xbfc0358a6d076d 0x1fe435e812309ee 0x26443f187c50e3a) (w 0x10f424c809b06aa 0x214032855908c2 0x15642a8808501c6 0x3bc11c40658aba)) (q (w 0x38e1b98398810b 0x191c39f81130c59 0xe2c013812b0e66 0xcf40b8816d06ea) (w 0x20a2077c55901ba 0x1b545a681870a62 0x1f0435987cb0eea 0x79428941138136))) (q (q (w 0x12cc07380ad0162 0x15742a883d307aa 0x14c43564147810a 0x17940f4806d0156) (w 0xbfc42084290c8a 0x169a055c09b0502 0x1b7c1af8531030e 0x1fbc3c088090d7e)) (q (w 0x2d9c244414d8136 0x44c0a680ab1642 0x2ae04d86790502 0x2ac50180ef0e6d) (w 0x2374042814706ea 0x1942358559087a 0x28040de82810aa2 0x154452d84f50aba))))) (q (q (q (q (w 0x194071809b0ab2 0x281c0f840858aa2 0x26c17f861d0c76 0x2b9c1b587188157) (w 0x3be3bd87ef0db6 0xbfc41c89dd1369 0x44e04d828109ee 0x1c7c35f812313d5)) (q (w 0x21ac41b863b0226 0x3bc5a886550c92 0x18f2077c09b0502 0x1f9435b86d9018a) (w 0x3bc59087170ef2 0x1aca077c09b0502 0x1c4c3e387bf0aea 0x6e441d41138f82))) (q (q (w 0x51e43b8a391692 0xa3c12988dd01dd 0x19e40a382791406 0xa0444981131122) (w 0x1b6c4c9871881df 0x354584411396c2 0x5360898a0310ee 0x5340a3847701dd)) (q (w 0x10f444986791122 0x13d4042828108d6 0x154403280e314b6 0x2ac4ec40858ab2) (w 0x9e413240ab8136 0x1134501898881c7 0x10f4357835f0156 0x1e643c6879108d6)))) (q (q (q (w 0x1943c985930ab2 0x15742a880850f3e 0x9cc29883a880cb 0x243c3ba81b90b22) (w 0x1f1c3e687cb0de6 0xc4a042c09b0cf2 0x2ae04d811904e6 0x1bb4077c2410ec9)) (q (w 0x26c38086c70a7a 0x2ae17f80aa828f 0x1b643bc8b2101dd 0xa040a380ab0fd2) (w 0x2ac38041478136 0x51e0a385910fd2 0xedc03687410c89 0x51c3f582950d8a))) (q (q (w 0x3ba0a3c2810372 0x1e042c880ef8a62 0x51c40588090dbe 0x28042248679010a) (w 0x296c27a887b0986 0x12441ff840107fa 0x15742ac8551087a 0x26c140806507ba)) (q (w 0x280c2a3841e810b 0x13d4584814789ae 0x11a43f682ab0656 0x15642a8808508d6) (w 0x2a2042c0650756 0x21f4346854b013e 0x2be42e180f10b76 0x145433c83a10622))))))) (q (q (q (q (q (q (w 0xff452d887b1126 0x154424883ff0802 0xa04032855d0ab2 0x191204fc09b010a) (w 0x277409186b91656 0x1f043f78ae70e32 0x156421e809f0fbe 0x1fa04fc0850502)) (q (w 0x10041fe8a5b10f6 0x53423540a98922 0x27c054c5510152 0xe22042c065010a) (w 0x6e400a835f00da 0x1c008800d05fe 0x51c39b8b491472 0x15742ac84f51402))) (q (q (w 0xcac15982ab0502 0x121423583ab08d2 0x202204fc09b0aa2 0x27c04240f18356) (w 0x2bbc077408580ca 0x1b442c884490ede 0xf741ff84010f3a 0x1e5c27a84c30f3e)) (q (w 0x26c2ac85510aba 0x27c0a3846a813f 0x13d417989891402 0x20541d585590aa2) (w 0x13dc04d855d0f2e 0x27e2ac855d0f32 0x13d4179887b0119 0x23604d8797102a)))) (q (q (q (w 0x164c20a88cb0915 0x224c035808d0f26 0x10f4054868f0d5e 0xbfc2a8879f07ba) (w 0x15643cc84f70f22 0x1943c6809f0e1a 0x19604d80850aba 0x82042c241104d)) (q (w 0x214396408d8136 0x10042c886d3011a 0xf74061828107fe 0x23143c58469035e) (w 0x4c15387bb0a1a 0x2414c82a9001e 0x15442ae8065053e 0x216437887a80cb))) (q (q (w 0x11a204fc1b90155 0x1232054c2ab055a 0x26c1af806d03c6 0x51e29189d681df) (w 0x1f3453b825f0d89 0x38c584414d8136 0x26c01088c68357 0x1f7c19487188043)) (q (w 0x2c242ca82c8835f 0x78e0bb8014836f 0x6e430285950fdd 0x79604d82591402) (w 0x1b520f6c1b9107d 0x3ba0bac6f302ea 0x18a20f8c4fb05fe 0x26c4c3423987da))))) (q (q (q (q (w 0x97e298880c8497 0x5920b0c09b02c1 0x26c24741658136 0xa2604d848a84cb) (w 0x59a0b1c09b02c5 0x26c21641678136 0xace04d842a8523 0x121a15ac09b0919)) (q (w 0x26c1e442c78136 0xbbe04d83ca8597 0xd1217ac09b078d 0x26c1a3430f8136) (w 0xcae04d83488653 0x20a21a2c09b0b95 0x26c4cc43478136 0xdae04d89be8693))) (q (q (w 0x16aa1b9c09b1381 0x26c34a43838136 0xe6604d85d6872b 0x1a621d0c09b0d35) (w 0x26c41c43b18136 0xf2604d858e878f 0x1a721bdc09b06f5 0x26c00e43cb8136)) (q (w 0xf6604d882a803b 0x169a1fcc09b0e11 0x26c54844178136 0xe2604d83888853) (w 0x2802188c09b0621 0x26c348442b8136 0x73604d81cc885b 0x552189c09b0625)))) (q (q (q (w 0x26c26a41558136 0x10de04d8462886b 0x17820afc09b02bd 0x26c477443b8136) (w 0xea604d83a88893 0x621b3c09b06cd 0x26c20a40198136 0x30604d80c0882b)) (q (w 0x742229c09b0a3d 0x26c3b241d18136 0x8b604d822c88af 0x17222dc09b1365) (w 0x26c486405d8136 0x26e04d875c88c7 0x1f9a234cafb101d 0x1ff426c446b8ac6))) (q (q (w 0x38c3ab44758f6e 0x1d5c12984f288f3 0x1edc3fe89910812 0x18dc165440988ea) (w 0x2bfc08f870a88eb 0x79e0f38b70823f 0xdb43b081a3055d 0xffc5748253092e)) (q (w 0x14b414c82ae88f7 0x142c1688766855f 0xabc29684bd06da 0x148c25883ff0a06) (w 0x14b2157c47b0a8a 0x2aac23dc29f0532 0x102407d82af0bda 0x13342ac84f481f7)))))) (q (q (q (q (q (w 0x11f608c8312855f 0x3ec2a88371055d 0x2a72157c4090bda 0x1a7c0d180b110f6) (w 0x51c15785ed0ec2 0x156c20480fb0aa2 0x29420440b18812 0x29607d80b10922)) (q (w 0x2c60b0898b161d 0x15aa07dc4a115bd 0x2b7c3938a2304a6 0x97c10987fd0992) (w 0x38601180e082c3 0x5120d1c443101d 0x101c16f425f804e 0xbfc0dc8388855f))) (q (q (w 0x584563878286e3 0x273c1b784d28713 0x1edc3fe83891286 0x29043ab436f8992) (w 0x5843c184c906de 0x5843c1857b011a 0xd5c22082b486df 0x15ec00c801c8713)) (q (w 0x1fc40b087830b0e 0x43c0b1416186de 0x54e0a9838e821f 0xdbe1e3886b058d) (w 0x2032204c59507ca 0x11fe0b0840908f2 0xe3c22189970fcd 0x261413e80bb101e)))) (q (q (q (w 0x1f6423f843d02ae 0x13ec06d80dd02e6 0x1da43e482c30dc2 0x1ec023804f030e) (w 0x2c48d812b0d82 0x36406986148177 0x1b840c386c081b7 0x2ee05d80db02af)) (q (w 0xe3e37f81850d81 0x9443ab40bb8176 0x12060bf86c088ff 0x2ee05d84838e42) (w 0x120e05d816d0905 0xf742c9844306dd 0x5844d88109101e 0x1f2416184fb08fe))) (q (q (w 0x1f400f82810ed2 0x4bc30a879b0fce 0x5c40258129025a 0x120c2408721071e) (w 0xe6205dc1570176 0x55e0b38109906e 0x1221b7c2270449 0x286c4b083af16e6)) (q (w 0x11e43db87fd1442 0x173a1c7c0bb0fe2 0x74c0ea856f0386 0xe0c22b85e50d16) (w 0x1f2409984fb0732 0x16440b087490ff6 0x24e430a41c3850e 0x140427381c30506))))) (q (q (q (q (w 0x1d5c0f980b70ed2 0x164404687830482 0x203c16b82e705e6 0x10f4248846710f6) (w 0xf7423c880d071e 0x2ec3f887b70ffa 0x1b84360817b0e42 0x21604284948387)) (q (w 0x1fc43db87fd0386 0x60436041c38176 0x70e37081c30dfe 0xea42f2822703a9) (w 0x4cc27d8399085a 0x5843da87fb0f92 0x1ec06d81028507 0xa0c067834f0072))) (q (q (w 0x8342a7879b0232 0x5dc390828f04da 0x1b0423f87570ed2 0x16440468783153e) (w 0x203437f87e7101e 0x21ec4a4867708be 0x1ff424c84970826 0x2ec3f882610f6e)) (q (w 0x36415142838386 0x5dc390847f020a 0x125443d83b30dfe 0xa0c4c886c10816) (w 0x1fc43db87fd04c2 0xdea05dc1c30176 0x11a440641c38372 0xa8e2ca85930507)))) (q (q (q (w 0x105216bc61f061d 0xe3e1af82b51196 0x56210ac21505e9 0x273c4eb43338666) (w 0x24544f443af8992 0x102e32183b68767 0x71e0e481c70389 0xadc49f82f313a5)) (q (w 0x105628687a68393 0x1e42234c06902c5 0xbba058c0c10162 0x64426f40c18c6e) (w 0x1e40b3418d831a 0x60445186d68323 0x1c540b58b188903 0x1ad40c286f502fe))) (q (q (w 0x22ea0b5c7d116a6 0x9dc53c44838252 0x12c0268af30082 0x120c501816b10d2) (w 0x61437a817f0e2a 0x5ae3e88b530d6a 0x104454814b13f5 0x5b40b8812d003e)) (q (w 0x1bd438a816b01b2 0x1f440c28b5302fe 0x280c39d416b8d6a 0x122613a873a890f) (w 0x7c47380410436 0x5dc38a80d902e2 0x5ac35a84870dea 0x4b453789d48437)))))))) (q (q (q (q (q (q (w 0x10423b873a890f 0x1bd40bd8715090e 0x1ad410d86d70302 0x1c5429586d68437) (w 0x2c8c37a81770302 0x1cea0b5c16b0d6a 0x5ae0b5828f048a 0x1c540b680b701e9)) (q (w 0x1b5c37a817b0262 0xa3c39d82510902 0x5ac020821b0d6a 0x4c60b580410912) (w 0x5ae130887b0cb9 0x1e0210dc4430511 0x28ba240c7d70a66 0x24841e4448784a6))) (q (q (w 0x122e22282908913 0x1f62246c82f06a1 0x1c8a020c0410aba 0x2a843b7448f91a2) (w 0xc941a644918502 0xf7c1f1860c864b 0x3be27d80ee8947 0x129e2c98451082d)) (q (w 0xf1a245c1190915 0xb9c33b447588ea 0x12621a7c34f06a2 0x27dc159440f881e) (w 0x202c22586fc895b 0x122624484de8963 0xd0e39083430f05 0xe6225ac34f10c1)))) (q (q (q (w 0x90436144bb8bca 0x31c43344bd8d46 0x6fe43f81be8997 0xb2c177839706f9) (w 0x201c0dc843a86fb 0xdfa1cbc79b02c2 0xdfe0918659093a 0x12762c880a51019)) (q (w 0x133614080c508c5 0x1c62105c20b051d 0x42414244d391d6 0x1f0404f86f88213) (w 0x1e4c3ef87ef0fea 0x16543c9409f91fe 0x1e8a0f2c60503ca 0x110c22444d58a16))) (q (q (w 0x92612489aa8893 0x55e0ad868f02ad 0xf9c26cc0c90595 0xa04550875487cf) (w 0x1d5226fc2870426 0x1cc2273c2811536 0x283c025886704ce 0x5c412684e90502)) (q (w 0x1604046824d046a 0x4ac06f888684cf 0x1e2c3c687310696 0x3ac5408867018e) (w 0x11cc14084e904ce 0x1604046824d0a6a 0x1e343288730818f 0xa0407580e50996))))) (q (q (q (q (w 0x5b40638581011a 0x31e2c08019018e 0x1242072ca750edd 0x1a3c26f84e7018e) (w 0xd4c1918350818f 0x99e0b0847481d7 0x2ba20dfc1bf0691 0x2adc11b80a111ee)) (q (w 0xc0c1474237849a 0x16443a84303848a 0xc0c1a5c2c90647 0x8dc0464303846e) (w 0x23e438d42378606 0x37c4334303849a 0x12dc28043038606 0x2a9423788e1065e))) (q (q (w 0x943b583c308ee 0x21844f18497069e 0x23446e836d14b6 0x23741b684d50606) (w 0x9611b8303011a 0x23211bc49d101d 0x11c40db430391ba 0x154415141b795f6)) (q (w 0x15443f88afb011a 0xcdc22f432f804a 0x296c4458087092e 0xdb426a808786da) (w 0x1f22012c025065e 0x1f2a197c0250aa2 0xf0e04683378b22 0xf0c43380df0e6d)))) (q (q (q (w 0x96012832f0f9a 0x155c18140df8996 0x189a197c0df004a 0x92191c2750646) (w 0x23419782370aae 0xc8c11540df81be 0x157406f422b8696 0xf941444025804a)) (q (w 0x8be158822e81bf 0x26a191c369081d 0x15ec010409b8516 0xa2e23384968043) (w 0x43a10dc5930435 0x14cc1f3410f8502 0xf0e2868a46865f 0xeba055c44b0155))) (q (q (w 0x296c27a43af88f6 0x8b60ad822c87cf 0xdc2207c28108c5 0x14bc20443718502) (w 0x116e2c9845a8813 0x172231c1611605 0x13dc320405d8952 0x656501819488eb)) (q (w 0xb3400182d90785 0xf0e4798a5514ba 0x1be224ec50913cd 0x6dc18144a98232) (w 0x9141a541b7811a 0x156411b4245851e 0x2342ad82368607 0x1faa25bc555036e)))))) (q (q (q (q (q (w 0x1b0a265c7e90b22 0x2d5226fc6c50b22 0x74403684df08e2 0x11f2273c08d004a) (w 0x1c0c405854b05fe 0x202448880aa88fb 0x2ae23e85910e02 0x11f63ce85910f3d)) (q (w 0x1c0216bc2d70521 0x132c08c82950b22 0x11f425880aa852b 0x11f414a82a10606) (w 0x132c122822b04da 0x139c25b81b7011a 0xeda055c02503a2 0xd542ee88cf0d42))) (q (q (w 0x28e4115c37103d2 0x155c4c485530232 0x2ac2388b49020e 0x74427384b7036e) (w 0x8ac01240ab804a 0x11dc5a481d109ce 0x74625b81b70156 0x11dc2a9834b0119)) (q (w 0x11c05f42458156 0x8c1a5808104fa 0x2bb40b7816d011a 0x43409188770a56) (w 0x26241228a3903a2 0x11dc5a48025066a 0x23625b81b70156 0x11dc046855d0ead)))) (q (q (q (w 0x1c6c119408d8156 0x93429a847316e2 0x91c57b40ab811a 0x8d42648ac70492) (w 0x2341268025066a 0x79c3f840258156 0x93429a8919004a 0x79c15140bf811a)) (q (w 0x2341268535004a 0x156415141b78032 0x10ac05f8019036e 0x11ec283401987e6) (w 0x14d423984c9004a 0x81400c808d049a 0x66046824d0156 0x96a012c6810435))) (q (q (w 0xf5a046c72507de 0x2ae16984c10052 0x2fe29882410729 0x1c4c3df81230f19) (w 0xc441348162836f 0x79e25783a883a3 0x1e3436a88a50999 0x81638987bf0eea)) (q (w 0x8ce3df84430f99 0x44c11aca030519 0x91e300865e848b 0x124a0e1c4f90385) (w 0xebc4e78323076a 0x8be264836d045e 0x203a124ca5b02d5 0x2054268424d91d2))))) (q (q (q (w 0x64020425b8756 0x36400f817084d3 0x9941ad8b1a803f 0xe4449942d38512) (w 0x542162c2c5122a 0xf9a101c26b0406 0x123a181c5010ae2 0x127404a4311814a)) (q (w 0x22e412d854900ca 0x1c4438e89b5114e 0xe4627c801c8647 0x233c21a43af8d1e) (w 0xe0c1d881e70d16 0x1c3413983af095e 0x1a3c18883230aba 0x1c944a48717087a))) (q (w 0x1c4443d86e708be 0x1c844e480190e3a 0x1c440f1861883cf 0x78e004800f0026) (w 0x1bba188c2ff061d 0x1e44191c111095e 0x3af95f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(6,15302295691),(8,15302295699),(10,80273610948624),(12,183),(14,507950),(15,87421443186823),(16,136354475204704),(18,21270183533376267081364230986264936480),(19,118761685377159),(22,296760455348794936320427928500258407178262),(25,693282995252667918627511648273),(30,309514329630138465305336471574),(32,14362787926),(33,614088989948012807706455433368),(36,990904080825294996),(40,12483649695),(46,57491484122092335728539755907505143818),(48,13893132446),(50,1094496220117393614),(51,8265105217604838694970),(59,8634040080387332194393),(63,86871888822305),(66,1026944424595701917),(67,139103322104002),(68,9187505493131147157698),(69,9187505493131415535773),(70,7018337715373481954060030612308060),(71,1117015867252965465),(72,113810125070475),(73,19949416080169151672434694),(74,136904366022863),(76,136905507012835),(77,10551893420373096783894),(79,5111746643766496111482519551737903),(82,2040033),(84,1135030266232520905),(85,1017932277471658119),(86,102266796662930),(87,703177750375228977241928114187),(88,708167595791297905581151739926),(91,99516473909395),(93,1982497),(94,8043618171440365453455),(95,316949224343240762349010214937),(96,15827837887833084313622),(99,639039),(103,113810125037703),(106,84119149355039),(109,1089958531266961546),(111,106390195037559124419862560),(112,1089990971020664967),(113,16711590045),(114,12214288438),(116,128653397794922),(117,113813212414094),(119,316941969902739739749866799121),(120,1117021362663121002),(125,136905439920310),(126,87421443227783),(131,12080873500),(132,2596440616365502790089456438468622),(135,10551803340134145040398),(137,123155906756641),(141,117570471193471488694116358),(143,963870386419859479),(152,14362001441),(153,133054731771919),(156,14026924169),(162,7969961827574884679814),(163,136905506881717),(166,827020116169886810472400371759),(167,995414277253963912),(169,4908885406506227821687221066547340),(170,299617156877461251850079027232),(171,38689980154682532230774798),(175,11693407055853687609605208276125465695437935886367),(176,1982583),(177,10551816850933027127310),(178,10551816850933027094542),(179,10551816850382935736334),(181,1026944423119003801),(185,1491007),(186,7600761203478323535903),(188,968361341193633816),(193,8412692695292820635790),(198,1630363545428901923),(200,86441110967258649601458198),(201,873790146729820294),(202,125355802468505),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,873797843311214726),(209,1135040153514647643),(213,136904231329888),(214,124258102984838),(215,5801323809674264364125649811922976),(216,1414224295265525786),(218,12416393335),(219,8043708259925788049435),(221,13872496542762679066649),(222,9298280538114992349392),(223,37781108803955435071840278),(224,15704875146),(225,38689980141187128122269722),(226,1414163272302936090),(227,1414190210337841178),(228,564568970524953862752867811522),(229,76171477040523100018942011),(230,47688650789385109689850340366119813142),(231,11585118278274758623261),(232,708167595791297905581151739918),(239,1378131176279400466),(240,138554170417353),(241,107212988186657),(242,9150639026030527914027),(243,1013431425616298014),(244,1360145915297783822),(245,8634071641874916573391),(246,109416161992388192296722479),(247,1089971177462849682),(248,2596413377755666622079396575707153),(250,9150593984536695742522),(253,517250467903357361828870051258463081267266),(254,32342123337929554871451679),(256,309514329630174494103362068497),(257,56826413419416140163268748),(258,337596333627093041772017156320542098833440),(261,16443654332),(264,118761685901462),(266,846786653429897554815919513651),(269,12987070831177367224352),(270,117570471175457090184601610),(271,12987052816778924777545),(272,11437526291494759424041),(273,16241631385),(275,247607957310063223079140941863),(276,12765583798204147130397),(277,557105359801759053259477303310),(278,708167596529302768272017711126),(279,9187537019979215528130),(280,133056612122735),(281,9298140911124588765262),(282,1008905832937758753),(283,138554707288193),(284,2454419179369444230807677804544018),(289,14027399334),(290,123157450309665),(291,2957639),(292,1013424278388056217),(293,316948317427434059349931573274),(294,1135040161635336285),(295,73450656243293413999018188),(299,1116996073896181912),(301,8560316192426871554242),(303,7969961827574884720778),(304,15101141145),(305,12987052816778052313120),(306,12987084341976047943712),(307,599201668699031782001530617878),(308,1753174),(319,113260369199238),(320,516155),(321,16241361016),(322,10551947470165694996494),(324,12987084341976316444704),(325,139103322112157),(326,123155906789409),(328,1558296054712582170),(330,76171477202652687275352091),(336,3947873480190233624590),(337,16241401953),(338,6369256027706776000641441565368346),(343,16711868569),(345,1558296054712647706),(346,12987084341976316379168),(352,1468216364308684806),(353,133054732181585),(354,68916704772862492011937931),(355,12987084341976316444752),(356,16644472952),(357,12618104419557713690646),(359,972895730972352647),(361,67797767510161627584789409332214644768),(362,963883583378350214),(363,272374617294302549769829171214),(364,8412692696942423695502),(365,8634058129426230091926),(367,16711876761),(369,127243279833567804797796360),(370,8633760840166997958711),(372,828746454143238278),(374,1094495120404390089),(375,12618104419007622332438),(378,12618104419557713788950),(379,15637487750),(385,128658431516880),(386,9298167937122211668057),(387,12175328513094859710474),(390,32947139672586426409041964),(391,12322920481182758551566),(392,100949364703452945466384398),(393,27808651491857247890653210),(394,1053962173263995018),(399,8412728728487684751513),(400,1292591920887226382),(401,6862900449929091866651),(402,995409880751382726),(403,86441553675605619815735313),(404,12322920481182758518798),(405,12322920480632667160590),(407,12618009843414642122777),(408,981886983818403975),(409,623992510520559270836959420564),(411,1117005965943611470),(412,1017931177355690118),(414,972895731106177177),(416,32947139636544433371283490),(417,599217990968484010571505860634),(418,316948317427298918922094559246),(419,316948317427456577898226892832),(420,10551803340134145040406),(421,138555109572737),(423,8412710712440176369806),(433,316941969865886791146456473629),(435,292170776262191395368325029902),(437,316948317427298932117844934678),(439,3456776135666122009760479060130304743606411286),(440,32342123342444150420529166),(441,316949224121776236378945110041),(445,38689980154697927004340250),(446,846853145456794517391634776082),(447,281786700799821341859215160030325406687254),(449,1860057022767939646),(452,106390194929469433955590176),(454,981902380739747986),(455,2596420805395902280315100656181262),(456,7449960510),(457,2028404386284037923462673126735878),(458,316949224417054772337985437752),(459,599233708037336825507453722662),(460,1945625415687979070),(461,74962366951659658565591218),(463,1058460275534192779),(464,1891582220159533118),(468,38689980154698477364133914),(470,14020088509750865256508),(471,8043618172539943247899),(472,1873567821650051134),(473,9187541523577970483394),(475,12765628834750780792858),(477,127558517186767),(478,1094487969752801310),(479,981871590386647073),(480,9150427321111833264248),(481,8412733229339070030006),(482,16241877176),(483,1927611017178497086),(484,1909596618669015102),(485,316948317427298918922094592022),(492,316948317427456575698666766368),(499,1135035764528881872),(503,9298140900131283918875),(508,12765561280206010277917),(513,9187505488733838868674),(516,36574064763938495865159742),(517,15827788350986566361114),(518,1058460275534569670),(519,316948317427429538154762461206),(522,14497112150),(523,316948317427456577897690021920),(524,1950117466483318798),(525,118208171556999),(526,12215287862),(532,6774904225824438300009259652792334),(533,1523758),(534,38689980154698477364199450),(535,16711950489),(536,1094493471136538771),(537,1876150),(538,63145347830456800377835441619514777626),(539,38689980141187678482087983),(541,38689980154699576070455334),(548,21270183506135238876872490277729992735),(550,837753100084658209),(553,7140032177226632345236222520336416),(555,316949224417027747441686331448),(557,309520677191744294048063815709),(558,8412710713539151020189),(559,9335079445721964413122),(561,599230684468377666726889242656),(564,86440483710397902728937489),(565,16241877082),(566,1094495120471548054),(570,13355924648408021327914),(572,16712089757),(573,2040003),(574,1135043458022514746),(575,16241860761),(576,1053959972763656298),(577,87421711753363),(579,136905507012789),(580,316948317427501617192095957034),(581,12765583798203610259485),(582,936862535235584167),(584,12214329398),(592,16242262243),(593,123314123386405015691821122),(594,13872528070710259392600),(595,309520677191744289650017304605),(596,8264843959346414444571),(598,104580053358461655569883162),(600,9298212941231439978587),(602,8412728729037709107342),(604,8412670174545569169602),(605,1364661063757185086),(606,1116976274297249808),(611,197919140020264),(613,1135043460169998426),(617,9298167939323516395550),(618,13960241230),(619,12349513885),(620,103367511405016790554042393),(621,13357037043014613557295),(622,1597622),(623,138555109154832),(630,1639370194860736556),(632,1067482319941173442),(638,1139544861244620988),(646,14497276099),(647,9150598488137800417432),(653,133053457227823),(654,307044494512725194975226642484),(659,272376128451482474869789286417),(677,9298212957725321977899),(679,16241893563),(692,6369300612288459074867893543829551),(697,272374313882107386263637319697),(715,14351864145614343323654),(716,936862532081139847),(717,125357010428043),(718,14315123789751604543522),(719,14942159955973048975366),(720,15089733908562725388294),(721,3449143),(724,3547451),(728,3318037),(730,3449113),(731,3514649),(732,3547417),(735,3547421),(736,3383583),(740,3514655),(744,14647165183078376472610),(745,14499591248083033849922),(746,128452205653182433972502536),(753,9298276025712023183453),(754,3547439),(755,3186995),(757,10552627601129059090479),(759,3383607),(761,3547447),(762,123323789606410322788605997),(766,113810125013127),(768,3187015),(769,1121521666642116802),(770,1117021362931564587),(773,36272091504896278249619508),(774,15052993570294320398402),(775,3318091),(778,133050705985670),(781,262466865186225991416331452422),(782,3383631),(785,3514703),(790,1116972981198831736),(791,8412728721890614984857),(792,3383639),(794,3449175),(795,3514711),(796,119310904795302),(797,3383643),(799,75264044999737504878420162),(801,3514715),(803,1053922586415644778),(808,113810125045899),(812,27808651491856696322809878),(814,1026944424864137369),(816,215511326064680),(817,13318846477486608433158),(823,309520677191744295699076333600),(825,292183168932524154519998906393),(826,38689684907728950354436127),(827,1026942225639629000),(828,128656685785135),(838,3416445),(839,1294399),(843,114363102126215),(869,684627416971264024),(870,68917073748281861346967709),(909,15302295719),(916,116009685147786),(921,6715331001493094449206),(923,13825900622),(927,981864992377716826),(929,8634058125577939419334),(931,119861331779735),(934,544757393989323757898312097932),(936,16912908412),(939,1982644),(944,1859764),(955,8265123232005697019962),(980,2535566147130843135409465820684302),(983,15704875151),(1033,1094495120471548102),(1034,1026942225639678146),(1035,113813010628689),(1037,3449209),(1038,8264979067335235330075),(1039,133606435258566),(1040,8412692696941886718105),(1041,9298212975316300472413),(1047,12215181455),(1051,3547423),(1056,316948317316753594907674402878),(1057,114852675792881974466011165),(1058,136351656632407),(1059,136353804632183),(1060,67707778714526292569571424),(1065,1135043461982617785),(1068,1135026959375114256),(1070,123709018415257),(1071,123615100291544634567647238),(1072,15101264079),(1073,118208171548814),(1074,118208171557017),(1077,3514721),(1079,15101264073),(1083,12080889886),(1084,9150566931049000927325),(1085,8412728729037172129949),(1086,3416379),(1089,1134987379708313724),(1090,1008886590141939808),(1094,118211460325578),(1095,9335079445721024839833),(1096,113260301246479),(1098,8412728724089973891266),(1102,299607786669183913019509448718),(1104,1135043459901522039),(1105,12617949337),(1110,9150593984536427307062),(1111,2892119),(1112,113812004135051),(1113,14315123807345938333762),(1115,1013429225385042039),(1118,102815008759955),(1119,873796744135131270),(1122,14430003350),(1123,1117015865104982112),(1124,15369691343),(1127,3416411),(1131,1507389),(1132,136905506881749),(1134,138555109933185),(1136,68917073707744516361486534),(1138,16617114724944771795730637837180223498),(1145,1017931727178743942),(1149,1094492920843780243),(1150,128657893744736),(1151,1135030266030686301),(1152,1540153),(1154,113812742193233),(1155,12214722614),(1156,118210050646163),(1161,1026938926433222798),(1162,1026937277300465858),(1163,127557778923686),(1165,87421711663243),(1167,15033401440),(1168,3481963),(1169,3416427),(1170,16711958694),(1173,13288915049),(1175,9150548930945954291766),(1176,12214550582),(1178,118211393175694),(1180,113812742332555),(1183,8412728726839155589314),(1188,8412728729038447247554),(1189,123708951314630),(1191,8043699262075067220106),(1196,8412728729038447321282),(1199,15101264077),(1200,1117016417008984216),(1202,10671513742),(1208,6863008500583537827867),(1209,120407194804371),(1210,981904030141407378),(1211,12080840728),(1214,12214681654),(1218,990879339733221515),(1220,12483723322),(1221,10551947470165694996502),(1224,1026944424327389378),(1227,8117553796212875042955),(1231,118211594543254),(1232,12765709902292852490266),(1234,114363102093451),(1236,120407194837134),(1240,16980050077),(1244,122407096840672632358789126),(1250,118761685926023),(1253,7047012391),(1254,2028466291749516073565333873770506),(1259,16712106200),(1263,2596440612436530886939045735743510),(1265,15101239504),(1266,136903627759821),(1267,118761685926095),(1273,86441553801713007995387935),(1279,6899902026121131114550),(1281,12147990681),(1285,103916063924278),(1286,1135043461982617789),(1289,124257028849735),(1290,118761685434503),(1291,1089975025887764626),(1293,1026944424864284866),(1294,138554170278089),(1296,1026944424864309442),(1297,136905574121699),(1298,118761684885527),(1299,16617195862012035563948715911860674566),(1300,12416393270),(1302,86871888371745),(1305,15571108022),(1308,15704948842),(1317,133606435135689),(1319,118208171458695),(1320,68916594069876203125751947),(1321,138554170351817),(1322,124259244040358),(1323,13893132430),(1326,15167774855),(1329,963870386017198219),(1332,11585118260682304167978),(1333,68917073748281311054282909),(1335,87421510344839),(1339,1135020364117319761),(1340,56826413423925238221193362),(1341,133606434980006),(1343,1135026963334570077),(1346,9150593986187641815192),(1351,3342435),(1353,118208171581587),(1354,1013422628717961364),(1359,16241836095),(1363,127556369473702),(1368,128651182932074),(1369,1013424825727049743),(1370,9150422813659485626426),(1374,1117015867252736089),(1377,1089994265327247447),(1380,15771877406),(1383,9187505493132019638466),(1384,68917073743778261719703746),(1385,8412728725739174199490),(1386,7969822201690302128264),(1387,68917073748282960992985282),(1389,716156463526002742),(1391,16711958710),(1396,16712106168),(1405,2072825),(1408,8633913996085943459883),(1410,133056612335798),(1412,15033860192),(1413,5756041752418271895585),(1414,85772108308513),(1424,1117012566570098778),(1427,6369300612288459218998474782474287),(1428,68917073730263064254103705),(1430,927786058224246799),(1436,1135043457754038391),(1437,7600896314764337471503),(1442,1116994974384054330),(1444,14631207002),(1450,1474576),(1456,86871619936289),(1458,9298140881437774815265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404612 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed635f81770df9 0x1b221ebc9710ef1 0x16ba1f9c72307d6 0xd405982c10c02) (w 0x3fc080839d03ee 0x22742e280970b6a 0x40201ac3eb02ca 0xd42e280170b6a)) (q (w 0x14cc062836702ca 0x51200bc24107d6 0xb3c4468351009e 0x25e2ad8064806b) (w 0x5961c083fb07a9 0x12e20fbc3e507b1 0xb3441083fb0616 0x21ec24b430b8422))) (q (q (w 0x10b411383a8873b 0x11ce221840888e3 0xf62189c2ff0625 0x26a223bc35f030e) (w 0x1662247c12f14de 0x164c55844938046 0x2ca424a449d8b2a 0x17d42ce44af892e)) (q (w 0x8640b3811b10be 0x16a441b815f14d2 0x6a40d383c91242 0xa1c1cc85e503ae) (w 0x39c316411b89f2 0x156c0b0415f81da 0x2024302831282cf 0x15640b041d78f3a)))) (q (q (q (w 0x4ac094862c850f 0x72c0eb87ca8627 0x14c3ce8879126a 0x3b40af83c10626) (w 0x2c840b78171021a 0x2ce4298828702ce 0x14cc02081610aa2 0x23ec31641d78426)) (q (w 0x57e03e807b02be 0xe3a189c55102c1 0xe3e2c1857b0bc6 0xe3c1e0ca21118d) (w 0x19402f88010f72 0x75c0af87cb05fe 0x2024299804102c2 0x59c5908531050e))) (q (q (w 0x21921c7c2130626 0x61c16b86e3021a 0x288446385e306be 0x20043dc8583071e) (w 0x1f2c17f806500be 0x1040b081d702be 0x14c414388090a66 0xc4c10981671642)) (q (w 0x1c8c0afc5310d86 0x61c00a41678a62 0x5e607380ed02f2 0x86c58680e30ec1) (w 0x6e423a866b10d6 0x14cc020840707ba 0x27a0ebc49b0426 0x161c00e81d70356))))) (q (q (q (q (w 0xffc19a81610aba 0x108410985330082 0x1db204fc21315be 0x994324861d029a) (w 0x15ec3628a77030e 0x27c37287f50b06 0xffc1ee84cf05fe 0x58419a8551080e)) (q (w 0x57c10985330082 0x27c2438a38813f 0x5840af84c90ab2 0x156c2438b48813f) (w 0x5840af84c9013e 0x13242438736813f 0x27944648402829b 0x27c0a641ab88f6))) (q (q (w 0x84c29980410356 0x1d8204fc15f02c2 0x57c04f8adf028e 0x249204fc1610426) (w 0x2620a6c71b0ec2 0x132451981610992 0x1b3451040998426 0xa8412281cb02bf)) (q (w 0x1d8436180690ae6 0x15442ad8b210246 0x160c2c3801d0c0a 0x96410985330082) (w 0x20043dc809f0e46 0x2640b0849f1012 0x149c59041ab8a62 0x21ec22e81cb918e)))) (q (q (q (w 0x93c05441d78b06 0x75c15582ad03c2 0x58410985330082 0x21f42b488010f72) (w 0x1c8c03481e90bba 0x27c04c85311012 0x156c0e540a984b2 0x181436180a9092a)) (q (w 0x127c0d58313003a 0x58410985830b0e 0x14c404c872304b2 0x5fc1e040a9813e) (w 0x1ee410985330082 0x18120d5c5311002 0x156c59041cb8ab2 0x72c36181ab0ae6))) (q (q (w 0x9640b082130b06 0x27c29880990e46 0x2aa04fc587003a 0xf0c47983810756) (w 0x58404f855b00ca 0x2a429880991002 0x26610985330082 0xeec52a84ff0919)) (q (w 0x3ac15b409f859a 0x7ac52586768153 0x194166834d006a 0x6ae073899e8157) (w 0x1f403d81990716 0x2a20e5c4ab05b2 0x5ca054c2cd1192 0xfd401241738032)))))) (q (q (q (q (q (w 0x28844ac8ad2804b 0x3b409d861483af 0x1852122c17102de 0x4fc09d80e181c2) (w 0x93e484824502da 0xf1c3118a130655 0x1f9c11b825985fe 0x201c3e485630aae)) (q (w 0x158403d84a10462 0x17c12780230c2a 0x2a7c0b08909048a 0x9643e442458032) (w 0x1ec2508231100e 0x17c00c81610ac2 0x153c135424f8fce 0x8c11b824f117e))) (q (q (w 0x2a7c3db816d0aae 0x289c37f42598032 0x119418b8841076e 0x125c4f181c9087a) (w 0xd5415d82bf0932 0x188c32183110656 0x1f2411882ff078e 0x1edc3fe87fb0e92)) (q (w 0x201c25087e702c2 0x4dc0e082588393 0x72403d807d0c2a 0x2a7c2b08557046e) (w 0x9143ec805f0032 0x13ec25d81d28383 0x7260b087c90266 0x228c2b081eb0085)))) (q (q (q (w 0x1392118c49704ea 0x19dc12d84b309e2 0x21842b2863911c2 0x9661b689e3092e) (w 0x9642b081bd0461 0x218424b834f105e 0x1d5c3db87fd06da 0x111c1bb8840837b)) (q (w 0x4dc0b6423182e6 0x4de00c81ef0142 0x4dc13a81ff051d 0xd9c11d83c4826f) (w 0x96600c878302c2 0x964370847f05d1 0x1da436080690176 0x1409b872103b2))) (q (q (w 0x201a002c09d0142 0x285c147409d8abe 0x6400281ef03fe 0x164427c83c6800b) (w 0x155c2b0880f100e 0x1da40b981610b92 0x2ec23440a1901a 0x1da40b980a10d82)) (q (w 0x9dc0ca826a8143 0x1bfc088846a826f 0x28408687fd026e 0x158c1274005800a) (w 0x203c06c80db0b22 0x5cc2ab816d02de 0x1fc446e80ee8143 0xbfc2ab81c1049a))))) (q (q (q (q (w 0x17f43e48561100e 0x1f9c06d861502e2 0x28409f812d0276 0x1c8405d88bd0d82) (w 0x163b4880d000a 0x1400c856101f5 0x1f642508094800b 0xd1c4068ac30ac2)) (q (w 0x5cc0b0851b08c6 0x154c40740958fe2 0x252077c8070143 0x203a04ac769000a) (w 0x25407dc4430aae 0x1eba04ac7e70fe2 0x21c1a781bd0ac2 0x1ff41b684970932))) (q (q (w 0x252088c0190f6e 0xd1204ac1110176 0x44627d80c500f2 0xfac22b84c3154d) (w 0x94c0ea880d034a 0x1edc14787570476 0x1f2427d83990bca 0x153c099817302c2)) (q (w 0xad209bc2450fb2 0x4dc3f882c301f6 0x21ac05d81110e42 0x2543e484fb078e) (w 0x1da40b981610fce 0x1437080190f06 0x13e41cc40058ac6 0x2560b98161100e)))) (q (q (q (w 0xa8c3f88557046d 0x1edc0434005800a 0x3ee15187f1046e 0x9f4233820b09f9) (w 0x1f24099822a8223 0x44437f811901f6 0x1e6c15187f1046e 0x154c40340fb8fce)) (q (w 0x8dc3b480fb0223 0x3ee00282a30fe2 0x167c0e3865b09b5 0x4341bd81dd0726) (w 0x1a4031872102de 0x74c0d481a700be 0x1fec3da87490876 0x17940dc80190f06))) (q (q (w 0x248426780950b52 0x5840b984f90792 0x48c0b7872080c7 0x18c3604137821a) (w 0x6c40de413b8f36 0x1f24043880f04e6 0x170c084887d09f6 0x1edc37f85eb02ee)) (q (w 0x48c00c817302c2 0x1b0439080690fce 0x1f6400b8342832b 0x1b3440680bb0dc2) (w 0x8bc24b824907ba 0x13ec3e4836d10c2 0x1e0c0b987b70ffa 0x6c60a1872100d2))))))) (q (q (q (q (q (q (w 0x6540d880bb0211 0x584390812300d2 0x1b043f3801902e6 0x3240b586e0832b) (w 0x643c187b70ffa 0xdac13689008363 0x74c0ea822708e2 0x3820e0c3990bca)) (q (w 0x5c43ec81290256 0x70406181b102da 0x643c187fb0f6a 0x3860b08173032a) (w 0x246c30a836d0925 0x17c099896502e2 0x4ec403819501c2 0x8f40ce40e18f36))) (q (q (w 0x6a40d3836b1372 0x74c0ea81b304ba 0x4a637083990bca 0x1ed43a4809101b6) (w 0x1e0c0b981610ff6 0x5b4061805f0032 0x298a06dc137021a 0x1edc3fe83b902d6)) (q (w 0x1f6406e8128834f 0x8c06d8081034e 0x4dc0b6805f0186 0x1ed43a480e1021a) (w 0x1e0c0b981610ff6 0x201c0ca87e70032 0x143cd80fb0276 0x1440de40db8ed2)))) (q (q (q (w 0x38627d87c9010e 0x65400c87b701b6 0x1e6c07d813b100e 0x38206dc769000a) (w 0x201c0ca80190f6e 0x143cd80fb0276 0x21c0de40e18ed2 0x65402880190f6e)) (q (w 0x1e6c07d813b100e 0x9fa028c769000a 0x704061816d0662 0x46407080510266) (w 0x1ed40ca80db0dfe 0x1e0c0b981610ff6 0x201c3f3879b0032 0x1da400280fb0276))) (q (q (w 0xd8c00b828280a3 0x1e0c56186730402 0x5cc03481230032 0x1b840b087f102fe) (w 0x36e0d1837e802f 0x5c3ec82cd0aa6 0x643c186e1018a 0xc9c41b80950f92)) (q (w 0x5e3f8817f02e6 0xc2c2a980c301b5 0x5cc3db87fd059a 0x7ec0e3830c81b7) (w 0x37c18c83e307be 0x110c4d0821b007a 0x28409187fb0f6a 0x5c06d87d901a2))))) (q (q (q (q (w 0x233c3468649012a 0x170441b84f910fa 0x1a419381090b86 0x58439086c102fe) (w 0x643c1876902e6 0x3ec3f380050f36 0x5e3e480510fe2 0xf63b484f90221)) (q (w 0x10941a8805f0381 0x99c17a83550572 0x20341f280df02aa 0x1e0c3fd87b515f6) (w 0x21ac31b80bb0032 0x2560b98161078e 0x111437f847f1361 0x203406480df0dc2))) (q (q (w 0x643c18afb012a 0x5841e3886b0176 0x1e6c3b4803d02e6 0x1fc407d87e7000a) (w 0x1d5a01ec7c900a2 0x15bc18e860b03e6 0x954147826d075a 0x2b0c1f283df101a)) (q (w 0x19bc20b868d07c6 0x5cc0b087b50762 0x288a04ac7f10886 0x13841d987570a52) (w 0x1edc3fe84c915be 0x91c26340db8032 0x940d482dd0582 0x904019832f044a)))) (q (q (q (w 0x17cc2dc83e50192 0x37c32486310caa 0xaf42ea40e18886 0xd041b08031098a) (w 0x15c1bc805d0c36 0x8a40a4805900aa 0x1bfc08c88430916 0xf943a481f31406)) (q (w 0x18ec32a85bf0c9e 0x192c34683ad0c92 0x9b43ab844301be 0x384370847f051e) (w 0x201c36080db101a 0xf4407809509f2 0x1e0c3b4817302c2 0x1f9c002879b0032))) (q (q (w 0x2ec02887f101f6 0x46425640318f92 0x185454980e70dfe 0x105c1aa839f059e) (w 0xf742a9880f0886 0xf1c32187d90176 0x28201ec17302c2 0x5cc0b0803d0cde)) (q (w 0xf63e488070176 0xf426784a1013d 0x1f9c3ec87c90032 0x15603e8a4e807b) (w 0x97c30a83a30355 0x138c49a84b900f6 0x201c166805511e6 0xc43ec803d09f2)))))) (q (q (q (q (q (w 0x1edc3fe87c9002e 0x143cd80190ed2 0x5e02887f101f6 0x105c188844301dd) (w 0x188c19a82c30266 0x5cc0b084fb078e 0x1443f880170176 0x5e3b487e701f6)) (q (w 0x13c0238153132d 0x4bc247808110ca 0x203c22886ff1352 0x10f400b89730aaa) (w 0xf62aa880e8063 0x203423c86ff094e 0xf6401886e107ea 0x5c05d8335082e))) (q (q (w 0xa8c0b0876909f6 0xc619a82c302e6 0x584062817d0689 0x13ec00c878302e6) (w 0x1bfa028c0790546 0xf1c2e4810f0446 0x1e402886e10176 0x58415180310e42)) (q (w 0x13ec002879b02e6 0x252432e40318ed2 0x1ff43db805184c2 0xdcc1b781c880af) (w 0x11540eb87d90192 0xe642f987fb0f6a 0x5843cd8555046e 0x9043fe87b702e6)))) (q (q (q (w 0x1b8400c8783101a 0x131c022866280b3 0x7040ee82dd057e 0xdcc1338033061e) (w 0x1b0409984570192 0x28841aa83dd0fb2 0x90402c8497092a 0x1fec3da8749101a)) (q (w 0x8dc1e386230b6e 0x2ec3cd84fb0aaa 0xc43f880570dc2 0x1edc0028017066a) (w 0x1da400c87830ffa 0x2522022c16102e6 0x11430184550112 0xc43f887b70ffa))) (q (q (w 0x157c00b4031802e 0x15e11b8062808b 0x295415c832f0fb1 0x18d41cb81a50982) (w 0x15c3f882a30742 0x643c1817302c2 0x201c27c84a10f36 0xc43e480450aaa)) (q (w 0x1b0400b8769000a 0x15e09e8650808b 0x16606789730c2a 0x1ed43a481b90235) (w 0x1a404e81610ff6 0x1e0c3b480590e42 0x5c002879b0032 0x1f2436080450dc2))))) (q (q (q (q (w 0x1600b803d0062 0xa8c3f8888f046d 0x1ff402286e1000a 0x1601887c90f6e) (w 0x89200bc0c50135 0xfac26c40318482 0x1161b2840c807b 0x1202cc52f03ed)) (q (w 0x1574002405d8ab2 0x1e62ad800480c7 0x22636e86d31441 0x264404480ab0009) (w 0x1e41fb86d30dba 0x25615682c48113 0x26e1b682cd0069 0x2242ad80650929))) (q (q (w 0x224369809b000a 0x19417689488137 0x27e53d8004813b 0x28621f84411165) (w 0x1ae356806b0ee9 0x1dec3bc81f10ea5 0x2ae3c086ad0eea 0x99205dc5510009)) (q (w 0x2bec0f240db8b2a 0x11844c8808a81df 0x127405287ee81f7 0x164405d854a821f) (w 0x2022087c10f0c0a 0x155c4058591014a 0x43e24e87ef021e 0x3bc3c985930a95)))) (q (q (q (w 0x1ee2077c10f0372 0xd2a088c7bb0b22 0xcdc3e6411b8342 0x2c242c987508253) (w 0x29405d847c825f 0x18c08781b901de 0x2b7c24384a081df 0x2374087c0190992)) (q (w 0x4ce052812f825e 0x4de40585911011 0x21ec2658295076d 0x4ee088843d1292) (w 0x5261b88355092d 0x125c27f855b1609 0x233c09d81490996 0x15f403681d30bba))) (q (q (w 0x46c07780190b02 0x18c23e813709be 0x3be09781e10266 0x17c12888d70541) (w 0xd3c0f58961052a 0x125c15b894910f6 0x4a41b6886113c6 0x18c23e81e101de)) (q (w 0x44408d834b026e 0x1e8a077c12f0266 0x44614c829b1296 0x5ba077c0bb01dd) (w 0x3ba08dc9650282 0x207c00240ef80ba 0x1604077801c8253 0x4be0a3814c81df)))))))) (q (q (q (q (q (q (q (w 0x21da099c1870d95 0xcb402440d581aa 0x4de104820702b2 0x1209dca0d051d) (w 0xe1c0024141877a 0x53628980048293 0xa220a9c0ef04c9 0x3bc2a0415581de)) (q (w 0x656077854282c3 0x120d0c3810009 0xe2c00241a3870a 0x6ae077856e834f) (w 0xb1a0d8c0ef0569 0x3bc1a241b381de 0x7060778346837b 0x277a0e4c0ef06e5))) (q (q (w 0x3bc33a41d981de 0x7ae46c800483cb 0xe520f7c0ef0705 0x3bc1cc41f181de) (w 0x7ee07783a083ef 0xf1a0ffc0ef0761 0x3bc420420781de 0x88e07783ca8417)) (q (w 0xf62113c8130009 0x3bc20b422b81de 0x8de077842c845f 0x10d20e6c0ef0399) (w 0x3bc21b423d81de 0x91e077843a848b 0xea2124c0ef0949 0x3bc229424d81de)))) (q (q (q (w 0x94e0778456849f 0x1212cc0ef1085 0x3bc207425d8736 0x196032800484cb) (w 0x92a0a3c1470009 0x10c4002424b81de 0xb6077802c84cf 0x1222135c0ef0711)) (q (w 0x3bc06f427581de 0x55e077815681bf 0x1213ec0ef0891 0x3bc0e14097812e) (w 0x2fe07780be8387 0xb4a084c0ef0211 0x3bc102428381de 0x72e0e58004840b))) (q (q (w 0x92070c0ef01c1 0x11b4002402581de 0x5960b28004850f 0x8c2144c0ef08ed) (w 0x3bc02c423181de 0x27604e800480b3 0x12055c0ef0155 0x102c1034005825e)) (q (w 0x3be27b81730896 0x112c139823d0389 0x13dc3cc412f8232 0xf943f441c58f1a) (w 0x162c1c8423d8fbe 0x1fcc1148700852b 0xa6602f89048453 0xa6e3c987770381))))) (q (q (q (q (w 0x286a0b4c169069d 0xa8615887730efe 0xa8e3bd81850d59 0x1dea150c6ed0542) (w 0x6040c286cf063e 0x1bb43b9877f0d5a 0x5dc35642a18542 0xa8c37642ad8e16)) (q (w 0xe409c80fc8547 0x95424c814f05e2 0x3bc4be40fd8826 0x205443082b58eea) (w 0x218c42387730efe 0x1de43c3810d01fa 0x1b3c0b88adb027a 0xa8c0b786ad0302))) (q (q (w 0xaee37682a10176 0xaec24c81690569 0x2b6c086813d0ef2 0x218c0b8816f108e) (w 0x3f405d87870efe 0xa8c35681810d9e 0xb2a07ec6ed0542 0x1dd406182f5139a)) (q (w 0xc01d807b04fe 0x25f201dc72b0efa 0xa920b4c43d076e 0x1d4c06789ff00ba) (w 0x5b408681690eea 0x190c2d4803b15b6 0x10410381f70c6e 0x241c20088b70ef2)))) (q (q (q (w 0x126418b845507ba 0x12443b9877f0c5e 0x60436780bb0f0e 0x1bb415082a30d5a) (w 0x28a40a7403b81fa 0xec40a80fd0272 0x604367877f0ee6 0xab437682a10d5a)) (q (w 0x280c20e403b8dda 0x282c14740fd8076 0x53e07d84948273 0x2163b9877f0109) (w 0x1b3c3bd81870d59 0x4a418140fd81fa 0x264443782f305ce 0x2a54024887b08c2))) (q (q (w 0x1dfc13c84d70412 0x3f420e803b0ee6 0x1c2c08f82648077 0x8da072c0e50076) (w 0x179c2cb81df024e 0x146401780b30b5e 0x1cac0f8810101fe 0x7bc2d9803b0ee2)) (q (w 0xbc11d8138805f 0x2cc07f402f8286 0xa3c0ce823b0b62 0xbc136826f04e2) (w 0xcc17a837706f2 0x50c01d872b0efa 0x81c31b81ef0b66 0x5b42fe8732805f)))))) (q (q (q (q (q (w 0x1b3c3c2802f0186 0xcd4063892f0082 0xce05d8786805f 0x394031876f005e) (w 0x1252017c9310d5a 0xda456940b395a2 0x2ce059887b08ca 0xbe3b9877f005e)) (q (w 0x241c01780b3108d 0x57a017c7730efe 0x396423877f0ee6 0xd541ce828b03c1) (w 0x124410386230852 0x1dcc3bf877900ba 0x1e40728907005e 0x394036875281cb))) (q (q (w 0x5ac01787750d5a 0x2163b9877f010a 0x1dcc0428acf0115 0x1dcc042814f0efe) (w 0x29ac24a40858efe 0x192045c08b0c7e 0x5ac01740e588b2 0x8ba017c7730efe)) (q (w 0x2645a240fd8886 0x1e74033829a81ff 0x4a611487e880cf 0x3209cc4a90fbd) (w 0x20c0f4414f84a2 0x5a6226879282bf 0x41a0efc0e71091 0x1aba083cb55030a)))) (q (q (q (w 0x36a0f8c6ef030a 0x178c3f94229915e 0x8ee00c8432846f 0x25611d809514a1) (w 0x3ac12181a3056d 0x8ec011829d0926 0x306060820684db 0x2042137c2950c8d)) (q (w 0x8a417a427f860a 0x8a640487ef07ca 0x3dc015802904d9 0x12fa145c0190146) (w 0xc541a9429b89fe 0x27c011802b0006 0x6407b802b0052 0x28c145838d0562))) (q (q (w 0xa860bf86b68517 0x2a2014c029013d 0xd4394825f0486 0xd614e83d1079a) (w 0xa2c1e881a10129 0x2454249409f853a 0x27c01a40a98476 0x25d201ac28b0342)) (q (w 0x217424c84971292 0x8ec051829d01ea 0xdb41e68498813f 0x90c34b809e8487) (w 0x27e00c836d006a 0x90e15883090719 0x6407a802b0051 0x68c054425f8146))))) (q (q (q (q (w 0x298c121825f062a 0x64051829d01ea 0x3d6094879c8153 0xd4076829d0289) (w 0x2a41e88939079a 0x14c32840a9806a 0x2a406e8243062a 0x10e402e80a3006a)) (q (w 0xd4c01181ac8153 0xbbc02040ed8032 0xdd406182b907a2 0x8a403d88168253) (w 0x51614a81eb0c8e 0x4e415980bb11fd 0x30209cc7df0f26 0x30c19a80c7028a))) (q (q (w 0x2a404f803506ea 0xe3402082b90e8e 0xac1e880a300f2 0x275c42241458032) (w 0xe341d3805d028a 0x6405183d10082 0x6620a2c0790e8e 0x3b41a9802300f6)) (q (w 0xd405481450146 0x30402e826e8047 0xcd406381ad0572 0x23cc02083750186) (w 0x2a600c80a30332 0x14cc09881a10785 0xec05181990152 0x2a611d80190046)))) (q (q (q (w 0xd4c394826d129d 0x2a403e802b01d6 0xf4449c40a9806a 0xd4054801914c6) (w 0x3d41f281b28183 0x2ec48d813911fe 0x233c32481eb00c6 0x24e409486330c62)) (q (w 0x28c1ba8747071a 0x14cc054807b013e 0xd406080dd0082 0xd5400c80230076) (w 0x15e02b80348047 0x15c01189a502dd 0x8e01a80a900f6 0x279a01ac12302ad))) (q (q (w 0x6400180f70046 0xf3c1fd809480af 0x3cc07b800f00ae 0x166a02bc0190006) (w 0x4d403240958476 0x208402d815102b2 0x3c00182f715aa 0x56204fc23b0172)) (q (w 0x2b54410825b00b6 0x2e400780030072 0x89c032405b8476 0x1014024810b05d6) (w 0x2e404f805b0556 0x53c11d8095001a 0xc07b80f300ae 0xcca001c23b0032))))))) (q (q (q (q (q (q (w 0xada024c209026e 0x8ec22f40578476 0x25611d88e080b7 0x24fa04fc23b1129) (w 0x8ec0c140a38476 0x4611d80108153 0x1a006c23b0019 0x8ec20140078476)) (q (w 0x30611d8a208173 0x2052063c23b1435 0x8ec48940eb8476 0x3d611d888e81db) (w 0x21ea07bc23b0ced 0x8ec0b5410b8476 0x4d611d834e8253 0x12ba09bc23b0969))) (q (q (w 0x8ec02841398476 0x51611d81d680a3 0x19720a7c23b0c05 0x8ec04e41518476) (w 0x1611d8004813b 0x2ca07dc23b01f5 0x8ec04540b38476 0x56611d8ad68117)) (q (w 0x202440581870049 0x23f436f87e50d7e 0x42c0634025852a 0x31e15382b10556) (w 0x5ae09780790fbd 0x67c34b802b0535 0x60e48d80b702e2 0x60c37c816b123d)))) (q (q (q (w 0x74c02f806d0f82 0x1a2c2f285a9034a 0x7bc0fb82470c86 0x1ae458481b9040e) (w 0x1fbc3d6801d11fa 0x643bd80990502 0x324018416b8f26 0xf44e582528063)) (q (w 0x17cc36482410062 0x14c4103863703ee 0x14d438a83f30d1e 0x2b7c08787608307) (w 0xa540dc82748343 0xa0414b82930856 0x8c10841a38f12 0x2640d1402393ce))) (q (q (w 0x8a0d1c0630f12 0x1ec205cc9e50172 0x28a0d1c1a300ba 0x643b84045808a) (w 0x3ac44641a38346 0xfdc05440eb8046 0x58a054c2cd0046 0x1472090c0710242)) (q (w 0x75e0d18441087e 0xae416681e50081 0x36e1f280da83cb 0xd6c090821d0141) (w 0x81c11581c10b92 0x23920f5c1730346 0x104408542098346 0x118404f41398272))))) (q (q (q (q (w 0x4e404fc499092a 0x7560b981d48273 0x58a0e9c17303a5 0x5cc112416382e6) (w 0x6f60b981bc844b 0x19ba0e0c1730381 0x5cc0e4422782e6 0x7be0b981ee8393)) (q (w 0x7ea0fbc17303ed 0x5cc0ff41fb82e6 0x81e0b9820683ff 0x2105c1730415) (w 0x68c2cf40018346 0x8ee0d185a08453 0x1832121c1a31165 0x68c2e9425b8346))) (q (q (w 0x88e0b9822284bf 0x217a00ec1730039 0x5cc115426d8346 0x8be0b9822e8457) (w 0x872137c1a30619 0x5cc123421d8346 0x24e0d18092848f 0x116a129c17304a5)) (q (w 0x5cc125428182e6 0xb60b9802c8497 0x1022058c1730161 0x68c251428b82e6) (w 0x9d60b982748527 0x1ea213ec17304f9 0x5cc05f429782e6 0x4260b98108817f)))) (q (q (q (w 0x742141c1a30505 0x5cc07041d182e6 0xa6e0b9847281c3 0x282144c1730511) (w 0x5cc02c40a18346 0x3f60b980fc80b3 0x19a0c8c1730321 0x5cc018406782e6)) (q (w 0x4860b981208063 0xc8a0b9c15b075d 0x2c00141a382b6 0x2e10980fe8007) (w 0xf207fc4f70621 0x14bc018403d8a5e 0x2b600c80ac8063 0x95a07dc0fb029d))) (q (q (w 0x9cc126414f8032 0x1bb43b78787052a 0x84e00e87811602 0x6aa126c33f0595) (w 0x24a0d5c271038e 0x4cc00a401b8036 0x4ce02e86788127 0x1a8a0e3c4fb0039)) (q (w 0x81c43581b306be 0xec3718531038e 0x95e37286d90886 0xa54151c05d0d7d) (w 0x120c32342a5830e 0x244152805d0dbe 0xa436f42a7852a 0xa9c06785fd0056)))))) (q (q (q (q (q (w 0x1cda014c2a5052a 0xa9e00e84fb1406 0xa415381c70da9 0x280c06a4029854a) (w 0xa406ac4850226 0x71e13c8b548053 0xa45868251020d 0xd5415c81d884f3)) (q (w 0xe7c49c83e511fe 0x374585804100f2 0xba438080c301a6 0x1bf437980cf15d2) (w 0x7665868a2d090a 0x8340ec81850545 0x13ec083827b041e 0x9e4147801d052a))) (q (q (w 0xa601480190b06 0x3ca0ecc4f70221 0x83e462850d0802 0x484131821d0141) (w 0x1d3c40185c910d6 0xfb412140a18886 0x1724090821d03d6 0x1241474121840e)) (q (w 0x12602e81c7029e 0x1b0c25e83f504a5 0xa9458680490986 0xec0be8167030e) (w 0x2ec03c80650032 0x540bc85fc8093 0x2d840c38a930122 0x5e200ac049161a)))) (q (q (q (w 0x2d52024c1711236 0x61c00a8b0d01c6 0x53e1ba824a802b 0x5458680e312ed) (w 0x24403e809281c7 0x26143a683d280fb 0x24c15c80470096 0xf7431180270652)) (q (w 0x59c05d8257040e 0x1b54032835f01c6 0x1a8c024805f00fa 0x56c5868a930052) (w 0xec00a807916c2 0x26c36d40158032 0x12602e816a804f 0x12203ec015025a))) (q (q (w 0x80c53c4049802a 0x134023804904ee 0x1f40b6816f03be 0x11e00a80191526) (w 0x11c37c81810d71 0x192023c015004e 0x4f402980c101d6 0x302024c047001e)) (q (w 0x1ec023800f012e 0x2232024c04902de 0x218406083fd01ee 0x14e023804d86da) (w 0x106a03ec15900c9 0x51408d80810662 0x14c060807d12be 0x1bc2024c049008e))))) (q (q (q (q (w 0x124029c6b10302 0x4ea024c015004e 0xffc12e814d0176 0xa7c14e82a90a1a) (w 0x1f60238a93015a 0x125204bc0c70145 0x25e059809701ca 0x126023804900fa)) (q (w 0x22c403ec0650181 0x5ba007c563001e 0x135204dc41b0102 0x2b619a804d06da) (w 0x26c096805300f9 0x54013800f015a 0x3e02380490ac6 0x25c388817b0d61))) (q (q (w 0x4c107404780fe 0x11c08940498012 0x3e00a8027001e 0x5600c80490251) (w 0x126424a80230139 0x540f180478802 0x3c11a8015801e 0xa3406a8b088093)) (q (w 0x7da00ac049002a 0x1263f787930832 0x14e147814b05d1 0x214c0da814f0299) (w 0x41c221805304aa 0x221403c8b490052 0x440cc8883032e 0x219408688630096)))) (q (q (q (w 0x374462804702ca 0x3c00a80bb000e 0x101400f80388053 0xa3c10681050206) (w 0x3c128801501ba 0xf74011400f8052 0x7e0328494802b 0x11e0518029813e)) (q (w 0x94a029c0bb1045 0x1b7a03fc1a51256 0x25e35f818701d2 0x25c37e81850d7d) (w 0x1f94222822f012f 0x2ec03c88228137 0x27e04b81c1013b 0xae406182cb0fad))) (q (q (w 0x1ec49c817110c6 0x7433c80cf0c8e 0x1f9410d86490c62 0x28e04f809700f2) (w 0xc1c276860f0ce1 0x122c0d580af0636 0x1bf4086827304b2 0x7427d848302da)) (q (w 0x1f9406986bf012e 0x16a431d868d12e6 0x1954324864b0b7e 0x25cc3f288230436) (w 0x202c04f80970146 0xb7c40440a38176 0x29c32340ad87ca 0xcf44328a150096))))))))) (q (q (q (q (q (q (q (q (w 0x1f5a025c86301ba 0x2be1ee804b015a 0x19e400e40a38146 0x1bf206ec0cf01ab) (w 0x5b4096813f0136 0x364051879901ba 0x1afc06787c706be 0x19e40f786488137)) (q (w 0x1f1c1af801d02a6 0x26c45e86471162 0x25c0518799015e 0x101c025409b8d7e) (w 0x6404d848101e2 0x120415780f08097 0x2894125409b8032 0xc32340a38446))) (q (q (w 0xe1ea89c501ae 0x1924132826b0241 0x26c04f40af83de 0x30c1a486fc813f) (w 0x1f940a482870006 0xfc401187c7015e 0x81c2e4809f07ba 0x1e0404b87f70e8a)) (q (w 0x26c025871f0032 0xe3cc82af1012 0x2ec00e82011015 0x1c7c01183dd0d7e) (w 0x1e406a87e50096 0xe03187990006 0x1704324805302a9 0x25c031879913e6)))) (q (q (q (w 0x643c080030fae 0x12e3f2804b0e3e 0x1f5c02583dd0159 0x9b2001c0790006) (w 0x640d0404b80ea 0x130c48b87d680a7 0x202c35f802501c2 0x19e427d81a50176)) (q (w 0x12142f781ef044a 0x904078801d012e 0xc36f80531012 0x1e43f280190f02) (w 0x65417081d6804b 0x40410d81550376 0x942d986490cfa 0x25c3fb80790fca))) (q (q (w 0x643c0824101e2 0x1b7c029880907ea 0x9651c81f30006 0x1543e386790511) (w 0x5b435f812b0c8e 0x3143eb871f1526 0x1bf401280c30192 0x64078801d0f02)) (q (w 0x1b7c029880907ea 0xb6c54240258006 0x70433c8211133e 0x25c24287e5088a) (w 0x20241fa80f1003a 0x1f5c061802500a6 0x1e0400186df0192 0x294c20f40758032))))) (q (q (q (q (w 0x8444cf85550746 0x202a04dc01d0cf2 0x1d404d82810aaa 0xfd40788097090a) (w 0x30c01280531012 0x643c080c90fae 0xf2012c0030dbe 0x245c25f87d70572)) (q (w 0x8940ca81a50986 0x19342f986311036 0x55433c86550c92 0x90400e809d0382) (w 0x2024078802507ea 0x1e0400186df00a6 0x932001c0970032 0x8ac10381bd0c6e))) (q (q (w 0x1d640e87de804b 0x1ffa04dc0070671 0xcec148409d8492 0x98c090409f845e) (w 0x9ac3ca879d0ede 0x1e1a056c20710d6 0x27c11b84430142 0x81c2e481630446)) (q (w 0x2860568792813f 0x37c10f82390415 0x86c3ca879d0f32 0x4741f7826b0886) (w 0x9a2056c0750246 0x64c52a4015802a 0x3261928742815f 0x75c12f819b0cc1)))) (q (q (q (w 0x36c21f844106c2 0x1fd40b0819502aa 0x2284401881104fe 0x366190828481af) (w 0x7d206dc2b906f9 0x11206ec3dd0046 0x6c2022c023059a 0xa0a070c357089e)) (q (w 0x384131825b07da 0x6f4025822281c3 0x334065823a8097 0x1c40b1404b8096) (w 0x190c091809e80e3 0xf74051409f840e 0x3ca051c443044e 0x4c462850d080e))) (q (q (w 0xe9423740098012 0xf5424a895f008e 0x4e1dc84150186 0x105400980290161) (w 0x5c00e40138772 0x12542008089040a 0x56c00c82070b92 0x7200bc00b00ca)) (q (w 0x81c2e48029845a 0x5c134884701a2 0x1ac14b40178032 0x1e0437680bb0f0e) (w 0x5c3bc8775010a 0x5e03c801900ba 0x4e1ff80bb0025 0x4c13480d10051)))))) (q (q (q (q (q (w 0x4e00b82070b92 0xa63e3812f0de5 0x14cc13483ff003d 0x72009c0170026) (w 0x1dbc00bc78103fa 0x17400987790eea 0x14a009c0790032 0x11e005801f80ba)) (q (w 0x2ec056402d805a 0x1740f782230c92 0x4c01687910f1a 0x72016c047003e) (w 0x9b40384065835e 0x1f843f580e10096 0x192404f87e90e7a 0x2ec10385c903de))) (q (q (w 0x3340ad801900ca 0x1f32025c2070b92 0x1f040db80a30176 0x4c0ad804b0f7e) (w 0x12e023802d003e 0x1cbc3c880a10f19 0x4c00c802d0096 0x1efa016c047003e)) (q (w 0x9943ef823d004a 0x1e4c012878c8097 0x9a4068804b03ea 0x4c00f8047005a) (w 0x9605d8b388027 0x174001402d8886 0x1de402e8016808f 0x5e00c876f0eea)))) (q (q (q (w 0x5a025c27d0065 0x2ba009c0790026 0xd5411540178332 0x2a41ee835100ea) (w 0x8aa032c023059a 0x1ae0f281bd0532 0x643b7804b0ef1 0x1e1c097878080e3)) (q (w 0xbc07a805d0dda 0x1e43bc80710ef6 0x7dc34586430b52 0x1dcc00981ef040e) (w 0x211c08f80190ede 0x1c60ad801904d2 0x1e0402f80d90039 0x1e402e80ed0ef2))) (q (q (w 0x1dbc00980c300e2 0x1e41eb40718032 0x552044c8470446 0x8c1ee8019005a) (w 0x1e040978024805b 0x8401780450dda 0x233c3468649005a 0x262c2e185c110fa)) (q (w 0x22403c877904ca 0x1dbc3b9801300e2 0x12c3bd40218032 0x47c03c8779085e) (w 0x643b7815b04d2 0x1dcc00980b90042 0x1dba012c0210032 0x643bc82690096))))) (q (q (q (q (w 0x1e040978032805b 0x1dec045805d0dda 0x21f4467868d005a 0x1e43bc898b0b86) (w 0x643b787730026 0x8405c80250042 0x8600980190ee6 0x64012c3e500d5)) (q (w 0xb601080d10026 0xc412081e500fd 0x5cc09c86d907d6 0x1f7c0fd82230b46) (w 0x9943d587e9005a 0x6442380790026 0xb6010826901a2 0x6442380250025))) (q (q (w 0x1e74010826901a2 0x7e400d4025805a 0x2ad40e480bf0062 0xfc0d181390da2) (w 0x7ec0de82230b46 0x1e743c880250f26 0x211c068802d0f16 0x84009801904d2)) (q (w 0x7b400e401b80f2 0x13c084873f14ba 0x223402f81a705f2 0xd54076899f0006) (w 0x8ac49180c300ba 0x8400c81ff00d6 0x6c01183dd00f2 0x4243ef40258026)))) (q (q (q (w 0x3b4013805f0802 0x9e01180c3018a 0x6f4111805f00c9 0x6c0108025004e) (w 0x84005801300f2 0x89c05d879e8017 0x4c00d802307ba 0x2c5a280790f22)) (q (w 0x17c0e840258032 0x943c980a90166 0x1e2c5a282070b92 0x6403c801b0016) (w 0x8ec547400b8026 0x248c0dc818d04ea 0x48c4c4401b83fe 0x1ac1ee81471692))) (q (q (w 0x5cc52b808b00ea 0x14cc0de822300be 0x4c00c826901a2 0x8603c800b0042) (w 0x2c00c80090171 0x26009802102b6 0x11a005c2e51011 0x72009c009052a)) (q (w 0x4a402140218266 0x8fc1a0402586da 0x6ac0ed81cd0636 0x6fc13982590cb2) (w 0x48c3a2880b0962 0x1bf42e1868d10fa 0x9a401280d113e6 0x1343f288090f32))))))) (q (q (q (q (q (q (w 0x742c188fd0176 0xa544be815b00c2 0x6403c80130012 0x21f4014401380ba) (w 0x9ba013c68d119e 0x4c010402987d2 0x11ec05c40098012 0x2600f80088027)) (q (w 0x860f480970091 0x5dc36881390ddd 0xb63c586af02f6 0xbe14a809711f9) (w 0x144368817b0d5d 0x25c3f740338f16 0x48c1508074807f 0x18ac06d8352808b))) (q (q (w 0x77400d800105f2 0x17c039806f031e 0x18dc06881570386 0x1ae2000c533040e) (w 0xd4c0f286bb0526 0x6c11d82f905fa 0x1bc034818f03ba 0x70c000805f00e6)) (q (w 0x114068853302ae 0xec007813100f2 0x2401f801d0032 0x17940ae80208003) (w 0x3c098853303ee 0x6c44881568037 0x344299815b0002 0x3c09880190076)))) (q (q (q (w 0x602e801d0012 0x4004805d005d 0x1e4c0bf86ae8003 0x5d2000c0010012) (w 0xed200dc1730322 0x25408581e5052a 0x125c4f18a1d07ba 0xec1b68861010e)) (q (w 0x9c3df40218032 0x16c0b9808d0322 0x9840a88129087a 0x17240ff80d102b6) (w 0x7433c82070c86 0x1e401d81310a66 0x400c84dd0042 0xefa01fc009001e))) (q (q (w 0x56c2878ab3006a 0x3c09880d10a66 0x2ec0f0403581f6 0x1e401f801b006a) (w 0x8433c82070b92 0x344299801d09ba 0x2400781310076 0x6e02e80010032)) (q (w 0x278c02b846703c1 0x5cc1aa80c7092e 0x56c59d819101fe 0x1e643c687910f16) (w 0x81c2e48623003a 0xcc016805d038a 0x14cc06880010036 0x2400781310076))))) (q (q (q (q (w 0xc3f740018032 0x2612081948007 0x6e3df80270f99 0x8607d80b30049) (w 0x1e7a012c0011591 0x1e4c3c880dd044e 0x70406f8014804f 0x1c8a00ac20710d6)) (q (w 0x86c1ee8015000a 0x1c5c05d872509a6 0x81c43580010e32 0xf84014402d80f2) (w 0xf6c07380168053 0x23cc0e583a31272 0x6401182cd00aa 0x2d2405b873e802f))) (q (q (w 0x29fc1aa80910d2e 0x563f4801500b2 0x2c9c04884830c59 0x8e1348abd07ca) (w 0xb2c42c821701ad 0xb4401181c10436 0x18dc0d284c10572 0x7dc2d4820710d6)) (q (w 0x5400e81ef0cfa 0x6e4123403384d2 0x2af40678022806b 0x35c10a81c28047) (w 0x86c42c84270846 0x126c13a80230382 0x9a400a80350066 0x18dc00e81b9002e)))) (q (q (q (w 0x7dc2d4820710d6 0x9c00181ef0cfa 0x2ec03c802d00ba 0x14c016805d02d6) (w 0x4c134401580ba 0x4e00081670a66 0x5402e82950005 0x1445640138026)) (q (w 0x163bd81c107ba 0x14423810f0839 0x1e1c4be8443052a 0x1de405d805d002e) (w 0x4c385877b00f2 0x37a002c0010032 0x1c62009c7cb0466 0x1a9a00ac00102d6))) (q (q (w 0x1e438b80fd06be 0x1c3438987250132 0x202013c0010282 0x218c5018007001a) (w 0x6c3c64007849e 0x219405e8862801b 0xf74133824f0037 0x21ac0038a7f0382)) (q (w 0xa540008167040e 0x89c5a44007804e 0x93c501808f0ea2 0xa5400a820710d6) (w 0x4bc38040278006 0x1a2c13f83e5047a 0x19c0e086430b52 0x9a410381f703de)))))) (q (q (q (q (q (w 0x34325402d94fe 0x9c01684f70026 0x40b3800704d2 0x7c00a80bb0006) (w 0x1e002805d00f2 0x1de422180190155 0x1e1c03c80190ef6 0x14003805d0176)) (q (w 0x6426e40058032 0x243ce4007800a 0x4bc35b40098da2 0x1f92009c6c50d4a) (w 0x9e40586fd039e 0x219420080a70679 0x3c098401b8036 0xce04181d4805b))) (q (q (w 0x120c39f829b1105 0x1b5201fc28b11fe 0x2dc008404584ae 0x6240d480328023) (w 0x17440ce85cd0452 0x884093812504e2 0x17cc2f281c3048a 0x14cc0fb85a914d2)) (q (w 0x1a9a019c1b9005a 0x2ec392829b02be 0x1c3439180790e2e 0x7dc2f280030e32) (w 0x4012801d005e 0x11e003802d0a66 0x96023802500a5 0x1c4c48a0302d1)))) (q (q (q (w 0x11e003879303e2 0xcc15c82190595 0x1d443b0803f035a 0x280c06782c91692) (w 0x7ec31a801901f2 0x2440a180350316 0x14cc0f7867d013a 0x440494033805a)) (q (w 0x2d940d983550d2e 0x401180910066 0x16a40f78649001e 0x74017800303ee) (w 0x11c03c802d0a66 0x9402e80bb002a 0x1d8404d4011800e 0xcbc59681b28047))) (q (q (w 0x2af402281e916ca 0x5400880231406 0x7bc324800f0032 0x7ec31a81f70bca) (w 0x11c01a81a500f2 0x2ec0168533005e 0x1c00e805d0006 0xa2c0af8012801f)) (q (w 0x3c59388ff002a 0x16a44678079008e 0x7dc0ff868b0bca 0xb429980bb03de) (w 0x7402e802f0006 0x12001c01f000e 0x6400187730076 0x190c2d4812e8007))))) (q (q (q (q (w 0x81c0fb86e70d16 0x1c9404c802103de 0x1c4438f87170176 0x17403c80010e1a) (w 0x272c01840058006 0x1b4455a8009007a 0x40a003c79d0a66 0x85c0ea400981a6)) (q (w 0xae402f82530596 0x4dc59383dd0986 0x218424b83e70192 0x2ec010836d003a) (w 0x16a42f282070c6e 0x5c020853303ee 0x17400c800500f2 0xc088801f0006))) (q (q (w 0x272c1294005866a 0x10403b803d0062 0x7dc2f982070c6e 0xd64104400f8dbe) (w 0x5bc02f80ff0656 0x3bc0868117022a 0x1bbc02082ff0462 0x144094801b0f22)) (q (w 0x1cbc10386230032 0x4386878d0f2a 0x1f402040118006 0x1abc0088079000e) (w 0x19f4002879f0f32 0x17cc103863703de 0x64000816703ee 0x1e02e80bb0006)))) (q (q (q (w 0x13141ae803705c5 0xd04104826f0052 0xa441bb830105f6 0x4641fc82590356) (w 0x1bf435f81dd03b6 0x20243f2880b004e 0x74a008c7f70e8a 0x4c00e81b900da)) (q (w 0x79c00d80410022 0x4a40a8800d087a 0x7fc0fd800500a2 0x81c32181ef0d16) (w 0x59c0fb85a90bca 0xc0f080190002 0x36003805d0176 0x1c8c0f380c10305))) (q (q (w 0x2c03e800e8023 0x1e40b380051012 0x402e8019001a 0xac0b8400b8006) (w 0x7a425f805f05aa 0x7401a81a509fe 0x44005807d0a1e 0x784003800d00f2)) (q (w 0x59c0fb85e5000a 0x2ec001805d0002 0xa002c01909ba 0x1c7a002c005014a) (w 0x2b240028001052a 0x2d400440018002 0x28e403d819f04a2 0x10c27c8039026a)))))))) (q (q (q (w 0x1344308697092e 0x78406a836d003a 0x402e80bb00f2 0x600f80050006) (w 0x40ec805d0f65 0x84a000c003000a 0x2ec3b9804d108e 0x17403c87790232)) (q (w 0x1dbc00180850dda 0x3ba002c0190002 0x143ba807d108e 0x1e43c387790232) (w 0x1dbc02e87810176 0x404286ed0ee6 0x18c00f80030032 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h80 h88 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404612 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4150,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1319 82),Z2256,Z3620⟩,⟨(R (R Z349 u72 72) u87 87),(R u63 Z1566 63),(R u63 Z2401 63),Z3860⟩,⟨Z590,Z1867,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3959⟩,⟨Z788,Z2093,(R u63 Z3236 63),Z4045⟩⟩,⟨⟨(R u65 Z117 65),Z1363,Z2276,Z3684⟩,⟨(R u65 Z446 65),(R u34 Z1720 34),Z2539,Z3886⟩,⟨Z633,(R u34 Z1924 34),Z2994,(R Z3978 u57 57)⟩,⟨(R u82 Z914 82),(R u34 Z2137 34),Z3327,Z4079⟩⟩,⟨⟨(R u1 Z207 1),Z1404,Z2331,Z3738⟩,⟨(R Z510 u66 66),(R Z1769 u51 51),(R (R (R u115 Z2646 115) u119 119) u123 123),(R (R Z3915 u57 57) u72 72)⟩,⟨Z669,Z1970,Z3094,Z4000⟩,⟨(R (R Z1072 u86 86) u87 87),Z2180,Z3460,Z4105⟩⟩,⟨⟨Z302,(R Z1470 u61 61),Z2368,Z3794⟩,⟨Z547,(R u34 Z1815 34),(R u125 Z2731 125),(R Z3937 u57 57)⟩,⟨Z747,Z2029,(R u127 (R u125 Z3165 125) 127),(R Z4025 u87 87)⟩,⟨(R Z1260 u57 57),Z2226,Z3540,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1328 82),Z2261,Z3637⟩,⟨Z406,(R u63 Z1572 63),Z2457,Z3868⟩,⟨(R Z616 u80 80),Z1880,Z2946,(R Z3963 u87 87)⟩,⟨(R Z798 u32 32),Z2103,(R u63 Z3244 63),Z4051⟩⟩,⟨⟨(R u65 Z128 65),Z1369,(R Z2297 u61 61),Z3697⟩,⟨(R u65 Z452 65),(R u98 Z1732 98),(R u34 (R u18 Z2561 18) 34),(R Z3899 u72 72)⟩,⟨Z645,(R u98 Z1938 98),Z3007,(R Z3982 u87 87)⟩,⟨Z934,(R u98 Z2152 98),Z3339,Z4083⟩⟩,⟨⟨(R u65 Z225 65),Z1424,Z2337,Z3758⟩,⟨Z522,Z1779,(R u120 (R u115 Z2678 115) 120),Z3919⟩,⟨Z695,Z1984,(R (R Z3118 u123 123) u128 128),(R Z4011 u57 57)⟩,⟨(R u18 Z1094 18),Z2195,Z3465,(R Z4111 u57 57)⟩⟩,⟨⟨Z308,(R u125 Z1480 125),Z2376,Z3806⟩,⟨Z554,(R u98 Z1828 98),Z2761,Z3942⟩,⟨Z761,Z2042,(R Z3198 u61 61),(R (R Z4031 u57 57) u87 87)⟩,⟨Z1274,Z2231,Z3559,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1337,Z2267,Z3644⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),Z2472,Z3876⟩,⟨Z622,Z1893,(R u125 Z2957 125),Z3968⟩,⟨(R u18 (R u1 Z840 1) 18),Z2115,(R u63 Z3265 63),Z4055⟩⟩,⟨⟨Z148,(R Z1388 u95 95),Z2307,Z3716⟩,⟨Z472,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),(R Z3905 u72 72)⟩,⟨Z650,(R u98 Z1949 98),(R u63 Z3025 63),Z3986⟩,⟨Z1023,(R u98 Z2160 98),Z3418,Z4093⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1432 96),Z2345,Z3762⟩,⟨Z531,(R u115 Z1791 115),Z2703,Z3924⟩,⟨(R Z718 u80 80),(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3151 125) 127),Z4016⟩,⟨(R Z1151 u24 24),Z2211,Z3489,Z4115⟩⟩,⟨⟨Z315,Z1509,(R u63 Z2385 63),Z3816⟩,⟨Z558,(R u98 Z1838 98),(R u120 Z2782 120),Z3948⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u120 Z2054 120),(R u125 Z3211 125),Z4036⟩,⟨Z1286,Z2240,Z3575,(R Z4138 u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1355,Z2272,Z3668⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3882⟩,⟨Z628,(R u34 Z1906 34),Z2978,Z3972⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3318,Z4060⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R (R Z1393 u95 95) u123 123),(R u125 Z2319 125),Z3724⟩,⟨Z497,Z1746,(R u115 Z2636 115),(R Z3909 u72 72)⟩,⟨Z657,Z1961,Z3075,Z3995⟩,⟨Z1038,Z2170,Z3439,Z4100⟩⟩,⟨⟨Z262,Z1447,Z2359,Z3771⟩,⟨Z543,(R u34 Z1800 34),(R Z2721 u61 61),Z3930⟩,⟨(R Z723 u80 80),Z2015,(R u127 (R u125 Z3161 125) 127),(R Z4021 u87 87)⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3527,(R Z4121 u57 57)⟩⟩,⟨⟨Z320,(R u96 Z1538 96),(R u63 Z2394 63),Z3849⟩,⟨Z565,Z1852,(R u63 Z2821 63),Z3952⟩,⟨Z781,Z2077,(R Z3229 u128 128),Z4040⟩,⟨(R u18 Z1297 18),Z2252,Z3594,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4151,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1322 82),Z2257,Z3632⟩,⟨Z362,(R u63 Z1568 63),(R u63 Z2402 63),Z3861⟩,⟨(R Z612 u80 80),Z1872,(R u125 Z2943 125),Z3960⟩,⟨Z790,Z2094,(R u63 Z3241 63),(R Z4047 u57 57)⟩⟩,⟨⟨(R u65 Z125 65),Z1364,Z2281,Z3686⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),(R Z3895 u72 72)⟩,⟨Z634,(R u98 Z1932 98),Z2995,Z3979⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u98 Z2145 98),Z3333,Z4080⟩⟩,⟨⟨(R u1 Z211 1),Z1414,Z2332,Z3739⟩,⟨Z512,(R Z1770 u51 51),Z2647,(R Z3916 u72 72)⟩,⟨Z671,Z1979,Z3096,Z4004⟩,⟨(R u18 Z1081 18),Z2186,Z3462,Z4106⟩⟩,⟨⟨Z303,(R Z1471 u61 61),Z2369,Z3800⟩,⟨Z548,Z1824,(R u125 Z2743 125),Z3938⟩,⟨Z748,(R Z2034 u56 56),(R u127 (R u125 Z3166 125) 127),(R Z4026 u87 87)⟩,⟨Z1262,Z2228,Z3542,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4161,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1329 82),Z2262,Z3639⟩,⟨(R u1 Z408 1),(R u63 Z1573 63),Z2458,Z3873⟩,⟨(R Z617 u80 80),Z1881,Z2948,Z3964⟩,⟨(R u18 (R u1 Z833 1) 18),Z2106,(R u63 Z3245 63),Z4052⟩⟩,⟨⟨(R u65 Z129 65),Z1370,(R Z2299 u61 61),Z3703⟩,⟨Z459,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),(R (R Z3900 u72 72) u87 87)⟩,⟨Z646,(R u98 Z1942 98),Z3016,Z3983⟩,⟨(R u115 Z963 115),(R u98 Z2154 98),Z3341,Z4084⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1426 96),Z2339,Z3759⟩,⟨Z524,(R u115 Z1780 115),(R u120 (R u115 Z2679 115) 120),Z3921⟩,⟨Z703,Z1991,(R (R Z3119 u123 123) u128 128),(R Z4012 u57 57)⟩,⟨(R Z1100 u24 24),Z2196,Z3467,Z4112⟩⟩,⟨⟨Z309,(R Z1494 u95 95),Z2378,Z3808⟩,⟨Z555,(R u98 Z1829 98),Z2762,(R Z3943 u87 87)⟩,⟨(R (R Z771 u80 80) u95 95),(R u120 Z2043 120),(R Z3199 u61 61),(R Z4032 u87 87)⟩,⟨Z1277,Z2233,Z3560,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,Z2268,Z3654⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3879⟩,⟨Z624,Z1894,(R Z2962 u123 123),Z3969⟩,⟨(R u82 (R u65 Z859 65) 82),Z2116,(R u63 Z3267 63),Z4056⟩⟩,⟨⟨Z158,(R (R Z1389 u95 95) u123 123),Z2309,Z3718⟩,⟨(R Z484 u2 2),(R u98 Z1740 98),(R u115 Z2623 115),(R Z3906 u72 72)⟩,⟨Z652,(R u98 Z1950 98),(R u63 Z3037 63),Z3992⟩,⟨Z1025,(R u98 Z2161 98),Z3432,Z4094⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1433 96),Z2356,Z3763⟩,⟨Z539,(R u115 Z1792 115),Z2704,Z3927⟩,⟨(R Z719 u80 80),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3152 125) 127),(R Z4017 u87 87)⟩,⟨(R Z1153 u24 24),(R (R Z2217 u111 111) u123 123),Z3491,Z4116⟩⟩,⟨⟨Z317,Z1510,(R u63 Z2388 63),Z3823⟩,⟨Z559,(R u98 Z1839 98),(R u120 Z2793 120),Z3949⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2059 u72 72),(R u125 Z3212 125),Z4037⟩,⟨Z1288,Z2241,Z3579,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1356,Z2273,Z3670⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1692 65) 98),Z2488,Z3883⟩,⟨Z630,(R u34 Z1911 34),(R Z2989 u57 57),Z3973⟩,⟨(R u18 Z891 18),(R u34 Z2125 34),Z3319,(R Z4062 u57 57)⟩⟩,⟨⟨Z194,Z1394,(R Z2324 u111 111),Z3733⟩,⟨Z498,Z1751,(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3910 u72 72)⟩,⟨Z658,Z1962,Z3086,Z3996⟩,⟨Z1039,Z2172,Z3452,Z4102⟩⟩,⟨⟨Z282,Z1452,Z2362,Z3773⟩,⟨Z544,(R u34 Z1801 34),(R Z2722 u61 61),Z3931⟩,⟨Z724,Z2016,(R u127 (R u125 Z3162 125) 127),(R Z4022 u87 87)⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3536,Z4122⟩⟩,⟨⟨Z341,(R u96 Z1539 96),(R u63 Z2396 63),Z3854⟩,⟨Z567,Z1854,(R u63 Z2826 63),Z3954⟩,⟨Z782,(R Z2088 u57 57),(R u63 Z3233 63),Z4041⟩,⟨(R u18 Z1306 18),Z2253,Z3595,(R Z4147 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1323 82),Z2258,Z3633⟩,⟨(R Z377 u24 24),(R u63 Z1569 63),Z2435,Z3864⟩,⟨(R Z614 u80 80),Z1874,(R u125 Z2944 125),Z3961⟩,⟨Z792,Z2096,(R u63 Z3242 63),Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1366,Z2283,Z3688⟩,⟨(R u65 Z449 65),(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34),(R Z3896 u72 72)⟩,⟨Z637,(R u98 Z1936 98),Z3001,Z3980⟩,⟨Z917,(R u98 Z2148 98),Z3335,Z4081⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1421 96),Z2333,Z3741⟩,⟨Z518,Z1777,Z2667,(R Z3917 u72 72)⟩,⟨Z674,Z1982,Z3111,Z4007⟩,⟨(R u18 Z1082 18),Z2191,Z3463,Z4107⟩⟩,⟨⟨Z304,(R Z1473 u61 61),Z2370,Z3801⟩,⟨Z550,(R u98 Z1826 98),(R Z2749 u119 119),Z3939⟩,⟨Z749,Z2039,(R u125 Z3175 125),(R Z4027 u87 87)⟩,⟨Z1264,Z2229,Z3543,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4165 u57 57),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1331 82),Z2265,Z3641⟩,⟨(R u1 Z414 1),(R u96 (R u88 Z1643 88) 96),Z2459,Z3874⟩,⟨Z618,Z1882,(R u125 Z2955 125),Z3965⟩,⟨(R u18 (R u1 Z836 1) 18),Z2112,(R u63 Z3246 63),Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z1375,(R Z2300 u61 61),Z3704⟩,⟨Z460,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),(R Z3901 u72 72)⟩,⟨Z647,(R u98 Z1944 98),Z3017,Z3984⟩,⟨(R (R Z964 u84 84) u87 87),(R u98 Z2157 98),Z3399,Z4086⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1427 96),Z2341,Z3760⟩,⟨Z529,(R u115 Z1789 115),(R u120 Z2690 120),(R Z3922 u87 87)⟩,⟨Z707,(R (R Z2005 u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4014⟩,⟨Z1142,Z2200,Z3471,Z4113⟩⟩,⟨⟨Z310,Z1500,Z2379,Z3813⟩,⟨Z556,(R u98 Z1836 98),(R Z2776 u56 56),Z3944⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u120 Z2045 120),(R Z3200 u61 61),(R Z4033 u87 87)⟩,⟨Z1282,Z2235,Z3561,Z4134⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1344,Z2270,Z3656⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3880⟩,⟨Z625,Z1903,Z2965,Z3970⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,(R u63 Z3270 63),Z4057⟩⟩,⟨⟨Z159,(R (R Z1390 u95 95) u123 123),(R u125 Z2310 125),Z3719⟩,⟨Z488,(R u98 Z1742 98),(R u115 Z2624 115),(R Z3907 u72 72)⟩,⟨Z653,Z1958,Z3071,Z3993⟩,⟨Z1027,(R u98 Z2163 98),Z3434,(R Z4097 u57 57)⟩⟩,⟨⟨Z249,(R u96 Z1439 96),Z2357,Z3764⟩,⟨Z541,Z1794,Z2710,Z3928⟩,⟨(R Z720 u80 80),Z2011,(R u127 (R u125 Z3153 125) 127),(R Z4018 u87 87)⟩,⟨(R Z1154 u24 24),(R (R Z2219 u111 111) u123 123),Z3495,Z4117⟩⟩,⟨⟨Z318,(R u96 Z1527 96),(R u63 Z2390 63),Z3830⟩,⟨Z562,(R u98 Z1840 98),(R Z2804 u86 86),Z3950⟩,⟨Z778,Z2064,(R u125 Z3213 125),Z4038⟩,⟨(R u18 Z1293 18),Z2242,Z3589,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1357,Z2274,Z3680⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2512 u51 51) u57 57),Z3884⟩,⟨Z631,(R u34 Z1917 34),(R Z2990 u57 57),Z3974⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2126 34),Z3323,Z4063⟩⟩,⟨⟨(R u1 Z195 1),Z1397,Z2329,Z3735⟩,⟨Z504,Z1755,(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3911 u72 72)⟩,⟨Z659,Z1964,Z3092,Z3997⟩,⟨Z1043,Z2173,Z3456,Z4103⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z1464,Z2364,Z3774⟩,⟨Z545,(R u34 Z1802 34),(R Z2724 u61 61),Z3933⟩,⟨Z726,Z2018,(R u127 (R u125 Z3163 125) 127),(R Z4023 u87 87)⟩,⟨Z1247,Z2223,Z3538,Z4123⟩⟩,⟨⟨Z344,(R u96 Z1542 96),(R u63 Z2398 63),Z3858⟩,⟨Z587,Z1860,(R u120 (R u88 Z2901 88) 120),Z3956⟩,⟨Z784,(R Z2089 u57 57),(R u63 Z3234 63),Z4042⟩,⟨(R u18 Z1308 18),Z2254,Z3596,(R Z4148 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u57 57),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1325 82),Z2259,Z3635⟩,⟨(R Z378 u24 24),(R u63 Z1571 63),Z2456,Z3866⟩,⟨Z615,Z1875,(R u125 Z2945 125),Z3962⟩,⟨Z795,Z2102,(R u63 Z3243 63),Z4049⟩⟩,⟨⟨(R u65 Z127 65),Z1367,Z2285,Z3691⟩,⟨(R u65 Z450 65),(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34),(R Z3897 u72 72)⟩,⟨Z638,(R u98 Z1937 98),Z3004,(R Z3981 u87 87)⟩,⟨Z922,(R u98 Z2151 98),Z3337,Z4082⟩⟩,⟨⟨(R u65 Z221 65),Z1423,Z2335,Z3756⟩,⟨Z519,(R u115 Z1778 115),(R (R Z2670 u51 51) u56 56),Z3918⟩,⟨Z694,Z1983,Z3117,Z4008⟩,⟨(R u18 Z1083 18),Z2193,Z3464,Z4109⟩⟩,⟨⟨Z306,Z1479,Z2371,Z3803⟩,⟨Z551,(R u98 Z1827 98),Z2753,Z3940⟩,⟨Z750,(R u120 Z2040 120),Z3197,(R Z4029 u87 87)⟩,⟨Z1265,Z2230,Z3553,(R Z4130 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4166 u57 57),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1332 82),Z2266,Z3642⟩,⟨(R u1 Z420 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2460,Z3875⟩,⟨Z621,Z1892,(R u125 Z2956 125),Z3967⟩,⟨(R u18 (R u1 Z838 1) 18),Z2114,(R u63 (R Z3247 u61 61) 63),Z4054⟩⟩,⟨⟨Z146,Z1381,(R Z2302 u61 61),Z3706⟩,⟨Z471,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),(R Z3902 u72 72)⟩,⟨Z648,(R u98 Z1948 98),(R u63 Z3024 63),Z3985⟩,⟨(R Z995 u24 24),(R u98 Z2158 98),Z3412,Z4090⟩⟩,⟨⟨(R u65 Z233 65),Z1430,Z2343,Z3761⟩,⟨Z530,Z1790,Z2700,Z3923⟩,⟨Z716,(R (R Z2008 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4015⟩,⟨Z1145,Z2205,Z3488,Z4114⟩⟩,⟨⟨Z314,Z1507,Z2380,Z3814⟩,⟨Z557,(R u98 Z1837 98),(R u120 Z2781 120),Z3945⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u120 Z2051 120),(R Z3201 u61 61),Z4034⟩,⟨Z1285,Z2236,Z3572,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1349,Z2271,Z3661⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3881⟩,⟨Z627,Z1905,Z2977,Z3971⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3317,Z4058⟩⟩,⟨⟨Z160,(R (R Z1392 u95 95) u123 123),(R u125 Z2312 125),Z3722⟩,⟨Z491,(R u98 (R Z1745 u66 66) 98),(R u115 Z2630 115),(R Z3908 u72 72)⟩,⟨Z656,Z1959,Z3074,Z3994⟩,⟨Z1037,Z2166,Z3437,(R Z4098 u57 57)⟩⟩,⟨⟨Z261,(R Z1444 u84 84),Z2358,Z3765⟩,⟨Z542,Z1799,Z2716,Z3929⟩,⟨(R Z721 u80 80),Z2013,(R u127 (R u125 Z3154 125) 127),(R Z4020 u87 87)⟩,⟨Z1155,(R Z2220 u123 123),Z3508,Z4119⟩⟩,⟨⟨Z319,(R u96 Z1529 96),(R u63 Z2392 63),Z3848⟩,⟨Z564,(R u98 Z1841 98),(R u63 Z2820 63),Z3951⟩,⟨Z779,Z2065,Z3222,Z4039⟩,⟨(R u18 Z1296 18),Z2250,Z3591,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1361,Z2275,Z3682⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),(R u115 Z2525 115),Z3885⟩,⟨Z632,(R u34 Z1918 34),Z2992,Z3976⟩,⟨(R u82 Z903 82),(R u34 Z2131 34),Z3325,Z4064⟩⟩,⟨⟨(R u1 Z205 1),Z1403,Z2330,Z3737⟩,⟨(R Z509 u66 66),Z1764,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3913 u72 72)⟩,⟨Z660,Z1965,Z3093,Z3998⟩,⟨(R (R Z1070 u86 86) u87 87),Z2174,Z3458,Z4104⟩⟩,⟨⟨Z300,(R Z1469 u61 61),Z2367,Z3793⟩,⟨Z546,(R u34 Z1810 34),(R Z2726 u61 61),Z3935⟩,⟨Z735,Z2020,(R u127 (R u125 Z3164 125) 127),(R Z4024 u87 87)⟩,⟨(R Z1259 u57 57),Z2224,Z3539,Z4124⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z1551 u86 86),(R u63 Z2399 63),Z3859⟩,⟨Z588,Z1866,(R u120 (R u88 Z2904 88) 120),(R Z3958 u57 57)⟩,⟨Z786,Z2091,(R u63 Z3235 63),Z4043⟩,⟨(R u82 Z1316 82),Z2255,Z3613,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
