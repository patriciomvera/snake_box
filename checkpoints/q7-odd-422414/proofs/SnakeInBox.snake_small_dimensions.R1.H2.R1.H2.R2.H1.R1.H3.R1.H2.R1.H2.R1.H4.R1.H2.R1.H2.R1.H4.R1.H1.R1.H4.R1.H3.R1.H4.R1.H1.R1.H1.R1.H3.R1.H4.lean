import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454441230366) (lf 155655) (lf 155655)) (lf 15637749927) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 113811198697607) (lf 131956831289446) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 133605361361107) (lf 1135040162709586106)) (node (lf 7896026202252887867526) (lf 35737953443865) (lf 123709622493337) (lf 3522881)) (node (lf 88521357615255) (lf 106115557171361) (lf 1013430876934635680) (lf 3211639))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 15906611405) (lf 16443662563)) (node (lf 82814444134824463330082835) (lf 133602810945683) (lf 5973385237) (lf 3514795)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 14832853195) (lf 3457359)) (node (lf 53328528777241) (lf 56630687948871) (lf 127558852821158) (lf 1425454))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 114363102478478) (lf 16443662549)) (node (lf 954848893111279762) (lf 7852171285) (lf 5973401623) (lf 3195173)) (node (lf 120407194837147) (lf 35738222026781) (lf 68725718556701) (lf 3375457)) (node (lf 1008911880453062808) (lf 5973352521) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 112710479093899) (lf 128657222615126) (lf 112710479093899) (lf 112710479093899)) (lf 97318524477583) (lf 132506252353741) (lf 15638143161)) (node (lf 118207768879251) (lf 3691405351) (lf 53332287348809) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 9298167940976811344028) (lf 3457387)) (node (lf 100617059360903) (lf 50033081294923) (lf 68726792478765) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 6241787981) (lf 132507057856689)) (node (node (lf 927837190347636870) (lf 133056611369066) (lf 927837190347636870) (lf 927837190347636870)) (lf 864788446912544936) (lf 120410953375891) (lf 1711436585662906428)) (node (lf 84628054252200188107210760) (lf 12416639157) (lf 15101272217) (lf 3227973)) (node (lf 87971601793174) (lf 106115490054320) (lf 15705358563) (lf 3187075))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204810) (lf 1695823) (lf 134706483716275)) (node (lf 10403111059) (lf 837769598330101906) (lf 14832804051) (lf 3375385)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 990912328639266970) (lf 3277139)) (node (lf 106113677910173) (lf 127008023060679) (lf 1908841) (lf 1687630))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 53331750412365) (lf 16443416757)) (node (lf 17044108140563) (lf 16443154611) (lf 119311441748167) (lf 3162407)) (node (lf 102815008776339) (lf 68723570860061) (lf 123709890977949) (lf 3514795)) (node (lf 160532187676712) (lf 14027399367) (lf 1630362445917274154) (lf 119856968712216))) (node (node (node (lf 112161729912970) (lf 123159932829786) (lf 112161729912970) (lf 112161729912970)) (lf 96768768688270) (lf 1080987069898670284) (lf 134155989614776)) (node (lf 100615582834823) (lf 101717107957911) (lf 53332287234073) (lf 3211577)) (node (lf 121506840682645) (lf 139100905906333) (lf 1585320401323098192) (lf 3342701)) (node (lf 819750800968704134) (lf 12175256455500821782538) (lf 13429788193594314162220) (lf 128653330300956)))) (node (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 7315496973) (lf 132506990543024)) (node (lf 1543675923) (lf 1080969475564863656) (lf 1089988771796639890) (lf 139104664395965)) (node (lf 101715094462601) (lf 12416639145) (lf 51133398212635) (lf 3211591)) (node (lf 1318945) (lf 696393) (lf 7047274595) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 128655343566906) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 1504246261309030414) (lf 16309182643)) (node (lf 14161240211) (lf 1482805) (lf 16443449557) (lf 3522845)) (node (lf 32437673615379) (lf 103916399648939) (lf 68725987057755) (lf 3539287)) (node (lf 123708011454623) (lf 127007486173319) (lf 132506789404873) (lf 1884262))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 62128917192783) (lf 942135)) (node (lf 47832447000599) (lf 12685058197) (lf 118761685926086) (lf 3195179)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3260771)) (node (lf 12081004712) (lf 14564335817) (lf 15906726059) (lf 131951596797976))) (node (node (node (lf 25840603750407) (lf 133055537627226) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622125) (lf 50033618231379) (lf 2072795)) (node (lf 118208171532435) (lf 101167352135830) (lf 119311441764505) (lf 3506491)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 12986944727638820388896) (lf 3457393)) (node (lf 3288670247) (lf 129206509478091) (lf 139104396091597) (lf 95668115193886)))) (node (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 96218878664843) (lf 13758980237) (lf 7852679251)) (node (lf 5570224147) (lf 11289920813158069854226) (lf 5973385299) (lf 3293443)) (node (lf 119309428007049) (lf 12416622745) (lf 1558295504352788506) (lf 3195211)) (node (lf 35736342749209) (lf 1745101) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 109962438312073) (lf 113262583201856) (lf 109962438312073) (lf 109962438312073)) (lf 7315267629) (lf 114912858267791) (lf 68727329415253)) (node (lf 29138736029715) (lf 7852171315) (lf 16443416725) (lf 3473695)) (node (lf 50031738740763) (lf 846779546229620890) (lf 68725718605853) (lf 3473755)) (node (lf 123708011454617) (lf 1035945575462789254) (lf 16175145161) (lf 2064508))) (node (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 132505178595533) (lf 1684408939645157430)) (node (lf 47830836371463) (lf 3825655859) (lf 118761685827734) (lf 3408175)) (node (lf 8043618171440365453450) (lf 139101174472891) (lf 139103322218653) (lf 3309929)) (node (lf 100617059377319) (lf 14564270217) (lf 1062978719843958954) (lf 100066027552796))) (node (node (node (lf 113810124955787) (lf 131956428636256) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446953) (lf 12470512451469814947858) (lf 1990843)) (node (lf 118209782210711) (lf 1515577) (lf 14564384969) (lf 3375425)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 123709823844560) (lf 3277173)) (node (lf 7046832169) (lf 129206509461643) (lf 1135039063399415980) (lf 113260301500446))))) (node (node (node (node (node (lf 155659) (lf 128653464518686) (lf 155659) (lf 155659)) (lf 12416589993) (lf 5436448843) (lf 1657386792527921200)) (node (node (lf 113811198828687) (lf 133056342933606) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 120410819158163) (lf 2072701)) (node (lf 7896026205551422750854) (lf 11511025036863824265240) (lf 14564368537) (lf 3547567)) (node (lf 88521357615247) (lf 106115557105825) (lf 1859683) (lf 3252619))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 14832738445) (lf 16443662547)) (node (lf 10134659219) (lf 102816619585683) (lf 7852499029) (lf 3547567)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 14698569931) (lf 3490127)) (node (lf 53330676293661) (lf 12027736550504451858438) (lf 1044962122311188646) (lf 1490998))) (node (node (node (lf 2885902347) (lf 128655746220096) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 114363102445710) (lf 16443662517)) (node (lf 954862087250813074) (lf 12416622771) (lf 5839151127) (lf 3260709)) (node (lf 102814874558611) (lf 68723839311931) (lf 123709890978005) (lf 3408225)) (node (lf 368681) (lf 7047094345) (lf 59930564976683) (lf 105563317338136))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 96218744414351) (lf 132506252353737) (lf 16376463576)) (node (lf 87421443301511) (lf 3691405335) (lf 53332287348761) (lf 3195187)) (node (lf 121506840682651) (lf 106115557073053) (lf 9298167940976811278492) (lf 3506539)) (node (lf 127005875364007) (lf 58829979639883) (lf 68727060930637) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 7315529805) (lf 132506789224625)) (node (node (lf 927837191354310794) (lf 138554169589866) (lf 927837191354310794) (lf 927837191354310794)) (lf 1080961229026328744) (lf 133605092909203) (lf 1711436585126035516)) (node (lf 101715094462613) (lf 106115288719529) (lf 14564270233) (lf 3293509)) (node (lf 87971601793166) (lf 106115490054304) (lf 16242229475) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 119859250413626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064422538) (lf 44535523139599) (lf 134706483585203)) (node (lf 12013723795) (lf 1089971177462849682) (lf 16443416787) (lf 3375389)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 1810525) (lf 3293523)) (node (lf 123705863954589) (lf 118210990497927) (lf 62129453998121) (lf 1753174))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 62127843434573) (lf 1135041812513849524)) (node (lf 17044108140551) (lf 12685090997) (lf 119311441748119) (lf 3211559)) (node (lf 120407194820755) (lf 68723839311925) (lf 121510733455517) (lf 3539297)) (node (lf 1417385) (lf 14564270279) (lf 1630361895557480490) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 1080987069898670280) (lf 15571026104)) (node (lf 118207768879239) (lf 101717107859607) (lf 12691760790363645214744) (lf 3359035)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 1585320401323098144) (lf 3285391)) (node (lf 1035923583082487942) (lf 12175328513094859710474) (lf 139104396091627) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 113261912113206) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 14027432139) (lf 132506722107568)) (node (lf 3422724115) (lf 1466419) (lf 1089990970819895442) (lf 1139544861982818492)) (node (lf 119307817394325) (lf 12416639129) (lf 1558296054712647754) (lf 3342663)) (node (lf 18144022470681) (lf 178126521466952) (lf 7047274567) (lf 3473789))) (node (node (node (lf 110511187370119) (lf 131953878499386) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 1504245711217672206) (lf 133605898215603)) (node (lf 14161436819) (lf 3825639475) (lf 14564368533) (lf 3359007)) (node (lf 50029859659795) (lf 12685107379) (lf 53332555816989) (lf 3211609)) (node (lf 106113677893785) (lf 127008023044231) (lf 132506789404841) (lf 1917034))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 62128917192781) (lf 843863)) (node (lf 30238650327059) (lf 16443220149) (lf 972895731106496662) (lf 3309867)) (node (lf 8043492070650799079562) (lf 106115557187765) (lf 123709890928797) (lf 3309923)) (node (lf 1368103) (lf 15638077641) (lf 15772442827) (lf 133051108442136))) (node (node (node (lf 43432789794823) (lf 138553095848026) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 63228026200147) (lf 2072763)) (node (lf 118209782145171) (lf 828762948696850582) (lf 123709622509769) (lf 3522875)) (node (lf 8117414155484147122316) (lf 1581121) (lf 123709890961569) (lf 3482023)) (node (lf 3825541159) (lf 113813212455051) (lf 139104396091565) (lf 100066161770526)))) (node (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 14832771277) (lf 7852679219)) (node (lf 3422773267) (lf 102816619602099) (lf 7852433491) (lf 3326211)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 121510733439179) (lf 3342667)) (node (lf 53328528793625) (lf 14228750536) (lf 128108608413863) (lf 1245208))) (node (node (node (lf 1138699) (lf 117660629778496) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 113813078204559) (lf 68727329415221)) (node (lf 86321931657363) (lf 4094107701) (lf 1761367) (lf 3490079)) (node (lf 87421711769747) (lf 1548349) (lf 68725987057749) (lf 3490139)) (node (lf 864779649745649816) (lf 1646665) (lf 16175145129) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 123709085573321) (lf 16443580633)) (node (lf 47832447049751) (lf 3825655847) (lf 118211594469526) (lf 3457327)) (node (lf 8043618172539877081226) (lf 103916399665309) (lf 139103053717661) (lf 3342697)) (node (lf 127005338443943) (lf 15638012041) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783085) (lf 120410953392339) (lf 1925339)) (node (lf 118209782145159) (lf 35737953558569) (lf 119311441666201) (lf 3408193)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 123709823844512) (lf 3309941)) (node (lf 7046897705) (lf 1053962173398221003) (lf 1135037413930401964) (lf 117658348077086))))) (node (node (node (node (node (lf 141838208024582) (lf 131951999451166) (lf 141838208024582) (lf 141838208024582)) (lf 11879653513) (lf 6241755211) (lf 1657386792527724592)) (node (node (lf 783713206178758790) (lf 138553901154406) (lf 783713206178758790) (lf 783713206178758790)) (lf 132504104607917) (lf 133604958691475) (lf 1711436585663037532)) (node (lf 1253401) (lf 106115288719541) (lf 15101272265) (lf 3178821)) (node (lf 88521357582479) (lf 106115288670369) (lf 194621209362531) (lf 3342711))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430763) (lf 15906480269) (lf 16443662515)) (node (lf 10403094675) (lf 133603213631667) (lf 7852433429) (lf 3383707)) (node (lf 7969822190145161560200) (lf 1531963) (lf 14698569883) (lf 3539279)) (node (lf 53330676293657) (lf 118211393167559) (lf 127558852591782) (lf 1523770))) (node (node (node (lf 5033385995) (lf 131954281152576) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 113813011087502) (lf 16980549845)) (node (lf 954862087519248530) (lf 12685058227) (lf 5839052823) (lf 3309861)) (node (lf 102814874558603) (lf 68723570860085) (lf 123709890977997) (lf 3473761)) (node (lf 434217) (lf 7047159881) (lf 1630362445917470794) (lf 113259898847256))) (node (node (node (lf 94568470126730) (lf 133055269191766) (lf 94568470126730) (lf 94568470126730)) (lf 792729753094504590) (lf 1008921229322191048) (lf 16376463544)) (node (lf 100615985504407) (lf 3691307031) (lf 48934106505241) (lf 3309875)) (node (lf 103914386186389) (lf 139101174472877) (lf 9298154428528259072156) (lf 3244397)) (node (lf 127005338427527) (lf 50033081278475) (lf 13429734148749316948012) (lf 123155772080156)))) (node (node (node (node (lf 9799024774) (lf 138550143057966) (lf 9799024774) (lf 9799024774)) (lf 15637749897) (lf 5436448781) (lf 132506990739664)) (node (node (lf 927837191354310790) (lf 133057014022256) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080969475564880044) (lf 1089990970954121427) (lf 16980549853)) (node (lf 101715631349911) (lf 106115288719513) (lf 8265118743802991411352) (lf 3342661)) (node (lf 87971601760398) (lf 106115489988768) (lf 16242262243) (lf 3375485))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 1504246261309063238) (lf 16309313747)) (node (lf 14161207443) (lf 1089973376486105234) (lf 14295916693) (lf 3391773)) (node (lf 50029725442067) (lf 1414163272302936090) (lf 53332555817045) (lf 3359063)) (node (lf 106113677910169) (lf 127008023109831) (lf 1621353597059530792) (lf 1785946))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 53331750412361) (lf 942183)) (node (lf 30238650343447) (lf 12416622741) (lf 119311441649815) (lf 3309863)) (node (lf 102815008776331) (lf 68723839311917) (lf 121510733389981) (lf 3162467)) (node (lf 1482921) (lf 15638012103) (lf 15906726115) (lf 126454038577176))) (node (node (node (lf 25840603750411) (lf 128657491050586) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 1080987069898653896) (lf 2072819)) (node (lf 118209782161559) (lf 100617327796375) (lf 123709622509781) (lf 3391803)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 1585320401323032608) (lf 3375473)) (node (lf 1035927981128999046) (lf 12175328519691929477130) (lf 132507057873101) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 10994736881380184383498) (lf 14832738507) (lf 1085497268139327664)) (node (lf 1812127763) (lf 63225878470707) (lf 1089990970954113170) (lf 3162371)) (node (lf 101715631349897) (lf 106115288703129) (lf 1558296054712647706) (lf 3408201)) (node (lf 35736342749213) (lf 1679561) (lf 7047274535) (lf 3506557))) (node (node (node (lf 92369178402950) (lf 133053390143546) (lf 92369178402950) (lf 92369178402950)) (lf 4094042157) (lf 114912858300615) (lf 1099011914909499570)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 16443482325) (lf 3408159)) (node (lf 32437673615371) (lf 12550824091) (lf 68725718605909) (lf 3359067)) (node (lf 123705863938201) (lf 963883583378350214) (lf 15638257865) (lf 1966192))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 62128917192777) (lf 843831)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 118761685926038) (lf 3326251)) (node (lf 8043618172539944263826) (lf 106115557187757) (lf 139103322218701) (lf 3178857)) (node (lf 56628540203047) (lf 14027399305) (lf 15772442795) (lf 138548666662936))) (node (node (node (lf 43433863667727) (lf 126458870415456) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446959) (lf 50033618214931) (lf 1990891)) (node (lf 100615985488007) (lf 101167352037526) (lf 15101272279) (lf 3326269)) (node (lf 8117414157133615890572) (lf 11806208974138999439392) (lf 123709890896033) (lf 3506545)) (node (lf 7046766631) (lf 129207314800843) (lf 132507057627309) (lf 102265185058846)))) (node (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 15906513101) (lf 64329148424243)) (node (lf 5570256915) (lf 100617462112403) (lf 6241853525) (lf 3350935)) (node (lf 7969714099905612644488) (lf 12953526441) (lf 14832853203) (lf 3359055)) (node (lf 53330676293663) (lf 1630279) (lf 127008828350631) (lf 1277980))) (node (node (node (lf 1006739467) (lf 119859653066816) (lf 1006739467) (lf 1006739467)) (lf 7315234829) (lf 114363102478534) (lf 1675403390463148084)) (node (lf 99516339658901) (lf 3825639445) (lf 5973401683) (lf 3522847)) (node (lf 87421711769739) (lf 35738222026805) (lf 68725987057741) (lf 3539291)) (node (lf 1008894837821505688) (lf 5973286983) (lf 15638012073) (lf 86871619387416))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 97318524510375) (lf 132505178595529) (lf 16443580601)) (node (lf 87421443301523) (lf 3825655831) (lf 1777753) (lf 3506479)) (node (lf 1286173) (lf 103916399599773) (lf 139103053652125) (lf 3359083)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 68727060930667) (lf 105563585773596))) (node (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 133605092925651) (lf 1925307)) (node (lf 6715326495144419672198) (lf 35737953558553) (lf 14564384921) (lf 3473729)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 123709823778976) (lf 3342709)) (node (lf 11879653543) (lf 1053962173263995018) (lf 1135039063399170220) (lf 119857371365406))))) (node (node (node (node (node (lf 1138823) (lf 133051511095326) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 927828394254614662) (lf 131957099724906) (lf 927828394254614662) (lf 927828394254614662)) (lf 132504104607913) (lf 133605361377491) (lf 1711436585663037500)) (node (lf 48932092846103) (lf 101717107974297) (lf 123709622395033) (lf 3195205)) (node (lf 87421577519247) (lf 869298094524989600) (lf 133606435250403) (lf 3449251))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 1053937981860438154) (lf 8707854109071898132620) (lf 134706483716307)) (node (lf 12013707411) (lf 133602945163411) (lf 14564368595) (lf 3424531)) (node (lf 1269787) (lf 33539064422427) (lf 14698504347) (lf 3162451)) (node (lf 88521357631641) (lf 127007486189767) (lf 127008761233574) (lf 1572928))) (node (node (node (lf 9597722763) (lf 133053792796736) (lf 9597722763) (lf 9597722763)) (lf 11879686285) (lf 1712209) (lf 16980549813)) (node (lf 1237015) (lf 12148170901) (lf 12617969311018801217558) (lf 3326245)) (node (lf 120407060603019) (lf 68723570860077) (lf 139103322218715) (lf 3490145)) (node (lf 434221) (lf 99135754527527676485877768) (lf 1630362445917470762) (lf 117657945423896))) (node (node (node (lf 112160656171146) (lf 138552827412566) (lf 112160656171146) (lf 112160656171146)) (lf 96768768688294) (lf 1080978823360118984) (lf 16376332472)) (node (lf 118208171548823) (lf 101717107957927) (lf 53332287332377) (lf 3326259)) (node (lf 103914386186381) (lf 139101174472861) (lf 1843297) (lf 3309933)) (node (lf 127005875298439) (lf 58829979607051) (lf 13429788191944845393964) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 7315628109) (lf 132506990739632)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 1080969475564880040) (lf 981902380739747986) (lf 16980549821)) (node (lf 119307817394327) (lf 12953526455) (lf 1794139) (lf 3162439)) (node (lf 87421510402190) (lf 106115221553312) (lf 1892455) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 1504246261309063182) (lf 16309313715)) (node (lf 12013756563) (lf 1089973376620322962) (lf 14832836821) (lf 3490077)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 53332555817037) (lf 3424599)) (node (lf 123705863954585) (lf 118211393151111) (lf 16175145191) (lf 1835104))) (node (node (node (lf 10403045515) (lf 123159127523406) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 62127843434569) (lf 942167)) (node (lf 47830836387863) (lf 16443187381) (lf 118211661586583) (lf 3162411)) (node (lf 120407194820747) (lf 68723839311901) (lf 139103053766813) (lf 3195235)) (node (lf 1482925) (lf 13490512009) (lf 15906726091) (lf 128653061865496))) (node (node (node (lf 43432789794827) (lf 131956025983066) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 1728595) (lf 2072811)) (node (lf 100615985488019) (lf 101167352135846) (lf 14564384981) (lf 3473723)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 1585320401054597152) (lf 3408241)) (node (lf 1035927981531652230) (lf 120410416455883) (lf 132507057873069) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 15906480331) (lf 1990771)) (node (lf 3422740499) (lf 63225878437907) (lf 1744981) (lf 3187075)) (node (lf 119309428072601) (lf 12953526453) (lf 1558296054712582170) (lf 3162443)) (node (lf 53328528793629) (lf 1745097) (lf 128108608643271) (lf 3539325))) (node (node (node (lf 109962438189190) (lf 138550948364346) (lf 109962438189190) (lf 109962438189190)) (lf 3288702989) (lf 114912858300559) (lf 2007157)) (node (lf 15944596496403) (lf 3557187605) (lf 14832803989) (lf 3440927)) (node (lf 50029859659787) (lf 12550758555) (lf 68725718605901) (lf 3391835)) (node (lf 123708011454621) (lf 1035941177416278150) (lf 15638257833) (lf 1982578))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 123709085573325) (lf 712759)) (node (lf 30238650327047) (lf 1499191) (lf 972895731106496662) (lf 3359023)) (node (lf 8043618172539944263818) (lf 106115557187741) (lf 123709890863261) (lf 3211625)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 15772246187) (lf 86871887822876))) (node (node (node (lf 96217938911371) (lf 128657893703776) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446957) (lf 63228026183699) (lf 1990875)) (node (lf 118208171532423) (lf 100617260679318) (lf 123709622509721) (lf 3350935)) (node (lf 1302559) (lf 1441187618913452080) (lf 123709622460577) (lf 3539313)) (node (lf 3825606697) (lf 120410416439435) (lf 1135039063399416012) (lf 105563719991326)))) (node (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 14027432077) (lf 7718199347)) (node (lf 5570453523) (lf 133602945179827) (lf 7852466261) (lf 3482023)) (node (lf 7969822190145161576596) (lf 12953526425) (lf 121510733439131) (lf 3408207)) (node (lf 35736342732825) (lf 47834058006599) (lf 127558852821190) (lf 1294366))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 936862535504150670) (lf 16980549875)) (node (lf 117108525703317) (lf 7852204085) (lf 5973401671) (lf 3178789)) (node (lf 102815008792731) (lf 35738222026797) (lf 68725987057693) (lf 3318163)) (node (lf 1008911880453079192) (lf 7047028807) (lf 1080992019110232232) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 126458199326806) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 132506252353743) (lf 16443449529)) (node (lf 100615582834835) (lf 30239992635415) (lf 53332287348821) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 9298167940976811344076) (lf 3391851)) (node (lf 127005875314855) (lf 1663051) (lf 62129722712141) (lf 113260167282716))) (node (node (node (lf 113810124955783) (lf 128658296356966) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 118211795902611) (lf 1794235)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 15101272277) (lf 3506497)) (node (lf 1288046537603203086) (lf 106115557171377) (lf 123709555343520) (lf 3162487)) (node (lf 12416524455) (lf 1053962173398212746) (lf 1974385) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22463d082750f4d 0x1102449c3d10735 0x3244ac4450792 0x1e64359489781d6) (w 0x5e444dc6f91133 0x227e3cc86f8913b 0x1c02450c13902f1 0x1a8437f47018d46)) (q (w 0x20b2451c6bb06fa 0x13ec1cd48a58272 0x22a63cc86d6914f 0x20ba455c19d0add) (w 0x32456c86b0272 0x22643a048af803e 0x1baa459c17d1163 0x227c36b46eb8f32))) (q (q (w 0x22de17c82f0916b 0x3245cc01f0885 0x104c44948bb80a6 0x1db245fc443117b) (w 0xa9c17848c18f32 0xfcc1cd48c381be 0x231e02b800c918b 0x1d9235ec6a30d79)) (q (w 0xe4c2f387090f06 0x886110826c8bcf 0xdf2384c8a90ed9 0x1dcc35c476584ea) (w 0x31c17847838db6 0x232e07584d89193 0x674466c13902f5 0x11c147824e919f)))) (q (q (q (w 0x1112468c05100f6 0x23440e848bf917e 0x234e109825691a3 0x1eba3f8c7f10fea) (w 0x1e2437048d5833a 0x1b860e482990d7e 0xdda46bc0f9031d 0x107430748d98686)) (q (w 0xf4426c48db8c26 0x11641cd48dd8792 0x5ea46fc3c9076e 0x3340be48e18f06) (w 0xb0c15448e38336 0x239e37586f891cb 0x1832474c1b10319 0x129c45e48eb8bd6))) (q (q (w 0x23b60f185a0917b 0x5f2477c4fd0cd5 0x742478c37b1136 0x141c2bf48f3862a) (w 0x1e3c3c8874291eb 0x23e622f857e91ef 0x62a47dc0e70319 0x1dc00648fd8106)) (q (w 0x1a943c6480d901a 0x24063a4874691ff 0x24162b689038dfe 0xe3a390c7730e41) (w 0x118c2bf4907850e 0x1c8e3a487229213 0xd840e8490b8dba 0x23fe47f86b2921b))))) (q (q (q (q (w 0x1bea487c8b10ad9 0x1cd2488c78f0f22 0x24563a089138f32 0x1bb248bc6a10de1) (w 0x246e35a89198f22 0x1e3248bc9170e75 0x4f4006491d9226 0x1a74386491f8276)) (q (w 0xe6a490c6c70726 0x15542a8892388b6 0x10f2492c57b0afe 0x15144914927875a) (w 0x15542a8839a9247 0x24a6124838c8aab 0x229a479c31b11e5 0x121c26848a789e2))) (q (q (w 0x202c041884c9257 0x1b6e34f86da9017 0x32496c6fd04b2 0x1b5c12c492f80f2) (w 0x2c0aa46a58d4a 0x115c1cd415582ae 0x52c0a7800c82af 0x24c6149832a8daf)) (q (w 0x1cb2397c7870e5d 0x2304359472d8f32 0x181c35187768d67 0x24ce35186de9183) (w 0xbda49ac27b0719 0x1e443c7493783c6 0x24ee35086ba9273 0x74249ec4fd0ccd)))) (q (q (q (w 0x1e2c360493f8402 0x62a4a0c1c90dd2 0x25160a6894380f2 0x9a24a3c27b03a1) (w 0x251400649498106 0x96435086dc9297 0x1c141c946a18d76 0x72434e86c68d77)) (q (w 0xe4c15e870d0d3b 0x1b1e03b818a857b 0x251a4a6c63f0ccd 0x190c49f494784fe) (w 0xdea49fc6670cd6 0x524006494f9206 0x1dc0c74951829a 0x20e24aac14d12a7))) (q (q (w 0x20c0c74957925e 0x20ec327884692b3 0x211e14183889077 0xdea4adc3f70019) (w 0x1e6438e495d925a 0x10c44afc7410e3b 0x258e3c8873692c3 0x259644285af111d)) (q (w 0x1ae24b3c63f0cc5 0x25ae21889698e42 0x19ac169820703a1 0xe324b6c2450cce) (w 0x14244b6496f850a 0xc340dc838b071e 0x25ae4b5817c92db 0x110c21e80530109)))))) (q (q (q (q (q (w 0x10f420a839a92e3 0xb1417749738afa 0x25ce22b897292eb 0x10542a2815500b5) (w 0x78c4ba894682ab 0x25de0f185a492eb 0x1644bcc1e304d9 0x1ec22184410772)) (q (w 0xd0c1a087ee92f7 0x20bc1a087e692fb 0x2606451817c92ff 0x3124a0c9410605) (w 0x4ac4344983858e 0x1e0c0be49858fca 0xda40b9498784b2 0x11fc26a43698aba))) (q (q (w 0xb2431282ac9313 0x76413f826a9317 0x194c3268864931b 0xf441eb8612931f) (w 0xf44209846c9323 0x1dc24c9c443088a 0x14e443449958d3e 0x17f24cbc7e510fa)) (q (w 0xe6423645fd883a 0x1e643ae4999872e 0x266e1d884428f33 0x26761a482130659) (w 0x180a4cfc92d06f9 0x104c1fe49a18e12 0x183c20e85fa9347 0x69c0c449a58c26)))) (q (q (q (w 0x227c3ae49a781ce 0x26a610182888ebb 0xde24d5c07f0019 0x3c400649ad9222) (w 0x7424d8c0f7135f 0x239c19549b3847e 0x80c0e849b586f2 0x26e63c48694936f)) (q (w 0x26ee0e480050d7e 0x324dec21304b5 0x270604089bf80f6 0xdea1ecc3d9006d) (w 0x124e1c257116a 0xee234ac6970d2a 0x3bc00646978792 0x24e43b749c581ea))) (q (q (w 0x27261208228938f 0x9524e5c0270885 0x1a5c22049cd8db6 0x8fc1144697888a) (w 0x27463c886d8939f 0x273c13546ed8dda 0xd6c0e849cf84da 0x2756473837893a7)) (q (w 0xe224ebc8e70659 0x276e14389d986e2 0xe6a4eec1cb039a 0x1a8c37949df88ba) (w 0x1bce1a487e28d47 0x6324f0c6eb0f19 0xfd422249e380fe 0x1a7e34f86fc93cb))))) (q (q (q (q (w 0x1dc24f3c20f04d9 0x7f40f5469f8d3e 0x27a603e800c8ee3 0x134a4d0c9a104ad) (w 0x1d824f5c8a701c2 0x91413447618ee6 0x7f413447738482 0x27be3c8875e93db)) (q (w 0x18324f8c0dd0019 0x1c2412b49f38b62 0x1d7e4e8875e8e13 0x1c9e38287890e4d) (w 0x1c5a4e8c0830f41 0xfa438287178f12 0x6c40c443e98726 0x27de1b281d093eb))) (q (q (w 0x248e2bf85431245 0x1ed24fcc45f0af1 0x22443da49fb84ea 0x27fe2ee868a93fb) (w 0x13541d284ed0735 0xf2c1db4a0189b6 0x281626d84d51407 0x281e27983a509b1)) (q (w 0xbc2504c5dd0c09 0xeb42224a0b855a 0x15162a2839a941b 0x136a507c3490fb9) (w 0xe6a508c0250052 0x237426a8a13895e 0xe9421e4a158836 0x20e403f8956942f)))) (q (q (q (w 0x28662c6859e92af 0x136250dc1cf0521 0x12c41cd48bd917a 0x13b4279839a943b) (w 0x28861d784da943f 0x562511c1ab0af9 0x14141cd4a258162 0x28a614982f6944f)) (q (w 0x2092292c525031d 0x12a41cd4a2b8426 0x19ac167864a945b 0x150c2a24a2f8cc6) (w 0xa3c0e5828c9463 0x16a431b8662851b 0xbe42d4866a851f 0x199c10585be9467))) (q (q (w 0x81c3354a358cc6 0x8641488203146f 0x9b251cc26b04da 0x116c0ab4a3b8446) (w 0x24a6126892882af 0x10f251ec0830889 0x230436f4a3f88be 0x23060ff81ea8dbf)) (q (w 0x1c12520c2f705e2 0x1c161c980051372 0x239415482c50715 0x17c1b1816a9373) (w 0x118e231839a9487 0x29162bf841b0af5 0x291e0c580a911d1 0xe2a490c9210391))))))) (q (q (q (q (q (q (w 0x15ea524c38f048a 0x1f82525c57d07a2 0xed2526c85b025e 0x253c2b54a4f8796) (w 0x15841cc8562929f 0x158e3a487748ac3 0x232a528c48709a9 0x8400648cb914e)) (q (w 0x82c3334a53809e 0xf2c26a4a558cc6 0x3ec0064a5789b6 0x15aa52dc0f314b3) (w 0x297e0bc8a5d9162 0xbc2530c0cf02f1 0x1e4435a4a63853a 0xf841f2870494cb))) (q (q (w 0xf4c1e485a487cb 0x29a648d832c94cf 0xde2535c4f509a9 0x119c2bc4a6d869e) (w 0x29c61cc839714df 0x15a2539c4210bf5 0x29d6228842f12be 0x184a53bc5dd0b89)) (q (w 0x6cc1c54a798b5e 0x1cde532873694f7 0x299609c85171142 0x141e28385010735) (w 0x118a513c4ff144d 0x4ac28b446388c2 0x9245394a7d87c6 0x74253fc6130c1a)))) (q (q (q (w 0x76c0068a818432 0x22c42b74a8383ca 0x5e2543c17b150b 0xeb426d4a898252) (w 0x2a3609d800c9517 0x9b2547c5310a2d 0x844b849ed93da 0x13c2204a918886)) (q (w 0x24542b54a9380ae 0x1d1a54bc515152b 0x257c21645638ac6 0xc740e847478ade) (w 0x2a1654281789533 0x168254dc4510c01 0xe2a54ec1df0b66 0x1c341c94a9f86ce))) (q (q (w 0x2a86488868a8e1b 0x1352458c8b102f1 0x10f2551c4d1004e 0xcaa552c4410046) (w 0x1e3c3454aa78692 0x6e41c5478f8f22 0x2a8c1db84d09553 0x10f455283b89557)) (q (w 0x2abe2288604955b 0x15e2558c4f51469 0x940f54ab389ea 0x15b255ac2ef05e2) (w 0x10742bc4ab7922a 0xc440e84ab98842 0x2af610182f49577 0xbc255fc30b05dd))))) (q (q (q (q (w 0x7fc3354ac1815a 0x1682561c5b70b42 0x742562c5b703be 0x271c3424ac78632) (w 0xa41da4ac98c02 0x169a565c59f0b42 0x16bc3314acd8762 0x2b460108442959f)) (q (w 0xcba569c7410ad9 0x81c2df4ad58272 0x2b6610085be95af 0x145a56dc6370d11) (w 0x1041f64add8272 0x1c2e385839287db 0x18f256fc1b11489 0x13d4555477b8ef6))) (q (q (w 0x1c9e393839295c3 0x1cea4b0c9610add 0x227c39a473b8e92 0x227e1cc84668e6b) (w 0x32571c28503a1 0xeb42684ae58156 0x2ba62d7860c95cf 0x10c2537c4a914dd)) (q (w 0xc3c3334aeb873a 0x260e053898295db 0xda21b9c37313f9 0x1dc51d436980c6) (w 0xdfe1bf897493fb 0x5524bac55314e1 0xe544b941558aae 0x28e603b8a3892e7)))) (q (q (q (w 0x1234cc6990009 0x1a9c05040058d36 0x1a6e35f81c88143 0x722353c6c10391) (w 0x1b140e446bf8d86 0xe4e38383928393 0x19621e3c715078d 0x1e1432c46c18f02)) (q (w 0x19663bf86588d87 0x282356c7910d59 0x1d2435740a18f0e 0x1ac638186b08d5f) (w 0x1c3a362c7890e99 0x1e2436447038f12 0x1b3e3c486ce8d93 0x1d3a32cc7890cb1))) (q (q (w 0x1e2c37147078f16 0x1b463c586d08dc7 0x1a9a387c78b0e31 0x1e2c1c946a78f16) (w 0x1c563b587508727 0x1caa35fc76b0d7d 0x1cfc34c47198e7e 0x1c2e39f870a8d33)) (q (w 0x1b9a36ac6f70da9 0x1bdc37a46e78dee 0x1637b80048deb 0x25ea0aac42302a9) (w 0x10542bc46f7800e 0x1cfe32181d08e57 0x2a9a3a4c9630e3d 0xba4472474d825e)))))) (q (q (q (q (q (w 0x1d4601183b68e9f 0x7423b5c02105ed 0x1084308477f848a 0x29023c2c3850f03) (w 0x17223c3c009015a 0x1a7c3024789864e 0x1e4614381d08f17 0x1e424bdc73702f5)) (q (w 0xfbc5564aa7850a 0x25a64b4817a95df 0x49c0c54af18866 0x14c1fe4af380d6) (w 0x2bde221843d15eb 0x183430982490bf5 0x2bee1a6869c95f3 0x145a57ec14d0019))) (q (q (w 0x14e4097868b123a 0x19045674aff8692 0x2c0e29c8a7c9603 0x123a582caa106f5) (w 0xb440614b07815a 0x6240b681710146 0xb463c5837a8147 0x1b823c5c9c70d0d)) (q (w 0x240ac4b0983ee 0xa9c07782f09617 0x2c3e2d78a7e961b 0x2c1245bc293116d) (w 0x183430985db04de 0x7f41774b058b5e 0x2c4e1d984da9623 0xe3258ac4ff1601)))) (q (q (q (w 0x1a2258bc26f0676 0x11dc1f24b199272 0x2c6e48e851487cb 0x145254cc3171531) (w 0x2c6c3444b1d8e6e 0x10ca58dc349025e 0xee42214b1f8e42 0xff4590c053000e)) (q (w 0x1d3430e85149647 0x31c26c4b258d12 0x2ca614988c8964f 0x1d9a595c70b0eb1) (w 0x23ea2f2c5e50e16 0x231c2224767835e 0x2c6e29c8b1a918f 0xa2a596c35f03a1))) (q (q (w 0x2cbe1c7838b048a 0x1a1a490c5e11241 0x17743004b319272 0x1d344f086889667) (w 0x2cd629c861f0c32 0x135259bc5af1595 0x18dc3334b3988de 0x14e40978b249677)) (q (w 0xdf434f8606964b 0x4ac29c8514967b 0x1e1e0598786967f 0x30a5a0c30d14f5) (w 0x2960ba8171014a 0x11e25a1c02309b5 0x24042b447278e4e 0x2d1e20d8464968b))))) (q (q (q (q (w 0xe6a5a4c0e709a9 0x6322aec55b0aba 0x1da23a8c4d90ea2 0x177434247698d3a) (w 0xe7423784d09697 0x2b42494b4d8a26 0x167a5a7c4d909a2 0x167a5a8c3a90b62)) (q (w 0xf4c3074b538752 0xa7c0e84b558c22 0x2d66056800c96af 0xfb621883ed0859) (w 0x1d6a589c0fb1625 0x23dc2b54b5b8d3a 0x260c0904b5d8d12 0x2d86044818e96bf))) (q (q (w 0x2d8e2d383cd0b41 0x5e25b2c3b309b1 0xf5c4754b67921e 0x2bc17848eb87a2) (w 0x2dae231857c96d3 0x2db65b584ed0af5 0x2dbe1cb83c9169d 0x2dc61cb83a9169d)) (q (w 0x16c61ca85b115f1 0x5e25b9c2a505dd 0x1a743be4b1d963a 0x2dde00f8b5896eb) (w 0xe6a5bcc2f906f1 0x19922a5c54d0a96 0xde434482f90c6e 0x1d2c3a187011272)))) (q (q (q (w 0x2c1658284470ada 0x2c125bdc0f716c9 0x1c5c35d4b058b5e 0x2cac2d64b7d87da) (w 0x2e06187838896ff 0x15b447bc8f70d15 0x7a25c1c53f0692 0x2e162d0859f0052)) (q (w 0xbdc17a82c30559 0x2e2607a81e7170f 0x2e2e1d484f909b1 0x63c26c806b15d5) (w 0x2e3e2dc839a971b 0x2e4627c84ef0735 0x2d4a5c9c5b50b3d 0x3ec5b24b538b6a))) (q (q (w 0x167c1e58aca972b 0x142c281839a972f 0x2e6e0678a849733 0x28ba5cec31f071d) (w 0x16bc5678b9f896a 0x12bc20d88929743 0xe5c2dc8a2e9127 0x2e962f6860c9747)) (q (w 0x19aa5d3c64b0ccd 0xd0c1bc4ba9863e 0x13642cd82f49757 0x2ebe1a1837a975b) (w 0x940ff82eb03d1 0x19925d8c4d90b46 0x19aa5d9c6470612 0xea61d48bb19762)))))))) (q (q (q (q (q (q (q (w 0x2ed61cb83d3145d 0xbda5dbc5a90b3d 0x166c26b4bb98546 0x19ac33382f50956) (w 0x18025ddc31301da 0x1d144ca8685051e 0x199a147c7431272 0xb4c3254bbd8612)) (q (w 0x2f06027800c977f 0x16dc5e1c3110cd5 0x183c101866a978b 0x7425e3c5eb0b76) (w 0x8fc1444bc98c8e 0x104c20a8ab29797 0x16fc0e6864a979b 0x2f46147856c979f))) (q (q (w 0xbd21f2c47307c9 0xa8c00644738b32 0x2f561a1894e97a7 0x77c5ebc29b03a1) (w 0x2f6e48a851697b3 0x2e92239c66108e5 0x190c5de4ba588c6 0x26b64d68688977b)) (q (w 0x2c125eec4cb05e1 0xf442d84bdf8686 0x2cb61b18b2c97c3 0x24043b14be394f6) (w 0x2f9e189866697cb 0xe225f4c4511665 0xa9455a4beb86aa 0x2fbe2c38b5297db)))) (q (q (q (w 0xe6a592c3491649 0xeb42cf4bf18bda 0x10f41e58aac97e7 0xebc45c84d897eb) (w 0xe5c3228a349173 0x2fe6255839a97ef 0x1c5e35d871707d5 0x2fee2dd85af03d5)) (q (w 0x15b25fec6450735 0xe945a74bff9166 0x1442204c01872e 0x3016063817c9807) (w 0x1c42603c0f31515 0xd9448647118726 0x9dc13c869c921b 0x302e15986e09813))) (q (q (w 0xe2a606c02103d1 0x1c2c3bd4c0f861e 0x284e20a8a128ef7 0x10f25bacb750c79) (w 0xfe42204c11879a 0x122c07984d49827 0x305e20b860c982b 0x306622c85af124e)) (q (w 0x277a60dc3f10879 0x16e457c49df88b2 0x285a60ec39b08ba 0x122c26a4a1788ba) (w 0x30861018612983f 0xeb44938af50885 0x111402b818a95eb 0x30961d28af69847))))) (q (q (q (q (w 0x2be260bcc1715f1 0x19dc33a8af7079a 0x28b2613c45d072a 0x116460e4a2d882a) (w 0x30ae5fe86669853 0x1804616c5630add 0x136c21d8528985f 0x2b360f38acc8877)) (q (w 0x30c60f383b10b49 0x2b9a619c4a70925 0x30d61d684d9015a 0x30de05880a91515) (w 0x19aa61cc2cf03a1 0x2e4a61dc5b70642 0x7f40f44b93874e 0x16dc1888664987b))) (q (q (w 0x31062b18606987f 0x5b40b7824b00d1 0x311607781889887 0x1342623c9170659) (w 0xa4c1774c49874a 0xf2c4758af69897 0x24341c548eb872a 0x313e3238666989b)) (q (w 0x1832628c4b50735 0x2a62629c39b0842 0x16bc2cf4c558be6 0x316622b8a2698af) (w 0x19aa62dc677145d 0x81c5974c5d863a 0x9bc1c44c5f871e 0x318e023806498c3)))) (q (q (q (w 0x192a632c35303a1 0x31a63328c678962 0x31ae0e681cf0515 0x1a2636c0e50319) (w 0x4bc28a4c6f8832 0x2d660128b5898e3 0x2f52639c3af09b1 0x128415e4bd58a62)) (q (w 0x57c0fb8237081a 0x14fc4a7423782c2 0x2bac26c42bd869e 0x24145d744a18e3a) (w 0xd243454aeb8a62 0x136425388be98eb 0x2eba63bca21075e 0x22d412b4aa19542))) (q (q (w 0x274e1ae89d298f3 0xd2c1bc82bf0d11 0x9c4139869a98f7 0xd0c4eb8bae98fb) (w 0x4cc09b869898ff 0x155c2a9839a9903 0xde2642c5791907 0x30f2643c33d05fe)) (q (w 0x2a2a61ec02104c2 0x160c5db4c898916 0x4e45ed8568976f 0x322e13e826897b7) (w 0x123a646c07b0889 0x7b41364c8f894e 0x27c3704c9193da 0x151625785449927)))))) (q (q (q (q (q (w 0x289a150c2a10c69 0x184264ac4ff174a 0x6ac0c545d18ba2 0x129c5834c97827e) (w 0x326648a8512960f 0xe2a4afc95f085d 0x8040f64c9b86be 0x63401184d8993b)) (q (w 0x32861aa8c64993f 0x5ea651c12f1339 0x2a45e04ca58256 0x4641048038994f) (w 0x26744f089fe8073 0x13c29441198692 0xfdc21e84451126 0x1742ed842693c3))) (q (q (w 0x2e7e5cf86629953 0x2f3e5178bcf1469 0x32ae2688b5909b1 0x1c2236fc6df04b1) (w 0x1192384ca090426 0x275c1bd4cad8826 0x32be61984d893af 0x32440f681cb0451)) (q (w 0x32c66488055139e 0x28f44d1c9a30885 0x32ce02a89ce947b 0x45e1c281170381) (w 0x281245ec8bd0885 0x8bc4dd4cb58912 0x9ec13f8bc89377 0x32e60f182f4996f)))) (q (q (q (w 0x11041d680591921 0x1e46114cbb8886 0x169c10081e89847 0x129c26c41e98b3e) (w 0xca265ec3af1442 0x1d7c2e44cbf8dda 0x330607881888ebf 0x7a2661c3ad0b4d)) (q (w 0x7fc5054cc5875a 0x282e5c381eb039a 0x15c2663ccaf09b5 0x180a2b8ca090ac6) (w 0x199c2d486370f16 0x1b3c34d478b8cd6 0x332e20d846c9993 0xeb450688bd1515))) (q (q (w 0x22d645a8254917b 0x1692666c28517d5 0xf3426c4ccf875a 0xd243f54cd187ae) (w 0xb2c1c0832299a7 0x2efa1c0c66714aa 0x8c50146918d22 0x2e1a501c4db09aa)) (q (w 0x8aa52aca0b0042 0x8c2d3422b80a2 0x12bc26a4bbf8042 0x23746124cd588fe) (w 0x25f43d24c25872a 0x1c005810099af 0x336e4e2818e99b3 0x95419481d31895))))) (q (q (q (q (w 0x2b92625c9330d46 0x337617a82ef01ea 0x117457c83cd0885 0x33862d785a099bf) (w 0x27660e581fd13b1 0xbbc07a81eb039a 0x154c0ab4ce385e2 0xff2672c57b0afe)) (q (w 0x1fc4cd4ce78ba6 0x2fc64c88bf099d3 0x1a1a675c3cd0771 0xf2c1dc4ced8bba) (w 0x4b405b815e99df 0x4b62dc860c816f 0x1e7a4d0c2751341 0x2042678c7a900ea))) (q (q (w 0x2142679c8410caa 0x11446174cf58caa 0x11444af856e985f 0x1fec329880092bf) (w 0x194c32a881499ef 0x217c32b881a99f3 0x26543014cf999f2 0x201409487ea99f7)) (q (w 0x3344c04cfd9066 0x3406329888099ff 0x340e44286551045 0x10ba682c6550f61) (w 0x9d441c4d0788a2 0x342e329885c9a13 0x1fda680cd0110c5 0x632686c83900ea)))) (q (q (q (w 0x99a071c0e300fa 0x1d02529c26914a6 0x1dc4f444a18942 0xce433c82aa9a1f) (w 0x147c25484928557 0x9ac10c89e88a3f 0xed24f4c27d04ce 0xf3c01b4d1196c6)) (q (w 0x34562c385a69a27 0x345e10181ff04cd 0x123a659ccb304d9 0xcc08e4d198952) (w 0x346e05782f68067 0x3476136821b139d 0x347e29885330fdd 0x184a10bc2170f41))) (q (q (w 0x14a43404d2188c6 0x34961b181d09a47 0x136401584f90071 0xe61f1842c8057) (w 0x3302216c3e3085d 0x122c5024d278276 0x33060a48cc09a53 0x28465088029195d)) (q (w 0x34ae07b807d031d 0x144c1ce8b1f0e71 0x34b60f082f6963f 0x34be61a866117e5) (w 0x742698c0230019 0x8c0c74d33862e 0x34de5728b609a6b 0x1eca69ac0f71a69))))))) (q (q (q (q (q (q (w 0x14fc4394d3987c6 0x331a68fcd1f0fc6 0x29142b24cc78cf2 0xb0c19c4d3b8af6) (w 0x34fe33e82269a7b 0xaaa6a0c2031365 0x1d526a1c3390156 0xd4c1c54d458d92)) (q (w 0xcde19b826c9a8f 0x15926a4c5a90b41 0x265a6a5c395072e 0xc741c749979a3e) (w 0x353e2ee88029a9b 0x2a8e26a8aa301f9 0x19f433c858d0b41 0x7c012826a9aa3))) (q (q (w 0x355613e81d09aa7 0x19d42c54d578502 0xf5c56c4d598bb2 0x357633286671ab7) (w 0x12c41cb8ad90cd5 0x11aa6afcd5d0c96 0x1192234c469072a 0x11442b6446b8732)) (q (w 0x9ac02882289ac3 0x80c0ff81cb1a2e 0x358e1ac83889a2f 0x15e26b2c5af0c1d) (w 0xb2c3324d6788c6 0x1ff26b4c6470d26 0xf8c28b4d6b87c6 0x35be2d788009adb)))) (q (q (q (w 0x35c62bd84b51a75 0xeda6b9c4ab02ad 0x35d62498b4f0012 0x1b940eb81c50531) (w 0x4c04d86990d9a 0x95412b8329065a 0xddc37c88a90dd6 0xfc196409b8426)) (q (w 0xfe45486eb04ae 0x84c1bb809b0df2 0xfe109803e8137 0x16820e2c5310ff9) (w 0x73c1b746e58b6e 0xc3c5f5436d86da 0xee420a8af686df 0xa46554d77955a))) (q (q (w 0x35ee07a800c9af3 0xe3a6bec30f0cd5 0x31126bfc27f0616 0x314268dc0ef1a36) (w 0x15fc522857b07a6 0xab26c0c6670cd6 0x360e164862b0166 0xf4c2df860b04d1)) (q (w 0x361e1cb889e9b0b 0x212a6c4c3e31115 0xbba6c5c7c509c6 0x360c1784d8d8592) (w 0x3646079800c9b1f 0x364e26883cd1555 0x365643b84e30f9d 0x365e13d83650711))))) (q (q (q (q (w 0xab26ccc05104cd 0x366e17a82ef0156 0xda6cec1d903a1 0x1ec65d4d9f87aa) (w 0x36666cc826a9977 0x24261ca85071211 0x35be3f986551add 0x2fc26d0c45f19e1)) (q (w 0x19ac4d286650962 0x366c19982ee97e3 0x36964a888d69b47 0x33ae6758d850885) (w 0x225266fc39519bd 0x26926d3c39507fa 0xc7c5544da98b76 0x13441e6866a9553))) (q (q (w 0x36b626e866a9b57 0xe2a5bfc1f516fd 0x1e7a6d7c31f06ae 0x114440948d591aa) (w 0x19241cd4db1903e 0x15f427681569b67 0x36de50f857e9b6b 0x15126dcc4510add)) (q (w 0xe64286454589e6 0x132c5834dbb872a 0x1a4625a8690960f 0x31ba28fc0b10a3d) (w 0x23543d34c6f809a 0x36be0d98dae91ab 0x34b2096c45d0259 0xf445b7445d81f6)))) (q (q (q (w 0x23ae1e888ea96df 0x25ca696c4f91b55 0x245c449738732 0x32ee0038cba9713) (w 0x36a215ec1a30579 0xe545774da98396 0x2eee2778bba95df 0x22e04580070119)) (q (w 0x331a046c4f91801 0x19c462d4cc78cfe 0x2cd61a48b3498b7 0x33aa51ec0831479) (w 0x65c3f74ceb93da 0x7c5a14dab90fa 0x36f60f08b869687 0x9926dfc653105d))) (q (q (w 0x940c649c99392 0x2c2e0038b0a9b83 0x3276014859b1939 0x14fc6e1c9010ad5) (w 0xc141b083889b8b 0x8a26e4c1d11b8f 0x90e1338d990486 0x2bb26e5c3050711)) (q (w 0xf8c57f4dcd944e 0x298e0778a629b9f 0x1f8442e8b8310cd 0x374e2378a049ba3) (w 0x3756156800903d5 0x13626ebcd99010d 0x7c17a4dd9876e 0x2bb408781bc9bb7)))))) (q (q (q (q (q (w 0x2aee1848aba9bbb 0x35726efc13b1889 0xa9c17b4de183c6 0x369c1dc4de381de) (w 0x1a5a51eca3d1b4f 0x2ecc0e84de580b2 0x37a66f082f49bcf 0x31126f5c5d50b19)) (q (w 0x62a6f6c0ef16d2 0x14cc3d64def827a 0xe5c1cc8a6e9be3 0x37ce072818894df) (w 0x16b254fc1a9153d 0x7f46cd4b5b96b6 0x326e0d48c9a9beb 0x37de66e81e10019))) (q (q (w 0xbc26fcc2d30cc9 0x169a6fdc6650592 0x3bc5b44d119a22 0x1c1fc869696d3) (w 0x27145b489589bfb 0x3bc0c74dff9bee 0x380e327885c9c03 0x19d42c44e0590f6)) (q (w 0x38261f185189c0f 0x1432705c6350f6d 0xf8c2e54e0d9332 0x18342128af88b97) (w 0x383e2988848884b 0x9ac6cc801f010d 0x384e10d82669c23 0x6f270ac4ef15d9)))) (q (q (q (w 0xa141b74e1788be 0x2a469f83389c33 0x3b41784d3f8016 0x38762ab8a1e9c37) (w 0x2fb65f681fd16e5 0x19e2fb8067049d 0x2faa2fbc5390fcd 0x12ac3254e1f84f6)) (q (w 0x32860ec8ca09c43 0x30462df83d31821 0x110a36ac6d50e19 0x32c0024e238052) (w 0x2b6e56d86669c4b 0x271e4ff89c71411 0xd6e1ad829b0671 0x3582713c1430671))) (q (q (w 0x9c17a4e29851e 0x2dcc01282f09c57 0x2f5c1784e2d854a 0x1c32717c02503ba) (w 0x19f42c64e319812 0x38d626680fe9c67 0x32653c01f194d 0x364271bc0ab1aa6)) (q (w 0x12bc3334d9188ba 0x6f41c54e398c8a 0x376e0108dda9c77 0x38f61e983d10cd5) (w 0x38fe27a850901fd 0x3906152829b0c95 0xd6a721c1e104d9 0x2a41784e45828a))))) (q (q (q (q (w 0x32723c2a30672 0x3cc1784e499bb6 0x39360f182ee9c97 0x2f661788bd905e9) (w 0x16ec727cc691af9 0x394e31b8aec9ca3 0x199472acc670cd5 0x396618e85b71caf)) (q (w 0x32e272dc31d0cc9 0x396c6994e5d81f2 0x30d40064d338cca 0x396e262817c986b) (w 0x1e9272fc2870711 0xcba730c2550426 0x220c1098295025e 0x246432a882f0fce))) (q (q (w 0x206a14ace610db2 0xa5614a88210c9a 0xa543d181d50f61 0x208614e82ee852b) (w 0x21c4730c64d10d5 0x30214ac7b3052a 0x1e82060c2d50226 0x2fec4104295852a)) (q (w 0x6f2731c00903a2 0x399666e82f501d2 0x2334733c1290fc5 0x1a863508e6982f6) (w 0x20d4735c64d105d 0x63c3cf8cf10d42 0x376c73281d3004a 0x340c8826f154a)))) (q (q (q (w 0x9bc14a8e6302b2 0x182c338866f0cda 0x16e42ae8a130b5e 0x1e8472f82850cca) (w 0xe2c34986670ae6 0xa5642386730712 0x43c28680f90379 0xabc06046a19416)) (q (w 0x1c00581d10d42 0x16bc2b9855d052a 0x38e433286670b72 0xe2c339866d0d26) (w 0x211c72f8389050a 0x84c3af88d28183 0x3043048664852b 0x16bc5c240c18712))) (q (q (w 0x397c5e480c0855f 0x2434060c389050a 0x182609487e88abb 0x3042dd868f0cc9) (w 0x18fc33240c18aba 0x1a8610987b28abb 0x1d7e42783e310d1 0x220a5e4c64d0f6d)) (q (w 0x38e65e4881b0ca2 0x222472fc64d10fd 0x398e09c8e669113 0x299262acc550181) (w 0x2a640604e6587c6 0x36c06687c69ccf 0x39b632a87cc8f8f 0x206a737c65510d5))))))))) (q (q (q (q (q (q (q (q (w 0x38e240dc64d0ca2 0x304187860f0b5e 0x3154733866d050a 0x31560d0879a8183) (w 0x1f5a6bcc0071af1 0x1f6a71cc12f0272 0x33c4144e678256 0x2052738c7c10fea)) (q (w 0x1f1e3e387bf019e 0x233240ac19b0f5d 0x10ba739c2570f06 0x952485c2571216) (w 0x13345cb4e758d42 0x39e6327884a9cef 0x24aa73dcdc30db9 0x24aa73ec3cd07ae))) (q (q (w 0x22ca73fc3c907a2 0x622740cd6100ea 0x9d41bd4e83803e 0xbf40cc83789d0b) (w 0x16540fa85ac9d0f 0x3a2e18782ee9d13 0x261a746c5b718b9 0x1b9c3be4e8f80ea)) (q (w 0x1b9e15c82990c7a 0x21fa6c0c5091b01 0x10c421783a107c6 0x27ec44888449d23) (w 0x20740ea887e9d27 0x35c20eac25911a6 0x141a6b8c57b0d1a 0x6bc47a4e958aae)))) (q (q (q (w 0x3a5e623851691eb 0x1c2a74cc1b10315 0xd2c57d470b8a76 0x14f429d870c95f7) (w 0x1c2e29e870a9d37 0xbd265fccbf04a9 0x185c6cd4e9d81d2 0x3a863a985849d3f)) (q (w 0x75a0fdc1fb16b5 0x3a8e12a82570026 0x115430083c50add 0x1c2e3858ea09d4b) (w 0x14f429d845107d1 0x27fc5048ea50a62 0x1bfc49c89951202 0x17741bd86fb0dfa))) (q (q (w 0x1a6c3648ea287d3 0x103e20785e68d93 0x34422f3c07b04d1 0x1c4c1d14ea1977e) (w 0x7f45c24713800a 0x2040f0826a970b 0x3a9e1fb84409d47 0x199209ac1350d29)) (q (w 0x14243334ea98b5e 0x1b960ed86e49d57 0x3072756c1290fc1 0x170c28b4eaf95de) (w 0x2c542314eb18d16 0xd7c18a8a7a9d67 0x2bbe22b8aee862b 0x5fa75ac45f14f1))))) (q (q (q (q (w 0xc5c333417f9236 0x35c34a4eb78c86 0x3aee16e83789d73 0xda283c4570a0d) (w 0xf043824ebd87b6 0xf425280910022 0x15ac2b68689081a 0x5840af817b02f2)) (q (w 0x1abc49d89010f1a 0x14fc19586f10dd6 0x2d9a008c3490252 0x211a01ec1390a62) (w 0x184a048c2c50586 0x38c21edc3db07aa 0x55c2bc440d88a6 0x30ee61d81d08e0b))) (q (q (w 0x15ea718c5b91a41 0xcaa75fcb6b09fe 0x1102760c37905b2 0x370a665c8951996) (w 0xca26e1c6f10a66 0x22a4375825505c2 0xb6416d8cbe9d87 0xd0c76186f911b2)) (q (w 0x2644210839a997f 0x4c409a4ec38c22 0x3ae209ac69b0263 0xc5c1c540d381a6) (w 0x3b1659681d11d73 0x15fa763c5310d11 0x155c5134ec9944e 0x277a765c57d0afe)))) (q (q (q (w 0x1b434c4ecd8c8a 0xf0c2d64ecf80e2 0x8d411d86050c06 0x3b4e3e387fa9da3) (w 0x184a761c4af1d85 0x1e0c12b4ed588be 0x3b661f18adc9daf 0xac60e882b10ef5)) (q (w 0x13ae1c9873309d5 0x177401f83e90b91 0xdec37c87990426 0x1b9a01fc34304ea) (w 0x17d45c743e9813e 0xca2399c6110c26 0xae42f283298426 0x102c24f877b038e))) (q (q (w 0x1bac49c868b0d12 0x2f5437c86fb0782 0x14c41a1837b15d6 0xae65408268838f) (w 0x38da24fc0c71141 0x78c65c82ef1b32 0x35741648d5e8bcb 0x2284594832a9503)) (q (w 0xdec37c88990dd6 0x8a41334b298272 0x37c0064b8f9b32 0x15741eb8ad69c6f) (w 0xf5c3334ad7929a 0x3b6e5d986470b7e 0x17a276ec2510519 0x142c33545e98ed2)))))) (q (q (q (q (q (w 0xbba285c3130b6a 0x23323b4c2c50596 0xacc6494edf80ea 0x3b860ec8d9a9927) (w 0xcb2771c0751ce5 0x1bb610988d30dda 0x2ad25f8cbf10c1d 0x3b9618785af0506)) (q (w 0x1e82773c8b30add 0x14c43d64ee984d6 0x3bb613387a09dd7 0x2a5c2b584c31161) (w 0x12f42608b1c9163 0x396c21848b19162 0x1d0435e871d163b 0x12fc4b54e5b8e96))) (q (q (w 0x25ae72d856f0982 0x1f7a72dc6570f45 0x9146b24eef869e 0x193c3db4ef1849a) (w 0x3bd6040826c9de7 0x3bde3d484510f69 0x297a77cc53f0f39 0x16dc2d24a5f8256)) (q (w 0x3bf625a8e409df7 0x199425783d70a19 0xbf43cd4eff8cce 0x3c0e1be87a69e03) (w 0x12ec3e380d10f79 0x19ac2588e4081a3 0x1e82782c5af1d52 0x1d40be4f0792f2)))) (q (q (q (w 0x297a785c0cf1e13 0x9d45574a5f8a66 0x35842b18a9a955f 0x11446208d608ac7) (w 0x3c361f18a8e9883 0x15b4775ceeb0f71 0x260a788c7411e1f 0x5ec3cf49838972)) (q (w 0x7160e288089e27 0x3c563f5834f111d 0x3c5e3f5812b10dd 0x3c666b089030ec9) (w 0x329278dcd050f45 0x4e44584f1d8d7a 0x1eaa790ceeb1e3f 0x4ac4584f239cb6))) (q (q (w 0x15aa792c7db1163 0x22643a08f279dd6 0x3cae79087ac9e53 0x1eda796c66d1de5) (w 0x194c3d84f2f8cda 0x3cce32787ec9e63 0x1f7a79ac3410f39 0x250279bc84d025e)) (q (w 0x77c6cd49418566 0x74c17c82f49e73 0xcb279dc25906fa 0x1bfc378837b04a6) (w 0x3cf62d7866a84a7 0x1fb279fc5a90c0d 0x2ad2458c8711162 0x1d9478a4f4197ae))))) (q (q (q (q (w 0x260c0924f4386f2 0x1c004815a9307 0x36ce6d9866682b7 0x199a7a2c1390f49) (w 0x14c478f4f478c8a 0xb6c16e8e8e9e93 0x1be417286a49e97 0x1a967a5837d1302)) (q (w 0x226448c86f91d81 0xa7c70d4ec18d6a 0x39043334307860e 0x3d3632b87aa9e97) (w 0x1e827a7c3e30fd1 0x68c3ce4f5199e2 0x38de0748e368347 0xf9628b83e50a29))) (q (q (w 0x3d4e18c86430ccd 0x3d5642985dd10a9 0x263c42f864f1105 0x263e79987e09107) (w 0x3cce445853110d9 0x3d5e1b5824b02d9 0x19927acc6431d51 0x84c56a4f5b8c86)) (q (w 0x3d762f88ae895ab 0x1462307c24d0c1d 0x214a1f3c13707ce 0x4a40bd4f5f80ea) (w 0x3d8e32887a29ec3 0x1eda78ecf1d0e79 0x243c6524f659ec6 0x1a843d24f678a66)))) (q (q (q (w 0x1e727b5c2571ed3 0x1af47894f6d832e 0x209c46988529e27 0x36ae6d588089edf) (w 0x221a7b8cf6d0f3d 0x1ed27b9c8330426 0x1e943d987b90e12 0x3c7678e8b029eeb)) (q (w 0x2d7e0768b5f1c35 0x3dde41380750fe9 0x1f84425853f1d01 0x31c076886310ce) (w 0x3dee07687fb1ef3 0x1e727bec1971511 0x20a27bfc7a50252 0x3cc43d54ead9d5a))) (q (q (w 0x176c30287b49f03 0x3e163c689fe9f07 0x34927c3c6571031 0x193c4584d25862a) (w 0x3c9678f8f249163 0x1e427bec0c71ef9 0x21127c4c38f06c6 0x1f0a7c5c7d1034a)) (q (w 0x1ef27c6c19d0336 0x1efa7c7c19d034a 0x3bcc3d547bf9cda 0x3e460cd879a9cdb) (w 0x3e4e0cd81970f75 0x3e4c3de81a10fad 0x214432688568343 0x3e5e1848c4e9f2b))))))) (q (q (q (q (q (q (w 0x29364148a4d0655 0x1e726f8cdf10f39 0x3e443cf4c5598aa 0x1f5427188669f23) (w 0x385e70b86109f33 0x7f41038b731c9d 0x32925b9c30b039a 0x32963f7885900ea)) (q (w 0x21aa483c30b120d 0x22127cdc85b0ca6 0x1f327cec8670ca6 0x3d5442c4f9f89c6) (w 0x3e8e3b48d9a9f43 0x3e9642c8f550d15 0x14342ed8e3d13e5 0x19ac31b84b10d0a))) (q (q (w 0x30a7d3c5af1d52 0x12de0b58171096e 0x29762988a5d1141 0x193c7d4c6770f6d) (w 0x3eb6324850c9f57 0x1e927d7cb971af9 0x3cae0cd8fab1e56 0x29764138a5d1099)) (q (w 0x277c28683a71521 0x35f4164864905de 0xc3c75485af1c9e 0x33c477b8ee69f57) (w 0x3cae7968f2a9f63 0x193c7d9c6790f6d 0x2232795cf2b1f6b 0xd5c0de4fb78c9e)))) (q (q (q (w 0xe241b181bc9f73 0x28127ddc2851492 0x3ef617a84db0052 0x37441378b2d0711) (w 0x1d42ee84510e12 0x20a4425886110c6 0x2182384c56710ce 0x1ad44b18d6d0cea)) (q (w 0x212c09c85311dbe 0x374642d88671052 0x2bb433284f90b7d 0x14c47404fbf861e) (w 0xe2412381729f83 0x3f160de8fc386c6 0x1ea27e3c9610f51 0x3f2e1ce8fc98862))) (q (q (w 0x188c3188bdd15d9 0x19942cc863497bb 0x261c1b18c609f9b 0x9445978cf1037a) (w 0x134432d859e98c3 0x13342cd8d7c9f9f 0x3a2c7e686211f9e 0x169a7e8cbdd05e2)) (q (w 0x136a7e9c2ed099a 0x3f4c17a8fd58b36 0x18bc3128aed0cca 0xe227e8cbdd1fa2) (w 0x37427e9c2850c1e 0x66c79586771fa2 0x3eec7df4fd7861e 0x2ad414f862503a2))))) (q (q (q (q (w 0x4142b38251061e 0x66c79586771ba2 0xc2c7e84fbb9fae 0x3f666c186649faf) (w 0xbc417a8fbd0402 0x3f761438da89fb7 0xedc26884dd1f62 0x3ec33a8bdd1a5a)) (q (w 0x3f5c1858fdb018e 0x3cac0cd8dd11f76 0x13a43934bdd8cee 0x14542b5809f09ce) (w 0x24644b1874115aa 0xf435a88990806 0x14c40cd88a114ca 0x2b543d944038272))) (q (q (w 0x1d2c35187ad0f4a 0x4e44394dd19e4e 0x93470b4fbb906e 0xa145c0838f06c6) (w 0xa7c0e886251f7e 0x1eac1288fd1156a 0x3f5e0828bdd1e56 0x1eb2788c8991e21)) (q (w 0x2182788cf111142 0x216c43388290806 0x3f6e09381728807 0x5ca7efc41b0abd) (w 0x4e43d64fe180be 0x3f5e1878fd69fc7 0x3c9c459c06b1165 0x13742668da91326)))) (q (q (q (w 0x159c55f81fd127e 0x31c33a830b0396 0x13743128aec9fcb 0x19d47f282931ba2) (w 0x5e47a287ac9ba3 0x3f963a586bd1e8b 0x66c0638dd10805 0x19d433b86171e56)) (q (w 0x3572201cfd717ba 0x77c33a8fdd0c4a 0xc2c20182f105ea 0x212a201c6791fae) (w 0x36b4228859b087a 0xf7c7d3856b10c6 0x226453289390e82 0x228429884470d6a))) (q (q (w 0x219c414885b007a 0x297442c4bdd8ace 0x13745c0826f1d1e 0x3aa47278d7d05a6) (w 0x372a52ec30f0b5e 0x2cbc14581bd06be 0x31840e88dd1839e 0x159c1288a5d18c3)) (q (w 0xc3c201819b020a 0x2e446be4a5d83a6 0x3f0a7d3c5af1832 0x6f40e880c30836) (w 0x2cbc6e8846d1332 0xfe44938a0d009e 0x29740468fa7001a 0x159c33d8bdd1c96)))))) (q (q (q (q (q (w 0x100c795819b020a 0xc3c1288ab51d16 0x1c242d78fae94bb 0x13346be4709861e) (w 0x31825eec5af18ae 0x159c3848bdd04a2 0x74c1878251156a 0x1c260638e8b0b1a)) (q (w 0x3457684cb13c1 0x25c46e889990c96 0x462630c025061e 0x31827d7c53f0252) (w 0x1eac7258bdd075a 0x29742c686810e12 0x9447458ab5004a 0x3cac0cd81050ace))) (q (q (w 0x1c2618780c70806 0xc3c52ecea91ba1 0x33c4794817c98c3 0x31847df860b12e2) (w 0x1eac07d84cd0cf6 0x1994063856704a2 0x318657684dd061e 0xc3c2b3825114b9)) (q (w 0x1ae436d8f6a94bb 0x182c4b88cf102fa 0x3ec2668a5d1f7e 0x19941378c610f56) (w 0xb141648b8115da 0xc3c38480ab055a 0x3cac0cd810504a2 0x14a2384c0c70806)))) (q (q (q (w 0x12d43254a5d828e 0x2cc7e184db1dfe 0xab42cd80af014e 0x37440de8e4f03a2) (w 0xbd41788a81165e 0x37ec7274c61861e 0x19343d84f29861e 0x16bc7e1c7b71ed7)) (q (w 0x159c1288f2918c2 0x10d621a852898c3 0x414201870918c1 0x257e03a895e8e13) (w 0x318641b82131115 0x2e1c52a8e231415 0x3ce60e68f389c47 0x7346cd82011c9d))) (q (q (w 0x1c26384830b0806 0x12c41e58bdd0a19 0x3aa462b82f11afa 0x16341878f050b5e) (w 0x41438484030cfa 0x38647a04bdd8ace 0x1c245ee8f05861e 0x11447734bdd84a2)) (q (w 0x31c7d84ee780ea 0xa8c66387aa9e83 0x3ca417882f50b36 0x107c7ed4fd7861e) (w 0xd5c54280c30836 0x6f4223899908da 0x159c5978dd11522 0x1eac1d68cc301e6))))) (q (q (q (q (w 0x3f5c0638f411726 0x944187867d0b1a 0x3d060cd8f409fb7 0x3cac0cd81051fb5) (w 0x3f6e5ee87090806 0x16fc1cb83d7174d 0xc3c55a829b1c9e 0x2f747ed8251174f)) (q (w 0x39427edc7090806 0x3962728c30b039a 0x19344404e59839a 0x35327f3c88d1fbb) (w 0x159c5b98b811f72 0x3ee608287091fb6 0x362c42d8fc110c5 0x166c5a74fc190ce))) (q (q (w 0x2f5c0e88e8b0c92 0x3f6e18786671afa 0x12e40de814502e5 0x192c6078247096a) (w 0x3f6c0e7835506de 0x3f045ca80f3001a 0x199c2b380c70cfe 0x3f127e0c30f09ba)) (q (w 0x3bf47208b2f0972 0x3f041788bd9066a 0x159c128830f0cce 0x100c0cd810509ba) (w 0x2f747958fb90e12 0x4dc03880049f83 0x1c340bc817d0266 0x2b243cb84530d7a)))) (q (q (q (w 0x218c2ee85310d0a 0x3f16433886110b6 0xeb457384ab169d 0x79c2cd89709fb7) (w 0x31c56482f5088e 0x218c7e285dd0a62 0x3f6c433886110b6 0x19f42d486370cfe)) (q (w 0x9441878d7d0cce 0x3fa61d684d89f8b 0x100c0cd8fc51f81 0x13a427384dd0e12) (w 0x2e9c5ee8f2b1f72 0x1c24201825117ba 0x2f742018e5097bb 0x3fae26e8e8c9f83))) (q (q (w 0xe227f6c64d1109 0x2dcc6af8da39b46 0x3f047f5830b039a 0x100c3848fb917ba) (w 0x2132384c0c10807 0x5e403a8f770272 0x18fc6ae4bdd82fa 0x2ad40fe83889f73)) (q (w 0x19b42014fc185de 0x3d063848f409fd7 0x3fbe2498b071e8d 0x2e027f8c3ad117d) (w 0x1ac4c3826f13ee 0x2b9c2778dd11fe2 0x3cc66181d31fde 0x19c406385670f56)))))))) (q (q (q (q (q (q (q (w 0x3ce4337858d04a2 0x66c0828f41061e 0x3fac38484031e56 0x360c70a849293ef) (w 0xda40de4dd18166 0x1a3c05780a7181e 0x2ecc33282ad03a2 0x135426d8b910b36)) (q (w 0xbc479c86711ba2 0x9bc4e64e1585ea 0x2b545c082130dde 0x20a4486886110b6) (w 0x3ce4338866f1c2a 0xbd40e982f10526 0x159c4fb830f0ddf 0x100c7f58f2b020a))) (q (q (w 0x9bc7478d8a939b 0x74c2cd8b81169e 0x1bbc6cd868f018e 0x199c32386450ce2) (w 0x41426e85671afa 0x1eaa082c30f0336 0x137433886671fb6 0x3cac4e68105061e)) (q (w 0x3ef2082cfeb0806 0x3ec406382f11ba2 0x1bbe441830f0ce2 0x7ac55a80090559) (w 0x199c3238d9b0402 0x137418789cd9afa 0x100c0cd82510dde 0x1bbe0828feb0e12)))) (q (q (q (w 0x2ad47df86470559 0x7f43478b8093ef 0x7346cd8d5d1b17 0xca24fbc0f313ee) (w 0x21c43f68dc39b86 0x370c43547ed906a 0x1fb4326882f0fce 0x2e0419d83671112)) (q (w 0x28840f5867103fa 0xbd41498d5d1b06 0x19bc3d589f705e2 0x27323f6c2510336) (w 0xc3c12887ed09ba 0x3cac7f581050dde 0x100c33987090806 0xbd40fe8bd6820b))) (q (q (w 0x1e7a201cd6305e2 0xc3c7e84105820a 0x1c266e286f08ddf 0x12c42868c271f55) (w 0x16bc7548fa71afa 0x16cc4d247ed861e 0x3c122d9c1cb050e 0x3f4c39f48359ca2)) (q (w 0x19d42d78ea90b66 0x27de082879a8e7f 0x1ee43d28faf0f39 0x29ec3da87b31b87) (w 0x1fac384899c9b8b 0x20cc4438d2519fa 0x1af47be4709911e 0x15ac149874b05e2))))) (q (q (q (q (w 0x34943f4853f0022 0x323a4cec8311116 0xbc47e680df0cee 0x2ef414f86430ed2) (w 0x34946e14307860e 0x1c266e28709133a 0x1cfe39f867513ee 0x267601384cd149d)) (q (w 0x3a2c527c6250cc9 0x1e6a67ec1df0b6e 0x6446078f6d1a4a 0x7441af81a09b87) (w 0x349418383708343 0x303c1c782450342 0x1cfc0d0ccfd0322 0x43c3cd430799fa))) (q (q (w 0x393c79482d3181e 0x1cfe2d78ea91afa 0x1ee43d280110f39 0x31c1788dc58526) (w 0x15ac3a586bd1e8a 0x94459781b3132e 0x41439f89f70ace 0x1cfe1838f390cf6)) (q (w 0x7441628e1b131d 0x303c1c78d25048a 0x27dc39f8191032e 0x20aa39fc3071e72) (w 0x3ca2692c7db0256 0x16bc3f68d7d1cee 0x1fb62c6825118ae 0x3ca4169810f181d)))) (q (q (q (w 0x16bc7548d7d1c9e 0xc1c2b387ed1c2b 0x1c243cd47ed8e7e 0x3ce4082873f0fda) (w 0x13f44c74709860e 0x177419d826f0f16 0xe2c1c787eb0fd2 0x1c240c881971b56)) (q (w 0x1fb43cd856717c6 0x4141838f390e7e 0x1c262d78d7c860f 0x3b470d863109a9) (w 0xc1c26e87088e7f 0x31ac1698b808fdb 0x265c79287ac9b57 0x1e6c5f186770ace))) (q (q (w 0x68418384dd1d1a 0x6867e887ab020a 0x33c477b896b0f51 0x2eec4cc8a910f56) (w 0x36ac6cd864b0b36 0x199c12885671b86 0x1374746879b1afa 0x68408287ed060e)) (q (w 0xc1e32987aa8343 0x72c10383711701 0x2a466af8d9a8fdb 0x366a5ddc02903d5) (w 0xc1a6e1cab51baa 0x7f43d882f501da 0x2f8c0d9838f1bab 0x2ad273bc9f70342)))))) (q (q (q (q (q (w 0x39dc7b882511b8a 0x37541c44dc58342 0x37140e681cb06e2 0x1e7c73b89f70342) (w 0x3b45d688ee8343 0x1e6a6e2c4fd175b 0x68608281a1061a 0x6841b38b410f35)) (q (w 0x19b40d04b41820a 0x2d042b38e3a9bab 0x19343e68f39121a 0x4146ea87d30342) (w 0x14cc4384105861e 0x1eac3e9c8b10c9e 0xc343388dc5131e 0x1d4228896a90e3))) (q (q (w 0x215e327888d10ae 0x22c654488a10fc5 0x2d040828dd510e1 0x13f44e648718342) (w 0x3754438830d1106 0x3db412881a1020a 0x3852082c79f1682 0x31020d0c30d0cf2)) (q (w 0x3ca45f585a904de 0x3de4425853f17b2 0x263c42b886710c6 0xc346e281051b5e) (w 0x3f5c0638a5e90af 0x3f1424c851490e3 0x2b243c683c11226 0x199c2d486370d0a)))) (q (q (q (w 0x4ac43884dd1afa 0x218c430885b0bba 0x19fc4cb87d310ce 0x19f42b3898f10ae) (w 0xc346e281051b5e 0x4144fb86790342 0x1f4e33c81048343 0x357c17a80ed1105)) (q (w 0x94441a8ba7039a 0x27dc3e98105061a 0xd5c60741a18342 0x7423e9c1911f26) (w 0x215e1a9835516e6 0x6443e98c0f173a 0x16820d0c1050342 0x95a3e9c1df040e))) (q (q (w 0x19cc0d0487191c2 0x1fea082c79f020a 0x43c20141a18c9e 0xc341ac838b1afa) (w 0x2f84320850c861b 0x19d43848ea90dde 0x3e241c543598ace 0x2182201c1a91936)) (q (w 0x36fa486c87f0ca6 0x25ae4868a4d0652 0x3e47de84ef1851 0x15b43a586a312d6) (w 0x18444cb8aed088e 0x93433b86250c62 0x7441428b810676 0xa7c1498c550ace))))) (q (q (q (q (w 0x94433a840319c6 0x276a4b5c10506b2 0xa7c4b589cd8396 0x9441ac840319c6) (w 0x173462b4359820a 0x143471e83cb13e6 0x3aa479484b101f2 0x216a201c7090b5e)) (q (w 0x21943f08867164a 0xd6420148659052 0x1432201c567020a 0x3ca44b5c4b1099a) (w 0x16bc7548c5717c2 0x11024edc58d0e12 0x276a497c95b125e 0x100e2b383590806))) (q (q (w 0x3e46e88e231f79 0xe24332860b1106 0x2ad453182c51316 0x4141288e511b86) (w 0x27ce33d840306b2 0x326c1c782871b85 0x3d449749f78352 0x2954292492f9c46)) (q (w 0x24bc44180f91f7a 0x298c332860b0d02 0x370c16283890592 0x9444fb8ce313ba) (w 0x100c4f98359020a 0x2afc31787d286b3 0xd6459781df071e 0x100e08281a904a2)))) (q (q (q (w 0x84c6258a0919a5 0x24be4ff87b48a4b 0x149413783890676 0x1ee43d28ef71df2) (w 0x1d0c4ca89390f66 0x3bdc2b7874b0e8a 0x1f4427188628a4b 0x27de4ff886e93e7)) (q (w 0x1a8c3ce8ca30692 0x1ecc3dc8a5f8f4a 0x3c9c3a587431272 0x3bda531c567132e) (w 0x2182592c4470886 0x24e452f8b419b2a 0x2c942b6874b0e86 0xbc417781850b36))) (q (q (w 0x3e646d686670c4a 0x3f444cb8a6309ba 0x159c67e8b2f0cee 0x9441ac8675020a) (w 0x250a201c40318aa 0x293c55f4943827a 0xe3c597820703fa 0x9441ac81050352)) (q (w 0x1f9c32987e094bf 0x1f04271882894c7 0x13743128666957f 0x4141288ce30a4a) (w 0x2e0e2ee8b828a4b 0x1f863dd84e30fc1 0x360c51089d903d5 0x3e0407c82f51aba))))))) (q (q (q (q (q (q (w 0xa7c62a83590a4a 0x100c1288a5f19c6 0x2cba201c675020a 0x6a464d838f1bea) (w 0x100c1ac810504a2 0x1a8c77988648a4b 0x24e43a089130e96 0x159c4cb856b0e86)) (q (w 0x3ca46e88fd490cb 0x276607c82f105ea 0x1d3452684e30f91 0x2c940c282f10526) (w 0x1e5435189010ada 0x31541a486890f2e 0x366c2cd87e1157e 0x36b433386371b56))) (q (q (w 0x276443284dd1f32 0x3ce45978c55020a 0x265c12883590806 0x219633d85250ace) (w 0x338c63582c50711 0x94443289d99522 0x14942018359020a 0x393c6d5866490cb)) (q (w 0x27fc30d888c949b 0x24e43d986890652 0x15ac3a587430d46 0x1ee43d2853f0692) (w 0x138c3d5453f8f3a 0x166c2558fcf0f36 0x199c6d58d9b0c96 0x944526853f09ba)))) (q (q (q (w 0x1494432858d18aa 0x14944ec840306b2 0x41412883590806 0x63409e8e4886b3) (w 0x245c63844038312 0x35ec20145258e9a 0x79c66e4403961a 0x37b4724453f801a)) (q (w 0x21960c4818d009e 0x4141ac81ad01ca 0x223603c88bc86b3 0xe36142860f0719) (w 0x13c0448c370019 0xd6618783588c1f 0x63248bc36312dd 0x183e07c81890c1e))) (q (q (w 0xc3c41a867d13b5 0x276603c818e92df 0x309a4edc0191b3d 0x9447494a5f8cda) (w 0x34616b80d0964b 0x34fa5cec3091bf5 0x16ec7724c278156 0x30de0608e509853)) (q (w 0x38c2537c4a714dd 0x3dfc3cf4c4b872e 0x460cb801099a7 0x393a671c1c31da1) (w 0x6c45234cfd861e 0x2ed61e88bb4948f 0x20d20cbc1971ecd 0x20d6187896f1c2a))))) (q (q (q (q (w 0x20d2235c39708d5 0x9442b383590cf2 0x25be7db8862906b 0x7345b982011b45) (w 0x20d433c8a4d174e 0x1eca5b9c35904a2 0x35ee3018d3f8bba 0x1ee43a2899512de)) (q (w 0x34fc3424d958ad6 0x18dc6bd876f1272 0x13747cc89f315da 0x19e40d681911b2a) (w 0x19fc4cb88350cfa 0x159c08281a906b2 0x31966328b809a7f 0x2b1469f826f17d6))) (q (q (w 0x29342d4867d0b1a 0x20d41ac867916e6 0x29325b9c30f04a2 0x2dcc41a825118be) (w 0x2dce18783590cf2 0x60c0a88a111b49 0x166c6634a1181f2 0xa6c1518a4d1abe)) (q (w 0xc3c07c82f105ea 0x20d41ac810504a2 0x8c657483596e6 0x19e441a4a4d9686) (w 0x193c3d5435986b2 0xd846358dca906b 0x89e11f822686c3 0xd645b9c66d1cd9)))) (q (q (q (w 0x2cc5458d3697d7 0x317e156800b015e 0x317c6ae8d8b1b85 0xbc433982ad0012) (w 0xd8407c830f05ea 0xd64128866d0182 0x21921b0c10517d6 0x177443b486581f2)) (q (w 0x317e1b087ae97d7 0x1c22635c0cf1511 0x193c4034caf992a 0x37b429f48078ff6) (w 0x34fe07a89e29a6f 0x1f6a6bdc12f0fdd 0x118a6c5c82b0a72 0x14e43ce45438a86))) (q (q (w 0x1e6c0c9879c9b2b 0x15ec2808b6a9b47 0x7341038cfc8a03 0xb4c614866496d7) (w 0x21aa6d2c30f058a 0x4bc08c43a18742 0x1f9c097886a9b5b 0x37462f287a09b8b)) (q (w 0x1eba1edc3db006d 0x1ec6fe4dd59ee2 0x1f9c63588009beb 0x37ee42f882f0f9a) (w 0x24d26fec5310ad5 0xa6c6ce493586c6 0x3856725800c9b3b 0x1102593c39d164d)))))) (q (q (q (q (q (w 0x2aaa12fcd5904be 0x7347704e3188fa 0xd8c13d83889c77 0x393e0db87ae9c93) (w 0xcaa728c30b1e71 0x36b273bc3490252 0x200c3eb87fd0a72 0x1e82749c8050fea)) (q (w 0x9fc2f24ed198be 0x4e45424ee18616 0x137459c4ee59dee 0x73418589cc9df3) (w 0x1b2c00081d6939b 0xad40f886a70dc2 0x2b54196825b046a 0x246436d821311a6))) (q (q (w 0x609c86b50d72 0x301a0f8c30b1c75 0x193c43142358916 0xc2e3f88802856b) (w 0x1e7a353cb111569 0x24546b646cb9b46 0x1fc609785331ac2 0x2c4671c8e630ff9)) (q (w 0x301e03a80011dbd 0x37ba792c2a31c95 0x7646cc4f2b9a1e 0x3d061538e4a9e73) (w 0x3d9e7c68f8f0fed 0x1f027b6c1a50f4d 0x346a7b8c825034a 0x2902460cded1182)))) (q (q (q (w 0x17f268dc2a301e6 0x9a46ac84410492 0x17f611183f900f6 0x3de617b80b3170d) (w 0x181a45ac8b506f5 0x126c38b4c2d985a 0x1fe27bec5170a2a 0x46a7bfc839033a)) (q (w 0x235a1ecc11f07b2 0x1d2401c4f8980ee 0x3e3e25c81728e93 0x37627c9c1a71be5) (w 0x37662498397094e 0x2812601c0591805 0x6fc0b74dd99bb2 0x3ce61408f389f4f))) (q (q (w 0x99a7d5c08f0019 0x2b027d7c28103b2 0x1e1c50540b38166 0x3ec64ef843c9583) (w 0x3ede02b804f0d2d 0x1e9a7dfc1a50f35 0x22dc19541a38346 0x22de37f86f106f2)) (q (w 0x632033c36d00cd 0xa4c194436d8356 0x3f361f78a269f8b 0x3f3e0f08081139d) (w 0x2465e84931441 0x29360048a4c9fa3 0x18cc2d2866105e5 0x352c56c4fd59986))))) (q (q (q (q (w 0x3f5e0db8d7d1d16 0xae27edc0530885 0x190455842b9928e 0x3fbe06181729fd7) (w 0x115c0ab847d1401 0x30062798c009403 0x1f7a7f9c4ad0239 0x2ed42334ff58692)) (q (w 0x3fe607681ba9fef 0x32d25afc31316bd 0x1a8c1964cb581e6 0x1d9413a892c9ff7) (w 0x304e03c8c12925b 0xbda7fec2750c05 0x135426c86310b36 0x273c02a85289fff))) (q (q (w 0x3460688ed2a003 0x2bd6493841515e9 0x15e2032c04900c9 0x67c3ce4ed39462) (w 0x307e0788c1ea007 0x15e2802c3ab09a5 0xd3c4ff451b8a36 0xbe431b89aca00f)) (q (w 0x18d2804c66b0cc6 0x190423e866711ca 0x402e2d78b9691cb 0x20c44199007106d) (w 0x7f46d450078fb6 0x403615785af0b42 0x2b82807c1af0af5 0x404627a8b0108fa)))) (q (q (q (w 0x404e25484b50c69 0x15ea80ac1b10af5 0x287c49250179906 0x12d45738ab0924b) (w 0x324225ac4f50952 0xff42225019843e 0x327e07b8c9ea037 0x282280ec3c909a1)) (q (w 0x1a7c1bb501f962e 0x408603f818e8d3f 0x3dc4f1502381ee 0xb340625025801a) (w 0x1eb2062c11d0246 0x409e37c89130a2a 0x409c3b28f1506e9 0x212408c8844a04f))) (q (q (w 0x409c41287dd1086 0x327451c87a1164a 0x199c33182f91ffe 0x56400383b7159e) (w 0x1364237848b0c46 0x6c40c08d4b09aa 0x14ac2bf81910356 0x49c33c86750cda)) (q (w 0x5640788cd4a04f 0xd0c74b4cd59a76 0x1e941f182132053 0x1ea43d987ad0f72) (w 0x40ae13782690f42 0x35b2801d0030f35 0x46440f47498e92 0x40b6411881d0fb2)))))))))) (q (q (q (q (q (q (w 0x222c42c8d6d10e5 0x198c31184d0a05f 0x2392818c3d30792 0x2854268859701f2) (w 0x40447f586630016 0xe6c6b88cd50952 0x15d420d90311906 0x239633c866d204e)) (q (w 0x13640c7848b1a61 0x285647289b109aa 0xfea66acd7b10e5 0x31c43ec43fb882a) (w 0xcb46e28655102e 0xdd437c86eb1226 0x1954417437592fa 0x83c1ba87d9901e))) (q (q (w 0x184402d82f904de 0x188c55c84230cce 0x4044555856508de 0x19d41fd852b161e) (w 0x15d40c8866d1a96 0x34c633c88e5142a 0x9a44f682470521 0x275419649ed80b6)) (q (w 0x27de4fb886c93ab 0x27dc289812f1e9d 0x1be437d89131272 0x3354268846f06f2) (w 0x198c4ea859b1e6e 0x7fc19181ed0c86 0x27b41078219127e 0x7b64be80071472)))) (q (q (q (w 0x1fa402ec05d02c1 0x2754107821300b6 0x27fc3f5493f92fa 0x33544fb812f0fd2) (w 0x1bec3568939127e 0x7b43d0837306ee 0x1e8c78087a512fa 0xfec33c852b1a62)) (q (w 0x6bc0c8866d0cea 0x7b64728a150362 0x83c358805d00b5 0xf8c6b68e970e7a) (w 0x20e4424812f0692 0x209441e87dd1086 0x19e4336852b03da 0x2854472867507f6))) (q (q (w 0x270a02ec1b10322 0x7b63d2897d0d42 0x210c4248dad1089 0x7b4412883d0fba) (w 0x188c1db8acf164a 0x1dc26a84d90f42 0x14ac02e806b030a 0x352c00386790cea)) (q (w 0x28540d881910cda 0xedc7ff866280bb 0x3e426a84d90c46 0x352c50a800700ba) (w 0x4044233405d8cda 0x1742bf8a451a76 0x27da02ec66d1a96 0x258c81781ed8a2a))))) (q (q (q (q (w 0x40c423343fb9272 0x155c2bf846311cb 0x17602e81ab0aa6 0x1fda49fcc9d1955) (w 0x24ec37c8e6911b2 0x27560ea86dd1152 0xdd41098f5f1add 0x3b8a1bac9d51a1a)) (q (w 0x202442c887318c2 0x6ea1bac7d906ea 0xdd43d0827d158e 0x199c13782f9070a) (w 0x2ae423786230c22 0x2c3c2dd85651556 0x19d42958a7f2022 0x19b46a5805d0cf2))) (q (q (w 0x1afa1bac5750322 0x31ec116872903ee 0x1a2424d8479175e 0x7c26c49d586f2) (w 0x285604389ed8046 0x22644368edf10a5 0xdec63f86f90426 0x1e847498e6313f6)) (q (w 0x644804893f139e 0x1c0475d4ab992fa 0x40bc1f1873d14ca 0x222c42c887319aa) (w 0x25f455c88091046 0x17746e74ab98322 0x210c41c8849158f 0x34c642287dd107a)))) (q (q (q (w 0x1f7c3f18d6d0fd1 0x24644b1832d0692 0x35be73188b10d6a 0x200c3eb8ac71009) (w 0x35ba563c7fd0ff2 0x135413480c7041e 0x34335848b070a 0x19d44e78d79127e)) (q (w 0xcba49fc1910cf2 0x1a8412d8d6f05be 0x1ad435c89190db6 0x1e84678902d1cd2) (w 0x19b45638e63127e 0x34c43dc81910cea 0x19e433a866d1572 0xcac04f89d485bf))) (q (q (w 0x24644be832d07f6 0x1ad444c86f91272 0x2b1c7318e69013f 0x1e9450a82de927f) (w 0x19e402e852b06ea 0x2ebc107902a85bf 0x226448c86f9065a 0x5542b24a158d6a)) (q (w 0x14543794ab9841e 0x7b2379c96307f6 0x1bc4375873b0f1a 0x32744f381ed865a) (w 0x31c26a84d908de 0x285467888b10f42 0x279e4be8ac71cc6 0x11bc2548ab903d9)))))) (q (q (q (q (q (w 0x24fc4f3900883db 0x185c29584bb12fa 0x19d433c81910cda 0x39a46cc8f5093cf) (w 0x198c64e86b5070a 0x188c26c86f30cce 0x6e455180fd08de 0x2c00381910cda)) (q (w 0x1bce33a8ac71cc6 0x34c449f806b13cd 0x185c29584bb0de6 0x1ee40c886750cda) (w 0xb7c1ba87a50cda 0xbda16fc05d0cf2 0x3431883759af2 0x1bce60a8a5909aa))) (q (q (w 0x188c26c8aed1ff1 0x1c5878aab076e 0x279e2ba86750cda 0xb7c379866d1a96) (w 0x7b426a4a1580ba 0x1ac04f88b1018e 0x14ac25d897d127e 0x398c33c866d0c2e)) (q (w 0x3f5a04fc675158e 0x34c43778aed0c4a 0x1bcc33a866d013e 0x24dc1db409f8322) (w 0x135426c87a10c62 0x299435e80c7194a 0x335481783e30e7a 0x2024445885910e6)))) (q (q (q (w 0x1bcc0038a15013e 0x352c02e86750a56 0x27e16f81910cda 0x3431880fb06e9) (w 0x19b458789e71556 0x7b660a85750cea 0x17744128e530d09 0x1e340f68833200e)) (q (w 0x20dc3ed8a7d1226 0x1fd441588271062 0x19d429582df013e 0x19b46a5805d0cf2) (w 0x7b60ca879c813f 0x27c69d8d4b2021 0x15fc52284670cda 0x27e336809f1a96))) (q (q (w 0x1cdc16fc1390a29 0x16e464143759142 0x118c2bf857514fe 0x34e453246ef8aa6) (w 0x334249fc4d5018e 0x188c1ba8663018e 0x1eb433a893f08de 0x15d43cf8c850f52)) (q (w 0x17404f852b0322 0x174472857e80bb 0x19d404f86ef0aae 0x17633c87a50cda) (w 0x13a4273827d0561 0x9bc0e38bd50f42 0x108417c8611135a 0x157c33384010836))))) (q (w 0x16ec6c984a90c46 0x1f141a1900917be 0x14ac427884d1072 0x17fc02e866d0c2e) (w 0x13f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,224851335921670),(8,4612122900030191558685),(21,64987068548196707719037063),(25,65289410570967669760229511),(28,12322906976431257542726),(30,309514329630138465305336471574),(31,309519165923789298674753200160),(46,73450545571837270575210702),(50,94568470241421),(51,343044507442768503473090355885120332988554),(69,113261375897743),(70,1089990971021189321),(72,1085473625216540847),(77,18943669410322057190275958781503733807),(79,22199243657605349212834609982507653785049622863904),(80,127242468005662085500534803),(81,544757696257681158551681302668),(82,544757697290793403921059741836),(89,116010826260627),(91,703177750965524787600633831443),(96,16980517057),(98,534854175943384603354314457224),(104,7896026205551489114135),(105,1751930493697449994),(113,788217906391621767),(130,869295344000442415),(139,8265118727857723678876),(140,309519165923766777377276010522),(150,132506990534857),(152,1751932692720738310),(154,17833574498879822037737478),(170,557139818393957665187208216715),(171,123709286916303),(173,981886983952621703),(191,1418650926796947470),(203,3579078221848289452046),(208,117658348314654),(209,105563586043937),(226,9298140884736309698590),(227,20771499906162015413201339468149547040),(228,222104838832168),(234,747786514375139103323181146126),(244,8523413684433464967302),(246,85766269313055),(248,8929093428670369226921),(253,3874275662227241861164),(267,102815948431406),(272,1058448728514674830),(275,1053939631262097546),(277,1053944579064422543),(282,8966158069548157690003),(283,386576056749472643801173466243810168381466),(289,8744810635517526139046),(297,1059696320886729280101571313679),(303,584378731421040985658298343599),(326,131954281685166),(327,106695673137442950270910544),(330,32644945066125572801159182),(336,9003105606938620502163),(341,56826413423925238221193362),(343,8892371099298955641000),(346,131955757572208),(348,7121253956603356496011),(350,4612122915974116933661),(360,34156139261156903793066016),(367,12765561280206010277919),(387,1753191),(389,747786512751789650465547075598),(390,76473118249173041234149529),(394,106115020071065),(404,11585037196439035723823),(411,842269348727054478),(428,1135013221251162159),(429,6899906541816393212058),(432,106115153797167),(436,9334975834338937225364),(438,1013397337870090382),(439,869297544702066861),(441,131953072807985),(442,27808651527885493341773846),(447,8523265060698026549423),(448,9002983989405837172888),(454,1085495066498539680),(457,216059672625224),(464,8486484108109022879815),(468,70126220951342823417389230),(483,125732122559049518329413640),(492,55616786528941771532173446),(493,1085464278494945414),(498,856689267197407851383156326406),(499,12765628834200420605963),(500,4317051569790614159411),(502,827043686533867342118183862342),(509,69291121041790809157195973726378098714),(513,73449032767654550889013386),(518,279803768429039432424491483185),(519,37480722275694266527842348),(530,9298244509318241714317),(534,12322906976431257542670),(538,66499000698579723998519450),(541,544759813907237043329574289551),(558,968374537145409671),(561,132506252378321),(564,131956429430990),(565,123159598211278),(569,8597223194671707512982),(591,10552217703737335218207),(592,106695673542787255820214286),(602,72543851207124649225347272),(603,465519862336850895076083253388),(629,3283907800872843280408),(640,1085491220019675289),(643,1013429227197423769),(645,127007083389081),(653,8302021240249109840075),(655,133055739748507),(658,37782326473739374294351901),(671,8523224525001234464906),(673,1085491220087267537),(674,1013431426891849943),(677,121510733349021),(682,139103322218696),(686,139104530268344),(688,1135030266232520860),(689,34156139369260889183739936),(696,2535581007247682056356713288040480),(728,9298244509318174605513),(729,9298244509318174482601),(741,13355924648408021327914),(744,1085496716772638891),(754,1040432681274704047),(755,932341891634380939),(756,37480832969660159670714408),(763,8486204904174586142811),(766,76171182131349388753494155),(772,8633778846316015902747),(775,69823399006950930005614726),(812,1751962934055714870),(840,134706416558269),(842,213856219643910),(843,8486466158039661658246),(844,222652312666118),(845,213308745809960),(846,224853617901608),(847,1661864000654606384),(848,128646820257835),(849,3547451),(850,195614173281016867888986054670),(851,8486331036855090684078),(854,3416349),(855,3514653),(856,3547421),(857,3023135),(861,213310893555784),(862,3547423),(863,220455571390504),(864,1765473732937826358),(865,1837531326975754294),(866,3187043),(867,788217906391629963),(868,6125540256393235927987932551790632),(869,86871888822305),(871,3186987),(872,3219755),(874,164382626119752),(875,120407194820742),(877,3481903),(879,34155991687194967395319822),(880,34456378341592113233592338),(881,3219763),(882,127008761045161),(883,4317051569788667977746),(885,3383611),(886,32340979549718945017839630),(889,1094493471136735370),(890,3350845),(891,64685206127272410331078795),(896,3547457),(897,3187015),(898,1013430876934668495),(899,3219811),(900,1085494518286393527),(901,37783138180027561815023688),(902,224306009833544),(903,3219787),(904,179775788908616),(905,30830781564451929039388678),(906,3285347),(907,32039633624114613744893962),(908,3318099),(910,3383631),(912,3481935),(913,3514703),(915,34457559077345613054541842),(917,1013428677374484683),(918,3383639),(919,3449175),(921,1085484072388919469),(922,2842945),(923,2842911),(925,3514715),(927,8966090515552203628697),(931,29319698112943136233275424),(932,32342160285472444838887450),(934,11585118278274758623261),(935,837771247530205330),(936,569517707998561919609278292118),(942,2974017),(943,8265123242997524987979),(944,3481963),(946,11806425149669892284448),(947,1013428124329910414),(948,103916131229862),(949,824256598411174023),(952,1035925232752582790),(953,103915594293390),(957,4317051569790144544820),(959,103915929870504),(960,1085489020191482032),(961,2482463),(962,72845935029523422786298017),(963,1035943925054292115),(964,109411771653769707727052827),(965,65288783224021183625658416),(967,1878069771338743868),(968,1085473625149415596),(972,3383659),(991,126456052252696),(995,963870386016215063),(1001,1040455771018895529),(1004,126456320933946),(1008,7895909108658951888924),(1014,623992206850105193298558001308),(1016,279806791223248854758038175773),(1027,133055269552158),(1029,8043496567099238236206),(1030,76168193357941247314985006),(1034,123147517157401),(1037,15436529779),(1040,828762948898177171),(1050,1753203),(1053,133055269830720),(1059,1085473625686343855),(1067,9298028311794096201905),(1074,968375087236645023),(1080,14508844018487257410519054),(1089,16242229462),(1092,133056612319338),(1094,8523364149783822516363),(1096,105564794134577),(1097,14832836817),(1098,113813011112078),(1099,968358042658816138),(1100,3383583),(1101,2629919),(1102,1445673074652561430),(1103,1080981022584717512),(1104,10551947470165694996502),(1105,1292568830941724704),(1106,8264979067335235330075),(1107,119311441690777),(1108,3383599),(1109,12986944725439260139551),(1110,8486484160886587252763),(1111,83022926962826),(1112,86446239585456102966550550),(1113,1589849285690908694),(1114,19647258394225192691089440),(1115,1059731987518848873676346228762),(1116,972895730972352647),(1117,111610229284998),(1118,1040449725315334286),(1119,977397681265098894),(1120,69519986919886462005698694),(1121,1094475876802961555),(1122,954876934080757899),(1123,7637843844463923937414),(1124,101167352135703),(1125,968386083359498375),(1126,10551947470165694996494),(1127,86441775180659589822799886),(1128,4868362675143939162794154221756555),(1129,11142315338119512449038),(1130,123158188507169),(1131,968374535870169230),(1132,11806479192865622130736),(1133,132506722082992),(1134,118211527385238),(1135,8892366588004559020166),(1136,1364608281359892494),(1137,10551974489564368805902),(1139,2629947),(1140,1013416029701980302),(1141,9335137988668561154249),(1142,1044962122311065775),(1143,127557778735257),(1144,19647258394216945615552526),(1145,106115288629401),(1146,1013424278857834649),(1147,1589839395187032124),(1148,1085491219751624864),(1149,968361891486441614),(1150,932341340871843994),(1151,3121439),(1152,3514721),(1153,2892097),(1154,1445708812874547232),(1155,1085473625350676640),(1156,1085491218744606873),(1157,24181431311148993462222862),(1158,128658297241706),(1159,1292586425543950368),(1160,3121473),(1161,3383643),(1162,2892123),(1163,1085473624679514269),(1164,3416379),(1165,2580767),(1166,3121499),(1167,87421711769734),(1168,309517956997911143298609086504),(1169,8302030249097967558816),(1170,9335065929424584671392),(1171,1040449725382910154),(1172,130305081319584),(1173,1094495120471548102),(1174,34154552733070276633559054),(1175,14020606428656486285372),(1176,1414228693312036890),(1177,3547439),(1178,869290946961080477),(1179,1040432131183337622),(1180,3416445),(1181,3514655),(1182,134154848501913),(1184,2103172046823266517016),(1185,932333094467510411),(1186,932347937941610635),(1187,106114953126063),(1188,932341891634380959),(1189,7637794307617674379398),(1190,139104530137272),(1191,29319845722916825407553568),(1192,102815008776326),(1193,788217356300238987),(1194,842269348257251467),(1195,7084265876919165763648),(1196,932341340804694166),(1197,986402131471908998),(1198,19647258394225192422604814),(1199,279803768576604378913216659487),(1200,29319698112943135964528654),(1201,3416411),(1202,1135035207524417638),(1203,139104530268376),(1204,1508723469435748366),(1205,74054971570132142487961751),(1206,123708011634841),(1207,133057014841456),(1208,7674777888649368551558),(1209,1013423729370775712),(1210,8855450584058294812829),(1211,1044962120432017583),(1212,1040432130981970062),(1213,1562766664964194318),(1214,1134992872366907451),(1215,8486340029205837258813),(1216,19647110820264355939139598),(1217,606655908033303576105819775112),(1218,8265123215508995563547),(1219,14508844000472858901004302),(1220,972895731307430035),(1221,134702658117778),(1222,869295345141883022),(1223,133055269535772),(1224,132505715417264),(1225,8855446081008020537486),(1226,3481969),(1227,1135030266030686301),(1228,131956429463761),(1229,1040445877024571527),(1230,119310837670039),(1231,19647110820272602746191886),(1232,34156139369243293977493518),(1233,70730204160228680669446282),(1234,9298244509318241452204),(1235,968361341596418201),(1236,864792845160399020),(1237,932332543839166602),(1238,37783211921949166198521888),(1239,968361341193633926),(1240,118208171532426),(1241,98967926169768),(1242,19647258443769736931311642),(1243,101716906614956),(1244,7121280982050149761170),(1245,18438037404183536125165574),(1246,11142315338119445266446),(1247,932341339932188806),(1248,113811198722191),(1249,19647258394225192691040270),(1250,100615985488010),(1251,37783101309053563100954672),(1252,579413066993516285054074077322),(1253,936862532081139847),(1254,76171218835662160956563612),(1255,8633913992245169733770),(1256,113810124955694),(1257,103916399558813),(1258,34714232176000836032643961585131396813145961136146),(1259,19647258443765338347929626),(1260,932332544376094859),(1261,114910240563337),(1262,76171218835662161023672476),(1263,132505379938511),(1264,8080651300866537078923),(1265,932333094467453063),(1266,1058466322848465038),(1268,8892118868581690892434),(1269,7933045819780329840787),(1270,118761685377159),(1271,3416427),(1272,716156463526002822),(1273,8855401009271242760281),(1274,1013416029702013078),(1275,940906974040123966614305194044),(1276,1085491220020134095),(1277,131945757810735),(1278,1058442130840871051),(1279,14020088508102268911676),(1280,8966131047950527881366),(1281,8486470663288824971407),(1282,8486470663288824971398),(1283,1013428127551529110),(1284,13577366650333239574576),(1285,599232499111764944048062873734),(1286,1040449725315760270),(1287,7084252354570109820987),(1288,4908875494824631283617992176525458),(1289,121510599155912),(1291,1085485721589465289),(1292,1089999768255258822),(1293,1080969475833340072),(1294,134704738697416),(1295,123709622509772),(1296,968389382498336903),(1297,1013430876397363357),(1298,8043730777923791315082),(1299,15101272268),(1300,100616455241779),(1301,7084387452663326171179),(1302,121510196502728),(1303,1135040162575352020),(1304,123709890977992),(1305,14496374841),(1306,1099010265910542536),(1307,118759605280937),(1308,72543519035104939872608395),(1309,1058442130840731787),(1310,38884584370724171464149310769110007942),(1311,1085491219147604166),(1312,8486326530506415587462),(1313,58337054090517623562469515),(1314,123709555318944),(1315,1013416029701955726),(1316,106115221528736),(1317,123709823721632),(1318,8929206034601757237383),(1319,133606233538739),(1320,1094495120471548054),(1321,792729753094414482),(1322,599232499111764944048062873743),(1323,118211594494102),(1325,118209782145162),(1326,8117553796212875042955),(1327,133606837706953),(1328,10551929440923711389721),(1329,126458199769116),(1331,127007620407462),(1332,1292566082363932698),(1333,123709488251030),(1334,11806479192865420607517),(1335,1080987619922960590),(1336,8855450586257519452366),(1337,1135037413930541228),(1338,34155733486843123370377230),(1339,13356005721448725102666),(1340,132506654998704),(1341,869298094524833945),(1343,9298244509318241820880),(1344,76171255940843680185082023),(1345,8523206506205483950226),(1346,29319698112917294823981078),(1347,29319698112917294823981070),(1348,10551803340134145040406),(1349,1040449725517127830),(1350,716158662817693830),(1351,12765709902292852490266),(1352,623994928667391429176039235764),(1353,114363102093451),(1354,1562802403186245664),(1355,29319845736440270149648410),(1356,12953526444),(1357,13577312604388730871887),(1358,1085494518957400233),(1359,1139516820946149533),(1360,309517654212968340240143351840),(1361,65289927304997658451706002),(1362,114363102478471),(1363,132504104632497),(1364,123708011675801),(1365,8486475169637500305608),(1366,8486466158589753508040),(1367,111225344855148633803726895),(1368,9003092098339768557768),(1369,123709823836368),(1370,8486331036855090659496),(1371,1562802403186180128),(1373,12416639148),(1374,824256049930616982),(1375,7896044216647773003834),(1376,599232500034115663481835536518),(1377,127008761381033),(1378,127008761110697),(1380,37783212016548400826384464),(1381,8560329705974331457736),(1382,1040455772629557383),(1383,134156593717464),(1384,936862535235461255),(1385,1855536378965262368),(1386,94904624852840169098043423),(1387,9335147007963316027569),(1388,1080992019110232231),(1389,14020498374702230372412),(1390,12765561280205473407007),(1391,1013428677173059743),(1392,8486515702034146640072),(1393,1085473625149415592),(1394,98416425255046),(1395,1040450275608510671),(1396,132506990731472),(1397,309514329630138468605683433504),(1398,134154915684535),(1399,8486515704233438339277),(1400,23879015370781403396653070),(1401,87971600752655),(1402,70730683838633239379574991),(1403,8634058125577939419334),(1404,9298244509318241714380),(1405,1842040971433844776),(1406,842260551895761030),(1407,4612172457219889520669),(1408,1094507216106094805),(1409,104576695564619044209549341),(1410,596756919013758955509357445152),(1411,119861331779735),(1412,282267558142478786324829929490),(1413,981886983818403975),(1414,1094475876803010707),(1415,9298244509318174712016),(1416,981871590654828571),(1417,1040449725516931207),(1418,1094507216106168533),(1419,106113609998385),(1420,1878069771875614780),(1421,4612208486017445355549),(1422,827030387648830269847115128846),(1423,60147454136610015368790030),(1424,69521130771167260804972683),(1425,4746653365566915466453483746058440),(1426,131954280636463),(1427,118761684787223),(1428,3732416480631746550397719739105311),(1429,198467486580808),(1430,106115557032093),(1431,8855306451275415355552),(1432,1878069771875745852),(1433,13577366650333239771216),(1434,4612203982417885093917),(1435,8892371099301103386824),(1436,118761685434451),(1437,14497022069),(1438,34155991687204313848217632),(1439,12765709898993713274909),(1440,8634085150470546735193),(1441,118211594018951),(1442,1932097572630626384),(1443,1008927826593300680),(1444,972895731106177177),(1445,14020088509751939129436),(1446,104580053358429769665429575),(1447,8929206035155875692742),(1448,1085494518957662409),(1449,127008761372873),(1450,132506990485680),(1451,1094475326778867880),(1452,116009685147786),(1453,3874275662226906251304),(1454,37783211944482009621430304),(1455,65289927314005407328051336),(1456,62266099893248066636038278),(1457,127008761258150),(1458,1040450275608019079),(1459,29319845686869884500394006),(1460,828762947421692051),(1461,9298248990374592127145),(1462,1085491220020125856),(1463,1089990971021205705),(1464,8929264583050610270409),(1465,2072790),(1466,4317051569788533702696),(1467,116008611340426),(1468,1441253589946695712),(1469,1040450275608092807),(1470,6774587278111916776881606179225670),(1471,3874275668825586860071),(1472,106115490046128),(1473,309519165923789306921090285597),(1474,70126220951324129169359015),(1475,8929061901822569136274),(1476,8929264565456209174663),(1477,127008023060630),(1478,827009236169709322316370542671),(1479,8633913992795529773222),(1480,14564384972),(1481,127008761307337),(1482,1040450275608289415),(1483,8560329705974532849870),(1484,14564294809),(1485,240186967199489069562191888409),(1486,127555631227030),(1487,1135040162575392984),(1488,9298249016766092779736),(1489,1135040163179331785),(1490,8892389116998885998797),(1491,5111766455643270619336960078364840),(1492,127557845917849),(1493,11806479192865622130720),(1494,8523368657783174389913),(1495,11806479192865622065184),(1496,70126220951342823417364654),(1497,139103791669429),(1498,138554707157193),(1499,127006881423459),(1500,842273746773524627),(1501,1035937327380496551),(1502,133605159788725),(1503,127008760782983),(1504,85221950218374),(1505,127557845835945),(1506,127008090022057),(1507,1139543212648235177),(1508,1982567),(1509,864788446912536744),(1510,123709488210123),(1511,76171255940843682332836040),(1512,534827880072597838668734529568),(1513,842273747645841542),(1514,309514329630174497402702397472),(1515,842273747646120104),(1516,8523238036351483216022),(1517,240188176272918691969226989599),(1518,5801308950768048777592174132060182),(1519,596756919013758955509357436960),(1520,9298244509318174679241),(1521,869295894427836569),(1522,2974049),(1523,134154915602585),(1524,111225787599529900205940815),(1525,8634085101539662078048),(1526,73450729886136926427553966),(1527,1094503917571203273),(1528,9298244508215508598956),(1529,1044962122311327951),(1530,8486479672687237652682),(1531,1139542662556877013),(1532,134704336044232),(1533,1085495614979235974),(1534,139104664256712),(1535,29319845686869884500361230),(1536,8929237561452778873033),(1537,114363102224523),(1538,1288112508703596558),(1539,18943669410329915909079727572120764447),(1540,1842034374364004401),(1541,34456489031063754745643026),(1542,819750800968704143),(1543,106115490046112),(1544,8855486620551492485288),(1545,1058460275534192779),(1546,1094493471136735379),(1547,9298244509318241714379),(1548,1085494518219399373),(1549,1058460275534569670),(1550,9298244509316899528908),(1551,1094493471136538771),(1552,1085495067505270953),(1553,932353985255563403),(1554,8634058129426230091926),(1555,6936818040514165268627),(1556,8892380088356335665329),(1557,1139529466672382136),(1558,34155991763778153507848224),(1559,34156139369260888915304480),(1560,1044962121035997319),(1561,1089990971155439762),(1562,8523368657784717525126),(1563,1090003613928317097),(1564,134702590951592),(1565,1040450273259389081),(1566,100067437764751),(1567,134155922235561),(1568,34155991763780352463994912),(1569,66498447071048940483936394),(1570,824246703410593939),(1571,1562782060006162458),(1572,972895731106570441),(1573,132506252288176),(1574,1139516820946223264),(1575,139102717935797),(1576,134705007132872),(1577,8892375600151817486536),(1578,85772108308513),(1579,132506655146182),(1580,123709622460623),(1581,127558047432916),(1582,127557845917865),(1583,123158255820847),(1584,9298212957725321977899),(1585,94568470143117),(1586,7121285486199331717288),(1587,1135041812513890484),(1588,9298249011817350627508),(1589,86441406101644783734988825),(1590,824246703410585742),(1591,13624508557),(1592,12765561280206010277917),(1593,972895730904776839),(1594,14020088505352482938909),(1595,968387729405624455),(1596,1445681871819456526),(1597,114859759342597481028821024),(1598,1747432393037717551),(1599,37781330205425513064038426),(1600,1824007878944710662),(1601,123709890822301),(1602,1013428677374443677),(1603,11806208973589042167833),(1604,8966158069548157419667),(1605,1085463729074946190),(1606,932356186829086859),(1607,981904030141407378),(1608,8486322025257252274310),(1609,34457448275268036261675048),(1610,1085496718383653081),(1611,1013412731167154318),(1612,1589821252104241226),(1613,869295895300268189),(1614,128106460790951),(1615,972895727750733959),(1616,7121294495598079500455),(1617,94905289007702009469853725),(1619,10403111055),(1620,8117504253868194504717),(1621,972895730300936330),(1622,1008921229322182856),(1623,72846451646458173509345463),(1624,579425458483194356600140841094),(1625,8633913992245169840270),(1626,69521315270132644193656966),(1627,1139545408852598959),(1628,1040432681274695830),(1629,7933036814229268979851),(1630,968391031765778567),(1631,37781330205429361757511722),(1632,968376734960574611),(1633,1040455773166624934),(1634,69823804979453883109982342),(1635,968382784086392978),(1636,164380478373928),(1637,8855446083207043825806),(1638,1085473625619234989),(1639,1044962121573064870),(1640,128107534688406),(1641,102265185861659),(1642,9298140883638609731611),(1643,1135009371148263485),(1644,963870386017198219),(1645,824246153319137418),(1646,828762947891486858),(1647,9298244509316563935374),(1648,132506655146150),(1649,13578424996245335941165),(1650,1013428677307007133),(1651,1022436975872401546),(1652,1040445877024710791),(1653,576949579437753854169768378502),(1654,14020088509751939129404),(1655,1035947225669755014),(1656,113260301246479),(1657,126456723587136),(1658,126457662259255),(1659,126458199785502),(1660,15436791990),(1661,1914091971288039472),(1662,9298249011815740006580),(1663,160949132097932079029763121166),(1664,131956832125040),(1665,138553901629564),(1666,1884215),(1667,12322934001327489499150),(1668,7600923311624432263215),(1669,123159664451680),(1670,7600923336362504347663),(1671,96217938935951),(1672,8523413693231168536710),(1673,109412682375302),(1674,1094503917571063974),(1675,1053944579802652841),(1676,995415378779332754),(1677,69521167570066619963170950),(1678,6862977020473640075402),(1679,1135026963334570077),(1680,1085495068646342832),(1681,623994928445985477490598428826),(1682,8043618171433854951451),(1683,968361891486474387),(1684,73450730012249808406995078),(1685,968370137823658119),(1686,118211594494136),(1687,8523413693780991615123),(1688,5111761502069282085085689812615227),(1689,134155989426348),(1690,968383331963191431),(1691,8523224525001301680266),(1694,6936818046562083356826),(1695,932345738918355079),(1696,101716906614955),(1697,56826413423925238221193367),(1698,2957607),(1699,869297544769216672),(1700,127008760971369),(1701,1135028616763613340),(1702,106114684625056),(1703,8633787863964255625246),(1704,127558852501670),(1705,96768768532615),(1706,1085466478122492072),(1707,132503232192687),(1708,1062978720112394410),(1709,1080992019110371495),(1710,1099010265910280359),(1711,76171255940843680185090215),(1712,12987016787981905813536),(1713,1139516821147680944),(1714,132506990731440),(1715,1085491220020134100),(1716,1139540463667871925),(1717,8043492043707663343646),(1718,12765628834750780792858),(1721,1103505617925578959),(1722,4908912642396202648349303235002568),(1723,4746653366473757432139193024839814),(1724,118761685573767),(1726,127557845917879),(1727,869295345141883040),(1728,123707407466649),(1729,134704335896755),(1730,70428415436174596618125454),(1731,131955691233486),(1732,9298212923638247186507),(1733,8043618171438351753274),(1734,1103483076057931942),(1735,9039854957905986379926),(1736,7932924208295196156042),(1737,8597218685024632193230),(1738,85770296336475),(1739,1139516820946280621),(1740,96768768655499),(1741,8929061902373466046630),(1742,6899906540717217251495),(1743,114910240514182),(1744,8892344068353730928655),(1745,85772107784223),(1746,8892199942172217614513),(1747,4746653365566915461945481910894726),(1748,1135039612953428137),(1749,9039985566143403696302),(1751,106115422724249),(1752,8855364996965891448886),(1753,972889683121340597),(1754,8302025744398761451680),(1755,1013428127618662560),(1756,12987016787981637378080),(1757,1008925627905581208),(1758,73146875099735434166681735),(1759,126456320155706),(1760,752189109372567687),(1761,599232499111769452597506064552),(1762,8486484144393913065499),(1763,1139516820879220912),(1764,9334921796642242134184),(1765,869298094457921712),(1766,1099002017828315319),(1768,1040432681274703918),(1769,8486470661086043488339),(1770,123155906789409),(1771,62266173752288553118851206),(1772,599232500292500697545736077446),(1773,101167351849095),(1774,604182446138431453089542406295),(1775,824246703410618515),(1776,9003092073048182218919),(1777,1094475325906346131),(1778,69521130766643865874161798),(1779,1139538261355888808),(1780,9003092073048182218902),(1781,16242204843),(1782,828762947488833683),(1783,720663362090942603),(1784,119857237205085),(1785,824246703410593945),(1786,8671005660219421614219),(1787,6789226074074862731402),(1788,127556033904821),(1789,5801338663746843266007961497813024),(1790,12987070831177367224352),(1791,7637780809464249835658),(1792,824246153319178382),(1793,123159664549984),(1794,133055941099616),(1795,16309338339),(1796,12765628834200420999194),(1797,1099002567986659442),(1798,72543814295621553272455320),(1799,9298023757610624966720),(1800,7600851288121161269399),(1801,1058442681200779430),(1802,7932928714643803816070),(1803,596758433196655324194147631256),(1804,1085473625619226797),(1805,968375087236792473),(1806,1013431426757615773),(1807,869297544769167533),(1808,1135041812513841332),(1809,4908912639373555927299068930474130),(1810,15089576277628300705802),(1811,6936818042713054355603),(1812,4381309993554721494374273266606112),(1813,896317493198766215),(1814,1094477526137757831),(1815,6899911046515666509959),(1816,73450730016758360065032392),(1817,16242204859),(1818,65591568229887283272237190),(1819,100615582834826),(1820,711654509138894875),(1821,8929061902373466005673),(1822,14027399352),(1823,8302012201159990853766),(1824,9298262511619103187123),(1825,824254950485901447),(1826,6899906541816393212043),(1827,6936818046012461760659),(1828,869295894897729693),(1829,968375087236792467),(1830,1040432681274720431),(1831,106113677893728),(1832,8929264569304701395113),(1834,9298262528114797510836),(1835,1135040162575089844),(1836,1135040162508054697),(1837,1491031),(1838,8523364137141049614495),(1839,128658296430698),(1840,126458467868762),(1841,981870484633411611),(1842,264946977058585753522872246294),(1843,6862891406993494630427),(1844,86446239585456102966550542),(1845,126456320385082),(1846,1982678),(1847,126458467663927),(1848,7896044219949998620695),(1849,225322920576877649162462814222),(1850,11142887295272188502054),(1851,11585118260681968443421),(1852,117661569540174),(1853,1364644019581943840),(1854,1094502817254269129),(1855,1094495120404390089),(1856,279803768724178316658479456278),(1857,720663361889624199),(1858,11806425149670160719904),(1859,11806208974138932191257),(1860,197919140020263),(1861,106115154460838),(1862,127008090103977),(1863,23878056036510077672480790),(1864,827014676888993628745944915982),(1865,4868357726708106529163214493966366),(1866,1013431426757140633),(1867,27808651491857247890653210),(1868,1013416029702013070),(1869,1837537373954220104),(1870,828762947891437703),(1871,6863017558368784269427),(1872,8523413693231168536719),(1873,932345739992227975),(1874,111234162421339913628229664),(1875,986402681496125579),(1876,134156593717432),(1877,134155519590553),(1878,7896044218846057586715),(1879,5111763977949803436262902183100623),(1880,7708172341677700124820318760296474),(1881,1094507216106168529),(1882,1085494518890487984),(1883,133605159870645),(1884,106115490029728),(1886,128104380047494),(1887,132506252443808),(1888,86742825904327642453377050),(1889,1085489020795486384),(1890,869289297358094493),(1891,14020088509750865256508),(1892,123709018439840),(1893,123709018079389),(1894,1139545412074086607),(1895,1823983689688825871),(1896,123158255820974),(1897,1013430327178821832),(1898,1085495068646301872),(1899,1292559484488859662),(1900,104576031414278396255363103),(1901,76473413563709757532315816),(1902,131954281685039),(1903,86441553765684210439553055),(1904,1040437629077020841),(1906,4868288365492395307845976322203670),(1907,279803768576604364068803043350),(1908,96768164479022),(1909,138553095626845),(1910,96768433111086),(1911,7600761188634916823101),(1912,132506654843053),(1913,1982551),(1914,932341341542989959),(1915,131955220553809),(1916,118207567044691),(1917,127006881947814),(1918,9298262516566905512115),(1919,9003020035797189853336),(1920,83567246254135),(1921,1441257437633314848),(1922,72846267003352858871840936),(1923,1040432130646196270),(1924,10551893420373096783894),(1925,86441406191725022686732313),(1926,104576695564622343550132250),(1927,12987642854850899345440),(1928,623987669836029326546763505686),(1929,1950145502217715726),(1930,9298239962829606625341),(1931,8855419025868774957083),(1932,279803768724178326555694850080),(1933,1884342),(1934,309517351944682983435171766286),(1935,29319845736439718850330655),(1936,623987669836078881537639317535),(1937,1753270),(1938,968376736571383955),(1939,12987642854850899410976),(1940,9298249011815740006550),(1941,6457081089160434040971),(1942,2072663),(1943,2072690),(1944,1884247),(1945,9298212975316300472413),(1946,85766269542459),(1947,8043708243427744768027),(1948,1085468127255666827),(1949,6491118844266153468700924303376398),(1950,132506655064248),(1951,1657452763560935472),(1952,1094492919300546707),(1953,792357796324418850233786949664),(1954,10552519497137359413270),(1955,139102718173368),(1956,37782510941182860168790047),(1957,76170296584027418222059699),(1958,1753143),(1961,133605159772313),(1962,8855491110951476633678),(1963,41875144472763757057525538908229812372),(1964,1094507216105832629),(1965,133606233538741),(1966,1139543212379734221),(1968,10551803340134145040398),(1969,1491059),(1970,1982646),(1971,864778000075071521),(1972,128655343083563),(1973,1884275),(1974,105559626096665),(1975,747786513489713412628992614414),(1976,7084387477404552478753),(1977,8855491099955487432747),(1978,623994323982922476310088769550),(1979,7600896314764337471503),(1980,8929174493463661822102),(1981,2810220600318435580413683491466363033318973472),(1982,57491484122092335728539755907505143818),(1983,7600923336364719194145),(1984,1884374),(1985,1657456620173131824),(1986,15200680128819680215100),(1987,123157516910679),(1988,7932924206644854997131),(1989,8855301930079440609313),(1990,864774697848676383),(1991,74054823978158554413744268),(1992,86871619936289),(1993,824246153520562329),(1994,133056343687246),(1995,139102717927605),(1996,9298122867041077305433),(1997,126458468679770),(1998,138553901891708),(1999,8486186877131357364311),(2000,9298240005716868702286),(2001,8929075414271926919334),(2002,940910601039015841510602686524),(2003,4543804502870635771214118203359380),(2004,1794162),(2005,9262120979),(2006,74054971570139839136702616),(2007,1085468127255675049),(2008,1085484072322023622),(2009,1532018),(2010,1531991),(2011,8486466158036507517062),(2012,9335147007963316027559),(2013,9298140900131283918875),(2014,69521167673662056447795350),(2015,83569393803297),(2016,69520355917831526730317998),(2017,1982694),(2018,11585361481450796834863),(2019,62263258774864454521978894),(2020,1504315530608689166),(2021,1504315538594725902),(2022,1013430327245922507),(2023,70729798237272470224715911),(2024,8929206034605582499975),(2025,1085495066498629805),(2026,40379986145916227773438749987652812950),(2028,1044951124510441651),(2029,936862535571259531),(2030,131956831314032),(2031,9298167940976811344081),(2032,66497856833785376934101131),(2033,119850727104539),(2034,13024383203014439329814),(2035,133057014972528),(2036,1040450275608486038),(2037,73451099014695726731665608),(2038,138553901154419),(2039,4462655056206179551408873255616652),(2040,8523373161384681005198),(2041,65289853522512868277403784),(2042,7600761188634916790331),(2043,9298249016214860447948),(2045,1950091627960025114),(2046,13577312604388730609711),(2048,38884381549102805915778324874065657998),(2049,85772108046369),(2050,7969961829224621981831),(2053,8892371099301304778958),(2054,76171219020334487576166574),(2055,1013430876934234265),(2057,1094498969097773234),(2058,1013430876934512799),(2059,1013428676837245085),(2060,69520134529876093897367686),(2061,70730204160229230425260170),(2062,972895731106586825),(2063,911182205488357403853501104189),(2064,932332544376094855),(2065,968387730009702535),(2066,7933032284789574615178),(2068,309512818472836928721450778650),(2071,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf43808baf19e5 0xeda158c3e30a26 0x3e446b84d913da 0xac615887b28aeb) (w 0xac4377ce6f102d 0x184413785750563 0x11bc254855f0842 0x29fc58785b91556)) (q (w 0x27c0b186750a56 0x1742b081a9034e 0x3f7a04fc1910cda 0x17404f816388d6) (w 0x2d644e7409f8cda 0xa246878f2b031a 0x35e400648e5839e 0x3e42ba82f7027a))) (q (q (w 0xc8c0738750927f 0x108430888e5127e 0x18c4311855f0cce 0x16e46c9848b0952) (w 0x158433c8b0f0b76 0x19b453f809f00ba 0x2a6433346318cea 0x245c5878d930c46)) (q (w 0x27c02e85610c62 0x58c33a866d14fe 0xe204fc66d00ba 0xf8c38e8913169a) (w 0x19b404f87b88c63 0x204c5878cf4813f 0x1cfe189873e8ea3 0x1084308826f0561)))) (q (q (q (w 0x364c23784a90abe 0x1cfc158c751161e 0x64433a852b14fe 0x17404f81bf0cda) (w 0x157c3c286668e7f 0x2c3c6c984a90c46 0x19d43368a7f00ba 0x19b402e81630e7e)) (q (w 0x29fc29582b08e7f 0x1fda158c8d502c6 0x71e1ba87ff038e 0x71c3fe89811079) (w 0x9bc3d082f919e2 0x1ccc13e8667018e 0x11bc254862309b2 0x2ef46c983b703a2))) (q (q (w 0x1c58785bb0b72 0x14ac46a82b10de6 0x29fc04f85ff0c2e 0x19d4336805d02c6) (w 0x71e1098e72813f 0xac6553835f1d71 0x3e443e588150ffd 0x1bcc18a8aa68de7)) (q (w 0x29cc15886108ea3 0x158439f809f122e 0x19d4336805d02c6 0x213a04fc66d0f72) (w 0x67442141639efe 0x67441e42b190ee 0x1d2609c87488e7f 0x3bdc3c2c63115a5))))) (q (q (q (q (w 0x1ea43d687b30f5e 0x23961a1892e902b 0x282409e86c71121 0x1e344728845001a) (w 0x327c31881910eda 0x3bdc3d687b30322 0x3e12472c7a90f5e 0x239440a492f8c62)) (q (w 0x158433a852b183e 0x205602e866d013e 0xacc16e80970dc1 0x228419581f704ee) (w 0x1af43518baf06f2 0xd0c7d287970e02 0x215442688390272 0x24744ff48e58ff2))) (q (q (w 0x1d7c3ff834315ba 0x20fc43c886910ee 0x1c045d58844927f 0x399456e873d05ba) (w 0x1e142288805103e 0x177414749e787c6 0x21bc2288d61051f 0x1cec45b49e793ce)) (q (w 0xd0c52cc0c7142b 0x211409c8e6515ba 0xf8c3c28451100a 0x17741a188f694cb) (w 0x2994437883d1ac2 0x2ce41fd48f793ce 0x35845b38743018e 0x221c09c834308a2)))) (q (q (q (w 0x23dc401886d1086 0x24fc336861711ca 0x114449743fb8cea 0x23de1a1819d100a) (w 0xefc1a2859316b5 0x17244ff822d03f2 0x1d843c68a0917d2 0x1ce44898749132a)) (q (w 0x211456e84510bba 0xd161f188f70fee 0x200a39fc73f0ff9 0x1cfc1a282b18562) (w 0x205449f83fb02c6 0x17404f86750a56 0x21ba1a2c66d0f72 0x1ecc2b68785051e))) (q (q (w 0x19d43d487af1dee 0x2c5c4ff428f8a56 0x1db43c6860507f7 0x1ed422886310bba) (w 0x1ebc3d987ad0322 0x19d4295828f0f52 0x17404f83450f72 0x17633c87a50cda)) (q (w 0x244c2178af31ad9 0x35b204fc3e30e3a 0x13d402e428f9226 0x24445d543458f5e) (w 0x1f0c0c987f68c63 0x320c36541938fba 0x1eea279c4f709e6 0xd2474b473f8332)))))) (q (q (q (q (q (w 0x1d861f18749825e 0x1e160e886611935 0x157c20d87511d85 0x12bc33684f30ac2) (w 0x204407c8fbc89e7 0x2c3c33088410caa 0x210c1f1851308de 0x1c044898baf107a)) (q (w 0x14ac2b5874b0e82 0x157c20d8a7f09ba 0x20f23a8c4af0ace 0x1b641a189631ada) (w 0x1e843d988d30dda 0x1ac093813b1a1e 0x644073818d0312 0x1efc0d28cf28ddb))) (q (q (w 0x210c0d287ce8f7f 0x198443287be902b 0x1d440c886ed161e 0x106c53f85610a56) (w 0x1bb625785670abe 0x17a418084fd0fa9 0xdf481783270b92 0xcf438089130f32)) (q (w 0x253c3a58741067e 0xc9e44584dd0ad6 0x9bc3d486ed0f71 0x157c20d86751d86) (w 0xd1402e84af0ace 0x11442b845e98cda 0x2dd22b8cbd5108a 0x1a2c0fb849b0bc2)))) (q (q (q (w 0xd0c63d8bab1d8e 0x27fc2ee87888937 0x144c2b8849b108a 0x1d2c3808d6d07c6) (w 0x24e43a087991226 0x27da24dc56b0e86 0x126a2b8c83d0686 0x24e42b887b309ba)) (q (w 0x178626e856b0e86 0x6340358a750f69 0x1d02376c19101ce 0x3e2c2288569013e) (w 0x1bb60c883e30dda 0x11443a8cb450f29 0x1eca2b8c86f0ae2 0x13742f085710dda))) (q (q (w 0x14ac2f487a90f72 0xd1402e86750c2e 0x58c5ea45e18cda 0x159c42c884d1072) (w 0x210c76c87f68bd3 0x1c044898baf107a 0x23542b5874b0e82 0x9bc2f485670cea)) (q (w 0xc9a376c66d09ba 0x212440483e3033a 0x17a4376888b10e6 0x14ac2ff8ec304de) (w 0x106c20084dd0cea 0x17425785670abe 0xc9e2f0866d068a 0x58e42c816311c9))))) (q (q (q (q (w 0xd0c196809913a9 0x210c09c88a105be 0x244c49c849b1006 0x1d0c38086bd0d46) (w 0x2662b5874b0e82 0x2014228875113fd 0x2f6a24dc343033a 0x21143fb85e988a2)) (q (w 0x26415883e30936 0x17a204cc5670ae2 0x21cc447880907c6 0x58c04c82b19116) (w 0x14ac25d85e1064e 0x137433a866d0c2e 0x2661a2856700ba 0x3b0c48b82070f09))) (q (q (w 0x157c20d867514fe 0x159c2b081a9095e 0xc5c64d41638cda 0x27e77b809e864f) (w 0x27c437901f13ed 0x26543a087b30352 0x15a43a189390e8a 0x21ca24dc4dd1dee)) (q (w 0x1d0424d888b013e 0x58c3d48ef70ad2 0x137433a852b0352 0x19b41a285670ac2) (w 0x75204fc09900ba 0x5a416a829f1cf6 0x2c3c330865b0716 0x1e846788aa706be)))) (q (q (q (w 0x29fc761826f0506 0x137433a852b09e6 0x159c2af841b0ac2 0x174257866d068a) (w 0x20120b1c09f0132 0x35b20b4c86f1db2 0x1e6448983e30f12 0x5a42ee89ff0f5a)) (q (w 0x1d0c49c87411226 0x1ecc29584dd0ad6 0xb561fd8a0883ab 0x1d143a189951272) (w 0x6443da84510ad2 0x66c27e87ce87f7 0x14ac0ea83fb1006 0x58c3d482b109ba))) (q (q (w 0x14ac1a28099013e 0x17426e86750cda 0x1e8202ec6790f4a 0x27e0e8809984fa) (w 0x22720b1c2130ec1 0x2b3a0cdce87019a 0x3efc3d741d58c86 0xd161438d4c8563)) (q (w 0x3b7a1fdc7371ad9 0x2b6a24dc6f91132 0x106c3c044f385f2 0x4e462382de8ac3) (w 0xd1448b8ec48ad3 0x17862dd8bc28ae3 0x17145f4839d176d 0x1c743cc89950072))))))) (q (q (q (q (q (q (w 0x1774228878d0f26 0x1d3a2e2c3e313fe 0xc4c70d45e98156 0x27fc48e8d6c8ddb) (w 0x1d465bd800c8e9f 0x20123c0cffb0f2d 0x1d43d047859a9e 0xc7451b8d4c8f27)) (q (w 0x67455b8adc8f2b 0x227622e87a08f7f 0x21e20cac1950e7d 0x6a42b8473f97d6) (w 0x2134228886e8ae3 0x5a60b4888691cb 0x1ffa47bc3e314ed 0x2b7248ec8691dbe))) (q (q (w 0x232a497c19d152a 0x205443b43ab8756 0x4bc1a08e96902b 0x2ec070811c9197) (w 0x1fe42288804927f 0x279e11187a093ab 0xcaa4fbc2b10f4d 0x9bc1bb4a379c72)) (q (w 0x299648088b686ef 0x1f5a4bbc9770f41 0x64c0ca87bd033e 0x65677788588327) (w 0x3c12539d0030f4d 0x3a1253ecd7d0b76 0x3d543424a7f9222 0xfee1fd817a952b)))) (q (q (q (w 0x135426c846f163d 0x269a553c4dd1533 0x11444434ab7827e 0x214c7aa85c69573) (w 0x76c77d45c790b2 0xecc0f285a683b7 0x10c41f18ab883cb 0x23dc40244338866)) (q (w 0x21f255cc8091006 0x29fc4ff473f8e7e 0x2b1e066879a94ff 0x2b4e25484af1555) (w 0x2b6e13a8f7704ad 0x1282579c22314b5 0x11447408d61018e 0x2c5e6b588028943))) (q (q (w 0x2b5a58fc1c10311 0x16ec3064b398406 0x2d3658382f0968b 0x35d20f6c1ed0f3d) (w 0x2b4e02e8aab15a6 0x2d6e6418e1d16e1 0xbdc17c82931369 0x39525b8c1e31972)) (q (w 0x359475485af0be6 0x2fae00f8e4297b7 0x184455684171645 0x28c45694b2388be) (w 0x31a42dd8c5c95a7 0x3040e685bb063a 0x1f1c06887f2988f 0x117c7e68bf481a3))))) (q (q (q (q (w 0xd5415447c789ea 0x1fce1c482c503a2 0x18425fac1ab0fb9 0xe3c5c08577049a) (w 0x18d262ec30f050a 0x31745ab8b4d969a 0x19dc18786650b76 0x1d2629c874898bb)) (q (w 0x1d22634c0291c55 0x7423a4c3e30426 0x335441b4c9b83aa 0xd244174c9fa05e) (w 0xb146e14ca58fce 0x27e2679cf05156a 0x312c75a87c71462 0xf8c748886099eb))) (q (q (w 0x34ee1f1881c9a73 0x353e0bc88a11ccd 0x35ae1878d8f15d9 0x30d2526c01f1499) (w 0xd3c3444d6f93da 0x2c9e59384309ae3 0x2b3c79e82cf1c41 0x35ee2a38b6e9af3)) (q (w 0x1c325adc54916b5 0xc8a6c7c4e709d2 0x26c40c64d93859e 0x13d42bd4dad9bde) (w 0xf8c109890a9b9f 0x386e2308f5c9217 0x74423185f315d1 0x289c56785e10c8a)))) (q (q (q (w 0x2eaa2f0cbb31c36 0x38ae4668e1b9136 0x38e644c86f9175d 0x12d622d84b502ad) (w 0x374617c826f1ba1 0x58434583df1951 0x1ab409585390a2e 0xde2654c93912c6)) (q (w 0x37461bd8e851ba2 0x390e1848d8d0ccd 0x8fc5f58e331a21 0x78c65c85e51b36) (w 0x23a40278d369c67 0x23a60d8830f13ea 0x169a373c4710dcd 0x2e446d94e538b1a))) (q (q (w 0x395614e8e4a9b67 0x31ca4c4c0f31311 0x16e45fc4c7381f6 0x10c25fcc66b0cce) (w 0x14bc2b64e6780ea 0xb247104e6f8892 0x19aa73dc2f109aa 0x33442df4e87899a)) (q (w 0x3a46064800499a3 0x38ea713c2a31c4d 0x3b5c0be4e978406 0xc246c68ea89d6b) (w 0x1c00580fe9b1b 0x3aee0f982549d73 0x10c00a81f31375 0x5ec12c8257012a)))))) (q (q (q (q (q (w 0xaec35e893302fa 0x3b0e2448a8a9377 0x25400a80430009 0x3c240bd825904ae) (w 0x3b1603a88991152 0x29e276bc645159d 0x281276ccae90492 0x35923c3c0090f0e)) (q (w 0x3aec3644ee38bde 0xdf44dd837a8d93 0x24cc79d49bb8e02 0x2b6417a4ebb8e02) (w 0xc4c26c866b079a 0x2a340c44eef89fa 0x3bee03b8c8a951b 0x2582782c6bd02f9))) (q (q (w 0xd3c7424f2b88a2 0x3d3e0d681889e77 0x26fa3b5c76b1481 0x268c2224ef59dea) (w 0x20fc29c8bf49ea3 0x78c2d34bf58a62 0xcde19b818e9ebf 0xbd27bfc45f1db1)) (q (w 0x3dc0a48e2d1422 0x1d144ca8be89423 0x199426e85a90ad6 0x2f9447b4e2d8cce) (w 0x1cde39b851897cb 0x3e162d78c95159d 0x322a7c5cdf70f41 0x37927dec1d10436)))) (q (q (q (w 0x894114800700f6 0x37960938514844b 0xcb27dfc26d0f41 0x109a7ebc23b0466) (w 0x14fa7efc04b00b2 0x23b43d04ff98612 0x3ffe32e8d9a9ff7 0x15ea803c52b1ad9)) (q (w 0x273a804c5590356 0x35d424650119a1e 0x35d63228662891b 0x16324b4c969085d) (w 0x16ec4b38ac3178e 0x15e4223842e9587 0xfec35c852b0e42 0x1e825e3c3e302f6))) (q (q (w 0x3b640e84d179a2e 0x2b0c32387a913be 0x3f0a80fcacf1dae 0x398c3d250278cda) (w 0x3a9e03c8ea6a057 0x21ea80fd01f204d 0x20aa816c8750c9a 0x406a6a7c8b11a9e)) (q (w 0x406e5fd8029000e 0x40c600480f5170d 0x40ce65c80ed1c65 0x2cf20cdc1990335) (w 0xf242cf503584ea 0x130c0bc4acb9596 0x40e64cf87a6a06f 0x375a69ccd39085d))))) (q (q (q (q (w 0x325a6ebc98d03b2 0x28a741c13f1d06 0x320c280503b9b0e 0xbe478c45019212) (w 0x1ff43f888029213 0x1fe43fa87ff100a 0xb2c6fc503d8fae 0x37e62cb86628597)) (q (w 0x24cc1be82db04a9 0x1d4352503f8e02 0x3d6e18b8f5a8d4b 0x364e3318d930cd5) (w 0x31e2820c3170711 0x31e613a876500ea 0x286a821c5311ac1 0x3bd41364a1b839a))) (q (q (w 0x14060da85009deb 0x41167548c671e79 0x96a823cc3d0885 0x13843864f699ed2) (w 0xf2c509504989be 0x2b4a1e5c4410886 0xcb2509cab309ea 0x258c49c8eb19d62)) (q (w 0xd2446686b51232 0x19d433c88871066 0x6408a8034a097 0xf742d2844303fe) (w 0x16d41d3857f0cd6 0x2efc4bc40198a0a 0x4561698de0806b 0xe9e5e2899d03b5)))) (q (q (q (w 0xf7644585390fd1 0x1f6a5e2ce931011 0x2b763eb87e315ba 0x3a4e43781391065) (w 0x9527c6cf8d107d 0x215c1c7425584ea 0x39da42bc30f181e 0x4a40bf504d9236)) (q (w 0x1546c2417f9cee 0x8926c2c0831526 0x235c6fa8ceb043e 0xc246ff80071b0a) (w 0x8960e781cd0106 0xff21e8c3d108d9 0x16fa6c2c6710cde 0x19940e6904f87ae))) (q (q (w 0x6ac52550519522 0x33fe17e8cfe9497 0x414e43e8d0710b1 0x415627a8eab01fd) (w 0x415e72b85b71f85 0x41663d083592059 0xba410383330711 0xd64702505b9afa)) (q (w 0x2b9c07f8aa90f42 0x22c3398e21174e 0x74470f8355199a 0xa8c1528aed20b6) (w 0x22e174801f0536 0x19f42668e53174d 0x2cbc08780ff0ce6 0xa940e88e1f199a)))))))) (q (q (q (q (q (q (q (w 0x7c176829b0546 0x16921acc08b05d2 0x39642db830d1c6a 0x415482c430d8396) (w 0xba414d867318ce 0x7c0458359061a 0x22e15282a305da 0x22c13f8d6320ad)) (q (w 0xba414d82a506b2 0xa6c17490568117 0xa947e1430d854a 0xe9e03d83a706b3) (w 0x181c554cef70f5d 0x1e7c0be86b9132a 0x9bc3da8d510b52 0x1ac06385e5208a))) (q (q (w 0x2e9e03b88d500f6 0x16fc1cb83d71e95 0x333614d82a51cae 0x35541334d5185d2) (w 0xe9c5d38d511e97 0xbb4174829b054a 0xe9e03b808b043e 0x2e9e14d8faf1e95)) (q (w 0x199c77e8a711c81 0x7446668e3309ea 0xba45d3829b054a 0xe9c18682ed043e) (w 0x180c4b7430d80f6 0x3ec73643a78eee 0x3e324b7c2a517a6 0x3d9c3e587ff0332)))) (q (q (q (w 0xdec4888ec694e3 0x20145f488089223 0x28225d3c8030ff2 0xcc41c44be984ea) (w 0x2b22198c94704ca 0x20243eb85390f0a 0x180a564c7fd100a 0x354640288090f0a)) (q (w 0x38ce0ab8c5917ed 0x3d2e5c88b9901fd 0xa9433990451f85 0x220a7b3c29b05d2) (w 0x3e3c7204f8d95c2 0x15dc4c94f8f9dfa 0x27cc43c4faf8886 0x3e41528e6c93e7))) (q (q (w 0x415e1a78a7ea08b 0x25bc10f897906b1 0x4164339830ca0b3 0x12ac249505992de) (w 0x416682c87a0a0b7 0x25e413282071999 0xa6c1528e57061a 0x87c7b382ed05d2)) (q (w 0x3fdc2c0430d92de 0x320c0b880611e96 0x260a82ec007028a 0x41740c98eab0a12) (w 0x260e0c885bd041a 0x390477e889f0b01 0x41740c98eab0a12 0x395c4c18ccd0b6a))))) (q (q (q (q (w 0xa6c15182a50ce6 0xe2c7b3904512de 0xe2c46a82e90322 0x227e17490450322) (w 0x201444383fb10dd 0x21dc1fd88689307 0x41764c18c410ffe 0x1d44028c410ffd)) (q (w 0x38b4442505da0ba 0x40b45e488891fce 0x81c2d38ccc9113 0xa9472b8f6705da) (w 0x93a716c29b05d2 0x22247ca424f843a 0x93c0e885b71113 0x267421184211c5a))) (q (q (w 0x14ac77e86671e96 0x41144b780070546 0xa6c1748e57113e 0xa94339858d1ece) (w 0x44c25980c28843 0x3e3c0b981710cce 0x220a089c29b0546 0x199c255842389a2)) (q (w 0x44c0308f4b0736 0x108482282a3028a 0x1c2de85b7076e 0xa943398e5712de) (w 0x108a716c2e90536 0x265c4448e2118ce 0x16f41db8e2d0cfe 0x227c4b780070b6e)))) (q (q (q (w 0xa6c1748e571ece 0x2612211c2a50ce6 0x2b22250cf170942 0x210a2dec7ff13aa) (w 0x9d4740875f0712 0x41744c18af104de 0x5e2250c0750942 0x21640958a9511fe)) (q (w 0x16f4250884d0fbe 0x199c33f8637132e 0x16a4063839d133a 0x3bcc7bd44a18b4e) (w 0x395c25080ff1c0a 0x44a250c0070b1a 0x3334250814500be 0xa94210842303a2))) (q (q (w 0x25bc176829b0546 0x416417490451ece 0x17e33e8673113e 0xdea089cc6720a9) (w 0x180c0a2c8451e2a 0x1ae444c89950df2 0x20e40ca878a8843 0x1084784885510b2)) (q (w 0x216433e8f54832b 0x3cec41c44219e12 0x108e42a87df10b2 0x178c22786d50429) (w 0x1ee411986070bba 0x108c03a8eb5028a 0x1ae444c89950df2 0x31c19281950842)))))) (q (q (q (q (q (w 0x9d442441458076 0x342442a4195911e 0x16a459281448843 0x51600381131cae) (w 0x25b407f8ff71565 0x39041cc8efd1ece 0x411402f81130cce 0xa8c14d896f000e)) (q (w 0x1e12211c2e9054a 0xd3c13a878b0cfa 0x20143fb87d71012 0x227c7b39059028a) (w 0x44c3338e41092e 0x25bc003904500be 0xba415282a30536 0x199c72089750846))) (q (q (w 0xa6c15182a50226 0x3d9c4b7800705d2 0x17e339805f208a 0x44e619905b0ccd) (w 0x199a0a2c4ff1e8d 0xccc02f4423a0aa 0x38fc77e857a80bf 0x1c15188d50846)) (q (w 0xba44b78191208a 0x19cc42b44978ce6 0x125e0c884970943 0x330c50683f90b19) (w 0x1e840828e048b7b 0x33342de80ff12da 0x395c1998389040e 0x17c7b38007054a)))) (q (q (q (w 0x25bc822808b0662 0xa8c14d82e905da 0x13341dc408b8ce6 0xcc620f843e820b) (w 0x201c2ed89bb074d 0x16dc66188d11076 0x3f0c592806b0b52 0x125c4b782ed0666)) (q (w 0x1e8414d82e91cae 0xa942c690450116 0x19cc186805f0cfa 0x16f4736408b9ece) (w 0x25bc176808b06b2 0x395a02fc2a500be 0x2a02045c3110b76 0xc4404582f517b2))) (q (q (w 0x17c14d82a503a2 0xa6e78c88628117 0x1ec0358ef717fd 0x12fc21842a59476) (w 0x7f459c8d9a86b3 0x31ac48d8a36874f 0x21743f287ff10d2 0x1f9224bc82d0f96)) (q (w 0x21dc43e884f02c6 0x58e4cb882d10d2 0x65413a85dd1085 0x2cfa0cac6070c02) (w 0x244c44c812b206e 0x178e37c879f097f 0x1a2c11e84a516e9 0x5840af8d7118f6))))) (q (q (q (q (w 0x4ac25f86ab0f1a 0x7dc29c864f0f3e 0x1806536834f06f6 0x1f0c067802f0211) (w 0x2b3c17c831309ba 0x210c2ee88451d52 0x1dec3bc86bf0cea 0x129416086370c7a)) (q (w 0x1a2c344823d0822 0x4ac29c816102be 0xd2433c8824805f 0x1aa4355878d005e) (w 0x20443fb8841097e 0x3bcc32b85e30c02 0x5ea017c6530c9e 0x3b62000c1390002))) (q (q (w 0xf0c0fd41099d66 0xb067da87a4847b 0x2ef2208c3091eb1 0xc2414f8643169a) (w 0x12fe32d8b4c894b 0x178e18985090cd5 0x34440038bbf1a39 0x16fc7ad460183c6)) (q (w 0xe3c6bf8283128e 0x15dc65446a9861e 0x15cc0db8a63194a 0x3bcc2828a270d52) (w 0x15ce25d865319f2 0x6dc344853914c5 0x18dc5c0838f0676 0x15cc5de8aed128e)))) (q (q (q (w 0x12ec67c830f1de6 0x1b9c34445739272 0x14e405b8e77167e 0x12ec1928a63194a) (w 0x1ab4329864f0cae 0x1ad449c89631232 0x1a9a05bc13914c2 0xe2c1c7833b1262)) (q (w 0x24642b980b7036e 0x25b43e68a610d6a 0x4e467c8325061e 0x12ec3298f4910ea) (w 0x131c1cf83ea8ae7 0x1c3434384e50b86 0x146429a85370c7a 0x1df4001847505be))) (q (q (w 0x8b434e86e10e36 0x2eac5d78c8703ee 0x258c49c872f0df2 0x298435a86b71132) (w 0x4e43278657019e 0x7dc4a040038686 0x1a1c5d58baf1fae 0x1ad444c89390df2)) (q (w 0x2282116c3430cae 0x3aac31b822d1192 0xcb400187cd0626 0x21d409c84bb19f2) (w 0x15cc42083431e92 0x1ba2116c2930ca6 0xacc18182990dc6 0x2eac5d780d503ee))))))) (q (q (q (q (q (q (w 0x24ec37c88a114c2 0x195c11686f10dd6 0x15cc42081390c9e 0xf1c386422d8ca6) (w 0x1604002802d088e 0x14dc02085a90246 0x178c284852b0a6a 0x1f3417c82df0a32)) (q (w 0x35426080d90986 0x29845d580c7098a 0x1cec37c88cd1142 0x1bc437589191276) (w 0x4e467c822d0656 0xd0c25d8f4910ea 0xb632985731082 0x246419680030655))) (q (q (w 0x6d43e68a610d6a 0xbc1a18a63005a 0x3d2443a85731082 0x194c40084bb0272) (w 0x2644231850c8007 0x3aa479e8a790962 0x23f4054818c805b 0x88c4bc402f8106)) (q (w 0x20c07c89c51bea 0x33bc25888be8083 0x1c7db40d58cca 0x89406a8d7c81b3) (w 0xc3c6ff80070106 0x43c71a8fae81ab 0x2f3c0468cea8447 0x78c13082231afa)))) (q (q (q (w 0x78c3d0422d804a 0xc0e00f89be8533 0xbd41788e1f1b39 0x365c3128a80873f) (w 0x32e40ec82c903a2 0xc3c17a82f11bd2 0x6140bf87f8878f 0xa4c176826500d6)) (q (w 0x22c43fc417f818e 0x212c35e80f90cee 0x18dc34386530f2e 0x3d540bf8e8b1bc2) (w 0x214419d82410cea 0x2a4442c87df0322 0x39241c785e50712 0xc3c0e7827b1b2e))) (q (q (w 0x5fe41383c7018e 0x21440e886431791 0xc3c0f181d91bc2 0x3b94427426582fe) (w 0x21340c28e3f0ff2 0x37ac33d897917d6 0xf5c2df85a70b1a 0x13744ce86650322)) (q (w 0x1da472182c9181e 0xc3c13f894716ae 0xfae74580ab018e 0x3bdc01e86771099) (w 0x6a40db87f9109e 0x644413885906e2 0xe243b48fa30cda 0x5fc13283eb071e))))) (q (q (q (q (w 0xf1c063830f104e 0x7440ec8b8e82ff 0xfae6c887fa84cb 0x38544338ced10c1) (w 0xfac45886b51272 0xbb40c880c7061e 0x3e6c001888487d7 0xfac25d80038ca6)) (q (w 0x14e482543eb8322 0x21bc78b87eb111e 0x20a223ac677100a 0x20bc006865301e6) (w 0x378431b847507d6 0x99c4a4806b00f6 0x99472482410ee6 0x19b433b8589094a))) (q (q (w 0x6446a985e50cea 0xc3c1c4833b071e 0x1a3c1698a9084cf 0xe241338fa31bc2) (w 0x352133c30f0bca 0x33bc45f40d581f2 0x30421f5cceb1afa 0x88c6be822d12b6)) (q (w 0x303c06a83eb1c96 0x98454882d30c92 0xbb40f18de104ba 0x35613f830f004a) (w 0x88c60181b11c19 0x3ebc01383ad001a 0xc0c1f5c10f04da 0xb24332905107ae)))) (q (q (q (w 0x366c0558c0f1c86 0xc3c06a8e8b1f46 0x9c04180fe81ab 0x16fc2d38cc307d6) (w 0x390c5d9810f07ae 0x3e8c6cd80ab181e 0x19bc2c6830f1d16 0xc0c65b8de08607)) (q (w 0x35613f830f01aa 0x3a2c6f08643128d 0x9fc13d80d516ae 0xc3c1e3817f04ce) (w 0x166c1118d7c81ab 0xfcc02d84450302 0x16e012800d0736 0x5fe22284130885))) (q (q (w 0x1ecc3d68ca30f39 0x1ad448c87a50f72 0x14340db8bc51e8a 0x37c0bf859b1afa) (w 0xe6c02d80f301de 0x31c32086211726 0x19dc33686750322 0x19942cc8b4c80b7)) (q (w 0xc3c33b805b15da 0x3eba02dc2ed0f42 0xc3c57686650b36 0x12c47f88e6c8447) (w 0xc0e5738e6c84cf 0x166c0bf839b0956 0x88c1338d7d0b6a 0x9141238c0f00b6)))))) (q (q (q (q (q (w 0x1a9c0fe89b303a2 0xc0a133c2ed061e 0x5fc1cd84ab0c82 0x35f457685b50b36) (w 0x88c02d864a8607 0x92c1b2824109fe 0x77c0e883030712 0x1ebc1878267071e)) (q (w 0xdc202dc7a106c2 0x72c347824b9c9e 0xe2402d8ab51aba 0xd841878267071e) (w 0x2cba02dc2ed0f42 0x7341878dab0446 0x9402d81cd03d6 0xe3c0e5824a80b7))) (q (q (w 0x1dc455a8d5d0d1e 0x1e841b0830f1f82 0x2b9a111c2ed004a 0x108c75c89271ae6) (w 0x14c3d7896d1c7e 0x2cbc0c280850016 0x92e012830f03be 0x3f046ae82d30445)) (q (w 0x1e841b0830f0496 0x2a2202dc05b05da 0x9c45f4223a09a 0x2bb421184ff1bb6) (w 0x317c0d882679316 0x16c74580ab061e 0xc3c13343898f42 0x81c52742678156)))) (q (q (q (w 0x303c1c78b2f1f46 0xc3c02d8e8b0712 0xe2633b87ac80b7 0x1ecc3ce81190a72) (w 0x4663d28cd30f6a 0xca419586091005 0xf1e73a86d91232 0x4660db81b10231)) (q (w 0x4641c781fd0efd 0x35ac26a41198f72 0x31ac43343d789ea 0xf1c1a487d51012) (w 0x39d436e893b0f3a 0x6440db81b10f4a 0x25b45c08c0f04de 0x3f340428302878f))) (q (q (w 0x2e4c3408a310a52 0x2c05980af11d2 0xab4540858d0012 0x1e841e382c50232) (w 0xbc414982f503a6 0x46602d83d7061e 0xc0e0db8367181d 0x46402d83d716e5)) (q (w 0x19d41eb8e6c8233 0xd843d7805b0232 0x16e06a87a90f42 0x88a06ac1b11c7d) (w 0x3a2c17a8293018e 0x4543b44119861e 0x356c7454115965e 0xf1e14f8eb71eb6))))) (q (q (q (q (w 0x40c40c281050885 0xc143b4838a820b 0xc14571838e860b 0x194c07c885c87d7) (w 0x9341b188751c2e 0xa143178b8118ba 0x3aa41b081d1055a 0x262c576810f061e)) (q (w 0x99c3d744138156 0xa7c5c0860b020a 0x16e41f584130ed2 0x262c7548aed0cca) (w 0xc3c74582f50156 0x388a082c05b06c2 0xb245ce8ea90c16 0xc3c176829d053e))) (q (q (w 0x3fc266897084cf 0x304c66f850c87d7 0x341f5818501f2 0xfae4ef810f01aa) (w 0x21422085cf182d 0x2ba41f5800b01de 0x1c24754864913be 0xbc43538c29004a)) (q (w 0x2ad2133c30f04ce 0x2e0416282d31d52 0x406a133c30f04ce 0x376c33a867708b2) (w 0x9345fd8cf30c22 0x2e040e88fd31de2 0xe3a1f5cae3061e 0xfac1338c0f1b4a)))) (q (q (q (w 0x3d843ce4267861e 0x96436e893b07d7 0x1e8413381048827 0x2eec568410580b6) (w 0xd24439426783d6 0x258c195851715ba 0x398c73486b51232 0x5f41f58e708987)) (q (w 0x311c33a8da887d7 0x41602d8105050e 0x24cc35e8e690615 0x16c060810489cb) (w 0x369457141058f52 0xc3c4838c0f071e 0xb7c30e8ec68a2f 0x258c49c832b0a33))) (q (q (w 0x233409c86b51232 0x365c6e445738a62 0xbc41128ddc8c13 0x24416582d306be) (w 0xc3c2f2838f108e 0x19044ef42258506 0x2a4090461d8d02 0x1a4429484b914a6)) (q (w 0x187433b8e210c96 0x10dc6ac8b9915da 0x184470b83db08b2 0x1dcc12689490102) (w 0x8940e88e490482 0xe3c2f288470c12 0x30da054c283061e 0x7340e582650cea))))))))) (q (q (q (q (q (q (q (q (w 0x992054c2830152 0xa0c0e689cd0bd6 0x18442f68dcc844b 0x12fc34043db88be) (w 0xf6c2c48cf515da 0x18240e8809105a6 0x6dc308824d044a 0x1794054845f1daa)) (q (w 0x1ea41878847071e 0x16e02d81050506 0x2dac66640a98ce6 0xc3c5c08fc117da) (w 0xbbc1008cfc820b 0xd54199835303a2 0x231a112c679061e 0x92c72383390b36))) (q (q (w 0xa2c0e7823f19fa 0xc3c17782f103ce 0x92e5c08b6b020a 0x44c2cd84db1c05) (w 0x17c1518f2905ea 0x21ec11281050496 0xd8442786790cfe 0x16c054830f0f42)) (q (w 0x6041168f94844b 0x97433f8e470672 0xd4c6e583c70c92 0x7646f081e303a2) (w 0x387c1cf808b05de 0x2a418784a1044a 0x34b45e740a980b6 0x391c06a811301fe)))) (q (q (q (w 0x191c324825d0cfe 0x7441a98dcb078e 0x7646f081e103c6 0xe7c0d8805f05de) (w 0xc3c250896d1c3e 0x8962cd8ad88303 0x1344696805f05de 0x44c3358aed1cf6)) (q (w 0x19cc1878f2509ea 0x16c0548e6d0cfe 0x8b602f82f48153 0x2a2125c30f1d16) (w 0x16a054c05b0cf2 0x43c4b5425d8cf2 0x3aa462b8be101aa 0x1a9c2c68c270e12))) (q (q (w 0xd4c6e5867d108e 0xbc412e8c3703a2 0x92c70c808b1c5e 0x16c18784a10182) (w 0x138c15e405b8152 0x1e9c3cd87b90f3a 0xbba054c7ab0f5e 0x16ec309422d845a)) (q (w 0xaf60f087a084bb 0xf6e2148b91203d 0x99a21bc2751ee5 0x7b43d344bf83ba) (w 0x14a61cc8ba483db 0x346a00cc45b0031 0x2465a45eb8012 0x187610c8efa8c13))))) (q (q (q (q (w 0x1d8231ec1b11d05 0xe541d546478a72 0x192627f8d748757 0x2ab2325c19919fd) (w 0x5dc5ee468f9642 0x1aa61cb8fea8d23 0x2d7a355c0091181 0x1c2453e46ad89fa)) (q (w 0x1b5600389708d7f 0x2a2a370c0831479 0x1b2c20946e39faa 0x1b9e0e78bda8827) (w 0x3b6a374ca1110c9 0x3cc3c3471b8612 0x1b8e1d686e28e5f 0x375a3afc0ed1ddd))) (q (q (w 0x14c42e2427f84fe 0x1d8626e8db88b8b 0x249a3bcc5af17e1 0x3fc4655477d9126) (w 0x330c5df83ad000e 0x189c268477f998a 0x1e2e0db857a8f0f 0x216a14ac2950fe9)) (q (w 0xe8669c84310742 0x401a3ebc0cf0f91 0x111c36c857d12c6 0x12da403c90b11a6) (w 0xc3c1d34857808e 0x7643d043a7839a 0x16dc2ae8e5090f7 0xe9e1d38889861e)))) (q (q (q (w 0x2d3a112c3cd0449 0x25346cd82250ce2 0x51427a866b1f2e 0x19b46cd4145861e) (w 0x22c66e3830f113f 0x365c0e8866d03e1 0x73c44f48c1861e 0x394a44fc24b061e)) (q (w 0x313c38d829f133a 0x3a2c02d8429039a 0x742463c30f05ea 0xc3c1c78245022a) (w 0x2b147c04115981e 0x3a2c10386650c52 0xc3c1c781fd16d6 0x45608a879509ea))) (q (q (w 0x1f9c44282231001 0x234627a8f809193 0x2f3c2df83c70fd9 0x16c2148d8707a6) (w 0x23223f6c30f0cd6 0x2f22067c7cd019e 0x2acc56c8d4b1cfa 0x1e743dc87ab0232)) (q (w 0x3cc43d8830f0cd6 0x6440db88d10fda 0x4540d8879f022a 0x17544e747ed8f4a) (w 0xb7a2eacbeb0b4e 0x1eb43db8539166a 0x1b6c7b4867b0cea 0x3c4c7b0873d0d72)))))) (q (q (q (q (q (w 0x74c0f187a119e2 0x1ee43cf81290232 0x10a43f6879d0f4a 0x6dc0d8819100b6) (w 0x4a633e8119822a 0x1ecc78e867f0f59 0x33c409487b900b6 0x10a43ce879f0f42)) (q (w 0x6dc0d8819100b6 0x46411681e3022a 0xdbc6324115861e 0x4640c081048253) (w 0x19e46af4105822a 0x45408283530303 0x4161878119045a 0x2f0c08ac4f51105))) (q (q (w 0x22c40e88fb90402 0x2e046e38d6306ca 0x370a08cc105061e 0xe9c38d81d11b2e) (w 0x19cc16fc30f15ae 0x41208cc1050232 0x3cb43fd436f8ce6 0x6c43d28cf10826)) (q (w 0x9bc181896d0852 0xdbc3d08105028a 0xc3c0e98b2f00b6 0x516082836f074e) (w 0xe9c0a2889f0515 0x231a0a2c10506de 0x365c0f181d10cde 0xdbc1d381450607)))) (q (q (q (w 0x51608c8105061e 0x358c1b2888903a1 0x4640a28b811b8e 0x3b44082c30f020a) (w 0x371c6b188c10233 0xc3c1814145861e 0x3b440a282df074e 0x17520a2c673020a)) (q (w 0x92c5728ddb004e 0xc3c0f18e4d1972 0x262c8288e4285bf 0x51433a8d53128e) (w 0x2ac125811905be 0xc0e1878e8b05ea 0xb24721904f0cc9 0x5141878a9103e2))) (q (q (w 0x92c745811905be 0x251c4e48b8083e3 0x92c1878ddb0606 0x46416f81f1078e) (w 0x3a2c17a80ab001a 0x1c741d040ab861e 0x7c66b084510e82 0x1f2c42e80b710d1)) (q (w 0x3cc0f8887d105a 0x3423a903d01be 0x19dc4cb82f1030a 0x9946af8e490c4a) (w 0xe3c09482d30322 0x51403582611702 0x7840ec805b0852 0xb7c18780ab1aba))))) (q (q (q (q (w 0x2e0205bc119020a 0xf1c0e8827b0ee6 0x46416f80ab03b2 0x392c44140b7816e) (w 0x2dc540800d01bf 0x78416f830f028a 0x37a05bc1190156 0x2dc33a81451502)) (q (w 0x46418782df0156 0x46405581e1001a 0x28146c18d5c8157 0x10a407c82f105ea) (w 0x2ac003830f00b6 0xd846858874816f 0x6a409e86c70f42 0x37e05b80ab020a))) (q (q (w 0x7c641786531051 0x19d44868b831f39 0x7c44418d0114c6 0x16c21481451dee) (w 0x37c08287af016e 0x37e08287ae816f 0xbc45028d831bd1 0x1c187805b0852)) (q (w 0x19dc5e441f18156 0x1eaa181c7b105bf 0xf478f80c703e2 0x1ee418187ad1dd6) (w 0x1e8402d84291dee 0x7c60a280df06c2 0x2e9c40185930071 0x2f2438e89950cea)))) (q (q (q (w 0x1ff42b687410e8a 0x51402d8429038a 0x71416f8800838b 0x3bdc05b81f11002) (w 0x1e9402d842901be 0x16a462087ae816f 0x6f44cb810f0cd6 0x4a4722826f0cfe)) (q (w 0xe7c70f81d903a2 0x51408c821f0f6a 0x414250805b0156 0x37e18780b7045a) (w 0x76419c83830251 0x5144aa821f061a 0x534250830f045a 0x36ac0c041c58156))) (q (q (w 0x8b46ae80df038a 0x2de0a2830f016e 0x9840fe82d30571 0x37e0038d5d0ee2) (w 0x37c18289471da1 0x2dc0c88c0f071e 0x2de0558105061e 0x1ebc62082a51009)) (q (w 0x3d2c02384270a56 0x17342e989fd1476 0x26742d485a70b1a 0x11a472186650322) (w 0x251c4c58b57181e 0x3b84137827b06fe 0xbd406381190bca 0x16c2148e8b0496))))))) (q (q (q (q (q (q (w 0x2c0038105061e 0x3b42055c0b70156 0x41405b80ab03c6 0x17ec35386148157) (w 0xc3c1ca8e3d17c2 0x269205bc0ab0182 0x3e43ff8e8f04de 0x199425880b70a1a)) (q (w 0x94435f8bfb021e 0x74c33e8e2f00b6 0x31c2508191045a 0x30470c808b05e2) (w 0x211a05bc30f0156 0xc3c11680ab1942 0x1e841b080b681bf 0x3bc43bc40b781be))) (q (q (w 0x10444ce8a18820b 0xbc43538c290e12 0x744187805b0852 0x43e0558285050e) (w 0x2ac142828716ad 0x184465685d88233 0x7442dc85ef0436 0x30402d84291cae)) (q (w 0x179433a858b188e 0x317c3d080ab0506 0xa9c6914145861e 0x3e020c0c00d0166) (w 0x276c23581bd0d5a 0x39243b9824d0c22 0x211c02d84290396 0x1e8414185e5071e)))) (q (q (q (w 0x6f6055830f18be 0x7161698ddd05e1 0x211c06083710122 0x317c3d08283071e) (w 0x6f4055830f016e 0xd7c13f81d083e3 0x16c2148ddb03e2 0x2ac62f87a1108e)) (q (w 0x7120f8c1bd061e 0x26340e8809106be 0xe3c42381bd03e2 0x2ac62f87a10506) (w 0x17ec30841bd861e 0x14341cc846b0ba2 0xbc42dc8aed01f2 0x74404882cb05a6))) (q (q (w 0x16c21482690ee6 0x6a44ee81ad108e 0x1e84141838f037a 0xc3c06080b718be) (w 0x15840c041ad8156 0x18445aa8cad08ca 0x2440e88145049a 0x6140c1807705e2)) (q (w 0x6a44ee81ad1bb6 0xa0c423838f037a 0x10a405b8c5f0f42 0x2ac060830f00b6) (w 0x118c3208aec816f 0x74412686110aee 0x211c05b8091055a 0x2ac141838f01be))))) (q (q (q (q (w 0x11845fc4091861e 0x35407f8a1315c2 0x21c005809105e2 0xe3c2f281b104fe) (w 0x16c21482831896 0x376c05b896d0156 0x145c0554091861e 0x30a4657810e81ab)) (q (w 0xa0c05b830f0d4e 0x45472140df8156 0xa140e882ed1b1a 0x46405580b7050e) (w 0xf5c441410f81be 0xb24087808b1d52 0xa1c0e880df0232 0x2dc18780c1050a))) (q (q (w 0x24464540df8156 0x37c5c082410156 0xfac32987fa821f 0x3ab419541159bf6) (w 0x33c41741199052 0x246467b81190ca6 0x10a467881150d6a 0x16c1b8810f0f42)) (q (w 0x6dc0c8896d0182 0x2ac05b80d50362 0x2e0416282930676 0x386404540cf81be) (w 0x33a045c0ab0182 0x10a430a85b91426 0x22c1b8824d00b6 0x2e0406082c5036e)))) (q (q (q (w 0x2ac05b80d501be 0x15dc4c58aec80b7 0x27746e182a700b6 0x22c1b8810f061e) (w 0x2e0406082c5036e 0x2ac05b80d501be 0xb1404583711de2 0x3540db80ab0182)) (q (w 0x16e06f8b81016e 0x2ac6be85770c25 0x22e06f80b701aa 0x15dc00585d10451) (w 0xb4c1348aed0846 0x2fec09481d10122 0x6c4055808b0b76 0x37c5c080b701aa))) (q (q (w 0x16c17882ef004a 0x43c55a408b861e 0x16c082808b0396 0x2ac06080df1702) (w 0xc417405b861e 0x14c43e4408b8ca6 0x15bc2b684e31f32 0x3dc441640918976)) (q (w 0x2de4bd85148157 0x33e3e480cd102d 0x20da06acf5702dd 0x20244458873180e) (w 0x11a421340df90b2 0x1ee457587ac820b 0x3bdc087c7a50f4e 0x213409c8826822b)))))) (q (q (q (q (q (w 0x4e470441198ff2 0x39a4692817a8253 0x6060fe8abc828b 0xffa08ac1150f5d) (w 0x2c04341ad80a6 0x362443941bd8012 0x21644479053038b 0x87e4b1812883e3)) (q (w 0x1eba114c05b1e35 0xbf470d42419a0e 0x33c3e4883d02fa 0x66a125c8171056) (w 0x20e43e2819b8686 0x4664098119104e 0x1f52126c8a7127d 0x216213fc8230c96))) (q (q (w 0x1d442a42858a62 0x66c41f4287900a 0xa16142884c8337 0x3e82152ce0f1079) (w 0xb4e303860308a2 0x15e216fc3431541 0x3e1464a801918a2 0xc162d7845f0a52)) (q (w 0xc36257889318a5 0x1eba187c2750f41 0x114441c41a38346 0x289c335435f908a) (w 0xd96228883286c3 0x2d1212ec28104b9 0x113474d436f8bda 0x1a6a1b8c56b0ade)))) (q (q (q (w 0x7dc3458c7b0472 0x8da0fbc37b06f2 0x3f6c50b42378782 0x1a2a11cc3a513be) (w 0x196c31a437f8f02 0xe3e3e38ed28707 0x18d21cfc05d0d01 0x30541538f410cbe)) (q (w 0xe8624582350b12 0xe9e2d7830d1741 0x1794726829f1aad 0xf5e1898eaa878f) (w 0xfae1e9860b0b7d 0x33c427287251f91 0x2b7c13d87a10f4a 0x644223826f0f16))) (q (q (w 0xfaa1ffc5790af6 0x3d942f183132066 0xa340e581cf0376 0x11362468f8c8827) (w 0x11340f18fff11d9 0xe6422b83950b1a 0x2a8a230c28d039e 0x8c1da81bd20b6)) (q (w 0x39b223ac5a704da 0xfac23a8c9d169e 0x104c0da84611b26 0xe542c6823f0396) (w 0x104e14684570732 0xfac32e8e5d0c01 0x23b422644618396 0xa342098f6508c2))))) (q (q (q (q (w 0x15ec2c686710ce6 0x19b43498399072a 0x924337857908ae 0x242c3fe4413848a) (w 0x1ea44c387a51006 0x2d3c2d380d103a6 0x1e841ce83eb19e2 0x6e413d83ff0cd6)) (q (w 0x104c02d838515be 0x72c137839908ae 0x19bc2c686710ce6 0x15ec0c884470cda) (w 0xf4c5fe40d18af2 0xe163368f6484f7 0x19241cd8b6f1105 0xe1402d828d11da))) (q (q (w 0x19c434980d104f6 0x15e4336866f0b1a 0x1922068c2450492 0x15e40688d670c16) (w 0x3cb45a787aa81a3 0x19b42a88555079a 0x198a124c0d10a8e 0x34606882490d1a)) (q (w 0x9263ef83411071 0x3d8a13dc21310a5 0x16c3d1434180b6 0x1f2417e883c870b) (w 0xffe34f860487d7 0x37f2209c2750c09 0x14c61a444d89ba 0x118645c89270886)))) (q (q (q (w 0x15aa23ac1990f35 0x2c2211bc56d046e 0xdec1188093056e 0x1c040b0815f06f2) (w 0x19dc02e40938d62 0x5860048d2882bf 0x2e8a118c1a90f39 0x16c72d42b78c2e)) (q (w 0x12c63288fb28943 0x2bfa272c05b0f46 0x10b422386110bb6 0xa0c390826900d6) (w 0x35b43d087b50e72 0x4bc10782130e9e 0x13943d286470692 0x1e6a272c53907c6))) (q (q (w 0x24c0cf81a307ae 0x24e3d3815d05ae 0x3c6c16c83771ac9 0x18dc30d80930f46) (w 0x1a8c3c6874d0d12 0x1cf448987b50e02 0x2bfc6b6874f0bb6 0x14e41f18647025e)) (q (w 0x24e27287a7069e 0xd0c0aec66d0f71 0x1eaa0cfc05b0f4e 0x19e43d2434f8582) (w 0x107453c419f833e 0x13c426a43779aca 0x1d413f441d88fa 0x9fe40488591092)))))))) (q (q (q (q (q (q (w 0x2aa278c5b315c5 0x32fa055c37d11b2 0x320c51145178426 0x151e54989d88a53) (w 0xaba2a8cb430019 0x15866708d6503fa 0x3af22bbc45f1649 0xc4c74e458b841a)) (q (w 0x664280879a8b27 0xfe464641998f4e 0x173661a83ad0b73 0xa9633b866d0549) (w 0x29c22e8c05b0f4d 0x174e02d81911a7e 0x17564228b251411 0x39b22ecc0f52041))) (q (q (w 0x17d41fe45e38cf2 0x17960038aa50c22 0x2f5a2f7c2f90459 0x82e17a82f70416) (w 0x1c2f18d1d03a1 0x125a2fac08103c2 0x17ee4cb8cd7129e 0x12dc637833100d1)) (q (w 0x27941b5815b0152 0x37dc634855d037e 0x17d410382031d2e 0x273c68e800900b6) (w 0x9ac13780070bc6 0x3e9a034c08103c2 0xb243b4805b1dfe 0x27940ad82ef058e)))) (q (q (q (w 0x2040f089cf18d2 0x2403483091bee 0x1ef2054c5e3000e 0x1f842718abf0446) (w 0x335c2fd84971f32 0x9bc3d585d10152 0x246fb85d304d6 0xbbc14982f5018e)) (q (w 0x1a41848c6913ca 0x1c0f085e3139e 0x2044e7866f0102 0x164c00381e10bc6) (w 0x1054552406983c2 0xe00187aa8153 0x2354045c08b0f55 0x2a620d80a88447))) (q (q (w 0x38f433384b90735 0x99c0bf8b990242 0x84034831301d2 0x6c01481dd03ce) (w 0xfc442401b8b26 0x2982074c875105e 0x4d453041218262 0x1f444198805190e)) (q (w 0x7762d78c30826b 0x20243ea812118f9 0x2dcc6df8bab067a 0x9cc138813503ba) (w 0x3c3b2837d06f2 0x1e842f187ab0ba2 0x36fa090c01b00d2 0x9c413a813503ba))))) (q (q (q (q (w 0x111c4cd400f801e 0x16a44198c2d026b 0x194c4178c3103ba 0xc040be806b001e) (w 0x20b455f8e710fea 0x178c3d585d10f82 0x48400d80690f42 0x4860ee87b4801f)) (q (w 0x201443c8b9b0fa1 0x9ce01f87b884e3 0x1632163c6771cd9 0xb2656686770cf6) (w 0x296c5b286e31fa1 0x2bda198c1e7000e 0x6c286839908da 0xcc461885b50762))) (q (q (w 0x1eca24bc1dd0592 0x1be4630879914ee 0xcec1bd89c30242 0x30c1b9866d02e6) (w 0x37a417987a1053e 0x56c2e88acd0b06 0x13fc16483310bc6 0x25cc0dd81910152)) (q (w 0x774330853f00b6 0x196c1eb8009000e 0x10641ef899b00d6 0x125c5138c59154a) (w 0x30c41d881e71a2a 0x125c62c899b003e 0x125e1d881e71a2a 0x3c5d7809110f9)))) (q (q (q (w 0x1dd438086bd1202 0x16a413a86070eee 0x1e843d585d11862 0x6c02d8a7100d2) (w 0x9c2007c2c90662 0x3c40289f31d26 0x1c29f894d14e2 0x178c3d5805b0012)) (q (w 0xb24198801b092e 0xbe459e400f83ba 0x174c61885a9001e 0x1e842e882750036) (w 0x3e164833100d2 0x79c17786290ccd 0x3a138c497159a 0x84c7384135826a))) (q (q (w 0x95c185817d0f66 0x2264454813500d6 0x9c417c87650df2 0x9d4007844719d2) (w 0x79c68a85d10bc6 0x174c03487a10762 0x48416483310036 0x15e40548af6801f)) (q (w 0x64459e81208153 0xdcc03385530af6 0xbe4040822b051a 0x19b41fe8667088a) (w 0x111c0ab84570c82 0x3c5de81d10152 0x79c02d8d15092e 0x30c42d485b70762)))))) (q (q (q (q (w 0xcc42f180070ba2 0x1eac77981dd0592 0x2282007c2c90662 0x36f2033cbab1136) (w 0x13d463940a98012 0x1eac0078f308243 0x7c4e541218242 0x22141a1809a826b)) (q (w 0x9bc329890d105e 0x19b433a81d10bca 0xbe418483110c2e 0x110c0148c692062) (w 0x174400782d700fe 0x1a43d085e30f56 0x88a0eec2c70242 0xc441338b870cda))) (q (q (w 0x178c004800f00b6 0x774163812100d2 0x12fc17a41dd826a 0x1a4007813503ba) (w 0x130c3cf41dd8242 0x5b414989970f4a 0x19840ad80c305e6 0x18343368679094a)) (q (w 0x10642e98c330b12 0xf7c1f78c1b082e 0x1ac03f8021037e 0x2e4427e84f9145a) (w 0x288465e8c77154a 0x77463980fb075e 0x484007805b0012 0x11645c88c7283bb)))) (q (q (q (w 0x7760078f8103ba 0xbd2111c00f0f61 0x2f2402d810f1f72 0xbc456c8fd8821f) (w 0xdf417c810e8457 0x3c2b7874b0e02 0x137412881dd06e6 0x3ec510848718e6)) (q (w 0x2f2432986790f56 0x1fc4c9410f8446 0x31cc1d781dd0242 0x51433680d484af) (w 0x14ac133802b00d6 0x1bfc44c89010ad6 0xc441be80c30df2 0x3c00482f90612))) (q (q (w 0x32f41d781dd06e6 0x31cc27e81bf09ba 0x95c0ad812100b6 0x19e407d8a21090e) (w 0x99c11582f484cf 0x43c22382570f3e 0x31cc07d8a2109f2 0x194c5e486790f56)) (w 0x88c12881dd001e 0x1f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,76170813119897921514856480),(2,224851335921670),(7,62568663281427317858361376),(8,4612122900030191558685),(12,127008694198473),(13,8265105229153872060551),(21,64987068548196707719037063),(22,8892371092702020108440),(23,932341340871843987),(25,65289410570967669760229511),(26,8523413676186657964167),(28,12322906976431257542726),(30,309514329630138465305336471574),(31,309519165923789298674753200160),(32,8670902060383414247575),(45,1581239),(46,1094496220117393614),(47,102816619585687),(50,94568470241421),(51,309512515282083774287235506198),(52,8265105229153872240775),(69,76170813119897923394715680),(70,1089990971021189321),(72,871585958027008451779867836448),(73,4612167953620597694493),(76,132503030833198),(77,18943669410322057190275958781503733807),(79,1085466478122434606),(80,127242468005662085500534803),(81,544757696257681158551681302668),(82,544757697290793403921059741836),(84,8929061901823173116039),(85,6490925728341436600939762757861424),(89,116010826260627),(91,27808651527870649867649038),(96,16980517057),(98,534854175943384603354314457224),(103,8043600154838469697559),(104,1139534415279825069),(105,1751930493697449994),(106,5111711971772808855189187672096916),(108,1035945575932190859),(111,2810212435535938036314063761064562042285187104),(113,788217906391621767),(116,41875347376087046700575975576000913440),(130,594282553745472045276244557964),(132,1094507216106168493),(137,1089990970752565394),(138,5111761499046967536049118888984608),(139,8265118727857723678876),(140,36225641536942506632260676486966132767),(144,123708951158919),(148,104576031409769848825667615),(150,132506990534857),(152,1751932692720738310),(154,114363102060679),(162,86446239720617418101612558),(170,557139818393957665187208216715),(171,123709286916303),(173,981886983952621703),(174,1990780),(175,133605495595214),(176,8966153565948462940307),(177,5111746643766496111482519551737903),(180,7018308004812538888719964559761467),(191,113813212414094),(192,100617193595030),(201,864778000343957537),(202,7464550728467797665528642026471471),(203,3579078221848289452046),(204,8892344059007814869023),(205,4543735157975533664551676160458777),(207,16308953149),(208,117658348314654),(209,123158188490785),(214,1053962173398212751),(222,113260302065807),(226,9298212975317508284491),(227,264946673646399610962649014286),(228,222104838832168),(234,1094507216106094773),(237,127006881996969),(238,132505044181127),(242,1040455773166362759),(244,8523413684433464967302),(246,105563720744993),(248,6774948801943641015287354764525582),(251,960756330244797690802749276192),(253,3874275662227241861164),(261,8597025012095827361942),(267,102815948431406),(271,126034464707929516676702239),(272,1058448728514674830),(274,131957033328807),(275,1053939631262097546),(276,1884353),(278,102816686727334),(280,106113677910044),(282,8966158069548157690003),(283,58491792259051910611248842437237645338),(284,8892299034010014261387),(286,3874275667175044186156),(288,12323433909682220646414),(289,8744810635517526139046),(292,7600923335263932358715),(293,36225357568351565004677265996105637902),(294,64987289796530653948436616),(295,71333560175304735051579531),(297,1059696320886729280101571313679),(298,11142342363015744405542),(302,132505111224489),(303,584378731421040985658298343599),(306,70729023460508926341406892),(313,623955935902275888499130753056),(317,8634004010904221769771),(319,5111677309451561191505308756082735),(322,9298140911124588765262),(323,8855364983772758269967),(326,131954281685166),(327,15237492540627860709402),(330,3772919407976569945140582282412046),(332,127005875298350),(333,39881180549390833732995647108125417504),(336,9003105606938620502163),(338,1094480269077618752),(341,56826413423925238221193362),(343,8892371099298955641000),(344,123155503390753),(346,131955757572208),(347,1135039611745673331),(348,7121253956603356496011),(350,100616522227758),(352,712762),(355,1794262),(357,15570804917),(360,34156139261156903793066016),(361,7464550728467797728579036809797680),(362,7708226831593123118503808989888592),(367,37782916774043986778521632),(385,1884379),(386,1085496718316544207),(387,1753191),(390,1085495068377948360),(391,95665095450673),(394,106115020071065),(403,106115020087453),(404,11585037196439035723823),(411,6899870504772298784910),(416,1581171),(418,132504104542368),(423,1753146),(428,12322825909438941618190),(429,6899906541816393212058),(431,8855365002463449587776),(432,127558449987768),(434,8855274878243026100282),(436,9334975834338937225364),(438,1013397337870090382),(439,1085496716772876457),(440,123323420671523352985853984),(441,131953072807985),(442,27808651527885493341773846),(443,132506654974128),(447,37782916774041237999403034),(448,9002983989405837172888),(449,8966167082795397693618),(450,1581110),(452,1990746),(454,1085495066498539680),(455,72846267147485640811733192),(457,216059672625224),(463,76170960707363512923046074),(464,8966171580347039801491),(467,9298249016766092779720),(468,70126220951342823417389230),(469,118210990121095),(483,8966203114338980913327),(485,995414828620832910),(488,1080987070435565772),(491,134155519582361),(492,55616786528941771532173446),(493,1139543211305984204),(494,9298212941231439978587),(498,856689267197407851383156326406),(499,12765628834200420605963),(500,4317051569790614159411),(501,8043645190834743615543),(502,827043686533867342118183862342),(509,264946977058585738679398121486),(511,34156139261156903793131568),(513,73449032767654550889013386),(518,279803768429039432424491483185),(519,37480722275694266527842348),(520,1094507216105824437),(521,13577312604387119996975),(526,1094492921246458006),(528,8855365002462174257199),(529,73752776860074751944704134),(530,9298244509318241714317),(534,12322906976431257542670),(537,827016490425324027076103684110),(538,66499000698579723998519450),(539,72544183090809514660061227),(541,544759813907237043329574289551),(550,12987485177736650776608),(558,968374537145409671),(560,8523368657784785199302),(561,132506252378321),(564,131956429430990),(565,123159598211278),(569,8597223194671707512982),(570,83567246057503),(582,599232500292505204447992463560),(589,97019654687312215718232095),(591,10552217703737335218207),(592,1581143),(594,1094498968896200885),(600,1531959),(602,8855450586807208124623),(603,465519862336850895076083253388),(626,7121006221235287875613),(629,3283907800872843280408),(632,76171219020334485361557681),(633,14020498342264422498361),(640,132506251927705),(643,1013429227197423769),(645,127007083389081),(651,37782879758955350617096239),(652,517286689366230118061172669833153459150879),(653,8302021240249109840075),(655,133055739748507),(658,37782326473739374294351901),(660,1013424278790725789),(671,8523224525001234464906),(673,1085491220087267537),(674,1013431426891849943),(675,936862532618076299),(677,121510733349021),(680,968389378404638858),(682,139103322218696),(688,8892393620048824418478),(689,34156139369260889183739936),(692,27808651527886044909617183),(696,132504104460445),(697,2535585955985303143781221217329166),(698,569517707998561919610821795994),(699,8301976199303757439023),(709,15637487750),(728,9298244509318174605513),(729,9298244509318174482601),(732,1058459725174530187),(734,73148535450834849361936523),(738,571966081251154743316013768764),(739,896344759624742151614636867626),(741,13355924648408021327914),(742,71032915271017248731816070),(744,1499200),(745,8265073690760260411425),(746,911196411547329493163368251439),(748,932345738851205255),(752,9335137996366082220215),(753,1753275),(755,932341891634380939),(756,102266997989527),(757,8486470650642897944723),(759,102816619479097),(763,8486204904174586142811),(766,76171182131349388753494155),(772,8486488680436113793171),(775,69823399006950930005614726),(782,1085463729074856075),(792,14056981969858187427872),(798,8301904130712389525639),(803,37782879876059936313393181),(805,2398324453952106733582),(812,1751962934055714870),(839,8486466158589753491595),(840,708167596529302768272017711126),(842,213856219643910),(843,8486466158039661658246),(844,222652312666118),(845,213308745809960),(846,224853617901608),(848,128646820257835),(849,3547451),(850,23878683261842879380979743),(852,8966198610192349454549),(853,8486326528306452881555),(855,3514653),(857,3023135),(861,213310893555784),(862,3547423),(864,1765473732937826358),(865,1837531326975754294),(866,3187043),(867,788217906391629963),(868,6125540257300004097690147737665578),(869,86871888822305),(871,3186987),(872,3219755),(874,7674777888649368551563),(875,120407194820742),(877,3481903),(879,34155991687194967395319822),(880,4746653365566915461932288912212102),(882,127008761045161),(883,8929309626191561752749),(884,64986662715332832934453383),(885,3383611),(886,118209782366361),(887,126458468417626),(889,123155906756641),(890,3350845),(891,64685206127272410331078795),(896,3547457),(897,3187015),(898,1013430876934668495),(899,3219811),(901,37783138180027561815023688),(902,224306009833544),(903,3219787),(904,179775788908616),(905,30830781564451929039388678),(906,3285347),(907,32039633624114613744893962),(908,3318099),(909,9335133491663721636008),(910,3383631),(912,3481935),(913,3514703),(915,34457559077345613054541842),(917,1013428677374484683),(918,3383639),(919,8486470661088258408595),(921,1085484072388919469),(922,2842945),(923,1292583126337929242),(925,3514715),(927,9298240005718076661856),(931,29319698112943136233275424),(932,37782879876059936313434141),(934,11585118278274758623261),(936,8523368657781496365194),(942,2974017),(943,1080990368836018329),(944,12987485171139580911648),(946,11806425149669892284448),(947,1013428124329910414),(949,8486326530506415587471),(952,1035925232752582790),(953,103915594293390),(957,4317051569790144544820),(958,8523391176882903441610),(959,69823804979456633566838958),(961,2482463),(962,8855491084563197567006),(963,9039999095636198351046),(964,109411771653769707727052827),(965,1013430876934512797),(967,1878069771338743868),(968,1085473625149415596),(969,95662813470735),(970,118760209195168),(972,3383659),(991,240188176272882659873069162527),(995,8892366595152055836879),(1001,1040455771018895529),(1003,8043465012764586795031),(1004,126456320933946),(1016,279806791223248854758038175773),(1017,58337460017978533079220370),(1027,37387782831934017577006319188285014030),(1029,8043496567099238236206),(1030,76168193357941247314985006),(1034,8634085138375918829601),(1037,15436529779),(1040,828762948898177171),(1050,1753203),(1053,133055269830720),(1067,3813538712263482532463274011779211),(1074,968375087236645023),(1080,14508844018487257410519054),(1085,100616656707630),(1089,16242229462),(1094,8523364149783822516363),(1096,105564794134577),(1098,113813011112078),(1099,968358042658816138),(1100,3383583),(1102,968374537145081902),(1104,10551947470165694996502),(1105,1292568830941724704),(1106,8264979067335235330075),(1107,119311441690777),(1108,3383599),(1109,12986944725439260139551),(1110,8486484160886587252763),(1111,83022926962826),(1113,1589849285690908694),(1114,19647258394225192691089440),(1115,1059731987518848873676346228762),(1117,111610229284998),(1118,1040449725315334286),(1119,977397681265098894),(1121,1094475876802961555),(1122,954876934080757899),(1125,27808651491859996669722653),(1126,10551947470165694996494),(1127,86441775180659589822799886),(1129,11142315338119512449038),(1130,123158188507169),(1131,968374535870169230),(1133,132506722082992),(1134,118211527385238),(1135,8892366588004559020166),(1136,1364608281359892494),(1137,10551974489564368805902),(1138,8855419053355559501905),(1139,2629947),(1141,9335137988668561154249),(1142,1044962122311065775),(1143,127557778735257),(1144,19647258394216945615552526),(1145,106115288629401),(1146,1013424278857834649),(1147,109412398870107956041179215),(1148,1085491219751624864),(1149,968361891486441614),(1150,932341340871843994),(1152,3514721),(1153,2892097),(1154,1445708812874547232),(1156,458071970269077539887304269856),(1158,128658297241706),(1159,1292586425543950368),(1160,309520072249192106574746091552),(1161,3383643),(1162,2892123),(1163,1085473624679514269),(1164,3416379),(1166,5801323809674264364125649811922976),(1167,87421711769734),(1168,309517956997911143298609086504),(1169,8302030249097967558816),(1170,9335065929424584671392),(1171,1040449725382910154),(1172,130305081319584),(1173,1094495120471548102),(1174,34154552733070276633559054),(1175,240188176272918688670088126495),(1177,3547439),(1178,869290946961080477),(1179,1040432131183337622),(1180,3416445),(1181,3514655),(1182,134154848501913),(1183,65289927079803932852248712),(1185,932333094467510411),(1186,932347937941610635),(1189,7637794307617674379398),(1190,139104530137272),(1191,29319845722916825407553568),(1192,102815008776326),(1193,788217356300238987),(1195,7084265876919165763648),(1196,932341340804694166),(1197,986402131471908998),(1198,19647258394225192422604814),(1199,279803768576604378913216659487),(1200,29319698112943135964528654),(1201,3416411),(1202,1135035207524417638),(1203,139104530268376),(1204,24181431311140196295327758),(1208,7674777888649368551558),(1210,8855450584058294812829),(1211,1044962120432017454),(1212,1040432130981970062),(1214,1134992872366907451),(1215,8486340029205837258813),(1216,19647110820264355939139598),(1219,14508844000472858901004302),(1220,972895731307700371),(1223,133055269535772),(1225,8855446081008020537486),(1226,3481969),(1227,1135030266030686301),(1228,131956429463761),(1230,119310837670039),(1231,19647110820272602746191886),(1232,34156139369243293977493518),(1233,70730204160228680669446282),(1235,968361341596418201),(1236,864792845160399020),(1237,932332543839166602),(1238,37783211921949166198521888),(1239,968361341193633926),(1240,118208171532426),(1241,98967926169768),(1242,19647258443769736931311642),(1243,101716906614956),(1244,7121280982050149761170),(1245,130868618266211813188427790),(1246,11142315338119445266446),(1248,113811198722191),(1249,19647258394225192691040270),(1250,100615985488010),(1251,37783101309053563100954672),(1255,8633913992245169733770),(1256,113810124955694),(1257,103916399558813),(1259,19647258443765338347929626),(1260,932332544376094859),(1263,132505379938511),(1264,8080651300866537078923),(1265,932333094467453063),(1266,1058466322848465038),(1267,129204093018158),(1268,8892118868581690892434),(1269,7933045819780329840787),(1270,118761685377159),(1271,3416427),(1272,716156463526002822),(1273,8855446079355061403737),(1274,1013416029702013078),(1275,123158188458017),(1276,1085491220020134095),(1277,131945757810735),(1278,1058442130840871051),(1279,14020088508102268911676),(1280,8966131047950527881366),(1281,8486470663288824971407),(1282,8486470663288824971398),(1283,1013428127551529110),(1284,13577366650333239574576),(1285,599232499111764944048062873734),(1286,1040449725315760270),(1287,7084252354570109820987),(1289,8486515702034012422344),(1290,859185701154617269142688104474),(1293,131954281717937),(1294,134704738697416),(1295,123709622509772),(1298,8043730777923791315082),(1299,15101272268),(1300,100616455241779),(1301,7084387452663326171179),(1302,121510196502728),(1303,1135040162575352020),(1304,123709890977992),(1305,14496374841),(1306,1099010265910542536),(1308,72543519035104939872608395),(1311,1085491219147604166),(1312,8486326530506415587462),(1313,58337054090517623562469515),(1314,123709555318944),(1315,1013416029701955726),(1316,106115221528736),(1317,1013430875927601309),(1318,1089990971020664967),(1320,1094495120471548054),(1322,599232499111764944048062873743),(1323,118211594494102),(1324,859185698018648258062359674903),(1325,118209782145162),(1326,8117553796212875042955),(1327,133606837706953),(1329,126458199769116),(1330,874040981626041832441477595162),(1331,127007620407462),(1332,1292566082363932698),(1333,123709488251030),(1335,1080987619922960590),(1336,1008911880251703329),(1337,105563586494497),(1338,34155733486843123370377230),(1339,13356005721448725102666),(1340,132506654998704),(1341,869298094524833945),(1343,309519165923766780676683456544),(1345,8523206506205483950226),(1346,29319698112917294823981078),(1347,29319698112917294823981070),(1349,1040449725517127830),(1350,5903674262249538666630),(1351,12765709902292852490266),(1353,114363102093451),(1354,940906974040069923420387377230),(1355,29319845736440270149648410),(1356,534855082268526168386226962446),(1357,13577312604388730871887),(1358,1085494518957400233),(1359,1139516820946149533),(1363,532359555005559852862892752910),(1364,131956429406289),(1365,8486475169637500305608),(1366,8486466158589753508040),(1367,111225344855148633803726895),(1368,9003092098339768557768),(1369,123709823836368),(1371,968376734893449369),(1372,7342856270845887489854323978526750),(1373,12416639148),(1375,7896044216647773003834),(1376,599232500034115663481835536518),(1377,1139543212379799721),(1378,127008761110697),(1379,83566574952471),(1381,8560329705974331482318),(1382,1040455772629557383),(1383,134156593717464),(1385,69521536658088626178605256),(1386,94904624852840169098043423),(1388,1080992019110232231),(1389,6125797787819870336855373083172906),(1391,1013428677173059743),(1393,1085473625149415592),(1395,1040450275608510671),(1396,132506990731472),(1397,309514329630138468605683433504),(1399,8486515704233438339277),(1401,8670938089180433309847),(1402,70730683838633239379574991),(1403,8634058125577939419334),(1404,9298244509318241714380),(1405,1842040971433844776),(1406,842260551895761030),(1408,1094507216106094805),(1409,104576695564619044209549341),(1410,596756919013758955509357445152),(1411,119861331779735),(1413,981886983818403975),(1414,1094475876803010707),(1415,9298244509318174712016),(1416,981871590654828571),(1417,1040449725516931207),(1418,1094507216106168533),(1419,8634058098081557733406),(1420,1878069771875614780),(1421,4612208486017445355549),(1422,827030387648830269847115128846),(1423,67706930164301651246252182),(1425,4888640139939974774716667598012592),(1426,131954280636463),(1427,100953275899579284265820174),(1428,3732416480631746550397719739105311),(1429,198467486580808),(1430,106115557032093),(1432,1878069771875745852),(1433,13577366650333239771216),(1434,4612203982417885093917),(1435,8892371099301103386824),(1437,14497022069),(1438,34155991687204313848217632),(1440,8634085150470546735193),(1441,118211594018951),(1443,1008927826593300680),(1444,972895731106177177),(1445,14020088509751939129436),(1447,8929206035155875692742),(1448,1085494518957662409),(1449,127008761372873),(1452,116009685147786),(1453,8929264586899236511901),(1454,37783211944482009621430304),(1456,62266099893248066636038278),(1457,127008761258150),(1459,29319845686869884500394006),(1460,828762947421692051),(1462,1085491220020125856),(1463,1089990971021205705),(1464,4685689757393953241241532473016346),(1465,2072790),(1467,116008611340426),(1468,1441253589946695712),(1469,1040450275608092807),(1470,6774587278111916776881606179225670),(1471,3874275668825586860071),(1473,309519165923789306921090285597),(1474,70126220951324129169359015),(1475,8929061901822569136274),(1476,8929264565456209174663),(1477,127008023060630),(1478,827009236169709322316370542671),(1480,14564384972),(1481,127008761307337),(1482,1040450275608289415),(1483,8560329705974532849870),(1484,14564294809),(1485,240186967199489069562191888409),(1486,127555631227030),(1487,1135040162575392984),(1488,9298249016766092779736),(1492,127557845917849),(1493,11806479192865622130720),(1494,8523368657783174389913),(1495,11806479192865622065184),(1496,70126220951342823417364654),(1497,139103791669429),(1498,138554707157193),(1499,127006881423459),(1500,842273746773524627),(1503,127008760782983),(1504,85221950218374),(1506,5111761502069281994995005567393822),(1507,4564076983260720467581598351704078),(1509,864788446912536744),(1510,123709488210123),(1511,76171255940843682332836040),(1512,534827880072597838668734529568),(1513,842273747645841542),(1514,309514329630174497402702397472),(1519,596756919013758955509357436960),(1520,9298244509318174679241),(1521,869295894427836569),(1522,106692315775975040398090319),(1523,134154915602585),(1524,111225787599529898595065903),(1527,1094503917571203273),(1528,9298244508215508598956),(1529,1044962122311327951),(1530,58034379909235001332031552),(1531,1139542662556877013),(1532,1085486271613731000),(1533,1085495614979235974),(1536,8929237561452778873033),(1537,114363102224523),(1538,1288112508703596558),(1539,18943669410329915909079727572120764447),(1540,1842034374364004401),(1541,34456489031063754745643026),(1542,819750800968704143),(1545,1058460275534192779),(1547,9298244509318241714379),(1548,1085494518219399373),(1549,1058460275534569670),(1550,9298244509316899528908),(1551,1094493471136538771),(1552,1085495067505270953),(1553,932353985255563403),(1554,8634058129426230091926),(1557,1139529466672382136),(1558,34155991763778153507848224),(1559,34156139369260888915304480),(1561,1089990971155439762),(1562,8523368657784717525126),(1564,134702590951592),(1565,1040450273259389081),(1566,100067437764751),(1567,134155922235561),(1568,34155991763780352463994912),(1569,66498447071048940483936394),(1570,824246703410593939),(1572,972895731106570441),(1574,1139516820946223264),(1575,139102717935797),(1578,85772108308513),(1579,132506655146182),(1580,123709622460623),(1581,127558047432916),(1584,9298212957725321977899),(1585,94568470143117),(1587,1135041812513890484),(1590,824246703410585742),(1592,12765561280206010277917),(1593,972895730905047175),(1594,14020088505352482938909),(1595,968387729405624455),(1596,279798327561762288056119066655),(1597,114859759342597481028821024),(1599,37781330205425513064038426),(1600,1824007878944710662),(1601,123709890822301),(1602,1013428677374443677),(1604,8966158069548157419667),(1605,1085463729074946190),(1606,932356186829086859),(1607,981904030141407378),(1608,8486322025257252274310),(1609,34457448275268036261675048),(1611,1013412731167154318),(1612,1589821252104241226),(1613,8966203114341128306856),(1615,7018337715373481954060030478090332),(1617,94905289007702009469853725),(1619,10403111055),(1621,972895730300936330),(1624,579425458483194356600140841094),(1625,8633913992245169840270),(1628,1040432681274695830),(1629,7933036814229268979851),(1632,968376734960574611),(1633,1040455773166624934),(1634,69823804979453883109982342),(1635,968382784086392978),(1636,164380478373928),(1637,8855446083207043825806),(1639,1044962121573064870),(1640,8855486620552029077654),(1642,9298140883638609731611),(1643,1135009371148263485),(1644,963870386017198219),(1645,824246153319137418),(1646,828762947891486858),(1648,132506655146150),(1649,13578424996245335941165),(1650,1013428677307007133),(1651,1022436975872401546),(1652,1040445877024710791),(1653,576949579437753854169768378502),(1655,1035947225669755014),(1656,113260301246479),(1660,15436791990),(1661,1914091971288039472),(1664,131956832125040),(1665,138553901629564),(1666,1884215),(1670,7600923336362504347663),(1671,96217938935951),(1672,8523413693231168536710),(1673,109412682375302),(1674,1094503917571063974),(1675,1053944579802603566),(1676,995415378779332754),(1678,6862977020473640075402),(1679,1135026963334570077),(1680,1085495068646342832),(1683,968361891486474387),(1685,968370137823658119),(1687,8523413693780991615123),(1688,5111761502069282085085689812615227),(1689,134155989426348),(1690,968383331963191431),(1691,8523224525001301680266),(1693,8633895931661332865078),(1694,6936818046562083356826),(1695,932345738918355079),(1696,101716906614955),(1697,56826413423925238221193367),(1698,2957607),(1699,869297544769216672),(1700,127008760971369),(1701,1135028616763613340),(1702,106114684625056),(1703,86446239720617418101612566),(1704,911200040096166688525549699102),(1706,1085466478122492072),(1708,1062978720112394410),(1712,12987016787981905813536),(1714,132506990731440),(1715,1085491220020134100),(1716,1139540463667871925),(1718,12765628834750780792858),(1719,8523368657784717566090),(1723,4746653366473757432139193024839814),(1724,9298249016766092738771),(1725,76473487328188397346496713),(1728,123707407466649),(1729,134704335896755),(1730,139101912785034),(1731,131955691233486),(1733,8043618171438351753274),(1734,1085494516071702694),(1735,1837521980254421017),(1737,8560262133286075433112),(1738,85770296336475),(1740,96768768655499),(1743,114910240514182),(1744,8892344068353730928655),(1745,85772107784223),(1747,4746653365566915461945481910894726),(1750,968361891486474382),(1751,106115422724249),(1752,8855364996965891448886),(1753,968386083493970101),(1754,8302025744398761451680),(1755,1013428127618662560),(1756,12987016787981637378080),(1757,1008925627905581208),(1760,752189109372567687),(1762,8486484144393913065499),(1767,123709823836320),(1768,96722588789153246367678496),(1769,8486470661086043488339),(1770,123155906789409),(1772,599232500292500697545736077446),(1773,101167351849095),(1775,824246703410618515),(1776,9003092073048182218919),(1777,1094475325906346131),(1778,1558330689396105298),(1779,1139538261355888808),(1782,828762947488833683),(1783,720663362090942603),(1784,119857237205085),(1785,824246703410593945),(1788,1099005317906890951),(1790,12987070831177367224352),(1792,824246153319178382),(1795,16309338339),(1797,1099002567986659442),(1800,7600851288121161269399),(1801,1058442681200779430),(1806,1013431426757615773),(1808,1135041812513841332),(1810,15089576277628300705802),(1811,6936818045461833425043),(1812,4381309993554721494374273266606112),(1813,309512515282083774287235506190),(1816,73450730016758360065032392),(1817,9335133491666540437711),(1819,100615582834826),(1820,10588994084000791658528),(1821,8929061902373466005673),(1822,14027399352),(1825,118759538204838),(1829,968375087236792467),(1830,1040432681274720431),(1833,1089999768187879590),(1834,968375087236817043),(1835,1135040162575089844),(1836,1135040162508054697),(1838,8523364137141049614495),(1839,128658296430698),(1840,126458467868762),(1842,264946977058585753522872246294),(1843,12322785372643577421855),(1845,126456320385082),(1847,12986944727088460570656),(1849,225322920576877649162462814222),(1852,117661569540174),(1855,1094495120404390089),(1858,11806425149670160719904),(1859,1044953324406112407),(1860,197919140020263),(1862,127008090103977),(1863,23878056036510077672480790),(1864,15089576277628300640262),(1865,8855419042361449373723),(1866,1013431426757140633),(1867,8929061901823307538601),(1868,1013416029702013070),(1871,6863017558368784269427),(1872,8523413693231168536719),(1873,932345739992227975),(1874,111234162421339913628229664),(1875,986402681496264843),(1876,134156593717432),(1879,5111763977949803436262902183100623),(1880,63145348290970494991996903881989120026),(1882,14508844018487257410486286),(1883,133605159870645),(1884,963857191877664907),(1885,1072111387911702669827462397966),(1887,132506252443808),(1888,86742825904327642453377050),(1889,8523382168583599734931),(1890,124836680667673518697349151),(1892,123709018439840),(1893,123709018079389),(1894,1139545412074086607),(1895,1823983689688825871),(1898,1085495068646301872),(1899,1139543212379799765),(1900,132506654998701),(1902,131954281685039),(1903,86441553765684210439553055),(1905,1085496718316142765),(1907,279803768576604364068803043350),(1908,96768164479022),(1909,138553095626845),(1910,96768433111086),(1912,132506654843053),(1914,932341341542989970),(1915,131955220553809),(1916,118207567044691),(1920,83567246254135),(1921,1441257437633314848),(1922,1950076232918024206),(1923,1040432130646196270),(1925,86441406191725022686732313),(1926,104576695564622343550132250),(1927,12987642854850899345440),(1928,623987669836029326546763505686),(1933,1884342),(1935,29319845736439718850330655),(1936,623987669836078881537639317535),(1937,1753270),(1938,968376736571383955),(1939,12987642854850899410976),(1941,34155733468823776454246414),(1943,2072690),(1945,9298212975316300472413),(1946,85766269542459),(1947,8043708243427744768027),(1948,1085468127255666827),(1950,132506655064248),(1951,1657452763560935472),(1953,792357796324418850233786949664),(1954,10552519497137359413270),(1956,37782510941182860168790047),(1958,1753143),(1959,869282149592932502),(1960,8634058125027579117706),(1961,133605159772313),(1962,8855491110951476633678),(1965,133606233612469),(1966,1139543212379734221),(1967,1040455772025577647),(1969,1491059),(1972,11142887365091109683214),(1973,1884275),(1974,105559626096665),(1975,747786513489713412628992614414),(1977,8855491099955487432747),(1978,623994323982922476310088769550),(1979,7600896314764337471503),(1980,8929174493463661822102),(1982,57491484122092335728539755907505143818),(1983,1085494518890487981),(1984,1884374),(1985,1657456620173131824),(1987,123157516910679),(1988,7932924206644854997131),(1989,6789226065277897228334),(1992,86871619936289),(1993,824246153520562329),(1994,133056343687246),(1995,139102717927605),(1996,9298122867041077305433),(1997,126458468679770),(1998,138553901891708),(1999,8486186877131357364311),(2000,9298240005716868702286),(2002,940910601039015841510602686524),(2004,1794162),(2005,9262120979),(2006,74054971570139839136702616),(2008,1085484072322023622),(2009,1532018),(2013,9298140900131283918875),(2014,8892389088408227872910),(2015,93469629595694),(2018,11585361481450796834863),(2019,62263258774864454521978894),(2021,1504315538594725902),(2022,1013430327245922507),(2023,70729798237272470224715911),(2024,8929206034605582499975),(2027,1414190210337841178),(2030,131956831314032),(2031,8707854109071897878667),(2032,66497856833785376934101131),(2033,119850727104539),(2034,13024383203014439329814),(2036,1040450275608486038),(2038,138553901154419),(2039,4462655056206179551408873255616652),(2040,8523373161384681005198),(2041,65289853522512868277403784),(2042,7600761188634916790331),(2043,9298249016214860447948),(2044,8523220020302095466634),(2045,1044962122311065646),(2046,13577312604388730609711),(2048,38884381549102805915778324874065657998),(2049,85772108046369),(2050,7969961829224621981831),(2052,1139534415279677597),(2053,8892371099301304778958),(2054,76171219020334487576166574),(2055,1013430876934234265),(2056,70729023424472431599960202),(2057,1094498969097773234),(2058,1013430876934512799),(2059,1013428676837245085),(2060,69520134529876093897367686),(2062,972895731106586825),(2063,139104395919438),(2064,932332544376094855),(2065,968387730009702535),(2066,7933032284789574615178),(2067,2072806),(2068,309512818472836928721450778650),(2069,981886983817388059),(2070,133056343834720),(2071,856730678146176996341057290266),(2074,34155991687204313848209440),(2076,58030505593037079043112974),(2077,39881302521181481559280850763831771276),(2079,130868618297737561342558240),(2080,106115490029744),(2081,106390084321065885076414496),(2083,7674777888649905578151),(2084,1837521980254511180),(2091,309519165923766780675810918429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a463983af1325 0x1a60ee81210102 0x1e84090800f0f5d 0x31ca007c5d100d2) (w 0x3c2e9801b09fa 0xa54401400f8242 0x1a60038fce8037 0x1e82040c2751859)) (q (w 0x1ec80c410f9d46 0x16c0f64121800e 0x1d944818db883bb 0x15f4283857a8447) (w 0x95e5df800c8457 0x32133c9031755 0x1fc03c89b11912 0xa560738f4e84e3))) (q (q (w 0x11e428985310f5d 0x1c643aa85ad0722 0x16140fc87530d8a 0x195453b8b331412) (w 0x29d20fcc6510cae 0x7e433a88771e66 0x1c744b189ef0eda 0x13d455482410e3e)) (q (w 0x1eac0478c1f09ba 0x143c32887b70cae 0x343c34185ff0852 0x8c20fcc4290112) (w 0x1ecc5f485d509ca 0x2aa2118c76d0bfe 0x2a62120c4471566 0x1eac27a81ab1b2a)))) (q (q (q (w 0x1dc0fc42c98cae 0x9bc10781e504d2 0x29dc50485c90b06 0x195443a88770e7e) (w 0x1a0c3b6871f13de 0x10bc38e82310f42 0x143c02e85ff0482 0x1eac21486510f6e)) (q (w 0x64482182c90cae 0x904217871d0e82 0x1edc287805d0bfe 0x195c3d584290ca2) (w 0x14c45538a7483cb 0x1eba0fcc6570f56 0x143c02e81e51b9e 0x1eac21486510f6e))) (q (q (w 0x1eda0f2c1f90cae 0x8c632881f98cea 0x19443db815d03ca 0x5760ae87b683cb) (w 0x194479742c98ca2 0x3d0c33a88428617 0x2244504825905b6 0x15ec0c881b10356)) (q (w 0x1a0c2ff86510f6e 0x9043d784f50f42 0x195c3d584290bfe 0xdf44fe884285b7) (w 0x364c17c81ff001a 0x282430385a90cd6 0x172410782688663 0x19d43d9420f8bba))))) (q (q (q (q (w 0xcc4137820f0723 0x15ec0c881850362 0x1eac07880e701ee 0x19443db82d70cae) (w 0xcc675b8a82841f 0x1c7c4f7820f0f5d 0x24cc38e876d05b6 0x90421787250e02)) (q (w 0x195c3d584290bfe 0x29dc5db8b32841f 0x267443a867510ee 0x1edc32a820f09ea) (w 0x1db438f89ef0ca2 0x17fc120842f0e3a 0x83e32b87ab0852 0x1c542c288f70721))) (q (q (w 0x126404e84790e52 0x14c45478a750a26 0x27bc0f282c9041e 0x904217871f12c6) (w 0x10a402e86550bfe 0x1edc32b87ab0a1e 0xc9c278409d8ca2 0x24046fe87a718aa)) (q (w 0x84c28b85cb0ec6 0x195c3d584fd09ba 0x1eba0f2c58304de 0xa0c3d382b117aa) (w 0x1eac27e84f509ba 0x20fa107c26f0cae 0x145c0f281630ae2 0x1edc33c820f0f42)))) (q (q (q (w 0x1eac27a84290ca2 0x796287826f0cae 0x63c0c6891f0381 0x30f4014899d0506) (w 0x7942d0859f201a 0x13f427a84290b5e 0x1ee416b86570f56 0x19443db866d0b82)) (q (w 0x83e33a888a83cb 0x21dc40a8bd51085 0x16cc7ad8ae28593 0x79410782c905b7) (w 0x13f427a84dd0cda 0x1edc2d7867504de 0xe2432b87ab0ca2 0xb6a0f2c6510f6e))) (q (q (w 0x6945ea420f8b5e 0x19b442c820f1072 0x213c3e28677109a 0x9bc27e84f509ba) (w 0x30645c841a58cea 0xb261bb8b90841f 0x79416441a5834a 0x195c3d5820f034a)) (q (w 0x2d420d2c6510f6e 0x7961bb839b0c42 0xe6c1e4878716a1 0x2d246c942c995f2) (w 0x75456784f10c4e 0x80c2d7867512ce 0x355480643899e7a 0x3cf433a82030712)))))) (q (q (q (q (q (w 0x7942d7896703aa 0x1eac0d28b01159e 0x19443db82d70cae 0xe6c5f782c8834b) (w 0x2e445808acf12ce 0x40320f2c5af06ee 0x19d40e8827d0c42 0x2b3c0ea89670406)) (q (w 0x210a0eac5af1e7a 0x1d4352824b038e 0x9fc33b879f0232 0x19443db82d714e2) (w 0x161c16d87a1064a 0x83c27e84f504de 0x7940ea85af0cda 0x1eac32887b7034a))) (q (q (w 0x168208cc2d70cae 0x16bc08c81c7970a 0x1eac32887b703ca 0x3c9a08cc2d70cae) (w 0x19dc78186ff1202 0x190c75482f90f5e 0xa0c37981d10cda 0x13f408c828104fa)) (q (w 0x9bc0ea84dd09ea 0xb5c32b87ab03ca 0x4660d286510f6e 0x2fcc661860b208d) (w 0xd0c76041a5875a 0x30340128c7683ab 0xe6a101ccc3198a 0x13d42bf420f82fe)))) (q (q (q (w 0x199c2f486348497 0xb5c08c8f1a84ff 0x190413f84d48233 0x122c150428388fa) (w 0x16ec610866a8543 0xe5c2778e308593 0xe2680e8aaa85b7 0x21d21c8c0cd1141)) (q (w 0x3c454543af8a62 0x20c3bf862d001a 0xeb445f807f00f2 0x109c49485f88763) (w 0x26c40238b9108d2 0x19b433b839f035a 0x1f8a1f7c18509ea 0xd2421787e907c6))) (q (q (w 0x1c740f88b5d152a 0x15ac3a189390e82 0x172c2e34419932e 0x11e63d687b30426) (w 0x1e8224bc7410f32 0x1d043cc849988f2 0x12fe26e8aa90ade 0x17e42cc8fdf04d9)) (q (w 0x76c15c81cf1eb6 0x160c0068b91097e 0xfbc07880f7099a 0x19b41928677073e) (w 0x13d408c84690cea 0x1edc68284ef0762 0xb5c32b87ab0ca2 0xe0e1c1859e83b7))))) (q (q (q (q (w 0x223c437874d0fd5 0x1d14351899505a6 0xc9c554856f0e96 0xa4c3f982a904de) (w 0xe0c2d485b70cc2 0x19b433b81db0b3e 0x13d426e8119064a 0x341427783b10cea)) (q (w 0x133426586510f6e 0xb5c32b87ab01e2 0x4f409d825683b7 0x95e0d48189031a) (w 0x56424580af0c69 0xe0e0c4818d009e 0x7c42188ff51f49 0x2bc0c7806b03e3))) (q (q (w 0x136c31a839d0552 0x1edc16b86570f56 0x265c08c83250ca2 0xfbe4a9800c8553) (w 0x12fe0c18bbf181a 0x2c2c0ac82b903d1 0x169c2db84bf031e 0xe0c24584c90b3e)) (q (w 0xaa20f4c67704ae 0x1d043a1871d1272 0x95c33b84f50ade 0x13bc1d881e90cda) (w 0x34140ed84dd0cea 0xb5c32b87ab064a 0x13d455486510f6e 0x341408c84ef0762)))) (q (q (q (w 0x195c3d586510f6e 0x17743f441e985ae 0x1a145ae83490fd6 0x1ac0c78127205e) (w 0x2aa448989390832 0x265c2b587410e86 0x59c2fc810484af 0x6341c581ad06c6)) (q (w 0x197c12b81a90312 0x13d40f486370c7e 0x19d433b805d1722 0xec40ed811909ba) (w 0x195c3d58d0509de 0x41632887b705ae 0x59e0d68c63084d 0x1940ac8057084d))) (q (q (w 0x17e2032c167031e 0xa8423480650cda 0x4140e78643064e 0xc9433b8b9100ba) (w 0xec433a84f50232 0x1edc0ed8d0509de 0xb5c32b87ab0ca2 0x165c31684da80cb)) (q (w 0xc941218498820b 0x265c0f841678f32 0x1ac23c8ee883d3 0x45e08b8aa903d2) (w 0x6340358ef703d1 0x1c743cc8939022e 0x265c2b587410e86 0x4f4044411789ba))))))) (q (q (q (q (q (q (w 0x6a449a8189031a 0xe741d9859d022e 0x188426d86651a66 0x13d408c866d0c5a) (w 0x160c27783b10cea 0x76c03281050cee 0x1eac32887b71a0a 0x1eea032c2d70cae)) (q (w 0xfac17e832b025e 0x1c04351837905b2 0x34c42b5897d0e96 0x13743368119132e) (w 0x195c3d584fd09ea 0x19443db858700ca 0x9c47f841059a0a 0xdac3b98498822f))) (q (q (w 0x76e19280c302e6 0xa447ef82690931 0x76c0e681cf0bf2 0x6142b787410f32) (w 0x19b405184691552 0x3c40068061027a 0x13d426e811901ee 0x161c2c1806509fa)) (q (w 0x2e4433b805d020a 0x1eac68284ef022e 0x76e32887b70cae 0x15bc21381670e81) (w 0xa342348aa9035a 0x18409e8953031e 0x136c1d9859d001a 0x137408c866d0c5a)))) (q (q (q (w 0x161c2c1806509ea 0x2e4433b805d020a 0x1eac68284ef022e 0x76c32887b70cae) (w 0x2aa424b856e82cf 0x1e8433681ad8232 0x13d426e813d12a6 0x19dc08285870b06)) (q (w 0x1eac68284ef022e 0x76c32887b70cae 0x13d426e81ac820b 0x45c33b85870b06) (w 0x195c3d58d0509de 0x1edc33686510f6e 0x2aa47e341ad8ca2 0x6b43d089cf00d6))) (q (q (w 0x122c26d839d0b3a 0x45c0ed810502ce 0xc9432887b70b0e 0x13d426e8d050232) (w 0x41632b87ab09de 0x3c040b3cbab0f71 0x2a3c3c485c4835b 0x20e441e85dd07c6)) (q (w 0x6b442288491086 0x1d0438089130f32 0x464554856f0e96 0x20c7f841db9a0a) (w 0x19d433681da83d3 0x19443db867703d2 0x13f427a84dd1a0a 0x19432b87ab09de))))) (q (q (q (q (w 0x21242ea884283b7 0x1c044ca8675035a 0x2aa42b7874b0e8a 0x76c3d0877f0cda) (w 0x19443db8065020a 0x13d426e8d050232 0x195c3d584ef09fa 0x1eac27a87af05ae)) (q (w 0xeb410740658cae 0x34142e287ac820b 0x114471441ad8686 0x7a60d48dee83b7) (w 0x1dc0ed8d1f054a 0x307c5bd81ad001a 0x1eac32887b700ca 0x6b62ee8d050cae))) (q (q (w 0x1ec65d89990209 0x159c5bd8285186a 0x1eac65d8aa883b7 0x111c08c82d70cae) (w 0x6b40ed8bd1001a 0x307c5bd81190bba 0x341433b8b5300ca 0x195c3d586510f6e)) (q (w 0x4120d6c56705ae 0x9b20edcae708fa 0x7446c982190b36 0x9fc5a486430572) (w 0x1dc37284d509a2 0x211475b82b883e3 0x1cf417c87011756 0x11bc31185130cce)))) (q (q (q (w 0x76c42a83e303e2 0x21bc006853100ee 0x307c5bd8119035a 0x1edc192867716a6) (w 0x195c3d586e50ca2 0x6b60328d0505ae 0xe0419182cd02e5 0x37bc03089a70352)) (q (w 0x199c3f887ef027a 0x76c311805d10b2 0x21cc006880d03e2 0x2dec08c81ad111e) (w 0x1b9433b8251183e 0x2d4c19282830736 0x195c3d580651a0a 0x6b632887b705ae))) (q (q (w 0x366413483311085 0x3104380826f1756 0x358417c85a90e96 0x188c42986670cc6) (w 0x3403b81f103b6 0x6b4443888b1e66 0x4645bd8c1f0cea 0x1edc192867716a6)) (q (w 0xb5c32b87ab0ca2 0x1e720d6c0651a0a 0x1ea40f8c7ad0126 0x29140d587b30f72) (w 0x19d403b81db0f5e 0xc94141839b0cee 0x19443db81ad16a6 0x19468286570f56)))))) (q (q (q (q (q (w 0x1945bd8c1f001a 0x1eac32887b71a0a 0x37e426841ad8cae 0x19b40d6862d0c42) (w 0x19443db80651a0a 0x21d20d6c6570f56 0x6ac6ef420f9f3e 0x63c0d48b0a8487)) (q (w 0x349a12bc0f7031a 0x150c6db42698352 0xb340b5427196da 0xa0e03f825684ff) (w 0x1b1a146c141134d 0xc4c17842a1827a 0x3b642d78aca854b 0xae616189368553))) (q (q (w 0x3d42161c0e51971 0x363a16cc44500b2 0x78c5dc43239d22 0xe06761800c8663) (w 0xe0e5d78735151d 0x29e42d784390b3d 0x287c22b8c1a8763 0x29e476a8aca87d7)) (q (w 0x3bc41b544198b5e 0x11a642b818a884f 0x1e8223cc12f0fb9 0x273c3d0426184c2) (w 0x359c23e83888917 0x8e224bc9f90af2 0x381c8094239872e 0x12fe1d684608933)))) (q (q (q (w 0x28c2261c2931c99 0x13cc5d544cd9cfe 0x133402e44e58686 0x3fdc6bd8466899b) (w 0x34543db44f18836 0x141e298902889e7 0x1436296852f0d75 0x1ea22a1c67b1ca5)) (q (w 0x157635c87211cce 0x15c62a984631d95 0x160e56984cd074d 0x13522c9ca03031d) (w 0x56474c45979b06 0x5843db4159948e 0x166676c8c9a82c3 0x1eaa2cec2b10f85))) (q (q (w 0x91405244a18942 0x11d43cf45bb848e 0x4e41a1832a88eb 0x171613e8e128b83) (w 0x172e1fb854b14b9 0x351a145c2510515 0x121c3db45d3862e 0xab630b82ac890f)) (q (w 0x1eda14fc29f0f6d 0x161c3db45d58c86 0x163630b858c8b0f 0x1eda2f2c6290f6d) (w 0x18bc3db45e98c66 0x17e631087b68beb 0x1eda249c6170925 0x12043db447d88fa))))) (q (q (q (q (w 0x121624287b68903 0x1252248c6170921 0x18ac3db44958c2e 0x180631187b68bf7) (w 0x1eda305c6170d01 0xa9c3db46138c82 0x185630b883a854f 0x2d3a310c617145d)) (q (w 0x2c043db46238c2e 0x189e58a87b68c4b 0x2e82314cb0d0f6d 0x24ac3db462b8c2e) (w 0x18be30b8b888c5b 0x2dba319c6171769 0x185c04646358c2e 0x18fe52f87b6811b))) (q (q (w 0x2e1a320c6171415 0x185c5e746438c2e 0x197630b8a548c93 0x147a32fc617173d) (w 0x185c72c451f8c2e 0x19d630b8c668cdb 0x1eda33bc94d0f6d 0x185c44146799186)) (q (w 0x1a0e30b898e8d03 0x1eda346c6171f29 0x185c71d44038806 0x1a9630b8c008d3f) (w 0x2b02353c6a90f6d 0x185c52646a98c2e 0x1ac630b8f788d5b 0x1eda35fc6171fa1)))) (q (q (q (w 0x185c6ec46c59402 0x17602e87b68dc7 0x35e2384cc1f0f6d 0x185c37347158c2e) (w 0x1c6630b8e968dcf 0x1eda246c6170919 0x185c71047219d6e 0x1ce67ad87b68e53)) (q (w 0x1eda3a7c6172059 0x185c72b44118822 0x44e30b81128ea7 0x30ca084c1090f6d) (w 0x185c2de47558c2e 0x129625287b68b7b 0x1eda11ac2350f6d 0x67c3db415f82be))) (q (q (w 0xe861d087b6833f 0x1eda1d3c617074d 0x185c0544117822e 0x76e0ed87b68153) (w 0x1eda3b1ca510f6d 0x7943db441d883a 0xb6e16d87b683cb 0x2d6a3b4cde30f6d)) (q (w 0xf1c3db47738c2e 0x125e24b87b6878f 0x1eda24cc4990f6d 0x185c27844cd899a) (w 0x150e30b854289e3 0x1eda2ccc5990f6d 0x84c12a46179ea6 0x1de6415886f10da)))))))) (q (q (q (q (q (q (q (w 0x1bb407684fd0b2d 0x30d22cbc313127a 0x1e0600580091722 0x331a3c3c13b0345) (w 0x3dc00483370052 0x1e265378492866f 0x2bf419bc07d066d 0x17dc28947b78292)) (q (w 0x221448983e313a6 0x397c34686f910d6 0x19cc19d83790c9a 0x164c131846f0672) (w 0x19f40ec860905f2 0xcc41518bb91f66 0x6443d18f250ba2 0x3c4660818f12b2))) (q (q (w 0x1edc19b84b1001a 0x1edc7c487a283b3 0x7667d9865103b2 0x4bc29c83491d61) (w 0xd2609e8952866f 0x2b3a1f7cd2b07dd 0x62c0f644b19722 0x10442c484a48b27)) (q (w 0x1ede50688348bef 0x2b1a3ddc6710f59 0x1de43d041b98372 0x74c02d81e3107a) (w 0x181411e86028ef3 0x1c6e0e6871a847b 0x34ea206c4550819 0x204c22887470ca2)))) (q (q (q (w 0x3cbc3a3c30b103e 0x1ef63d7866f0f76 0x1ef63de81911899 0x3cbc15886511021) (w 0x1f843a387ae8fc3 0xe744ce82f50f7a 0x169c66185b70cc2 0x13f427a90270b42)) (q (w 0x3cbc2c684dd16e6 0xf2a2dbc7bb0cde 0x1f43d04187830e 0xe6c20f80a28797) (w 0x12cc66c8c428e8f 0x6243a3839909da 0x5042a48a4b0afa 0x9141b547bd8356))) (q (q (w 0xdae2848616848b 0x185e0db8db50f15 0x320c2ab845b1b6d 0x55a30bc1b70c2e) (w 0x1f86268846108fa 0xdea3f6cb310df5 0xbe44c047f18676 0x1fee2a4805c8fe7)) (q (w 0x72c6b2827d055d 0x203610c85e68397 0x184223cc4791079 0x1bca409c5f108b2) (w 0x20566d181770ab2 0x15642ce8f6d107d 0x154412b800c8b3b 0x156c13484930ce6))))) (q (q (q (q (w 0x11a212bc8350a9e 0x4f46f7804704fe 0x6441348a9f04ae 0x20543cf8367106a) (w 0x95c158859c84af 0x95e1a08a730ab2 0x3a1413a8cfb0df9 0x9fe3bf881a84d3)) (q (w 0x46a158c4dd0add 0x30e456740318062 0xa06140827d1e7a 0xd9e59b900b056d) (w 0x153e66b8a0f1091 0x2d222a8c2330429 0x3ec054455989ee 0x167607d86be8ab7))) (q (q (w 0x22ba3bfc31311dd 0x132c3f0481580f2 0x19fc24a47e1875a 0x32642b648179f66) (w 0x8e44628fb09053 0x180c2ee82148473 0x20bc34d85950d9e 0x19dc3dc4603975e)) (q (w 0xec0f9822f0c06 0x261c75a82f90576 0x27ec3b28e85010a 0x1be435c899504a2) (w 0x8be035817d1132 0x8ba301c07b14b5 0x16c06387a708ea 0x3ecc3d080ed18e6)))) (q (q (q (w 0x8be7d887b51f62 0x265433bcf3f199d 0x3ad435c81d31ee6 0x29c4223817d130e) (w 0x8bc3f084bf03f2 0x1ac07680c71f66 0x180c3d08b250996 0x8be7d8879f00b6)) (q (w 0x20bc33d82131cbd 0x26042f7869b8c9a 0x74c32685431082 0x17be02d89871d6a) (w 0x64446a81570afd 0x2c9411786230bde 0x31c7d886030f42 0x1ac3cf84cb00b6))) (q (q (w 0x260417c8422845f 0x1e7c2658c73015a 0x19dc4204423818e 0x16c51f8423108a) (w 0x74c0be86b9132a 0x323432687a1130e 0x31c035879f0956 0x1f72211c22f08fa)) (q (w 0x65e41e883f032e 0x65c4c082f917f1 0x108c0df846d02da 0x11c076805b088e) (w 0x11ec25684a9009e 0x132c11783970732 0x10f4035879f018e 0x6440b681ec832f)))))) (q (q (q (q (q (w 0x1ebc6f8856c8847 0x10f40df844702da 0x22645928741147e 0x1e84211817d032e) (w 0x31c646804f008e 0x1ac3cf80ed00b6 0x8bc25484ad08f6 0x132c63980ad001a)) (q (w 0x8be3268fb2832f 0x1cda0cbc1970889 0x1e947a284238272 0xfdc11785ef8f5a) (w 0x11bc1ef800d0f62 0x180e23a87a6845f 0x76e2de8a6703b5 0xbac2f781131f65))) (q (q (w 0x8bc61a83f703b6 0x16c30183df08de 0x31cc07681970886 0x31c056879f0996) (w 0x8be21188a083b7 0x31cc05688bb03b5 0x3fa0cbc1970996 0x38dc0cb80ad001e)) (q (w 0x299c240839a83b7 0x279409a817f0b1a 0x8aa211c01f0b4e 0x16c0ee88d50a92) (w 0x16c46a41dd8322 0x323c68c81910af6 0xf7c2f741dd83ba 0x3ae40ee846f018e)))) (q (q (q (w 0x65c0ed88170f3e 0x67c19645bd815a 0x1ecc3d682130272 0x1e847a286b51232) (w 0x16f40fc87a5191a 0x3ae40ee8495102e 0x1e7c0ed80ad032e 0x1eac3278fa9018e)) (q (w 0x133c1634197832e 0x12ac5f3419f832e 0x3fc0cf8c8f091e 0x65c26780ad004e) (w 0x20920cbccf901ff 0x65a0cfc54f19ae 0x40c01380250846 0x33e20cbc0ff015a))) (q (q (w 0x11141fe81db89e6 0x7c0138025000e 0xe6424a80ff0206 0x65e0568197091e) (w 0x1d040eecf0f0f5d 0x111c1ef882889e7 0x7c0138135088a 0x1ebc3d687b90a62)) (q (w 0x153e17c8112826b 0x3f4379866f0269 0x4d605680ff08de 0x4862e681210019) (w 0xfe42b688b30889 0x111c00687af1dd6 0x5b2090c12112e2 0xdd4416416d8366))))) (q (q (q (q (w 0x111c27945bd8ada 0x9447a289711132 0x1e842dc800c89e7 0x4863cf812109e6) (w 0x1114027804702d9 0x23546ea800d07f2 0x5b4337812082db 0x3fc063813501d6)) (q (w 0x188c25484ad015a 0x65c26584cf03f2 0x330c40d41218cf6 0x3fc0b6cb59026b) (w 0x65c09084870b1a 0x13cc646827e89e7 0x163423d84cf01fe 0x9fe0908197090e))) (q (q (w 0x163413f83f702d9 0x4840cb80ff090e 0x35bc533810482db 0x133c265846116b2) (w 0x1ec16c85e684ff 0x6962c68cc5034a 0x7bc03d82d91921 0x2bdc4cc8cab034a)) (q (w 0xe6409080ff004a 0x65c26584cf0c46 0x3fc2c6813502da 0x3ecc09ac121032e) (w 0x1f641ba86ee834b 0x1eb47f285bc83df 0x11bc0f78461088e 0x21a47978eea83df)))) (q (q (q (w 0x1e7c09a81a503de 0x65c26584cf02da 0x1e8a1bac0c701fe 0x3da4350832f05c2) (w 0xb8609c8a0d00d6 0x14c41708f2f1a05 0x1b6c64687a10f5e 0x1ad435c83df1232)) (q (w 0x20da170c8a1045e 0x20b4298832f9e5e 0x7bc237837505c2 0x5b43cf8135034a) (w 0x65c26584cf0242 0x199a090c0c701fe 0x48446a831f0c02 0x3fc056800701fa))) (q (q (w 0x4860cb81350996 0x48413f80ff1e35 0x4860cb813508fa 0x11ec0ab851b087d) (w 0x10fc39583fc826b 0xff4506881a82db 0x5b40ab845708fa 0x3fc05688af026a)) (q (w 0x4840cb84cf0996 0x206c6738cc282db 0x11140bf815708fa 0x5b45bb89e50886) (w 0x65c26780ff16b2 0x133c36a416d8242 0x15ea0d2c19702da 0x11f42548113021a))))))) (q (q (q (q (q (q (w 0x132c0d2815708f6 0x1c07e8121032e 0x44e05680ff02da 0x12ac2bd810d1279) (w 0x110c22d8157145a 0x3f4089807b191a 0x133c090816d000e 0x2b407f81970996)) (q (w 0x55c23e8f2281ff 0x28c4647410d9ec6 0x6bc47a857f0afa 0x1592089c0ad0202) (w 0x4d424984151e5e 0x6ac0c284a9087e 0x132c267857f0af2 0x48608680ff015a))) (q (q (w 0x4840898ce919f1 0x3462086c10d01fe 0x3e405685790a3a 0x3ea2089c0ff021a) (w 0x323c25381218922 0x43407c80ad0226 0x193c240411381fe 0x3fc07c87aa826b)) (q (w 0x2594651886e82db 0x3cbc24086eb1066 0x1fac32786f9102e 0xbe459e837d110e) (w 0x198c333858f0b52 0x6ac0c884ab146a 0x1e8425484a70af6 0x7e433d8494832f)))) (q (q (q (w 0x21245fa89c6834b 0x125441e8f2f033e 0x4d442288430356 0x1e842bb8197102e) (w 0x117c22d844700b6 0x55c25484a70af6 0x129c2558a34826b 0x65c0f18a38832f)) (q (w 0x5b40d28135001a 0x116c0ab845f094e 0x16c07a80f90226 0x43607f80ad021a) (w 0x1bda089c121091d 0x44c1cb839908da 0x3d408680ad001a 0x44a090c0ff01f2))) (q (q (w 0x3e408680ad1332 0x271407f411381fe 0x3e6401f87c2826b 0x27cc2718b41157e) (w 0x2c943f887a6832f 0x1d042b5899702e6 0x131c398872d0e02 0x12b40c88f2f032e)) (q (w 0x123c68c818b009a 0x2a4c220839d092a 0x11bc06384431d4e 0x5b4072805b021a) (w 0x3e440b80790f42 0x3fc0898c13015a 0x1d745d741978242 0x3cbc39f887d0b92))))) (q (q (q (q (w 0x12540c583df0322 0x1e47538a930882 0x21e402d883f04ea 0x3e440b882d0426) (w 0x21dc09087a1015a 0x3fc0898c13032e 0x44e07f89c5021a 0x12ac3298acf0f61)) (q (w 0x1a3a090c9df094e 0x123c1cb84ab159e 0x2b40908ea7160e 0x4d4089816d01f2) (w 0xf4c236411381fe 0x108c4d1412197e6 0x1fc012811319f2 0x76a09ac02701fe))) (q (q (w 0x9c01283f5092a 0x4d405681130202 0x44c056810119b2 0x3dc056895a804b) (w 0xf4c331410181fe 0x6140bf84430736 0x132c26786230c02 0x308c006413581fe)) (q (w 0x133c07b80ad026a 0x406012810101fe 0x206c25f8acf0241 0xe64255847d0b1a) (w 0x132c089810d0202 0xfe44d84101804a 0x9607f80250202 0x9407381131e45)))) (q (q (q (w 0x2054222402581fe 0x4360d382a08203 0x44e08984cf1e45 0x9408980ad0201) (w 0x1e40f4402581fe 0x3fe0128c48815b 0x4060fc85891c15 0x1c07e84fd0205)) (q (w 0x3f45d4810380b6 0x44e106805b000e 0x2f8a090c49300b9 0x1c07e81110226) (w 0x290c479411180b6 0x3f40d98111024a 0x446081805b000e 0x350a089c1b31491))) (q (q (w 0x81c5d4413580b6 0x6cc1c3811303a2 0x44405e810b0206 0x2f602d800701fa) (w 0x16c3d18e8d1a09 0x2f605e8103165a 0x23cc092820d1751 0x6cc1b18b2d02ca)) (q (w 0x1c18f80fc8217 0x2f40858a7b00b6 0x16c00380fd0206 0x291207ec897017b) (w 0x13246774103836e 0x2b9c0128fe88217 0x3064089cb910223 0x5b627a8110824b)))))) (q (q (q (q (q (w 0x4420c2c44d09c9 0x4dc0bd41978efa 0x324712413780de 0xefc0228712834b) (w 0x3cac5438095002e 0x114403a895f1dce 0x116451817a802f 0x5e2056c0ad2049)) (q (w 0x76e09c81af94d2 0x2d820f4c0f31d85 0x3bc09d800b0012 0x8363c1814483df) (w 0x1e8213fce4d0f41 0x9f439942e183b2 0x83e107885e86eb 0xd6639283590add))) (q (q (w 0xefe53c846b0c41 0x3a7a069c0d30a19 0x287c1e843d39042 0x23521e8c43d09a2) (w 0x13f408843f589ee 0x24fc104811e87f3 0x82605d84f7036a 0x1da21fec9370f41)) (q (w 0x24145d5441583c6 0x113426a44238a62 0x7e41d0443d9202 0x339474a822a887f) (w 0x6747a4422b836a 0x111607b89f4833b 0x346205ec00b0179 0x16c4dc41218242)))) (q (q (q (w 0x115e0e785ba889b 0x3afa22dc45f0969 0x117c71944618ae2 0x6562ff819488db) (w 0x2a2a234c00b08d1 0x20c2240c1110eaa 0x2094419883714fe 0x8e425389e0890f)) (q (w 0x3ea441a83ad0222 0x23540cc81ec8473 0x8e611c83028333 0x1e944eb87b70d35) (w 0x13c0938fa907ee 0x8e43d3805b164a 0x3daa247c05b033e 0x3ea424787a112f2))) (q (q (w 0x53c0f6804f00aa 0x16c2c9405580b6 0x1e40f6448f8322 0x150a247c05b091e) (w 0x1a6c0e987ab075a 0x3ea44ae89c30c9e 0x1ec3d08b250f4e 0x154247823900d6)) (q (w 0x1ec202ac05b033e 0x193c32687ab141a 0x16c38c8290891f 0x2e741848e868923) (w 0x3ea41fb848e892b 0x1c34b405580aa 0x11ec324448f87ee 0x1ac40f1848f0216))))) (q (q (q (q (w 0x323444a85cb004a 0x3ea41fb800700f6 0xf42085c0550472 0xfdc2e58395074a) (w 0xe9401286a8874b 0x3ea43408fa9000e 0x5c416282ac87a3 0xfe433081bf05e2)) (q (w 0x55c012858d17e6 0x11c03c84a70cf6 0x4440cb8927074a 0x42c1e882c7141a) (w 0xfdc0058055028e 0x19fc11c8fa900b6 0x5e43cf40558ce2 0x1f9463a882c8217))) (q (q (w 0x3ea20a3c73f10fa 0x1543d182398ca2 0xb160f18d8c80ab 0x67a1d2c9230af5) (w 0xefa1e8c14d027a 0x5821dfc5af0502 0x1ee21fbc0ef087e 0x1e1400d448f98fe)) (q (w 0x19f4054401b962e 0xbd2054c1f9003e 0x7e2256c26b136e 0x2a411080090c86) (w 0x3ec41a40a983c2 0x1a2a054c1f90152 0x210a110c3471fae 0x370400643479456)))) (q (q (q (w 0x12fe0718a8c896b 0x2332263c5dd0ac5 0x7ea264c531121e 0xdf46dc82bb078a) (w 0x7ee37c874106f6 0x2fc2258c3770961 0x3cf2265c5af0dce 0x12c2271c3771722)) (q (w 0x32e2167c4e3059e 0x1ac02242b98572 0x3a7c4d982f912f2 0x138e0f1871904de) (w 0xc8a272c4550a19 0x1c42279c0cb0a5e 0x10c421783a307c2 0x13cc2b687410e3a))) (q (q (w 0x1af409b817d0196 0x32e22884e909ce 0x9dc2d6840f1535 0x8ec0fd43e184f2) (w 0xf841bd86070c0a 0x1d5c0bd88990df2 0x15b41c985310a22 0x1ddc217842d1cde)) (q (w 0x139c06587250e96 0x1812065c45109d2 0x1c943bb8039081e 0x41c45083508477) (w 0x1af41bd837d05fe 0x5e2083c23b0e02 0x16b409986070d66 0x41c0e181a5000a))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c37a87570746 0x14bc2868d8f0726 0x13a427385310a66 0x32c039806f08a2) (w 0x15b448a83e4820f 0x2e405086b68477 0x4dc0d281788143 0x26ec3bb86068173)) (q (w 0x239421841a584ea 0x4e441243518866 0x349c05643a3907a 0x2b662a8f910322) (w 0x1e421f0c1911b59 0x2743da81e5122e 0x7e43d687b307c6 0x16c3288f1b1f52))) (q (q (w 0x1ea41f0806b064e 0x16c3d1819118aa 0x1ebc2b386f3015a 0x2b627a9014813b) (w 0x12640ab81870afd 0x1944056805d032e 0x13c0a78057031a 0x2c226805b0f46)) (q (w 0x2b202bc09d0322 0x62c03c809d02be 0x1e8c328819100ae 0x3874051405780b6) (w 0x13d447c40ad89da 0x13b40888d04829f 0x1e8c0c8824b02ae 0x13320afc09d00b6)))) (q (q (q (w 0x64480a857f09e2 0x57c04e85ff09ea 0x1743568088830f 0x11121f0c54502b2) (w 0x9c40ac80891616 0x1ed45b683e115be 0x2740c8815f030e 0x134a0acc05704a2)) (q (w 0x152409083c91362 0x1e2c2bf85531906 0x564693861709ea 0x15e04e819100ae) (w 0x116c6a5858308cd 0x405456f857f0ce6 0x27402b867f09ea 0x34f423441598322))) (q (q (w 0x185c1c5808900a2 0x325c09f83570c7a 0x94404e819102b2 0x160c278405780ae) (w 0x133412b81598c66 0x27480a81910afe 0x32c42fe800c82bf 0xa0c017808311fa)) (q (w 0x53c49283a50222 0x16c0c88adf02be 0x15c3d081d9013a 0x1fea02bc09d09ea) (w 0x185c02d87a30ca2 0x373c02b86f30d96 0x15e0c880570de6 0x113204ec0bd0019))))) (q (q (q (q (w 0x44407084991f66 0x15ec26686c502ae 0x15c1a084f70afe 0x84c3d040bd8322) (w 0x3147f984d4829f 0x276070809c818b 0x2f46ea831500ad 0x23cc01881d082bf)) (q (w 0x27402b403181d6 0x136204ec0bd1baa 0x18c453811d003a 0xe1a0c3c0eb0062) (w 0x76618d811b040a 0x18c1268d1313d5 0x3405881d903a2 0x5d40248187013a))) (q (q (w 0x375402b819102de 0x47a024c15f017a 0x2cb4031c31b09fa 0x1241b18031013a) (w 0x15c0af80bd1baa 0x3ac01940498322 0xf3c26c403389f6 0xcc04e811d023f)) (q (w 0x15c0c8854b09f6 0xce02480bd1baa 0xda024c4fb023d 0x15c0c8804900c6) (w 0xc7c08d4037813a 0x15c0c8809d006e 0x5ac6d7815a806f 0xc41b18033048e)))) (q (q (q (w 0x2f46ea819102be 0xe1a019c057006e 0xc41b18033063e 0x375402b8191006e) (w 0x162a018c15f017a 0x7609184d9003a 0x13f418f8ba901fa 0x15c01880bb0322)) (q (w 0x27b2018c0bd1baa 0xf62019c8fb09fa 0x1c2201bca7b02ca 0x13c019800d09fa) (w 0xc414a819111f6 0x343c3d0403180ae 0x1e8c32880308093 0x1d5426d403180b6))) (q (q (w 0x644019405789b2 0x62409f8a7280c7 0x18c07b80310322 0x1eb440387b2813b) (w 0x1e8459287a50f52 0x174035807d16da 0x6444f1818d13ee 0x27403180f70062)) (q (w 0x147c0c4407d824e 0x13d407b84d70af6 0xc40c8802313ee 0x64407b818d00c6) (w 0x7e403e818880c7 0x3ea403180f70322 0xc446a406380c6 0x16041d58c8280fb)))))) (q (q (q (q (q (w 0x18c018819111aa 0x27603180310c06 0x2ee03180310c05 0x18c018809d03d9) (w 0x18c01883f4813b 0x18c0188603013a 0x7b427b9016813b 0xc40c8860311aa)) (q (w 0x2f604e83d500c6 0x3f61358d4104d9 0x152464181212009 0x2405f81570af6) (w 0x13dc075811d013a 0x31405e81910176 0x64405d80eb09ee 0x18c46a80bd0012))) (q (q (w 0x13dc2bd40638062 0x180c03e85490322 0xc40f6409d8062 0xc404e81ec8177) (w 0x15243de857a813b 0x2fe0188a72817b 0x62407380f9017a 0x2f603186d70322)) (q (w 0x2f4018828d13ed 0x2f401881a3013a 0xc40d1409d813a 0x31626e8110817b) (w 0x349a075ca570735 0x46e031800d0322 0x64408d813d0311 0x2f401889f701ce)))) (q (q (q (w 0x17431a8c82823b 0x47e50f8ce50af6 0x3b22090c0310f4d 0x18405641238322) (w 0x160400684f7027a 0x18c0c885571a4e 0x6240278a2480c3 0x2fc07385590ece)) (q (w 0x48a0afc19102b7 0x40ea030c15f00c2 0x172091c9a716da 0x2b4804812302b2) (w 0x250c6f789a7008e 0x1840c8811b027a 0x47404e819102b6 0x2b613a851680c3))) (q (q (w 0x38449f82091b3d 0x38627b80630322 0x644328805d0af5 0x18430184f7013a) (w 0x87c3cf411b8062 0x1ecc3d280390e3e 0xe74237849303f2 0x1e8c07684d909aa)) (q (w 0x3842808d870236 0x7b43d687a909ee 0x18404e80310c06 0xc403088d5088e) (w 0x386030807c813b 0x19343d180ed0839 0x184c080411b8caa 0x1ec20acc47d023b))))) (q (q (q (q (w 0x55c27b81110236 0x27403080310c06 0x3fc503409d81c2 0x64412588d481c3) (w 0x18604e80610062 0x47a04ec3131759 0x15fc52280bb0cfe 0x1840c8847509ee)) (q (w 0x48a03ec12100fa 0x11c328824b0ff6 0x1e8c07380bf0316 0x1840a6818901f2) (w 0x18c006807d0322 0x18403e81911982 0x2fe08f8db68177 0x1f4660894b0175))) (q (q (w 0x18e031819100c2 0x2adc4fb40bb817a 0x18403e80630176 0x2bc1b440318062) (w 0x34053829d03a2 0x7f410385a480c3 0x1f601787a080c7 0x2ee24480f109a9)) (q (w 0x6a4596813d08d1 0x3fe06388b6817b 0x37f208dc33f06f5 0x240c6e8411f84ce) (w 0x3aa47d68f3c8243 0x56e17c809a8247 0x21a20afcc8b0f41 0x31fc43e4165914a)))) (q (q (q (w 0x3ccc78f416b82ca 0x3f465c416f90da 0x76618982c2830f 0x81626084c512c1) (w 0x82612d843704b1 0x61e0f182b9030d 0x87e4168f0d1061 0x190a126c0c716e1)) (q (w 0xbe426141bd837a 0x1ad448c80670b82 0x4e41a1824d1142 0x94e4808252849b) (w 0x25e212bc24d0f41 0x1a4006807b05b2 0x25e212dc3ad046a 0x61a133c18715e6))) (q (q (w 0x1be40358899093e 0x9ae09c837d008a 0x9b608883ad07d5 0x181a138c0311069) (w 0x1b0a0fdc45103f6 0xcf40fd8c092092 0x265437c8dd1067e 0x2a1435c88990a5e)) (q (w 0xb5c2c788a116ce 0x61a146c4510272 0x301c4b487a100d6 0x4e416b858f07c6) (w 0xb0e0c387a0853b 0xb6603580c7030d 0x20622a85ab0101 0x61e0f181bd030d))))))) (q (q (q (q (q (q (w 0x6f6224853d0ad9 0xbfc34e8d8f06e1 0x1db40fd42ff837a 0x1e8208dc6f90236) (w 0x133c35841fb9ebe 0x25e402c89ce862b 0x1540f4800c8637 0xf4c0064357959a)) (q (w 0x18421c3c1e306c7 0x35c0be43a5882e 0x8ae115860281af 0x17021d5c5331195) (w 0x1bac48989390a32 0xf261a186f90df6 0x3821e7c7ed06f1 0x3f21e9cc831c3a))) (q (q (w 0x78422e82f5053e 0x1a43d040fb81f6 0x302a0f0c00d00d3 0x3be46fe4097812e) (w 0x22644b187410a2a 0x3cf21eac5310d6a 0x17b45c883bf1352 0xefe76c8a7915d2)) (q (w 0x1c041eccbaf0f49 0x9bc3dc81dd0e96 0x111c319846506ee 0x193c3d5866f077e) (w 0x2e4476b839a877f 0x294106825887c3 0x1dfc3d081bf19e2 0x7440e58ef104fa)))) (q (q (q (w 0x107c13781fd1ad2 0xddc7ae85f10836 0x5dc5a983e10732 0x72e67081d30b5e) (w 0x29e479e82811351 0x16bc56582a92016 0x8340e5860a841b 0x58a0e5c3bf0b1a)) (q (w 0x9f64cb819f129e 0x1e3a140c2c90b31 0x5d437d8997033e 0x199417c82cd0156) (w 0x1e82055c5d50596 0x744052825d04fa 0x3b640df80ab084e 0x29e41378425161e))) (q (q (w 0x2be41cc8ae90bb6 0x13742d78f2f03f2 0xc6433240ab8502 0x17e459b41758baa) (w 0x5d40e883211d52 0xa043dc80ab09fa 0x16bc0bb8ed90b62 0x772055cf2f03f2)) (q (w 0x9bc1be86ff1202 0x5d679e82f903ca 0x2b3c0ba85f91595 0x2ac2238f2f0b5e) (w 0x9bc1ec41758396 0xe6c3a583770e02 0x13745f087b91156 0x111c23587af02ea))))) (q (q (q (q (w 0x72c0fc8f2f0156 0x67c58281628157 0x3a7c3d14175932e 0x1914311859b0ca2) (w 0x3f20e5c667189e 0x1ac7b18f9703c6 0x1ea41f1813912d2 0xdcc3d987a50f5a)) (q (w 0x1eac0e582f9167a 0x72e3da85a90c9e 0x74c063831509a9 0xdcc678892d1302) (w 0xbe40bb88ed0f42 0x20d42c686231ec6 0x72c33586630c8a 0x2ac554866f0f6a))) (q (q (w 0x30b47498a868397 0x1e841b98cf10f5e 0x16da0eecaa902ee 0x77432887a31bc2) (w 0x2ac2d4865b0cc2 0x26ea0eec1cb09ba 0x1e841b9874b19e2 0x16343d788ed1156)) (q (w 0x77432887a30cde 0x2aa40bb81cb09ba 0x2cf474941cb8156 0x286c74f84e305f2) (w 0x78c0c38e1104de 0xdcc08a41dd82ee 0x7747b1427d8156 0x72c0558aa904fa)))) (q (q (q (w 0x1fcc74f41dd8b52 0x99c1378a1b00d6 0x78c0c380c71c22 0x1634476426782ee) (w 0x19443d1827d04ce 0x72c32787ab03ba 0xa5c05041cb8156 0x1a5405c8c0908ee)) (q (w 0x14bc286870d0646 0x1bc039823b020e 0x1be27480cb09ce 0x9346e8849b0f41) (w 0x21a443e88790686 0xdf2050c82d109e 0x9343c940b984f2 0xb6454340cb8992))) (q (q (w 0xd944134107950a 0x301c0fc888683bb 0x2154447824d0f42 0x214a11dc2d70b1e) (w 0x9343d0803f03f2 0x77411d845110b2 0x16a4476426791ca 0x2b6c2c38c410f42)) (q (w 0xd3410a88311812 0x374409b88f718f6 0x24cc35e87991272 0x1d043a185850e02) (w 0x15b438386d10e96 0x14c416086c10d86 0x5dc41b88271066 0x143213ec2d70b1e)))))) (q (q (q (q (q (w 0x2a145b387d509d2 0x4e406380ed007a 0xa74065888a8553 0x163c32c82a903f2) (w 0x2baa065c4bb05ae 0x1e4a126c24d061e 0x1eac2608205020e 0x93442c80cb051a)) (q (w 0x32e13e823b0272 0xef41e28b3307d9 0x5e2083c70f0726 0x130403986bb0262) (w 0x41c360835909c2 0x22ac2b681bd0a76 0x226438e89951202 0x1be437e86ff0e02))) (q (q (w 0x21cc43783431ba2 0x99c065882b109a 0x3cbc2c782d70142 0x2eaa050c0ab0396) (w 0x10ac16e8a8f0e6a 0x223c0ea88cf1142 0x3e92065c13908a2 0x22840fc82dd0c62)) (q (w 0x21641a1813903aa 0x23940ee80cb050a 0xbec05c40cb9b62 0x72467181f68173) (w 0x31ec64086950eb2 0x1cc06b41078266 0x41c0fc821e80e7 0x24e409b80b900e6)))) (q (q (q (w 0x1c0435e8913132a 0x1d2c3a087450e86 0x20cc40785310ada 0x1ce2c78837104e) (w 0x1ee421182dd0079 0x3cbc06580730f46 0x28405581cb0f5a 0x2ae0ea88a080e7)) (q (w 0xb8c5d588e70b81 0x21f440c80ab05ba 0x1cc416886902ca 0x1ce0e58f2f0142) (w 0x742050c3091ca9 0x17dc055c25d06ea 0xc0411082fe8173 0x1f3c48c89390e82))) (q (q (w 0xfec35a88990b2e 0x1e8403a8edf1c56 0x7e429881390172 0x31c21e40b98f56) (w 0x15a40ed86f108de 0x2ac3d08213065a 0xd0c09c80b910a6 0x1eac0fc85f70a62)) (q (w 0x32e0638a648173 0x2e4223803d0ada 0x3d2429887ab05b6 0x1e9409c815d0686) (w 0x2e63d680731ed6 0x40aa06bc0f302c1 0x3fb206ac12701aa 0x9d408d41078cde))))) (q (q (q (q (w 0x3b7c44c864d1fba 0x3584065803c8263 0x14c47ee803d88a2 0x39ac09c81070686) (w 0x31c6e940cb8d1a 0x226448988a10252 0xedc5fb8622820f 0x137403784eb0776)) (q (w 0x14bc08387411b72 0x11441f187bf0a5a 0x12ec3268fdd1cbe 0x14c43df406f8272) (w 0x1bc442845107c6 0x39ac3268fdd1cbe 0x1a32037c55b0d1a 0x39ac03787a10262))) (q (q (w 0x1a0405c80730196 0x1be0398e6100e6 0x1d2c35e8b2702f9 0x7e2065c7410e3a) (w 0x16445f2410780de 0x20dc29884c70ada 0x20cc0ee88311e5e 0x3992098c82f104e)) (q (w 0x5dc443816914b2 0xd0c298803d0272 0x4c409c8f2f0f72 0x228404b85c0807b) (w 0x1c0435e86a31756 0xb7c3cb827904ee 0xa141a18f5513fe 0x3cbc429885510b2)))) (q (q (q (w 0x41c09882d7007a 0x1eb403780b900e6 0x9e4649403d8f5e 0x84448c8b290b82) (w 0x6bc11786b505f2 0xd0c16b88a100ce 0xf40398f1a80cf 0xe9c27c862a807b)) (q (w 0x2e4439484d480df 0x26ea039c3770962 0x399c392807304de 0x7441758ed9088e) (w 0x338433884950ea6 0xe7447687a1158a 0x1d42d7858d0b3e 0x19ec2c688ed0f42))) (q (q (w 0x25e01e88350b5e 0x132c16782eb00e5 0x1e8410988b504de 0x214c67088ed03a6) (w 0x21641a1867b0b1a 0x25c41a85af0ce2 0xea204bc7a5007a 0x19c401e40b989f2)) (q (w 0x35840cf8120820f 0x692090c52b0a96 0x19ec01e413180ea 0x135435e8c04826f) (w 0x3cac21884dd0e4a 0xc6c800416188a2 0x4840b0806b12f2 0x3d7c1ce83150f6a)))))))) (q (q (q (q (q (q (w 0x4862da858d03c6 0x270a0b0c3150b4d 0x25947b98343164a 0x4843d080750b1e) (w 0x1e9404b8107026e 0x11440984169807a 0x16a409087a102d2 0x4dc0838097007a)) (q (w 0xe7426e8bb0820f 0x1c943a58e671b72 0x1ed422882751376 0x163447687a100ea) (w 0x20d404b8137020e 0x14ec31d840c820f 0x3e943438b3305a6 0x23b449c89950b52))) (q (q (w 0x37443d086fb0dfa 0x21641a1803f0bba 0x19ec2c688530ce2 0xf404b810710aa) (w 0x25e01e8fa90f4a 0x3daa083c4f9056d 0x29a40bd4097812e 0x4c6188869e8243)) (q (w 0x25e01e80971f51 0x1eba09bc39d0c59 0x5a67b18097812e 0x5a401ecfa90079) (w 0x2fc254856482d3 0x6e426a857b148a 0x40c05f4179818e 0x2fe0bc8d4f036e)))) (q (q (q (w 0x2c6c29c861b0a49 0x13d479780be8207 0x1ecc04987b8817f 0x3cbc0fc879d0f5a) (w 0x1eac27a805d0f16 0x1f7a049c3410cae 0x213442c8853066e 0x1e2c79781f90126)) (q (w 0x258c48c84f500ba 0x1eac05f86b51272 0x1f6a049c3410cae 0x209c41888371606) (w 0x1ad44b180931056 0x17405f8f2f0f16 0x7e432b87ab09ea 0x3ea402d87a30682))) (q (q (w 0x24e02d87a30ca2 0x24c3d78aa91e21 0x37f447240bf8232 0xd4448e41798ade) (w 0x26f436e893b0e46 0x23320bbc17700ea 0x1f54035813907aa 0x166c18f80fd019e)) (q (w 0x1ebc30086630cce 0x13641ce81770f42 0x31c02d872109aa 0x24546dc41778f66) (w 0x1f4409c85311ada 0x13f406787cb0faa 0x1ecc02d817709ba 0x2ea40d9801c82ef))))) (q (q (q (q (w 0x4427e831f0fbe 0x5dc42788590f8a 0x7e406682e505c6 0x24c08c80bf018e) (w 0xe147a687a51e5e 0x19447d483850ca2 0x23343e04011870a 0x22f427e806b019e)) (q (w 0x36c06687ab0222 0x13bc082401d818e 0xd047d440938222 0xf9c22a80d2817f) (w 0x11bc4b18a87016e 0x1ecc3e886b50272 0x33400e80cf1516 0xe141a080c703f2))) (q (q (w 0x44427e84dd017e 0x44c0bf806b1832 0x4425083ad00b6 0x11543858a76803b) (w 0x1c9a05bc86f10e6 0x11bc22a8b431f56 0x37f4296822f111e 0xf7c02987b3016e)) (q (w 0x111c4938c1b1e5e 0x27bc3a0856f0ad6 0x740be86b51132 0x12ec05f83410b1e) (w 0x3064200811109ba 0xeb4089817f00d6 0x13d43d780110942 0x7600884a10222)))) (q (q (q (w 0x22643a08dfd065d 0x20ac41687c111c6 0x13f40bf806b003a 0xeb408984dd09ea) (w 0xe1405f84a10222 0xe02008c0110682 0x33c782401d80aa 0x2a1c2b781390e96)) (q (w 0x2de08481d080a7 0x4600880310941 0x169205fc0311e99 0x4411440cd873a) (w 0x12d465940118f3e 0xbe47e8083005e 0x129c61189af09b5 0x4441d68283022e))) (q (q (w 0x1eac7d480110107 0x33e68286570ca2 0xe12069c9430019 0xb2c1c540cf819e) (w 0x16bc1c681d1062e 0xcc01b40db868a 0x1e5418f829501ce 0x1943a8403389fa)) (q (w 0x195c3d58d050f4a 0x1943d24037817a 0xc9c68280371d1a 0xcc32b87ab1a4e) (w 0x327a019c6570f56 0x244c4ca893905aa 0x35843a087450e86 0x191a01bcd1f08a2)))))) (q (q (q (q (q (w 0x21bc3f581ad029e 0xcc01b8833111e 0x33c11c80110f52 0x1ebc18582310f66) (w 0xcc06d8d048067 0x24a019c05b0f46 0x2e0c3dc4037811a 0x1e9403281111552)) (q (w 0x6a432b87ab0f3a 0xc2c0198d050022 0x1ebc3da82310f66 0x79205ec0c10067) (w 0x19443d5873915c6 0x2f42d985af0cae 0xce1188d050066 0x21ac6e28d6d10fd))) (q (q (w 0x13d402e9014817b 0x1fa43a6886c8183 0x86c3d040cf9116 0x226128808881b7) (w 0xa22042c2510109 0x1dc3d040e784a2 0x41613187a080ef 0x1e8203dc07b0f41)) (q (w 0x9444b8414f8432 0x5ee12881ea82ef 0x19020d2c2511351 0x94452041a984a2) (w 0x6ce128865c835f 0x1e820dbc2511989 0x34743d040e381c6 0x72e4f487a08373)))) (q (q (q (w 0x1e820edc9c10f41 0x9445fd41dd92b2 0x7ae37087a083c7 0x1e820fbcceb0f41) (w 0x94415742059cba 0x86612f87a08423 0x1aa210dc2510bd5 0x944355421f84a2)) (q (w 0x8a62fe87a08443 0x183a117c6c70f41 0x3e243d0423b84a2 0x97679c87a0849b) (w 0x403212fc2510ee1 0x1b943d0426384a2 0x9de1288bca84cf 0x1daa13ccfbd0f41))) (q (q (w 0x944397427d84a2 0xa2630e87a08507 0x1e82146c8fd0f41 0x9441134035806a) (w 0x99613287a0844f 0x1e82020c0410f41 0x9442b042959dea 0x80e1288202853b)) (q (w 0x1e820d6c1ad0f41 0x17343d042a9a022 0xa8615087a0855f 0x1e82164cd2b0f41) (w 0x9440e342cb8662 0xb361e387a0838f 0x1e82167c5c50f41 0xfbc3d0410d821a))))) (q (q (q (w 0xb6640687a085ab 0x1e8216dc3490f41 0x9440f742e59966 0xbee20a87a083df) (w 0x1e8217fc4910f41 0x7643d042c5858a 0xc3e25f87a083b3 0x1e8218ac4ad0f41)) (q (w 0xae43d040fd81fa 0x2a605487a08573 0x1e8205cc2510171 0x4c43d04187830e) (w 0x94618d87a08263 0x1e8218bce110f41 0xbc3d04319870e 0x96e12d87a0805f))) (q (q (w 0x1e8218dc55b0f41 0x3ec3d040ab8156 0x9ae13587a081f7 0xca18fc5b51855) (w 0xce02d87a3017e 0x8e432880831e99 0xcc68280110362 0x19440608f4c8107)) (q (w 0xcc04180110472 0x2cd40814011870a 0x20e00887a68067 0x30606e87870311) (w 0x69c07189f1061d 0x1bb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,76170813119897921514856480),(2,224851335921670),(7,13893034119),(8,1581242),(11,18777475346039407842518329999451488287),(12,127008694198473),(13,326709956585003488761982289980815722135566),(14,8523382168583599734918),(18,14161666199),(21,64987068548196707719037063),(22,8892371092702020108440),(23,70729798237259824767254574),(24,1761313),(25,563013181447299101),(26,8523413676186322133038),(27,8523377664983972298867),(28,12322906976431257542726),(30,554659404363947973068988874783),(31,309519165923789298674753200160),(32,8670902060382340440110),(34,19647110820264355939172366),(36,87420973473838),(41,36225154660049913781514436500005314574),(42,14698537099),(43,8043748798918967836787),(45,1581239),(46,995415378846400626),(47,102816619585687),(48,626459624078972236524669714566),(49,127006882013353),(50,977368534273679392),(51,16717318928734647122732547577992794726103400005654),(52,8634008573885799260206),(55,9298244507668236132467),(57,623994626103827574898491048051),(59,87420772114478),(61,113809051181102),(62,932333094467428398),(64,279803768576577352367650185248),(65,1523776),(66,711647365468045359),(68,927820147581829167),(69,76170813119897923394715680),(70,981902930159935603),(72,871585958027008451779867836448),(73,1040449725315743886),(75,554659404363948011002140033055),(76,132503030833198),(77,18943669410322057190275958781503733807),(78,1040450275608289433),(79,1085466478122434606),(80,118209782390931),(81,544757696257681158551681302668),(82,544757697290793403921059741836),(84,129204898291758),(85,1085484072388952110),(86,37783101309038718284652591),(89,116010826260627),(91,8892371098749065560178),(92,8560329705974398525487),(93,986407080079646867),(94,7018293148323141635529339782684731),(95,450593),(96,67706930168806900073914401),(98,127008023109721),(101,874050957662197947152369704974),(102,127558852329543),(103,777502515631912631258514415666),(104,1139534415279825069),(105,7637672709877845344390),(106,41875144537137545794730024174260314139),(107,8486470661088258187378),(108,1035945575932190859),(109,129204227498030),(110,716158662683476014),(111,2810212435535938036314063761064562042285187104),(112,1013428677844263113),(115,864788446778294319),(116,41875347376087046700575975576000913440),(117,968390482211733654),(125,7932924188501302198318),(126,833264898251276334),(127,1059731984382879862596017799191),(128,1099004767009914994),(130,94019452526638),(131,1135039611678564467),(132,1085494518890209394),(133,1288116356994252822),(134,716158662683484206),(135,932345739991900206),(136,127008090284239),(137,127008023109836),(138,5111761499046967536049118888984608),(139,69823472938063306794721394),(140,16173719607),(141,8356632561984554134951846989922336),(142,1035945026377891954),(143,309514329630174497402702463008),(144,18136064199188913963876366),(145,596756922666741262641865859224),(146,132506655056079),(148,104576031409769848825667615),(150,132506990534857),(152,837770147347193902),(154,58337607614449670245531799),(155,986407080079278151),(162,86446239720617418101612558),(163,7707939643711617854771332781965404),(167,95119232557102),(170,557139818393957665187208216715),(171,123709286916303),(172,1035946126090846322),(173,30740709862170994265147398127098396719),(174,1015922),(175,1085462629361762350),(176,571996610391704227035112325235),(177,5111746643766496111482519551737903),(178,8265123232001669980187),(179,11807051150018298183712),(180,67707446821770989517668383),(181,343041848662213785122819237991125008777247),(182,127008694264015),(183,5111746641948974820441273131073567),(186,188590803732896361201441486919669678646815191053230112),(187,7674777888648294613039),(188,871582331249792817666055667744),(189,1035920284480225327),(191,113813212414094),(192,100617193595030),(194,63145470000283397004509129390430838816),(195,571990564692568881429140627502),(201,864778000343957537),(202,911200039874616583717674156079),(203,1040453024387555530),(204,1085473073916026911),(205,4543735157975533664551676160458777),(206,37782510941182860571664415),(207,1135012671697158205),(208,117658348314654),(209,123158188490785),(210,864792845160382511),(212,569508639874070957905364803631),(214,716104780036292640),(215,8486326530504804843567),(217,569508639874070957905968783407),(219,69823804979453883109654575),(220,6862968009424483991598),(222,12987070831176561827872),(226,9298212975317508284491),(227,8560329705972183736367),(228,222104838832168),(229,8892109857533675585582),(234,86745039536134485736423450),(236,1040432129908088878),(237,113809252540462),(238,932332544376094766),(240,70729798237272468278558766),(241,1085495614509203503),(242,1085494518219145330),(244,8523382168583600005267),(245,4746653365566915461923491409870894),(246,105563720744993),(247,7600882804521855770671),(248,8043483046405892333627),(251,576949579437753851419110195246),(252,1925234),(253,1040455772025577518),(257,69823804979453883109933103),(258,8523364137141049483310),(260,747788327911460495553596801038),(261,8597025012095827361942),(262,8892371099301103386816),(263,8486511197880870289497),(264,8892371099298955591727),(267,102815948431406),(268,584378731421040985658298343470),(269,8486470650642897723439),(271,569516195771272634766690508847),(272,8486326520609804279855),(273,279803768576604373966018437152),(274,131957033328807),(275,1053939631060500527),(276,76171182131349388753199150),(277,8301967183855884673057),(278,102816686727334),(279,720663361889591342),(280,1925175),(282,8523364149785433104498),(283,58491792259051910611248842437237645338),(285,69823399006943233356906543),(286,911158025053400114022767263788),(288,1080984871278067793),(289,1013410532143898771),(290,9298023808194401697969),(292,7600923335263932358715),(293,123709488234656),(294,7932924197848426307630),(295,71333560175304735051579531),(296,579425761341856577560853463086),(297,874005314993922238866702680079),(298,11142342363015744405542),(299,4685689742280203780257419433869343),(301,4746655841447030926187035053932590),(302,1085468126852767790),(303,1035925232282550319),(304,97317987409966),(305,76171219020334487576166447),(306,70729023460508926341382190),(307,127008760995886),(308,34156139369243294849949728),(309,38385170284571648457260987636536049695),(310,1058472921126330575),(312,942113),(313,623955935902275888499130753056),(315,864788446711185455),(316,8892389088407757897774),(317,8634004010904221769771),(318,8486326530504804917295),(319,1040432681274720302),(320,1085494518286516338),(321,8486470661088258187311),(322,9298140911124588765262),(323,8855364983772758269967),(324,1085462628623540270),(325,1080961228892078127),(326,932333094467485742),(327,15237492540627860709402),(330,932338592495321134),(332,127005875298350),(333,39881180549390833732995647108125417504),(334,8892393620048824418351),(335,100617462112370),(336,720663362090917934),(338,100617260572822),(339,100617327632498),(340,70729023383936185790447662),(341,56826413423925238221193362),(342,837768498751094899),(343,71032915271017248731480110),(344,1585386372356243488),(346,131955757572208),(347,1135039611745673331),(348,1040432131384459310),(350,100616522227758),(352,712762),(353,1040432129304018990),(354,1085494516071702574),(355,1794262),(356,968361341394935854),(357,8523238035799512604718),(358,8892371076209278074926),(359,1085496714423746606),(360,34156139261156903793066016),(361,7464550728467797728579036809797680),(362,7932816108708321968174),(364,932341891499909166),(365,716158662482157614),(367,37782916774043986778521632),(368,118210050646062),(370,8633913987296629211182),(381,8523220008206661992494),(383,72542412189929220567097390),(385,1884379),(386,1085496718316544207),(387,1753191),(389,2072631),(390,1085495068377948360),(394,55314997849946225621712942),(395,7600851283172822016046),(396,571984519989683820992238870574),(397,7932937721840172687406),(399,9335101967018300637368),(401,240187269024894923367306575878),(404,11585037196439035723823),(411,940939013525403961419945697309),(419,8633941019883402027051),(423,1753146),(427,8523413695980551921847),(429,6899906541816393212058),(431,8855365002463449587776),(432,127558449987768),(433,56221839838149382274859123),(435,76171219006820939109875827),(436,9334975834338937225364),(437,123707206082674),(438,1013397337870090382),(439,1085496716772876457),(440,123323420671523352985853984),(443,132506654974128),(447,37782916774041237999403034),(449,2535541388329872973888874172645402),(452,8486475169637500330190),(455,72846267147485640811733192),(456,86441553675610017862246425),(463,76170960707363512923046074),(464,8634044614227690414194),(465,8043645209524696244251),(466,1085481873164558512),(467,9298244507668236009587),(469,29319808766378283138105373),(471,8486511148949247336539),(472,8892371099300633378959),(484,6510963002542203947807878729392159),(485,87420772081710),(487,37783211994006760236449824),(488,9298023791699646570557),(489,1013431426623332509),(491,134155519582361),(493,1139543211305984204),(494,9298212941231439978587),(500,4317051569790614159411),(507,8486470648442263855218),(508,127008023109785),(510,1040432131183132718),(511,34156139261156903793131568),(513,55617339931267281823285362),(520,1085494516071702642),(521,13577312604387119996975),(524,8892371099301841649840),(528,8855365002462174257199),(531,76171219006802245734318260),(538,66499000698579723998519450),(541,544759813907237043329574289551),(543,968387731620257906),(555,66498742295524109997809816),(560,132506251952285),(561,132506252378321),(565,123159598211278),(566,1139537164663136463),(569,8597223194671707512982),(570,86871619674145),(572,8043645193032022056987),(574,118211795902578),(576,69823509831548701609443443),(578,117112149532786),(579,41875550224943700084874300167228350496),(581,8633913987295756763182),(582,569518312498392242719450267763),(583,76164724978189989360959514),(586,1044953324406104245),(587,72846267147486191104483442),(594,1017933374835564658),(603,465519862336850895076083253388),(626,14315182361289060737105),(632,72543851207124648956903539),(643,309514329630111447007919161370),(645,127007083389081),(651,37782879758955350617096239),(660,1013424278790725789),(671,8523224525001234464906),(675,936862532618076299),(679,981900727042334777),(680,10994750418568285085706),(682,139103322218696),(686,10589358883817684066335),(697,2535585955985303143781221217329166),(698,569517707998561919610821795994),(710,15705333875),(715,118209983733913),(718,8043748803868984664179),(739,896344759624742151614636867626),(744,1499200),(745,106115422920864),(748,932345738851205255),(752,9335137996366082220215),(753,1753275),(754,134705409581170),(756,124808731189362),(762,15235178610),(763,8892384605699858407538),(764,16443531378),(765,134704335839346),(769,105563720712225),(772,8486488680436113793171),(773,1135035763589070963),(777,16443416690),(778,117660630016064),(784,1135034663943438451),(785,8043753311868605218931),(786,1085494518286557298),(787,1085494518890537074),(788,828762947421626482),(791,8523233532200489115763),(793,138552492499059),(794,981902930294153331),(799,132505044328562),(801,6863013045421294633075),(804,76171182108823694370996339),(805,2398324453952106733582),(815,1135034664279015539),(822,1135034112643768435),(826,1135041810835865715),(828,828762947018973298),(832,15436791923),(833,117658214096924),(838,126457662562382),(839,8486466158589753491595),(840,708167596529302768272017711126),(842,213856219643910),(843,8486466158039661658246),(844,222652312666118),(848,128646820257835),(849,3547451),(850,8302016736099458162803),(851,8855473107004368265330),(854,981902925864427635),(855,3514653),(856,7785363769252576936051),(862,3547423),(863,8043748803866770071667),(864,1765473732937826358),(865,1837531326975754294),(866,8302003222002040750194),(868,6125540257300004097690147737665578),(875,120407194820742),(879,34155991687194967395319822),(881,569518312461471699435135221875),(884,64986662715332832934453383),(885,3383611),(886,118209782366361),(896,3547457),(898,1013430876934668495),(899,3219811),(902,224306009833544),(906,9298244507667900555379),(907,32039633624114613744893962),(909,1139542662556606645),(910,3383631),(921,1085484072388919469),(925,3514715),(927,9298240005718076661856),(931,4462655062553777987662172801679512),(932,37782879876059936313434141),(935,126458870521952),(937,1135034661795692659),(943,1080990368836018329),(944,12987485171139580911648),(945,986407080079573106),(946,11806425149669892284448),(948,824250001945419890),(953,8523409193480435769459),(956,6125881982252345275668867631603802),(957,4317051569790144544820),(959,127557778727065),(960,1040449725315776659),(962,8855491084563197567006),(964,72543851193611650849718387),(970,118760209195168),(972,3383659),(989,2072666),(995,8892366595152055836879),(1001,1040455771018895529),(1003,8043465012764586795031),(1029,8043496567099238236206),(1033,1139543210769096880),(1037,15436529779),(1050,1753203),(1074,968375087236645023),(1080,14508844018487257410519054),(1085,100616656707630),(1094,8523364149783822516363),(1100,3383583),(1102,968374537145081902),(1104,10551947470165694996502),(1108,3383599),(1110,8486484160886587252763),(1114,19647258394225192691089440),(1115,1059731987518848873676346228762),(1118,1040449725315334286),(1126,10551947470165694996494),(1129,11142315338119512449038),(1130,123158188507169),(1131,968374535870169230),(1133,132506722082992),(1134,118211527385238),(1135,8892366588004559020166),(1136,1364608281359892494),(1139,2629947),(1141,9335137988668561154249),(1144,19647258394216945615552526),(1152,3514721),(1156,458071970269077539887304269856),(1158,128658297241706),(1160,309520072249192106574746091552),(1161,3383643),(1164,3416379),(1168,309517956997911143298609086504),(1171,1040449725382910154),(1174,34154552733070276633559054),(1175,240188176272918688670088126495),(1180,3416445),(1181,3514655),(1186,932347937941610635),(1191,29319845722916825407553568),(1192,102815008776326),(1195,7084265876919165763648),(1198,19647258394225192422604814),(1210,8855450584058294812829),(1211,1044962120432017454),(1215,8486340029205837258813),(1216,19647110820264355939139598),(1219,14508844000472858901004302),(1220,972895731307700371),(1226,3481969),(1227,1135030266030686301),(1228,131956429463761),(1230,119310837670039),(1231,19647110820272602746191886),(1232,34156139369243293977493518),(1237,932332543839166602),(1238,37783211921949166198521888),(1241,98967926169768),(1242,19647258443769736931311642),(1245,130868618266211813188427790),(1249,19647258394225192691040270),(1250,100615985488010),(1256,113810124955694),(1257,103916399558813),(1259,19647258443765338347929626),(1260,932332544376094859),(1263,132505379938511),(1267,129204093018158),(1270,118761685377159),(1274,1013416029702013078),(1275,123158188458017),(1276,1085491220020134095),(1277,131945757810735),(1279,14020088508102268911676),(1282,8486470663288824971398),(1289,8486515702034012422344),(1290,859185701154617269142688104474),(1293,131954281717937),(1294,134704738697416),(1299,15101272268),(1300,100616455241779),(1304,123709890977992),(1305,14496374841),(1306,1099010265910542536),(1314,123709555318944),(1329,126458199769116),(1333,123709488251030),(1337,105563586494497),(1340,132506654998704),(1343,309519165923766780676683456544),(1349,1040449725517127830),(1355,29319845736440270149648410),(1358,1085494518957400233),(1364,131956429406289),(1366,8486466158589753508040),(1367,111225344855148633803726895),(1368,9003092098339768557768),(1369,123709823836368),(1372,7342856270845887489854323978526750),(1373,12416639148),(1377,1139543212379799721),(1378,127008761110697),(1379,83566574952471),(1383,134156593717464),(1386,94904624852840169098043423),(1388,1080992019110232231),(1397,309514329630138468605683433504),(1399,8486515704233438339277),(1402,70730683838633239379574991),(1404,9298244509318241714380),(1405,1842040971433844776),(1413,981886983818403975),(1416,981871590654828571),(1417,1040449725516931207),(1420,1878069771875614780),(1422,827030387648830269847115128846),(1423,67706930164301651246252182),(1425,4888640139939974774716667598012592),(1426,131954280636463),(1429,198467486580808),(1437,14497022069),(1438,34155991687204313848217632),(1440,8634085150470546735193),(1443,1008927826593300680),(1445,14020088509751939129436),(1457,127008761258150),(1460,828762947421692051),(1468,1441253589946695712),(1469,1040450275608092807),(1470,6774587278111916776881606179225670),(1471,3874275668825586860071),(1477,127008023060630),(1478,827009236169709322316370542671),(1480,14564384972),(1481,127008761307337),(1482,1040450275608289415),(1483,8560329705974532849870),(1484,14564294809),(1485,240186967199489069562191888409),(1486,127555631227030),(1493,11806479192865622130720),(1495,11806479192865622065184),(1497,139103791669429),(1500,842273746773524627),(1504,85221950218374),(1506,5111761502069281994995005567393822),(1507,4564076983260720467581598351704078),(1510,123709488210123),(1513,842273747645841542),(1514,309514329630174497402702397472),(1519,596756919013758955509357436960),(1520,9298244509318174679241),(1524,111225787599529898595065903),(1529,1044962122311327951),(1531,1139542662556877013),(1537,114363102224523),(1538,1288112508703596558),(1547,9298244509318241714379),(1549,1058460275534569670),(1550,9298244509316899528908),(1554,8634058129426230091926),(1558,34155991763778153507848224),(1559,34156139369260888915304480),(1565,1040450273259389081),(1567,134155922235561),(1570,824246703410593939),(1579,132506655146182),(1580,123709622460623),(1581,127558047432916),(1584,9298212957725321977899),(1590,824246703410585742),(1592,12765561280206010277917),(1596,279798327561762288056119066655),(1599,37781330205425513064038426),(1601,123709890822301),(1602,1013428677374443677),(1617,94905289007702009469853725),(1619,10403111055),(1633,1040455773166624934),(1636,164380478373928),(1637,8855446083207043825806),(1639,1044962121573064870),(1640,8855486620552029077654),(1642,9298140883638609731611),(1645,824246153319137418),(1646,828762947891486858),(1648,132506655146150),(1650,1013428677307007133),(1655,1035947225669755014),(1656,113260301246479),(1664,131956832125040),(1666,1884215),(1670,7600923336362504347663),(1672,8523413693231168536710),(1675,1053944579802603566),(1680,1085495068646342832),(1687,8523413693780991615123),(1688,5111761502069282085085689812615227),(1690,968383331963191431),(1691,8523224525001301680266),(1695,932345738918355079),(1698,2957607),(1700,127008760971369),(1702,106114684625056),(1704,911200040096166688525549699102),(1708,1062978720112394410),(1712,12987016787981905813536),(1723,4746653366473757432139193024839814),(1728,123707407466649),(1729,134704335896755),(1730,139101912785034),(1731,131955691233486),(1733,8043618171438351753274),(1735,1837521980254421017),(1744,8892344068353730928655),(1747,4746653365566915461945481910894726),(1753,968386083493970101),(1756,12987016787981637378080),(1757,1008925627905581208),(1762,8486484144393913065499),(1768,96722588789153246367678496),(1773,101167351849095),(1775,824246703410618515),(1778,1558330689396105298),(1779,1139538261355888808),(1782,828762947488833683),(1785,824246703410593945),(1790,12987070831177367224352),(1792,824246153319178382),(1811,6936818045461833425043),(1820,10588994084000791658528),(1822,14027399352),(1825,118759538204838),(1829,968375087236792467),(1839,128658296430698),(1845,126456320385082),(1849,225322920576877649162462814222),(1852,117661569540174),(1858,11806425149670160719904),(1860,197919140020263),(1863,23878056036510077672480790),(1865,8855419042361449373723),(1868,1013416029702013070),(1871,6863017558368784269427),(1872,8523413693231168536719),(1874,111234162421339913628229664),(1876,134156593717432),(1879,5111763977949803436262902183100623),(1882,14508844018487257410486286),(1884,963857191877664907),(1885,1072111387911702669827462397966),(1890,124836680667673518697349151),(1893,123709018079389),(1894,1139545412074086607),(1895,1823983689688825871),(1900,132506654998701),(1902,131954281685039),(1905,1085496718316142765),(1908,96768164479022),(1909,138553095626845),(1910,96768433111086),(1912,132506654843053),(1923,1040432130646196270),(1925,86441406191725022686732313),(1935,29319845736439718850330655),(1936,623987669836078881537639317535),(1938,968376736571383955),(1941,34155733468823776454246414),(1943,2072690),(1945,9298212975316300472413),(1946,85766269542459),(1947,8043708243427744768027),(1953,792357796324418850233786949664),(1954,10552519497137359413270),(1956,37782510941182860168790047),(1960,8634058125027579117706),(1969,1491059),(1973,1884275),(1975,747786513489713412628992614414),(1977,8855491099955487432747),(1978,623994323982922476310088769550),(1979,7600896314764337471503),(1982,57491484122092335728539755907505143818),(1983,1085494518890487981),(1984,1884374),(1985,1657456620173131824),(1987,123157516910679),(1989,6789226065277897228334),(1993,824246153520562329),(1997,126458468679770),(1998,138553901891708),(2000,9298240005716868702286),(2004,1794162),(2009,1532018),(2013,9298140900131283918875),(2015,93469629595694),(2018,11585361481450796834863),(2021,1504315538594725902),(2022,1013430327245922507),(2030,131956831314032),(2032,66497856833785376934101131),(2033,119850727104539),(2039,4462655056206179551408873255616652),(2044,8523220020302095466634),(2045,1044962122311065646),(2046,13577312604388730609711),(2049,85772108046369),(2055,1013430876934234265),(2059,1013428676837245085),(2063,139104395919438),(2064,932332544376094855),(2065,968387730009702535),(2069,981886983817388059),(2074,34155991687204313848209440),(2076,58030505593037079043112974),(2079,130868618297737561342558240),(2080,106115490029744),(2081,106390084321065885076414496),(2084,1837521980254511180),(2091,309519165923766780675810918429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2345c88bf70735 0x40e11581ec81c7 0x3164765422b8022 0x235211cc1ab19ca) (w 0x864308430f8022 0x8662f6845907e2 0x240437c878d0309 0x3720c2c6f10dd6)) (q (w 0x1ac01b40dd821a 0x2e6418f866a821b 0xc862aa8578863f 0x2f7a0a5c14b03b9) (w 0x74c06643278a62 0xcb628787ba819b 0x64402480c113ed 0x17741a6823c8183))) (q (q (w 0x4441cc8116865f 0x440b441178226 0x1eb41ef892e8663 0x14c2238eeb124e) (w 0x3ea40bf84dd00d6 0xfe408983ad0222 0xc2c328801102d2 0x195c3d58d050106)) (q (w 0x6b43cf87a505ae 0x5940cd40538f4a 0x441fc87cb1f52 0xc2c43e87a50ca2) (w 0x6b468287ff007a 0x440298f870f56 0x20c3d2865105ae 0x5fc035864a807b)))) (q (q (q (w 0x44c1d687d51012 0x3a22029c3f9022e 0xf1424e82551656 0x36e46b085df1152) (w 0x21641698aaf0236 0x40fc3a5877700a6 0x1e94328888b18c2 0x34142c782310616)) (q (w 0x1eac01e808304ea 0xe4443640538cae 0x45c3e788031f52 0x4dc5be411787f2) (w 0x2bac1e2853b1e66 0x36e46b081bd00ca 0x214c169879f08a2 0x265448081170662))) (q (q (w 0x1bf437f88990e3a 0x14c5d785170df2 0x194413a86570f56 0xf4041830b0f4a) (w 0x145a029cd050462 0x14c447888713f6 0xf4041830b0f4a 0x2b443e40538462)) (q (w 0xf4029887910ee 0x20c18587a50462 0x239c0b3403d817e 0x42c17182dd0656) (w 0x67c58887b903aa 0xc2c0418011036a 0x17427a857b035a 0x1e946828fa902da))))) (q (q (q (q (w 0x194401e86570f56 0x22641c887ac80a7 0x1e6c17e81670df2 0xc2c3288fa900a6) (w 0x6b43cf80830f4a 0x7540a240538f4a 0x1ee45e28d311622 0x14c00881b519e2)) (q (w 0x13d42bd8f2f0462 0x34147d4816d00ba 0x1eac01e86510f4a 0x34345e3410b8cae) (w 0x1fdc41e83a31072 0x59a08bc0111086 0x1a4409bc8990df2 0x45c17e8f2f158e))) (q (q (w 0x34147d4816d09ea 0x8c402986510f4a 0x1eac01e810b0f36 0x2b4404410b8cae) (w 0x45c08588051006 0x3ea40b684f51e5e 0x194432b8d050f56 0x8c4029803d0f4a)) (q (w 0x38f45228466815b 0x26b41ee886c8217 0x198c31b87b90a2e 0x1bf44ca81950b52) (w 0x34c417e87b506f6 0x1e6c0d58b25033e 0x2acc807857b088e 0x3cbc7d4816d00ba)))) (q (q (q (w 0x195c68280650f56 0x8c40088053015a 0x2fc01e87a50ca2 0xc7c5c8802c807b) (w 0x71c2f88ac303fe 0x16bc2d0829d0422 0xf408c87a4805b 0x14e0d58460807b)) (q (w 0x19600881990f3d 0x3aba056c0990e65 0x120c21a40bf93be 0x140c312411993be) (w 0x24622389df0122 0x43c0dc8a1b0629 0x4409d800d057a 0x1e8a087c1dd13a2))) (q (q (w 0xb6c0874145807a 0x59602082c2821f 0x320b4c10f0381 0x52e02a89c50296) (w 0x7e20bfc3130cf1 0xb6413241959ed6 0x2b646c186688333 0x3b427e82f509aa)) (q (w 0x3df20cdc6ed0626 0xb7c4ff84070782 0xe0c5ea8aeb1222 0x24e43d685310272) (w 0xd0c37c86fb1226 0x443dc87a7175e 0x6b63cf803b0852 0xe0c63f85c305bd)))))) (q (q (q (q (q (w 0x21bc4478e930a62 0x440d68845110e 0x9bc3d287af0f3e 0x3cbc1d0800d0332) (w 0x16240078fa9094a 0x22c0a28f6b032a 0x6b67b58f2f1f52 0x6e60ed83a10115)) (q (w 0x1040bf816900f9 0x3cbc0088229001a 0x66c0e0407d801e 0x3e40c6810f184a) (w 0x3c0a589d10022 0x157c7f7410f80fa 0xbb408081c10c26 0x9147df802501ca))) (q (q (w 0x16402683f303ba 0x2c06c822f0332 0x1294087869703d6 0x3cbc0a5807d0b12) (w 0x6b44e88145001e 0x2eba012c0111ed6 0x330c41a404d8792 0xc2418c407d8b1a)) (q (w 0x3c1c77489e71366 0x11ca080c2990262 0x330c0068ccf01e6 0x43e14c800f055e) (w 0x9bc4c0826b0fad 0xa640e880db1dda 0x19ec3cf806b0ba2 0xc243d2810f0f56)))) (q (q (q (w 0x1ec18c82f90626 0x514098800f0202 0x53c17f410f804a 0x3c1c0b4c48b1dd2) (w 0x43c03e417f8532 0x1f601281450532 0xa64783810102d1 0x1f44e88145001e)) (q (w 0xe54049407d804a 0x17d4133410f8226 0xc4c13f829f03a2 0x3c1c245814f1d72) (w 0x7e47d4825b0586 0x1f401281450532 0x31c09b817c82d3 0xa9c13f83fd05f2))) (q (q (w 0x5a4035879f03b6 0x96c3d585d10582 0x1f479781f91f52 0x5ca09bc025028a) (w 0x332c0e080c3048a 0x300c02589991436 0x3ba42458251051a 0x76417d82e51f7e)) (q (w 0x3cbc0fc813713a2 0x9403e81450532 0x1040c640258022 0x12e46a80c10083) (w 0x943d181910022 0x364117407d807a 0xbe0188191005e 0x94008807d11aa))))) (q (q (q (q (w 0x12e0c8804a8063 0x30403ec2e50519 0xc414c804b061e 0x4401281910f46) (w 0x26243244025807a 0x3434084f5011a 0x19bc114867b0152 0xc60fc8145004a)) (q (w 0x662020c9d10081 0x12e5138d8501a2 0x12c1ca8bcd0771 0x11b40e884430882) (w 0xc403480250e36 0x3cc2448a6a8097 0xb9c17580b48183 0x16fc51a83610972))) (q (q (w 0x14842bc87050c66 0x2bbc7e685270a46 0x122c00680c10d2e 0x1a4025860b00aa) (w 0x12e01281310062 0x13d4046846d0641 0x3463388681011b 0x3043404137804a)) (q (w 0x4dc30581db0183 0xc40a280250096 0xe6c60181548097 0x384006870502ae) (w 0x1a427a83a10d4e 0x940a2804b0062 0x5566d38f50826f 0x3ea479781370115)))) (q (q (q (w 0xe8400641378096 0x3ea40dc813682af 0x5140258f2f0062 0x343628546826f) (w 0xd820b4c43f01f2 0x7747df81f705d6 0x7ac06c805907e6 0x27440a581690d2e)) (q (w 0x514034804b026e 0x40a025c031004a 0x44018804b005e 0x23343eb402f804a) (w 0x22643cf803182fa 0xc4c3d281670df2 0x1ac03d831905f2 0x174433d81f90202))) (q (q (w 0x9b43d5866f0152 0x12e0178145004a 0xbc02589d102c9 0x6ec2bf404b828a) (w 0xc641898661190a 0x7ec7fd807b0872 0x1a4008858d02fe 0x9400c81450096)) (q (w 0x142461d4019805e 0x122c75c814f06d6 0x2a614c82c31e0e 0x1ee406cc2570f59) (w 0x3cbc160879f0ba2 0x5b43d580191f52 0x660a2802f004a 0x345c09bc5f504fd))))))) (q (q (q (q (q (q (w 0x53c17f82910fa6 0x27447df848b1dd2 0x51414c804b0032 0x40a00cc02f0022) (w 0x64401280110082 0x10601e80190f46 0x9600c822b0049 0x10401289d100f9)) (q (w 0x640c887a30532 0x36ca00cc03d005e 0x26241cd4025820e 0x19aa017c1071722) (w 0x7dc0968665143a 0x9434b85d70b9e 0x19bc00782790612 0xbc0ed40258432))) (q (q (w 0x19bc41a81450032 0x51409880250432 0x7dc6f340258032 0x1a5c0aa805902be) (w 0x10600c867100d2 0x7441f980a10019 0x13bc22c80ad0882 0x1a400c804107b6)) (q (w 0x641ed86808083 0x98433083628097 0x17c440984590c1a 0x1a4020807b0096) (w 0x407c0a28131004a 0x1a02020c4290032 0x1540f0404b805e 0x51401280410c16)))) (q (q (q (w 0x2b405081d080d3 0x12c1cc8459017e 0x104305813100d2 0x960a28019004a) (w 0x9740e880990331 0x55c0aa40418032 0x1a6242811c8097 0xa9c03489df0155)) (q (w 0x76c0fc8fa90bee 0x3ea42fb80410096 0x64012800f03f2 0x2647714025828a) (w 0x4c467081d10b1a 0x9414c8019058a 0x10e476c4041828a 0xb1455d897701fa))) (q (q (w 0xa6402082cd0b5e 0x6600c8145004a 0x235c0d780af0351 0xa9c0d7402581f2) (w 0x441a3404181de 0x22344d588bc8097 0x34a034c0f90742 0x64469f81a31bbe)) (q (w 0x1f6326884080f7 0x14c402640998022 0x193413a886b110a 0x13600c867b1fba) (w 0x1d3a055c64d1001 0x26433780ab009a 0x67a026c1f90f4a 0x31c478833b02e2))))) (q (q (q (q (w 0x6fc005804f0902 0x306c0cb841f010a 0xeb4035811307e2 0x193c3d583f9006e) (w 0x3c00c801104ea 0x19ec337804d028a 0x4343d540378106 0x21bc1a1819d0ae6)) (q (w 0x13401b8879111e 0x1e94041867b0cde 0x6840628bd4806f 0x1ffc3fe880904ea) (w 0x20c3d28037100a 0x13400c866f0cf6 0x5b441a403783f2 0x7e401b8195009b))) (q (q (w 0x8ac00888d5006f 0x19340744037806e 0x20c19680bf9cbe 0x3163da80370032) (w 0x1a5454b84e50add 0x2b5406483230c3e 0x226437589011142 0x2b52064c6f90dfe)) (q (w 0x1b647678919052e 0x1d9418086c90392 0x1b419e833f0192 0x1f3420089d700e2) (w 0x21d443588ad1ce6 0x9d4109875f01c6 0x3f7472f86810c9a 0x6401b8145007a)))) (q (q (q (w 0x2ac06280991cd6 0x26405f8fdc818b 0x26606280370032 0x26479740bf9f52) (w 0x114c4898f7c818b 0x4e437c891108aa 0x2ebc1a18aeb0076 0x222c0068f3310da)) (q (w 0x9cc00c40c990ee 0xe84064821302d6 0x10a413a80c50116 0x20c3d2800f0032) (w 0x51401b8099017e 0xcba04cc79f0f6a 0x2c04240bf8576 0x5f4063801d0902))) (q (q (w 0x1ac10486dd1276 0x1eac661809303a6 0x3c2c6864f1726 0xdc04c80830032) (w 0x24e7978085828a 0x123c062c03f1f75 0x10a4064821302d6 0x3ea400c8275001e)) (q (w 0x20c04287a50126 0x21da064c145006e 0x20438640d382de 0x724297852d2092) (w 0xcf419f8f1f000a 0x21cc038806d1d9e 0x31463f887113ae 0x1eac069821302d6)))))) (q (q (q (q (q (w 0x3ea4064808f046a 0x51413a87a50126 0x20c04c8019006e 0x1a4a040c7b5010a) (w 0xcec22385db15ea 0x1ac45a8c2d1342 0x74c2d484dd0cb6 0x2fcc088810f06ae)) (q (w 0x9d42c681a11986 0xfc10988091e5e 0x1fdc40287ff1006 0x4404c80810fea) (w 0x20600c8037028a 0x202042c0370f65 0x23e040804d01a2 0x3c02a80c10019))) (q (q (w 0x2212049c081028a 0x226437c864d175e 0x29ac0638f448133 0x1a943248a350956) (w 0x9d404c868109ea 0x643d280930106 0x1343da808f0102 0x24e7d4808f8102)) (q (w 0x275c37d8b1918c1 0x67c81584871d0a 0x28d429583d30c6e 0x13d435380e10e0a) (w 0x22c00c82750022 0xdc040808f1e5e 0x24e3da80830126 0x204049816d069d)))) (q (q (q (w 0xf0c251877a8133 0x172434384050566 0xca45f4809b04d2 0x21410985dd14fe) (w 0x1bac3cc8939132a 0x2ebc37c86fb0dfa 0x3cbc01e87b90686 0x26404780930b1e)) (q (w 0x21600c808304ea 0x223c049c9fb18fd 0x20c0428f731d26 0x23c7978fa90132) (w 0x682042c019006e 0x21404080ab02da 0x75c6a28e888103 0x7d41e180130b2a))) (q (q (w 0x9a416889c3116a 0x3cbc40487850686 0x200c13a82130102 0x2143fa87f7100a) (w 0x6401b803d0022 0x4c115830f0027 0xde03584408027 0x3b647788ecd0d25)) (q (w 0x20d2040c1d10be6 0x2160098f6b024a 0xba426a408f83f2 0x184c333815908fa) (w 0x110204ccc1d1722 0x31fc035826f074a 0x11643d982130242 0x1ee40418fe30686))))) (q (q (q (q (w 0x3ea43d280030132 0x640a28f2f011e 0x1102047c0850026 0x3c8443940ab982e) (w 0x20f2060c7a510fa 0x2e6a062c83f1e92 0x13743e481bf01aa 0x189428184b3088e)) (q (w 0x14ac2088c1d15f2 0x304062886917be 0x3ea40088f2f0f4a 0x1eac04281f9028a) (w 0x23c00985af024a 0x305c01b89c28193 0x16bc1bb845904de 0x32419387ae806f))) (q (q (w 0x3040628343006e 0x3cbc3d280d30426 0x4943d581f91f52 0x640088085011e) (w 0xada01bc79f0026 0x10a43e3838f203e 0x1f4c073408588be 0x3dfc1828a790b1a)) (q (w 0x21622f80850183 0x407c0468cef02ed 0x1f9a046c45f0852 0x13d40838033190a) (w 0x1934340886b110a 0x117c007808d0f4a 0x5140098037010a 0x4406080110032)))) (q (q (q (w 0xdc22f8019028a 0x17e461f40338026 0x1044042c1d1153a 0x514019808f1efe) (w 0x4e3cf8013006e 0x4e009822b061e 0x207401f8f2f1045 0x20444078819103e)) (q (w 0x3dac00c803d0022 0x14c42434033832a 0x1eac46b882b07a2 0x34329807900aa) (w 0x44417882d106e 0x3cbc00780130032 0xde7b581950066 0xdec0a382370fd5))) (q (q (w 0x1be43c68f431d0a 0xcac35789010dd6 0xf4414988b7132e 0x235c0d78127027a) (w 0x4c03c808301f2 0x3cbc01b800d00aa 0xcc00781951ed6 0x29fa046c0110032)) (q (w 0x3e6c3298343075e 0x1eac680890d1f3a 0xdc0068055011a 0xcc797800f0032) (w 0x1040418f6b032a 0x647b58033001e 0xbe481c40338026 0x2c9435880b303a6)))))))) (q (q (q (q (q (q (q (w 0x74545805700d6 0x1eac1d680f9021e 0xcc00c80110c9e 0x7e40a2800f0026) (w 0xde07c8a8a803b 0x193c3d580f90901 0x5140198f2f0ce2 0x67c24340418026)) (q (w 0x137c38b8512811b 0x2f5422a8453097a 0xfc4368f3315d6 0x1ee45d786f91226) (w 0x6421482750f4a 0xfe3d580550076 0x7cc15f840b1241 0xb7c48883c109be))) (q (q (w 0x2bac5ea88b50136 0x221c298834313f6 0x20cc437888f1ee6 0x15400c803d007e) (w 0x2dfa01fc7ab0c9e 0x14dc29a808f8786 0x22d416f82d104d2 0x21f413a82130686)) (q (w 0x21e439f887710d2 0x43c041803f105a 0x104006807900aa 0x74019858f0026) (w 0xfe0a2800f0032 0x392c43280610381 0x3c1fc87811a5e 0x163441a8ac50016)))) (q (q (q (w 0x7401980111e5e 0x106009803f028a 0x2ca030c1e9058d 0x1a401b858d1a5e) (w 0x31845a08dfc806f 0x240412a87790426 0x1d9437c86ff1152 0x1da417c831303a6)) (q (w 0x1e94030864f0c52 0x1043da80190106 0x51401f80370f56 0x1860098033003a) (w 0x193c1a1815b0c51 0x20fc43b887d04ea 0xdc3d58061105a 0x51401f87b50082))) (q (q (w 0x44019858f003a 0x760098019007a 0xdbc30882771ab1 0xbc1f885ed08b2) (w 0x4409280f90352 0x7e4337800f0032 0x5140fc88350026 0x6040734033803a)) (q (w 0x2bc40981c106d2 0x87c0758221014e 0x165c27781a9035e 0x3c00c801101f2) (w 0x4c7978429203e 0x740a28f2f0d02 0x2ecc1868080807f 0x163401f85af158a))))) (q (q (q (q (w 0x407c797867111d6 0xcc0a2801d0852 0x10ec2a681c0807f 0x3410f8c45005e) (w 0x3e42cb80250dae 0x4c00780190022 0x514305868100aa 0x96019803f003a)) (q (w 0x4641d88ed901cd 0x1b5c00683a71c02 0x945628c571726 0x442c6860b00aa) (w 0x740a2800f0032 0x9601f80330026 0x3404c84590a8d 0xbe00780f9087e))) (q (q (w 0xcc01f80251f02 0x106009801d028a 0x328c3ee813d1fc1 0x30fc25786a303a2) (w 0x184c31284b30e96 0x20f442489df0122 0x344ab80ab1f52 0x6421488251086)) (q (w 0x4421385af001e 0x4c7d485f7007e 0x1eac0a28033004a 0x15600e8041024a) (w 0xd0c754870116f1 0x2443dc86130e96 0x3403c80ab13be 0xcc00780550f4a)))) (q (q (q (w 0x4c0128fa9007e 0x4943d585af028a 0x1f7202ac01d0082 0x210c424883d1946) (w 0x4ec0cf8379104a 0x1d2c05a87010d46 0x24424286250966 0xc440e88ed913be)) (q (w 0x3bc31482a705f2 0x10409287ab00aa 0xfc0128fa90bee 0x4c00e80190022) (w 0x763d78033028a 0x13d407c821f09a9 0x6440d800f0d02 0x7e4012c01d0026))) (q (q (w 0x6bc2fd8ab08067 0x13d407c80e114d6 0x15045bf403f801e 0x22d43f383c30812) (w 0x9d413482d105be 0x17741a182130472 0x194c7ce882f1082 0xfc3d5890d1a02)) (q (w 0x9401981451e5e 0x7400980190022 0x97c3308cdc8067 0x35dc5918c1713f2) (w 0x18fc0178aad0d1e 0x3c79781f91f52 0xcc22f8025028a 0x9600e80130032)))))) (q (q (q (q (q (w 0xdfa017c01d009a 0x1f740cf84790a72 0x12c41e82390bba 0x209442288491086) (w 0xce00980190022 0x20dc11c8d8b0119 0x7e479780190022 0x74009802f1f52)) (q (w 0x14d404788b4807f 0x2fa410982690a6e 0x1f8c3f485dd13fe 0x275a020c2750fde) (w 0xcc00c8c6119aa 0x67c01f81f91f52 0x4400e802f1e5e 0x1a2423883e88097))) (q (q (w 0x21b406783dd18e2 0xa4c3bc82ee809b 0x26c194833705f2 0x2654020804b009a) (w 0x22a437589131272 0x374437c86fb0dfa 0x163c00c803d04ea 0x3ea4019816d0f56)) (q (w 0x8e40cf803f03f2 0xbc00981451e5e 0x12e008801d004a 0x1fac7b9812f0125) (w 0x8e4025888f10de 0x7e47d480330032 0x7401780131e5e 0x17e46704033807e)))) (q (q (q (w 0x6940738ea903fa 0x117c7bf8a79005e 0x4400e80250066 0xc4c6c040198032) (w 0x64411c9003003b 0xf43d1807b0ba2 0x4e00880130032 0x51400980970f3d)) (q (w 0x10c200cc0830022 0x2e2012c259019a 0x5c617402f8b6a 0x4404b85d0802f) (w 0x190a019c1450026 0xfe00482bd01ea 0x13641db83970c41 0xb52025c66f01f2))) (q (q (w 0x2eac09382f90166 0x1d2c4808701116e 0xd0c02584dd1b72 0x1a34326882f110a) (w 0x20c0098a0519a2 0x3e418d866f0262 0x202a025c1450032 0x9bc413885915d6)) (q (w 0x13741ce8eed1e56 0x19ec26a84db01b6 0xae4358806b03a2 0x4c02582990202) (w 0xc6c33781310106 0x2aa40a2801901f2 0xb52025c8350026 0x15607c86090dae))))) (q (q (q (q (w 0x3fec0b0866109a9 0x3e47b58299040a 0x12c2c681450032 0x154371404b906a) (w 0xc6c07c86430532 0x12c3da40558026 0x25fc129404b8f5e 0x13740a082591b72)) (q (w 0x136402b81271152 0xa446b811b03a6 0x6cc346882f0c86 0x3e400982830352) (w 0x3dd2030c2750c9a 0x19c4035867b1552 0x18431786d711ae 0x4c04182750032))) (q (q (w 0x209a034c04b028a 0x1fa203dc01304f6 0x11446b080390a66 0x235c12a813d00f6) (w 0x1ac454871d1202 0x1d9449686f90dfe 0xab43dd82f105f2 0x74c1ce8225092a)) (q (w 0x3e4321800d00ae 0x275a01cc66f0c5e 0x209c79b807b0492 0x88a040c0130022) (w 0x2c417c84d509ba 0x2e32046c0f916d2 0x3aec392874b0ec2 0x114404688d700d6)))) (q (q (q (w 0x19bc01c81ef0102 0x45413a80f90026 0x20c13a806100d2 0x514009804b0022) (w 0xe63da88350032 0x3e40358b251d75 0xe601c87ae8097 0x932030c3cb01f5)) (q (w 0x2814006846f1bca 0x244c030806981f2 0x20ac2988d610e82 0xfdc0098827106e) (w 0x1a46b0884c80c3 0x265c45b873b1202 0x93416d83d1024e 0x3e40098011001a))) (q (q (w 0xd0c17c89b480d3 0x1ee47c581270526 0x1a400382c9113a 0xfdc7d48f2f00c2) (w 0x6401c81450106 0x1a602482c280c3 0x51407c806105f6 0x3a82030c0190072)) (q (w 0xa6416183fd0bea 0xf2c18480fc811b 0x23e0068f8b057a 0x4da048c0611f01) (w 0x1dc783814f1576 0x3d403bcd110552 0xa6417d81f900d2 0x4c03081450122))))))) (q (q (q (q (q (q (w 0x45200cc0390032 0x20c13a8fa91e5e 0x4c00c80390022 0xbba00cc7af0f6a) (w 0xbe40e986eb1f8a 0x3a1404d88b50df2 0x1ea201cc21304ea 0x3fc03340618026)) (q (w 0x4e409483e30e76 0xd0c3cf87ad0f66 0x11bc04187a50f52 0x3cbc55987b90712) (w 0x7e400984f500ba 0x5141818f6b0032 0x2463da830700cf 0x20bc0338f2f0005))) (q (q (w 0x3dac18180911102 0x3407a836c8007 0x6ac12182a10092 0x19e164800c8093) (w 0x2acc26c88dd076d 0x24627a805d01f2 0x15c37180290c85 0x24e00980f90506)) (q (w 0x34d42bd81ab1615 0x1d8c26c805d0122 0x194c3d584f501f2 0x1ec4048c0130c9a) (w 0xe00c81450006 0xe204bca290655 0x26601e87b31e6a 0x198417b85e90b45)))) (q (q (q (w 0x27b401180211626 0x6ac1b6823b10ca 0x163c00c80f90132 0x26043cf40218006) (w 0x61c063831704de 0x1ac17c85d10026 0x13d47218e9f01fa 0xa6400c864f0f56)) (q (w 0x174204cc003028a 0x2ae43fe409b81b2 0x374437c87990136 0x16143d283430f52) (w 0x12ec36087070f72 0x17442c78013007a 0x2647978fa903f2 0x3ae204dc1450006))) (q (q (w 0x3a8404385f907ae 0x26c04680a9003e 0x51414c809903f2 0x21e00c80030026) (w 0x20ac418902b178d 0x23600987f51eee 0x13d412584f10af5 0x1d9451986068133)) (q (w 0x188a04dc6f90eda 0x33c432787ab1f96 0x19ec3d940a78026 0x22a438e80a711a6) (w 0x1dcc4ba82410136 0x20c3d280990376 0x13d404e8b2519e2 0x4c008864f0f56))))) (q (q (q (q (w 0x6404381450006 0x3b1403d85c6813b 0x111c04d87990f3e 0x45c559858504ea) (w 0x3cbc0fc805d0e0e 0x13d47d486c10d86 0x163c009803d0976 0x27400c80870006)) (q (w 0x1e7c58e8f6e80f7 0x26c44c88a90e3a 0x44592807b0f56 0x7e4041801319e2) (w 0x6ea04dc087013a 0x15e42a48a310a16 0x4404d84470afe 0x26e00c81450006))) (q (q (w 0x572053cf0b0f35 0x29c44c86f9175e 0x14243cf80610f4a 0x2c94041809b014f) (w 0x27403d87ab0022 0x210a04dc019010e 0x1fdc686883d0002 0x4c01e8011104a)) (q (w 0x2340f887b28003 0x37c00082750102 0xf42c780131e5e 0x64001809d03f2) (w 0x405a040c09b010e 0xc2046c50b036a 0x33c413a87a51c72 0x6c3fc40318026)))) (q (q (q (w 0x37c040808d0062 0x1ec3d5803d1e5e 0x7e404d800104ea 0x163c04e8019028a) (w 0x4c0438cf10006 0x26c0008275014e 0x27403d87ab03f2 0xc2c78019010e)) (q (w 0x1ac453540018f6a 0xc0a280f90532 0x6432787ab0002 0x11ec1128c5a8037) (w 0x3e453584d90c86 0x1eac27a80bb028a 0xc600080190c9e 0x2c058808919b5))) (q (q (w 0x51407c8a6b0f12 0x13d45bd801b0062 0xc009864f0f56 0x3ea400dc0010032) (w 0x3d407c80768063 0x51414c82fb00d2 0x1a22034c1f90026 0x24e43d287b90686)) (q (w 0xbe431b87650df6 0x320c2da8e3d0cc6 0x6ac765857b0a56 0x6c0348f2f0106) (w 0x1de00c80030002 0x84020804d0f55 0x26543d287b90072 0x1bf437589131272)))))) (q (q (q (q (q (w 0x67c74286f90df6 0xf4797808300ee 0x1a40a280110b1e 0xc00d803103f2) (w 0x25c3d240218002 0x3437580f503ce 0x2943b2833b0df2 0x4f42018ff905f2)) (q (w 0x14a420f8747024e 0x4c0f781ab1906 0x1340204077828a 0x26543d287b90072) (w 0x1bf437589131272 0x67c74286f90df6 0x1eac0418f2f00ee 0x13fc2828509144e))) (q (q (w 0x1a40a2802109ea 0x4400d803103f2 0xc2c78019007a 0x42a000c7b50002) (w 0x180c76585090626 0x4c00888d503da 0xf400087a30322 0x31b46f68bc08007)) (q (w 0x6ca00cc3131be6 0x31b47c584031a6e 0x3e4c09e831301ca 0x440d189f71bbe) (w 0x6e01e87a30322 0x3407a8ddb0319 0x320c20f80a3027a 0x90c00e8e3d08ce)))) (q (q (q (w 0x2010cecb1b0e 0xe60fc803184e2 0x1ecc1a185dd07fd 0x3cbc04187a50f72) (w 0x8417c8ecb088e 0x1ed40188049164a 0xc00d80130322 0x4401e80010f46)) (q (w 0x6c00e8a730072 0x1e8c0c880110006 0x125a000c03d0002 0x3ea4045400380ba) (w 0x3dac7d48002803b 0xcc000801309ea 0x1a04797801c8007 0x125a001c79f0006))) (q (q (w 0x7e47d48f2f073e 0x7627a80010026 0x4c42c682cf03a1 0x1e8c7fd82c50532) (w 0x8600085af007a 0x5f2018c5af0bc1 0x1344063839d0aba 0x1c542238da114d6)) (q (w 0x4c03784f51566 0xcc0a280310042 0xe641a80010006 0x18c2f2899d05e5) (w 0x2aec0e88ea903fa 0x13d45cb81450822 0x4242318d210502 0x4c01980390c4e))))) (q (q (q (q (w 0x1e7c00080030b5e 0xc03280008007 0x660d380188007 0x119426c866111b5) (w 0x98405688df11ba 0x11fc35881d119b6 0x2814050813b0166 0x4c07c805505b6)) (q (w 0x51401f81310042 0x1a04001800100a6 0x2d1c7f740338042 0x74476c8ef108d6) (w 0x77c0c78b9d008e 0x190c09e85af1716 0x407c800d0352 0x6441a801303de))) (q (q (w 0xc0a2800100a6 0x24c41a40198066 0x3d40d9818f0282 0x5140f780190c5e) (w 0x6600180130066 0x5140ec85970d01 0x2c458f40338006 0x4407c8055140a)) (q (w 0x159c340803f0026 0xcc0018019028a 0x118c05640338f5e 0x13d4050898903a2) (w 0x514098800100aa 0x8401986810006 0xce00580888043 0xe600881c10475)))) (q (q (q (w 0xc453584f50e29 0x1eac07c85970072 0xc0a2862f0c9e 0x3dac01080190002) (w 0xeaa010cfa90033 0x1fbc43981c518c2 0xf2c15e82e48063 0xc0fc800d00ce)) (q (w 0x35a01cc019028a 0x3e416d803905f6 0xc0a280190026 0x18a41448f8a807b) (w 0xfe13782f904ca 0xbec14c81cb1575 0x647974041859a 0x51400c80408093))) (q (q (w 0x253a020c0010006 0xd0c107811f007e 0x3e7443a80dd0a62 0x194c020882f1f36) (w 0x6c01e8f2f0f56 0x7e401085f70106 0x51400080190006 0xa4c13e88d6807b)) (q (w 0x6142838329024e 0x3e43d987ad07c6 0x3bac01fc6a10686 0x640fc87b900c2) (w 0x1243d280830036 0xf40a280030042 0xaa026cf810f5e 0x3429f83b303ce))))))))) (q (q (q (q (q (q (q (w 0x115c0b98183027a 0x91c76c846b0186 0x7942cb818101ce 0x4421380f900ba) (w 0x640fc85f70092 0xf40f7804d0002 0x840a280030026 0x36ec2328ed88057)) (q (w 0x3aa45f083131576 0xac10685f9159e 0x4c0088049009a 0x400c814503f2) (w 0xa2412e81d08057 0xc1fb8038807b 0x285201cc1450032 0x371404780bd01de))) (q (q (w 0x1eac3298851105e 0x20c00d80130072 0xac024819f132e 0x842fb803d0022) (w 0xc0a2801903f2 0x328a01cc0410002 0x21644268853030a 0xfc01840418fbe)) (q (w 0x20c00d87a50082 0x4c01c8163132e 0x7e401580210092 0xfe00c81450006) (w 0x194c4288749105d 0x3e6c4868f9d14c6 0x7e4009803f0f56 0x8401580490032)))) (q (q (q (w 0xc442c403f8072 0x58c01f8175106e 0x8401580490072 0x4c008801b0106) (w 0x400c800303f2 0xae3148f8a8037 0x21446e28539051d 0x3e6c4868a630df2)) (q (w 0x14c0cf83790122 0xf401582f90022 0x7400981f90bee 0x1e9400d8f2f0f72) (w 0x640a28fa90106 0x20c80180030002 0xac189801b00a6 0x7e47d485f7007a))) (q (q (w 0x51400180190002 0xf40158311016e 0xc0fc8fa90bee 0x6c0008019028a) (w 0x21fc3a487e68023 0x1e94048885110d6 0x5140fc80130f72 0x8402480190022)) (q (w 0x4001801b00a6 0xc08480848007 0x7e400d80210bee 0x60008019028a) (w 0x19cc0004003864a 0x4e1a980008023 0x200cc67d0001 0x544000401b866a))))) (q (q (q (q (w 0x860a68000803b 0x2015c13f0001 0x50c00040318292 0xf619c80008073) (w 0x201fc0030429 0x3ecc00040418cfe 0x13610b80008093 0x2029c3550001)) (q (w 0xccc00040558546 0x18610e800080bb 0x2031c35d0001 0xaac000406592a2) (w 0x1a65dc800080cf 0x2037c35b0001 0x86c000407793a6 0x206792800080f7))) (q (q (w 0x2041ce270001 0x8b400040858dd2 0x17e02f8000810f 0x2045c24f0001) (w 0x178c000408d8416 0x2461658000811f 0x2049c5d30001 0xc2a84097826a)) (q (w 0x26e17080008007 0x204ec9450001 0x21ec043400197a6 0xc2404340a18622) (w 0x284026810503a2 0x28e7b58048809b 0x19a052c78909a9 0x12341c4406780a6)))) (q (q (q (w 0x12ac55840a78c6a 0x13d431a8389014e 0x197c1e68622814f 0x29c5098ab3072e) (w 0x104008868109ea 0x14e02981d0814f 0x6fa054cf630091 0x91c25b83b5014a)) (q (w 0xbdc046805d052a 0xd4189805b0122 0x1043308b6303f6 0x3bb400c858d1ff6) (w 0xc2407e804d0092 0x2a40518299010e 0x17c03b803c80bb 0x3f402680a100ba))) (q (q (w 0x28c14c80870612 0x264554405d8152 0xa540dd83b5167a 0x35444c080c70122) (w 0x64c1be86fd132a 0x3fec5b185a900ba 0x642c6803503f6 0x174402d80110092)) (q (w 0x9bc035831305f2 0xc2407e804d1dda 0x1ed40518299010e 0x1ab40d040358152) (w 0x11d40358045001a 0x174402480410072 0x3bb4137831305f2 0xd40278127009a)))))) (q (q (q (q (q (w 0xa64043830901fa 0x54a01cc0a30152 0xe465380910082 0xc2407e8035009e) (w 0x28c0548299010e 0x3f40268eed013e 0xa6405080870612 0x20d201ac0a30152)) (q (w 0xd602480350136 0xa01cc6750cc9 0x4102001c2331992 0x1c7401240138026) (w 0x40d437c85a91152 0x8f2012c2750eca 0x70c01f40038006 0x1a6436686d303ae))) (q (q (w 0x31e449680450086 0x804101403f84ea 0x21a021ccc317e6 0x3d8a026c31103be) (w 0xbe44cf404f8ba2 0x3cc034808103a6 0xd340f9800280bb 0x3a3c75a89810696)) (q (w 0x9d44dd877711e2 0x5401f400380ea 0x1d4022899f012a 0x10441e401584ea) (w 0x5c26e80cb2086 0x210c41f835f0bba 0x1d42c7805b1092 0x1d8433540178976)))) (q (q (q (w 0x1b7c36e85a91202 0xbe404381d304b2 0x9d403a8451004a 0x257405f892c804b) (w 0x2bec1e7403f84ea 0x21c31c875b05f2 0x74c5bf8e8903ea 0x3ff4227844b007e)) (q (w 0x21f44dd87770826 0x9d4012873f10ee 0x20d403a858f002e 0x18e429d8684802f) (w 0x3a9401f845316fe 0x1ddc3cb82d30826 0x1452012c9bb0e96 0x2d2c00286190266))) (q (q (w 0x21340bc82851b1e 0x114c3bf87c50082 0x1e5c16984130b52 0x1b439e874b0eee) (w 0x213c7d0802500e2 0x16c41c842110a6 0x2d2a002c58f10b2 0x5e414284dd1676)) (q (w 0x1dbc48089390082 0x1d9417c80bf0eea 0x163c00287011ba2 0x16c210883910b2) (w 0x39e4429884f006a 0x6401a8f63002e 0x177401240058022 0x397c326888510ea))))) (q (q (q (q (w 0x1f4346827500ea 0xd47b1805b000a 0x21a002c0110032 0x1364189877f0b36) (w 0xdc46c784dd0fa2 0x16c592401790f2 0x3b43e84025806a 0x6f41b88d8f002e)) (q (w 0x166c26c401790f2 0x11627e877f01da 0xbe418080870fa2 0x1be41bd837d15f6) (w 0x26ec3a580171d8a 0x223c42a8035004a 0xad47ee805b108a 0x3d8c0088005050e))) (q (q (w 0x32143f74005806a 0x10bc5e384470256 0x1c9402081c510e6 0xd403a888b1376) (w 0x542a78a6a802f 0x3401d8003018e 0x16a432f8ab28007 0x17745f48ffd088e)) (q (w 0x26ec3bb80410006 0x9d427a801700ea 0x301475d4003806a 0x2e5400140158d7a) (w 0xb5c27a802f00ba 0x9d403a858f0b1a 0x2bec3434003806a 0x7d45bf875b0c72)))) (q (q (q (w 0x3ff4227844b1d12 0x219c2ee8be9007e 0x1ddc3cb800310c2 0x13c13a864f002a) (w 0x14008858f00ea 0x1ea401a8f630032 0x1e7c3da8005014e 0x96409388e08007)) (q (w 0x9bc11f8cf1007a 0x3bc417582e700e6 0x74c24a81d10ea6 0x33840268c5706ce) (w 0x642c680110b5e 0x3dac01a80031ec6 0x31c4c340038f3e 0x330c02e81d30902))) (q (q (w 0x3ff2002c03506ae 0xfc2ee81d31a92 0x1ddc002886710c2 0x193c01a8275002a) (w 0x442c685d10c9a 0x218c5928004802b 0x193c02d8035002a 0xf2002c58d0ba2)) (q (w 0x43c3d5401585ce 0x64327800500d6 0x1eaa002cf630006 0xc3278005024a) (w 0x7343a940039ed6 0x1604381e302f6 0xe13880030f3d 0x15a00bc313010d))))))) (q (q (q (q (q (q (w 0x3dc02b40258766 0x7401880650766 0x34078818e805f 0xee00180350112) (w 0x193c3d5802f1035 0x5e0228016805f 0x7440318f830115 0x1ddc00b81c100de)) (q (w 0x12c76e8b251552 0x8ec0068051008e 0x1eac02688d70ba2 0x24b42e8403f8c9e) (w 0xbc40e9806b05f2 0x1ed4077806919b6 0xfe01f800b00aa 0x16943308b7b0f55))) (q (q (w 0x79c29f8cdb0046 0xd401f80070012 0xfe3278f630006 0x1c943a582b11719) (w 0x114407c88d70096 0x1a047ee884110ea 0xd4326803f0d1a 0x212a01fcf630006)) (q (w 0x9430a885d0536 0x3401a853f05f2 0x1163278003138a 0x210443a89090109) (w 0x11434686811fba 0xc44cb864d001a 0xfc010801d0056 0xc01a80111ec6)))) (q (q (q (w 0x640208f508057 0x11607b86be807f 0x3403d8019006d 0x3c01a80f913b2) (w 0xac0018835006f 0x3d8c00780651ec6 0x3e13880030056 0x98a015c59d011d)) (q (w 0x206c016c035005a 0x11e00780190b1a 0x2c0788089031d 0x3dc69a80568017) (w 0x1d4a025c0410012 0x7045ce8077002a 0x5c67085af00a2 0x235c371800d009a))) (q (q (w 0xd401980f90312 0x163400188d7001e 0x11c00c80410022 0x16341b38680802b) (w 0x5400780190022 0x8c02b8834802b 0x5400480f5031e 0x2600180470082)) (q (w 0xd400ac1b71035 0x20d400c858d0012 0x4084013803e802f 0xc00b800700fe) (w 0x271400140078012 0xbac0918752802f 0x8e6708b930b5e 0xf40e880630381))))) (q (q (q (q (w 0x1402c83090622 0x4402f80230d2e 0x39400b809d00f2 0x3c001803501f2) (w 0x1c00480190b1a 0x89c03b8082800b 0x2a7415283b10382 0x62400081af001a)) (q (w 0x163400289d9031e 0x3c00180350032 0x1c2ec8009000e 0x92000c0030012) (w 0x1607b8031003a 0x15c014801b05ed 0xc4010800d003a 0x11c000800301f2))) (q (q (w 0x16002881a8003 0x742000c0011069 0x19b4003c28b0026 0x14c04b400980c2) (w 0x19a007c1890126 0x24003805b039e 0xd4008803b0cda 0x163402d802d0002)) (q (w 0xe2003c0010032 0x35343ca831d040e 0x62c0498051001e 0x16c003881a8013) (w 0xc01a800b0002 0x12c0014007906a 0x1e41a8007001f 0x12009c00300ca)))) (q (q (q (w 0xc003800100b6 0x52002c8350026 0xd481180190b1a 0x14000805b0006) (w 0x7402280648003 0x20d400280030002 0x1629c90568003 0x15d2003c0410f11)) (q (w 0x29ac0038715020e 0x2c00880f909ea 0xc0008f63106a 0x10c40d4007806a) (w 0x1c00c858d006a 0xdc001400b906a 0x218c00288668027 0x193c341886110b6))) (q (q (w 0x2a7407340058ba2 0x1434084191efe 0x10401a80110b1a 0x4c00080030472) (w 0x3c00c80070016 0x2740064005906a 0x6c40048088800f 0x3a644fa8011003e)) (q (w 0x6c401a80f1000e 0xc4fa8e99003e 0x12003c8350002 0x194002c00704e2) (w 0x29ac41a40078006 0xc43c4806501ea 0x40018005003a 0x3dac0f38ce08003)))))) (q (w 0x16347b18001000e 0xac01740018032 0xc400e8021001a 0x1240008003000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h8 h59 h72 h95 h124 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3975,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1000 82),Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z345,Z4154,Z345,Z345⟩,Z1215,Z2096,(R u125 Z3175 125)⟩,⟨Z562,Z1411,Z2262,Z3619⟩,⟨Z751,Z1644,(R Z2487 u128 128),Z3852⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,(R u98 Z1948 98),(R u125 Z2943 125)⟩,⟨Z429,Z1271,(R u34 Z2132 34),Z3337⟩,⟨Z615,(R u124 Z1440 124),(R u125 Z2310 125),Z3684⟩,⟨Z790,Z1763,(R (R Z2642 u119 119) u123 123),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R u124 Z2994 124)⟩,⟨(R Z507 u66 66),(R u18 Z1308 18),(R u59 Z2180 59),Z3489⟩,⟨Z648,Z1503,Z2348,Z3758⟩,⟨(R Z829 u72 72),(R u34 Z1810 34),Z2700,Z3924⟩⟩,⟨⟨⟨Z282,Z4119,Z282,Z282⟩,Z1161,Z2051,(R u124 Z3117 124)⟩,⟨Z542,(R u59 Z1356 59),Z2228,Z3553⟩,⟨Z695,Z1539,Z2378,Z3806⟩,⟨Z960,Z1854,Z2762,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R u34 Z1916 34),Z2898⟩,⟨⟨(R Z349 u72 72),Z4159,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1229 u72 72),Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨Z590,(R u124 Z1424 124),(R u124 Z2268 124),Z3635⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u81 81),Z1958,Z2947⟩,⟨(R u65 Z443 65),(R Z1282 u81 81),(R u98 Z2148 98),Z3432⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3703⟩,⟨Z806,Z1780,Z2647,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),Z2013,(R u124 Z3007 124)⟩,⟨Z513,(R u82 Z1323 82),Z2198,Z3498⟩,⟨Z656,Z1510,Z2359,Z3763⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4124,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R (R Z1179 u95 95) u119 119),(R Z2061 u72 72),(R u124 (R Z3121 u123 123) 124)⟩,⟨Z546,Z1370,Z2241,Z3582⟩,⟨Z710,Z1546,(R (R Z2456 u47 47) u64 64),Z3817⟩,⟨(R Z964 u81 81),(R Z1874 u33 33),(R Z2779 u50 50),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4035,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R u34 Z1924 34),(R (R Z2909 u119 119) u128 128)⟩,⟨(R u1 Z408 1),(R Z1234 u72 72),(R Z2114 u97 97),Z3222⟩,⟨Z599,(R u124 Z1429 124),Z2285,Z3644⟩,⟨Z777,(R u34 Z1720 34),(R u59 Z2596 59),Z3875⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,(R u18 Z1082 18),(R (R Z1983 u47 47) u55 55),(R u125 Z2957 125)⟩,⟨(R u65 Z450 65),Z1288,(R u98 Z2157 98),Z3458⟩,⟨Z630,Z1478,Z2332,Z3724⟩,⟨Z813,Z1791,Z2679,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z2019,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z522,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3519⟩,⟨Z660,Z1525,Z2367,Z3771⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R u125 Z2735 125),Z3936⟩⟩,⟨⟨⟨Z317,Z4130,Z317,Z317⟩,Z1184,Z2065,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),Z2253,Z3595⟩,⟨Z721,Z1551,(R Z2461 u64 64),Z3829⟩,⟨(R u18 Z971 18),Z1881,Z2793,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1052,(R u98 Z1938 98),(R u59 Z2915 59)⟩,⟨(R u1 Z421 1),(R Z1259 u17 17),(R u34 Z2119 34),Z3325⟩,⟨Z611,(R u124 Z1436 124),(R (R Z2302 u47 47) u61 61),Z3663⟩,⟨Z783,(R u98 Z1739 98),Z2624,Z3881⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4067,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u18 Z1089 18),Z1991,Z2971⟩,⟨Z462,(R u18 Z1297 18),(R u98 Z2163 98),Z3464⟩,⟨Z634,(R Z1494 u95 95),Z2339,Z3738⟩,⟨Z822,(R Z1796 u97 97),(R u124 Z2690 124),(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4113,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2040,(R (R u59 Z3042 59) u60 60)⟩,⟨Z530,(R u59 Z1345 59),(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨Z669,Z1530,Z2371,Z3799⟩,⟨Z948,(R u98 Z1840 98),(R Z2749 u119 119),Z3944⟩⟩,⟨⟨⟨Z341,Z4137,Z341,Z341⟩,Z1200,(R Z2088 u33 33),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z557,Z1394,(R u124 Z2257 124),Z3614⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2482 u111 111) u128 128),Z3847⟩,⟨(R u18 Z983 18),Z1894,(R Z2801 u114 114),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3976,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1007 82),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z346,Z4155,Z346,Z346⟩,Z1217,Z2097,Z3177⟩,⟨Z564,(R Z1418 u60 60),(R u124 Z2265 124),Z3620⟩,⟨Z752,Z1646,Z2488,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R u98 Z1949 98),(R u125 Z2944 125)⟩,⟨(R u65 Z434 65),Z1273,(R u34 Z2134 34),Z3339⟩,⟨Z616,Z1441,(R u125 Z2319 125),Z3686⟩,⟨Z793,(R Z1770 u33 33),(R Z2644 u123 123),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),(R u124 Z2995 124)⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),(R u59 Z2186 59),Z3493⟩,⟨Z650,Z1504,Z2356,Z3759⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2710,Z3925⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,Z1167,Z2054,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z543,(R u59 Z1357 59),Z2230,Z3555⟩,⟨Z701,Z1540,Z2379,Z3808⟩,⟨Z961,Z1866,Z2767,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u34 Z1917 34),Z2904⟩,⟨⟨(R Z350 u72 72),Z4161,(R Z350 u72 72),(R Z350 u72 72)⟩,(R Z1231 u72 72),Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨Z594,Z1425,(R u124 Z2269 124),Z3639⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R Z1075 u81 81),Z1962,Z2948⟩,⟨(R u65 Z446 65),(R Z1285 u81 81),(R u98 Z2151 98),Z3451⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),Z2329,Z3704⟩,⟨Z807,Z1781,Z2666,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),Z2014,(R Z3016 u114 114)⟩,⟨Z517,(R u82 Z1325 82),Z2200,Z3500⟩,⟨Z657,Z1513,Z2362,Z3764⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),(R Z2062 u72 72),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z547,Z1375,(R Z2247 u60 60),Z3589⟩,⟨Z718,Z1548,(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨(R Z966 u81 81),(R Z1875 u33 33),Z2781,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128)⟩,⟨(R u1 Z414 1),Z1235,(R Z2115 u97 97),(R Z3229 u128 128)⟩,⟨Z604,(R u124 Z1430 124),(R (R Z2297 u47 47) u61 61),Z3651⟩,⟨Z778,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z2602 59),Z3877⟩⟩,⟨⟨⟨Z176,Z4061,Z176,Z176⟩,(R u18 Z1083 18),(R (R Z1984 u47 47) u55 55),Z2958⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u98 Z2158 98),Z3460⟩,⟨Z631,(R u125 Z1480 125),Z2333,Z3726⟩,⟨Z815,Z1792,Z2680,(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,Z2025,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z524,(R u82 Z1332 82),(R Z2218 u111 111),Z3524⟩,⟨Z666,Z1527,Z2368,Z3773⟩,⟨Z917,(R u98 Z1837 98),(R u125 Z2743 125),Z3937⟩⟩,⟨⟨⟨Z318,Z4132,Z318,Z318⟩,Z1187,Z2070,(R u127 (R u125 Z3154 125) 127)⟩,⟨Z554,(R Z1391 u123 123),Z2254,Z3596⟩,⟨Z722,Z1606,Z2474,Z3830⟩,⟨(R u18 Z972 18),Z1882,Z2794,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R u98 Z1942 98),(R u59 Z2916 59)⟩,⟨(R u1 Z423 1),Z1262,(R u34 Z2125 34),Z3327⟩,⟨Z612,Z1437,Z2307,Z3670⟩,⟨Z784,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4068,Z194,Z194⟩,(R u18 Z1094 18),Z1997,Z2972⟩,⟨Z486,(R u18 Z1299 18),Z2170,Z3465⟩,⟨Z645,Z1500,Z2341,Z3739⟩,⟨(R Z824 u72 72),Z1799,(R u124 Z2691 124),Z3918⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R u124 Z3111 124)⟩,⟨Z531,(R u59 Z1350 59),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨Z670,Z1532,Z2374,Z3800⟩,⟨Z950,(R u98 Z1841 98),Z2753,Z3945⟩⟩,⟨⟨⟨Z342,Z4138,Z342,Z342⟩,Z1210,Z2091,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z558,Z1399,Z2258,Z3615⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2484 u111 111) u128 128),Z3848⟩,⟨(R u18 Z985 18),(R Z1899 u97 97),(R Z2804 u114 114),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3977,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1008 82),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z347 u72 72),Z4157,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1223,Z2100,(R (R Z3198 u61 61) u64 64)⟩,⟨Z565,Z1421,(R u124 Z2266 124),Z3632⟩,⟨Z755,Z1649,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3857⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1071 u81 81),(R u98 Z1950 98),(R u125 Z2945 125)⟩,⟨(R u65 Z437 65),Z1274,(R u34 Z2137 34),Z3341⟩,⟨Z617,Z1447,(R u125 Z2321 125),Z3688⟩,⟨Z796,Z1777,(R (R Z2645 u119 119) u123 123),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4075,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),(R u124 Z3003 124)⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),(R u59 Z2190 59),Z3495⟩,⟨Z652,Z1507,Z2357,Z3761⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4121,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R Z1176 u95 95),(R Z2059 u72 72),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z544,(R u59 Z1361 59),Z2232,Z3560⟩,⟨Z703,Z1541,Z2380,Z3813⟩,⟨Z962,Z1867,(R Z2776 u50 50),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z351 u72 72),Z4162,(R Z351 u72 72),(R Z351 u72 72)⟩,(R Z1232 u72 72),(R Z2111 u97 97),(R u125 Z3209 125)⟩,⟨Z597,Z1426,Z2271,Z3641⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3873⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u18 Z1077 18),(R (R Z1979 u47 47) u55 55),(R u125 Z2955 125)⟩,⟨(R u65 Z447 65),(R Z1286 u81 81),(R u98 Z2152 98),Z3452⟩,⟨Z625,(R (R Z1471 u31 31) u61 61),Z2330,Z3716⟩,⟨Z809,Z1789,(R (R Z2671 u50 50) u60 60),(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),Z2016,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z518,(R u82 Z1328 82),Z2205,Z3505⟩,⟨Z658,Z1515,Z2364,Z3765⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u125 Z2731 125),Z3934⟩⟩,⟨⟨⟨Z314,Z4128,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R Z2063 u72 72),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z548,Z1381,Z2250,Z3591⟩,⟨Z719,Z1549,(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨(R Z967 u81 81),(R Z1877 u33 33),Z2782,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1048 u17 17),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨(R u1 Z417 1),Z1248,(R Z2116 u97 97),Z3317⟩,⟨Z608,Z1432,(R (R Z2299 u47 47) u61 61),Z3653⟩,⟨Z780,(R u98 Z1735 98),(R u59 Z2603 59),Z3878⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4062,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u18 Z1087 18),Z1985,(R Z2962 u123 123)⟩,⟨Z455,(R u18 Z1293 18),(R u98 Z2160 98),Z3462⟩,⟨Z632,(R u125 Z1492 125),Z2335,Z3733⟩,⟨Z816,(R Z1794 u97 97),(R u124 Z2681 124),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),Z2028,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z525,Z1337,(R (R Z2219 u111 111) u123 123),Z3525⟩,⟨Z667,Z1528,Z2369,Z3793⟩,⟨Z935,(R u98 Z1838 98),(R u125 Z2744 125),Z3939⟩⟩,⟨⟨⟨Z320,Z4135,Z320,Z320⟩,Z1191,Z2077,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z555,(R (R Z1392 u95 95) u123 123),(R u124 Z2255 124),Z3604⟩,⟨Z723,(R Z1627 u31 31),Z2476,Z3831⟩,⟨(R u18 Z974 18),Z1892,Z2795,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R u98 Z1943 98),Z2922⟩,⟨(R u1 Z424 1),Z1264,(R u34 Z2128 34),Z3328⟩,⟨Z613,(R u124 Z1438 124),(R u125 Z2308 125),Z3680⟩,⟨Z787,Z1746,Z2636,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4069,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1095 18),(R (R Z2005 u111 111) u119 119),(R (R Z2989 u50 50) u60 60)⟩,⟨Z497,(R u18 Z1302 18),(R u59 Z2173 59),Z3467⟩,⟨Z646,Z1501,Z2343,Z3741⟩,⟨(R Z825 u72 72),(R u34 Z1801 34),(R u124 Z2693 124),Z3919⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,Z1156,Z2043,(R u124 Z3112 124)⟩,⟨Z539,(R u59 Z1351 59),Z2223,Z3542⟩,⟨Z671,Z1534,Z2375,Z3801⟩,⟨Z951,Z1850,Z2755,Z3946⟩⟩,⟨⟨⟨Z343,Z4140,Z343,Z343⟩,Z1212,Z2093,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z559,Z1400,(R u124 Z2259 124),Z3617⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2485 u111 111) u128 128),Z3849⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),(R Z2805 u114 114),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z348 u72 72),Z4158,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1226,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨Z575,Z1423,Z2267,Z3633⟩,⟨Z761,(R Z1653 u95 95),Z2525,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1072 u81 81),Z1955,Z2946⟩,⟨(R u65 Z440 65),Z1277,(R u98 Z2145 98),Z3405⟩,⟨Z618,Z1455,(R u125 Z2322 125),Z3697⟩,⟨Z804,Z1778,(R (R Z2646 u119 119) u123 123),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1114 82),Z2011,(R u124 Z3004 124)⟩,⟨Z512,(R u82 Z1322 82),(R Z2192 u47 47),Z3496⟩,⟨Z653,Z1509,Z2358,Z3762⟩,⟨(R u18 Z894 18),Z1824,(R (R Z2722 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4123,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,(R (R Z1177 u95 95) u119 119),(R Z2060 u72 72),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨Z545,Z1369,Z2236,Z3561⟩,⟨Z705,Z1542,Z2435,Z3816⟩,⟨Z963,Z1872,(R Z2778 u50 50),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1023,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R Z1233 u72 72),(R Z2112 u97 97),(R u125 Z3210 125)⟩,⟨Z598,(R u124 Z1427 124),Z2276,Z3642⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z2594,Z3874⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u18 Z1081 18),(R (R Z1982 u47 47) u55 55),(R u125 Z2956 125)⟩,⟨(R u65 Z449 65),(R Z1287 u81 81),(R u98 Z2154 98),Z3456⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2331,Z3719⟩,⟨Z810,Z1790,(R u124 Z2678 124),(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4105,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,Z2017,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z519,(R u82 Z1329 82),Z2211,Z3517⟩,⟨Z659,Z1516,Z2365,Z3767⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R u125 Z2734 125),Z3935⟩⟩,⟨⟨⟨Z315,Z4129,Z315,Z315⟩,Z1182,Z2064,(R u127 (R u125 Z3152 125) 127)⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),(R u124 Z2252 124),Z3594⟩,⟨Z720,Z1550,(R (R Z2460 u47 47) u64 64),Z3827⟩,⟨(R Z969 u81 81),Z1880,Z2783,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,(R u98 Z1937 98),Z2912⟩,⟨(R u1 Z420 1),Z1254,Z2117,Z3318⟩,⟨Z610,(R u124 Z1433 124),(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z781,(R u98 Z1736 98),Z2623,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4064,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u18 Z1088 18),Z1988,Z2965⟩,⟨Z460,(R u18 Z1296 18),(R u98 Z2161 98),Z3463⟩,⟨Z633,(R u125 Z1493 125),Z2337,Z3735⟩,⟨Z819,(R Z1795 u97 97),(R u124 Z2682 124),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),Z2039,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z529,Z1341,(R Z2220 u123 123),Z3536⟩,⟨Z668,Z1529,Z2370,Z3794⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R u125 Z2746 125),Z3940⟩⟩,⟨⟨⟨Z340,Z4136,Z340,Z340⟩,Z1197,Z2083,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z556,(R (R Z1393 u95 95) u123 123),Z2256,Z3613⟩,⟨Z724,(R (R Z1628 u31 31) u64 64),Z2479,Z3832⟩,⟨(R u18 Z981 18),Z1893,(R Z2800 u114 114),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,(R u98 Z1944 98),(R u59 Z2928 59)⟩,⟨(R u1 Z426 1),Z1265,(R u34 Z2131 34),Z3335⟩,⟨Z614,(R u124 Z1439 124),Z2309,Z3682⟩,⟨Z789,Z1751,(R (R Z2641 u119 119) u123 123),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R Z2006 u111 111),(R u124 Z2992 124)⟩,⟨Z498,(R u18 Z1303 18),(R u59 Z2178 59),Z3488⟩,⟨Z647,Z1502,Z2345,Z3756⟩,⟨(R Z828 u72 72),(R u34 Z1802 34),(R Z2696 u114 114),Z3923⟩⟩,⟨⟨⟨Z281,Z4118,Z281,Z281⟩,Z1158,Z2045,(R u124 Z3113 124)⟩,⟨Z541,Z1355,Z2224,Z3543⟩,⟨Z694,Z1538,Z2376,Z3803⟩,⟨Z952,Z1852,Z2756,Z3949⟩⟩,⟨⟨⟨Z344,Z4153,Z344,Z344⟩,Z1213,Z2094,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z560,Z1406,(R u124 Z2261 124),Z3618⟩,⟨(R (R Z750 u31 31) u47 47),Z1643,(R (R Z2486 u111 111) u128 128),Z3850⟩,⟨(R u82 Z998 82),(R Z1904 u97 97),Z2859,Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
