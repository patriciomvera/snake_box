import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2399910 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 136904835915977) (lf 17314234378) (lf 17314234378)) (node (lf 15637749927) (lf 13872496543863466033208) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297241) (lf 3359079) (lf 136901614297241) (lf 136901614297241)) (node (lf 2007253) (lf 131955757547606) (lf 2007253) (lf 2007253))) (node (node (lf 11745239183) (lf 139104127639757) (lf 11745239183) (lf 11745239183)) (node (lf 15906250925) (lf 1007679) (lf 15906250925) (lf 15906250925)) (node (lf 1630279) (lf 3375485) (lf 1630279) (lf 1630279)) (node (lf 66526963769369) (lf 138554706460786) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 12282175639) (lf 13577312605488510992432) (lf 12282175639) (lf 12282175639)) (node (lf 132503030849709) (lf 3449251) (lf 132503030849709) (lf 132503030849709)) (node (lf 1486246156249423882) (lf 100065759117336) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 1843297)) (node (node (lf 160532187676712) (lf 68727597867061) (lf 160532187676712) (lf 160532187676712)) (node (lf 31339772796951) (lf 3547567) (lf 31339772796951) (lf 31339772796951)) (node (lf 53331750412305) (lf 1687630) (lf 53331750412305) (lf 53331750412305)) (lf 1892455))) (node (node (node (lf 1368215) (lf 1925227) (lf 1368215) (lf 1368215)) (node (lf 1400875) (lf 1121530463204868280) (lf 1400875) (lf 1400875)) (node (lf 1414197357364871210) (lf 3391851) (lf 1414197357364871210) (lf 1414197357364871210)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 13892968591) (lf 7584211047) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 778303) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430052551) (lf 3383707) (lf 14430052551) (lf 14430052551)) (lf 136903762043081)) (node (node (lf 14429905047) (lf 16175145169) (lf 14429905047) (lf 14429905047)) (node (lf 1080961228892078224) (lf 3383707) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1695823) (lf 126454038577176) (lf 1695823) (lf 1695823)) (lf 12986944728738332016672)) (node (node (lf 12081004712) (lf 8121147495) (lf 12081004712) (lf 12081004712)) (node (lf 93696104730988573316399126) (lf 3490127) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178595533) (lf 1917034) (lf 132505178595533) (lf 132505178595533)) (lf 108203214782563847118569510))) (node (node (node (lf 900812294652559497) (lf 129758144512170) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7181033515) (lf 1007731) (lf 7181033515) (lf 7181033515)) (node (lf 1024061) (lf 3506545) (lf 1024061) (lf 1024061)) (node (lf 118761685827734) (lf 131956831289446) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 114909770817673) (lf 7449960527) (lf 114909770817673) (lf 114909770817673)) (node (lf 96768768688270) (lf 2072801) (lf 96768768688270) (lf 96768768688270)) (node (lf 15503909063) (lf 3506559) (lf 15503909063) (lf 15503909063)) (lf 1843413)) (node (node (lf 10738647182) (lf 111830139851395719213367346) (lf 10738647182) (lf 10738647182)) (node (lf 7717969971) (lf 3457327) (lf 7717969971) (lf 7717969971)) (node (lf 114363102445710) (lf 1425454) (lf 114363102445710) (lf 114363102445710)) (lf 63229100089443)) (node (node (lf 127005875314855) (lf 7986896983) (lf 127005875314855) (lf 127005875314855)) (node (lf 100617260679318) (lf 3375457) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709085573265) (lf 2064508) (lf 123709085573265) (lf 123709085573265)) (lf 127558852821158))) (node (node (node (lf 43433863536651) (lf 68727060930667) (lf 43433863536651) (lf 43433863536651)) (node (lf 7315267629) (lf 1711436586065756220) (lf 7315267629) (lf 7315267629)) (node (lf 696397) (lf 3424633) (lf 696397) (lf 696397)) (node (lf 53332287348761) (lf 131957099724906) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 47832446984211) (lf 7449731119) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688749) (lf 138555110064352) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638012103) (lf 123154966773776) (lf 15638012103) (lf 15638012103)) (lf 2072781)) (node (node (lf 6509830161) (lf 16376553650) (lf 6509830161) (lf 6509830161)) (node (lf 12416622771) (lf 3391803) (lf 12416622771) (lf 12416622771)) (node (lf 1712209) (lf 1490998) (lf 1712209) (lf 1712209)) (lf 133606435250403)) (node (node (lf 15503646887) (lf 7986667575) (lf 15503646887) (lf 15503646887)) (node (lf 66524279136281) (lf 3514795) (lf 66524279136281) (lf 66524279136281)) (node (lf 8265082710607389065360) (lf 128656685744206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 66528037642343)))) (node (node (node (node (lf 1237135) (lf 136904835915945) (lf 1237135) (lf 1237135)) (node (lf 12416589993) (lf 13872496543862660726840) (lf 12416589993) (lf 12416589993)) (node (lf 1116994424494424216) (lf 3424615) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13892722831) (lf 132507057627309) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 974959) (lf 1433647) (lf 1433647)) (node (lf 56630687948871) (lf 3391869) (lf 56630687948871) (lf 56630687948871)) (lf 136903762043093)) (node (node (lf 1499287) (lf 13577312605488510795824) (lf 1499287) (lf 1499287)) (node (lf 97318524493969) (lf 3482023) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712333) (lf 1245208) (lf 1712333) (lf 1712333)) (lf 1585320401457315920)) (node (node (lf 1417385) (lf 139104933028083) (lf 1417385) (lf 1417385)) (node (lf 93696104730989123407855654) (lf 3342661) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843434513) (lf 1753174) (lf 62127843434513) (lf 62127843434513)) (lf 65427854647335))) (node (node (node (lf 1630359) (lf 61030211084331) (lf 1630359) (lf 1630359)) (node (lf 3154485291) (lf 8389615731) (lf 3154485291) (lf 3154485291)) (node (lf 1414197357364789290) (lf 3375473) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 14497276102) (lf 136354475212896) (lf 14497276102) (lf 14497276102))) (node (node (lf 13892968591) (lf 7584211023) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122137102) (lf 14093861976347205419070) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127008023109831) (lf 3408255) (lf 127008023109831) (lf 127008023109831)) (lf 119311441666201)) (node (node (lf 119307817394313) (lf 16174948529) (lf 119307817394313) (lf 119307817394313)) (node (lf 1466419) (lf 3178789) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 128653061865496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1585320401054597152)) (node (node (lf 1368103) (lf 8121147479) (lf 1368103) (lf 1368103)) (node (lf 101717107957927) (lf 3342675) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 1966192) (lf 123709085573321) (lf 123709085573321)) (lf 108203214782563297027211302))) (node (node (node (lf 5033287691) (lf 15839617194) (lf 5033287691) (lf 5033287691)) (node (lf 129204361732267) (lf 1007723) (lf 129204361732267) (lf 129204361732267)) (node (lf 516151) (lf 3539313) (lf 516151) (lf 516151)) (node (lf 14430027926) (lf 133056342933606) (lf 14430027926) (lf 14430027926))) (node (node (lf 5570224147) (lf 7449960495) (lf 5570224147) (lf 5570224147)) (node (lf 96768768655502) (lf 2040049) (lf 96768768655502) (lf 96768768655502)) (node (lf 7047094345) (lf 3539327) (lf 7047094345) (lf 7047094345)) (lf 1843405)) (node (node (lf 1318945) (lf 111830139851395719213236274) (lf 1318945) (lf 1318945)) (node (lf 133602945179827) (lf 3522863) (lf 133602945179827) (lf 133602945179827)) (node (lf 13960339598) (lf 126455514972206) (lf 13960339598) (lf 13960339598)) (lf 194620672491619)) (node (node (lf 12282355879) (lf 7986896951) (lf 12282355879) (lf 12282355879)) (node (lf 1515577) (lf 3408225) (lf 1515577) (lf 1515577)) (node (lf 132505178595473) (lf 117661569302606) (lf 132505178595473) (lf 132505178595473)) (lf 127558852591782))) (node (node (node (lf 1187983) (lf 68726792478765) (lf 1187983) (lf 1187983)) (node (lf 90673421238059478307651596) (lf 1711436586065690684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 178126521466952) (lf 3449251) (lf 178126521466952) (lf 178126521466952)) (node (lf 66526426882073) (lf 138554169589866) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1253527) (lf 1974385) (lf 1253527) (lf 1253527)) (node (lf 62125695688745) (lf 3162371) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564335817) (lf 128652524994576) (lf 14564335817) (lf 14564335817)) (lf 6510338135)) (node (node (lf 10805780625) (lf 16309305522) (lf 10805780625) (lf 10805780625)) (node (lf 16443154611) (lf 3506491) (lf 16443154611) (lf 16443154611)) (node (lf 53331750412365) (lf 117659958689846) (lf 53331750412365) (lf 53331750412365)) (lf 15705358563)) (node (node (lf 7046897705) (lf 2039929) (lf 7046897705) (lf 7046897705)) (node (lf 101717107974297) (lf 3539297) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834460741651) (lf 131955220676686) (lf 47834460741651) (lf 47834460741651)) (lf 66527500754985)))) (node (node (node (node (lf 1368207) (lf 1117020816129196200) (lf 1368207) (lf 1368207)) (node (lf 15637815465) (lf 16712016089) (lf 15637815465) (lf 15637815465)) (node (lf 11585104751533025017898) (lf 3457383) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 47834326425623) (lf 126458870415456) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1433743) (lf 1135039063399170220) (lf 1433743) (lf 1433743)) (node (lf 26941189316623) (lf 974911) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211393167559) (lf 3416479) (lf 118211393167559) (lf 118211393167559)) (lf 119311441764505)) (node (node (lf 1761431) (lf 13577312605488242360368) (lf 1761431) (lf 1761431)) (node (lf 132503030849705) (lf 3514795) (lf 132503030849705) (lf 132503030849705)) (node (lf 15906513101) (lf 113259898847256) (lf 15906513101) (lf 15906513101)) (lf 1585320401457315872)) (node (node (lf 1482921) (lf 136905641320629) (lf 1482921) (lf 1482921)) (node (lf 93696104730989123407855638) (lf 3342667) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192721) (lf 1835104) (lf 62128917192721) (lf 62128917192721)) (lf 108203214782563847118798918))) (node (node (node (lf 1630375) (lf 109412288176133265261609002) (lf 1630375) (lf 1630375)) (node (lf 7181017131) (lf 8389615723) (lf 7181017131) (lf 7181017131)) (node (lf 8389107765) (lf 3457393) (lf 8389107765) (lf 8389107765)) (node (lf 118761685827734) (lf 138553498501216) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 44531361898509) (lf 7584210991) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943849737030778894) (lf 2072825) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430101703) (lf 3441023) (lf 14430101703) (lf 14430101703)) (lf 136903762043033)) (node (node (lf 119309428072601) (lf 1085497268139327664) (lf 119309428072601) (lf 119309428072601)) (node (lf 3691421747) (lf 3326245) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 131951596797976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15101206689)) (node (node (lf 30239724216359) (lf 8121147447) (lf 30239724216359) (lf 30239724216359)) (node (lf 101167352135846) (lf 3359063) (lf 101167352135846) (lf 101167352135846)) (node (lf 132505178595529) (lf 1982578) (lf 132505178595529) (lf 132505178595529)) (lf 128108608643271))) (node (node (node (lf 1171471) (lf 15772434602) (lf 1171471) (lf 1171471)) (node (lf 11678351531) (lf 2072701) (lf 11678351531) (lf 11678351531)) (node (lf 516143) (lf 3424627) (lf 516143) (lf 516143)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753))) (node (node (lf 1237015) (lf 7449927759) (lf 1237015) (lf 1237015)) (node (lf 96218677297294) (lf 2040033) (lf 96218677297294) (lf 96218677297294)) (node (lf 14027399367) (lf 1179664) (lf 14027399367) (lf 14027399367)) (lf 2072801)) (node (node (lf 2214797329) (lf 16376553698) (lf 2214797329) (lf 2214797329)) (node (lf 12215287987) (lf 3522871) (lf 12215287987) (lf 12215287987)) (node (lf 114363102445710) (lf 128654538260526) (lf 114363102445710) (lf 114363102445710)) (lf 194621209362531)) (node (node (lf 127005875364007) (lf 7986798679) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136309) (lf 3440993) (lf 66524279136309) (lf 66524279136309)) (node (lf 132505178579089) (lf 123159127523406) (lf 132505178579089) (lf 132505178579089)) (lf 127008761233574))) (node (node (node (lf 11745239183) (lf 139104396091627) (lf 11745239183) (lf 11745239183)) (node (lf 11879686315) (lf 2072813) (lf 11879686315) (lf 11879686315)) (node (lf 1679561) (lf 3506553) (lf 1679561) (lf 1679561)) (node (lf 66526963769429) (lf 136355548954736) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 12282175639) (lf 62129722695729) (lf 12282175639) (lf 12282175639)) (node (lf 62125695688721) (lf 3326211) (lf 62125695688721) (lf 62125695688721)) (node (lf 15638077641) (lf 131951059927056) (lf 15638077641) (lf 15638077641)) (lf 6510338127)) (node (node (lf 15100813465) (lf 2007157) (lf 15100813465) (lf 15100813465)) (node (lf 1499191) (lf 3522875) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 126456051843126) (lf 53331750412361) (lf 53331750412361)) (lf 16242229475)) (node (node (lf 11879653543) (lf 13872496543863466164312) (lf 11879653543) (lf 11879653543)) (node (lf 136901614297269) (lf 3162467) (lf 136901614297269) (lf 136901614297269)) (node (lf 1522279351851835410) (lf 136353267253326) (lf 1522279351851835410) (lf 1522279351851835410)) (lf 66528037642281)))) (node (node (node (node (lf 1630351) (lf 1117024664621220008) (lf 1630351) (lf 1630351)) (node (lf 15637881001) (lf 16712016057) (lf 15637881001) (lf 15637881001)) (node (lf 1414197357364871218) (lf 3342697) (lf 1414197357364871218) (lf 1414197357364871218)) (node (lf 103367511432038939215151174) (lf 128657893703776) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1695887) (lf 7584211051) (lf 1695887) (lf 1695887)) (node (lf 91277957943850287122169894) (lf 909375) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127008023060679) (lf 3359103) (lf 127008023060679) (lf 127008023060679)) (lf 123709622509721)) (node (node (lf 14429905047) (lf 16175177937) (lf 14429905047) (lf 14429905047)) (node (lf 132503030849681) (lf 3547567) (lf 132503030849681) (lf 132503030849681)) (node (lf 1941709) (lf 123155503644696) (lf 1941709) (lf 1941709)) (lf 1585320401457250336)) (node (node (lf 1482925) (lf 8121147507) (lf 1482925) (lf 1482925)) (node (lf 93696104730989123407757334) (lf 3359055) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 1884262) (lf 123709085573325) (lf 123709085573325)) (lf 108203214782563847118798886))) (node (node (node (lf 891803995751956616) (lf 15839617250) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 3154468875) (lf 1024123) (lf 3154468875) (lf 3154468875)) (node (lf 8389107757) (lf 3482023) (lf 8389107757) (lf 8389107757)) (node (lf 14497276054) (lf 128658296356966) (lf 14497276054) (lf 14497276054))) (node (node (lf 97317584773257) (lf 7449960551) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524510375) (lf 2072817) (lf 97318524510375) (lf 97318524510375)) (node (lf 15503843527) (lf 3473791) (lf 15503843527) (lf 15503843527)) (lf 9150593986187708924056)) (node (node (lf 1237135) (lf 1990771) (lf 1237135) (lf 1237135)) (node (lf 3691405331) (lf 3457325) (lf 3691405331) (lf 3691405331)) (node (lf 13960339654) (lf 136349643374616) (lf 13960339654) (lf 13960339654)) (lf 1859683)) (node (node (lf 56628540203047) (lf 7986896999) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352037526) (lf 3490135) (lf 101167352037526) (lf 101167352037526)) (node (lf 114912858284177) (lf 2031736) (lf 114912858284177) (lf 114912858284177)) (lf 127558852821190))) (node (node (node (lf 43433863553039) (lf 1941613) (lf 43433863553039) (lf 43433863553039)) (node (lf 15704883371) (lf 14020088513050675347516) (lf 15704883371) (lf 15704883371)) (node (lf 4228309039) (lf 3375481) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 47832447000599) (lf 7449927727) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 1974497) (lf 1450033) (lf 1450033)) (node (lf 14564270279) (lf 113259361976336) (lf 14564270279) (lf 14564270279)) (lf 2072789)) (node (node (lf 6509830169) (lf 134156727894194) (lf 6509830169) (lf 6509830169)) (node (lf 16241819827) (lf 3359035) (lf 16241819827) (lf 16241819827)) (node (lf 13893157006) (lf 131953073193006) (lf 13893157006) (lf 13893157006)) (lf 194621209395299)) (node (node (lf 15503581351) (lf 7986798647) (lf 15503581351) (lf 15503581351)) (node (lf 66524279136297) (lf 3490145) (lf 66524279136297) (lf 66524279136297)) (node (lf 132505178546321) (lf 126457662455886) (lf 132505178546321) (lf 132505178546321)) (lf 1908841))) (node (node (node (lf 13892722831) (lf 132507057873101) (lf 13892722831) (lf 13892722831)) (node (lf 15906218155) (lf 1007727) (lf 15906218155) (lf 15906218155)) (node (lf 14228750536) (lf 3187075) (lf 14228750536) (lf 14228750536)) (node (lf 66526963769417) (lf 136355683172466) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 14429659287) (lf 13577312605488510992464) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526737) (lf 3350935) (lf 97318524526737) (lf 97318524526737)) (node (lf 15638143177) (lf 136349106503696) (lf 15638143177) (lf 15638143177)) (lf 6376054863)) (node (node (lf 15100813457) (lf 68727597867123) (lf 15100813457) (lf 15100813457)) (node (lf 31339772796967) (lf 3350935) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (lf 16242262243)) (node (node (lf 12416524455) (lf 13872496543863466164280) (lf 12416524455) (lf 12416524455)) (node (lf 101717107875993) (lf 3342691) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777877) (lf 138552290541646) (lf 1777877) (lf 1777877)) (lf 13282160193960348811304)))))
set_option maxRecDepth 65536 in
private def p2399910 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8e19a80bd06a1 0x57c11581bd0295 0x8a41158376874b 0xea609d811e874f) (w 0xeae0ab813502a5 0xd4a0f2c26903c9 0xd5a1a9c391045a 0xd4e1a98229046e)) (q (w 0xd32180c3290601 0xeb61ce83890342 0x47a1d7c1d903dd 0xc6c17a41ab8356) (w 0x9f217ac1c90632 0xaaa18cc1f904d2 0xbc2164c2c9064e 0xca419343b18652))) (q (q (w 0xed615582f10767 0xca416b43b78392 0xb0c18242d785e2 0xece1d98316860b) (w 0x29a1dcc081040d 0xcc415543bb80de 0xef609081568663 0x63a1dfc03b00a1)) (q (w 0xf0e1a183c1807e 0x6540cb81a106c6 0x89c1178390878b 0x9ac13c835e878f) (w 0xe0c136835a8793 0x9b41ae435b8792 0x9dc1ca435d84d2 0x2a21aec35d06be)))) (q (q (q (w 0x1dc0f940a98122 0xe0e02f805086bf 0x986130810d052d 0x2ee05d81fd0481) (w 0x7f61b281b506e1 0x83a1e4c07503e1 0xc94179421d843a 0xbe417b43cb8646)) (q (w 0xba617c82e8879b 0x47a16cc32505b1 0x4ac0a743cf82d6 0xf3e0d983ce87a3) (w 0x6aa196c32d0555 0xb0c16841ab834a 0xd940dd836287a7 0xd840b3811e87ab))) (q (q (w 0xbb619482ec82cf 0xaac168830f065d 0xb4e16382d285a3 0x47a1ebc07501e1) (w 0xc9419143d98372 0xb1417b81c687b7 0xf760d8811e858b 0xa621efc02b0161)) (q (w 0x8ac1b043e18516 0xafc16643e386d6 0x9b41b742bf80c2 0x8421f2c359059b) (w 0xca4173421183b2 0xca60a682f105cf 0xb06160830303d1 0xd821f3c07503e5))))) (q (q (q (q (w 0xfae1a883e98472 0x9320f4c1f903d1 0x63a111c1690446 0x8a41cc424d834a) (w 0xb0c18643ed845e 0xe6411983568587 0x8b41138354861b 0x4bc0aa430d861a)) (q (w 0x444048810882ab 0xc5618d831486ab 0xaea1abc3170505 0x18400082cb063e) (w 0xe660d082808577 0x94a1f7c0910159 0x27404b425384be 0x5b60b6811e812f))) (q (q (w 0xe62163c2c705b9 0x1bc0f542dd81f2 0x6de0db83d883d7 0x412184c3250611) (w 0x6c41e74399858e 0xefe01383be879f 0x64a1ecc0f906dd 0xfce00483f1801a)) (q (w 0xc0a121c2190485 0x5ac0b343038636 0x6cc08f416786c2 0x6ce015815282d7) (w 0x32218dc02706c1 0x4b40c9406780ce 0x6c40b3814e87eb 0xd8c1ea81bf06c2)))) (q (q (q (w 0x1c0a943f78326 0x6c40b543f987ee 0xd840df83630252 0xf72094c3f707f2) (w 0xfdc09481350286 0x6f409683608253 0xfdc09483d506ca 0xd9c0e883688253)) (q (w 0x5ae0228128825b 0x59c027800b02a1 0xd841ea81290362 0x13e0b58363037e) (w 0xaea094c02b02ad 0x64a0a8c0cd019e 0x5940e44167800e 0x6c617c831082d7))) (q (q (w 0xb72188c18104a9 0xecc14042dd84da 0x99c12f83b38556 0xed61da81c487ab) (w 0x7e40d082f50505 0xf76110820e85eb 0xbda1fbc05b00a1 0x8c0a941b18362)) (q (w 0x8fe0af823e85ef 0xaaa0aec15d0391 0xc9419543f98656 0x46a191c2ab0646) (w 0x340f8411b85c6 0xc9c1d881c285c7 0xbbe17c82ee864b 0x42c17cc2c70665)))))) (q (q (q (q (q (w 0xb8416a43278556 0xaac072833305ab 0xcae01b80f905c3 0xec60c5800b031d) (w 0x53e0a98007029d 0x1c6101807103e1 0x99613280d304ad 0xee60f783b903e9)) (q (w 0x722192c3250555 0xbe415543298652 0x48c1d242f9820e 0xfee095818a874b) (w 0x9821fec1d9041d 0xa3c1aa4261851e 0xcae13c832a86ab 0x182000c2bd0001))) (q (q (w 0xb3c04d40618596 0xaf619982aa8137 0x26a155c32f0555 0xc7c17e409b861e) (w 0x616f80008597 0xd5205dc22d0175 0x9a417a42cf822a 0x7dc03581f285bf)) (q (w 0x4c40c942f58242 0xc3e04f822485fb 0x14218fc20f042a 0x10c028432f8036) (w 0x8ac0af83248667 0x1ee03d81fe864b 0x7ca0ffc03f0321 0x4c0004127824e)))) (q (q (q (w 0xbac1aac14d0296 0x61c0c4803302fa 0x9f403d82808067 0x5f610f820e80f7) (w 0x5340a580130281 0x52e02482fc8283 0x712140c1210321 0x7c2175c2990796)) (q (w 0x6421ffc1f50272 0x51c18744018262 0x1002187c20f042a 0xb141984401808a) (w 0x71c1e5829a858b 0x36406b43cb8222 0x1e406bc0f101de 0x68c08f44038086))) (q (q (w 0x50c1d441a38352 0x6e40d141a982fe 0xea604f80948373 0xf820d4c1a907f5) (w 0x7dc0f943e184be 0x5b60b4816c880b 0x7ca203c12f02ad 0xee2204c079025e)) (q (w 0xfea0f7c1ef027e 0x6c412243b9832a 0x54a0b5c16502d6 0x6ac0ff41b182e6) (w 0x102e0fc824483ff 0xf2a206c2c70211 0xf4028440f82ca 0x4fc04282068823))))) (q (q (q (q (w 0x69e0d381908827 0x59a20ac195031d 0x48419444178006 0x6f40c78193032a) (w 0xa6e088829a8653 0x2d2121c2270485 0x35204bc0b3012e 0x35612d825501b6)) (q (w 0xcca06dc21b052d 0x9c0aa4297804e 0x8541d4820e82ab 0x14400581568667) (w 0x6b60d683c08753 0x38a20cc2d3014d 0x4e40c8441b81a2 0x5940e54139827e))) (q (q (w 0xc601880108323 0x7d20e5c1950501 0x952140c005000e 0x10c077425584c6) (w 0x334086810484c7 0x1d405a40cd8226 0x10760b18244821b 0x1421ccc3990579)) (q (w 0x108601d841f804a 0xd62211c11506a1 0x6341b144258226 0x109e01280b2831b) (w 0x103c19a40c18182 0x14410c805300b6 0xd44060802506d6 0xf415482a1022a)))) (q (q (q (w 0xa8601284228183 0x1361e0804d00a1 0x304028805d06c9 0x3fc01e80690542) (w 0xd42060c42501f6 0x109408a80ff80e6 0x941a840c18182 0xaa60ec81f48543)) (q (w 0x103e1b3812306c5 0xd62214c1d903e1 0x44e034811301f6 0x2d405980930106) (w 0x10b605082128857 0xda4217c0fb00d2 0x108c057807f0182 0x24c08940af884a))) (q (q (w 0x44c05780b08227 0x3041b4842b00fe 0x2be21180250846 0x44c058842f0849) (w 0x108c012842b00fe 0x30602d832e8163 0xa0a089c30103cd 0x79c1808317078a)) (q (w 0x7e415382a503a2 0x96e12d836c854b 0x1d41b381db054a 0xda407980f100d6) (w 0x4041b7803d0162 0xac41b2811506a2 0x2bc1b882af06d6 0x3ac0128096815f))))))) (q (q (q (q (q (q (w 0x4541a880b1015e 0x24c04b40af884a 0x5941bd40b1816a 0xf402640eb82c2) (w 0x1cc06c80f0809b 0x2be05784230206 0x20c03f84270845 0xbfc0ea407f815e)) (q (w 0x1dc05940af857e 0x2ca081c28101b3 0xb22004c0030012 0x8b4122411584d2) (w 0x7560af81c682cb 0x47a120c1f90481 0x244106417782ee 0xa1e14380ee854b))) (q (q (w 0xa9e0cb819b068d 0xa9c1a781990715 0xd140cc8372854f 0x21404080b2868f) (w 0x8a408a83168103 0x22410941158632 0x2a611980a88633 0x33211fc22b047d)) (q (w 0xec06040cd851e 0xd3e115841c8183 0xf2a152c2930549 0x6f40ea4373851e) (w 0xa9611982a483ab 0xc921e5c28b07a9 0x5c0a64325837a 0xf560dd812302c2)))) (q (q (q (w 0xb8a20ec07301ad 0x79a171c3af03b2 0x1cc05941d183a2 0x10ae2128423004a) (w 0x1cc021807f04c5 0x81a03fc423084a 0xf9a0f8c1f107fe 0x98a1ffc1f70242)) (q (w 0x58c1ba426380e6 0x841c143398672 0x109403980b08707 0x3f40348423004a) (w 0xdbc2158083084a 0x108c13184248857 0x9ec03f44238856 0x7e413f407f8846))) (q (q (w 0x9fe014840684f7 0x3ba005c00b01dd 0x3b2211c0050006 0xc8c1f040ed80ea) (w 0xca191c2670516 0x34407240338246 0x106e03f841a81cb 0x62a20cc4190579)) (q (w 0xbe209ac1350276 0x33c074413b80fe 0x41e03f8106819f 0xa9217cc3a306d5) (w 0x8d40a643a38432 0x67c0ae44258246 0x1e402080ee82bb 0x3dc07a82be8083))))) (q (q (q (q (w 0x7c40038080833f 0x2061e4807503ea 0x7920f8c29d041d 0xa404b41e58602) (w 0x7d620682bc8053 0x38a10fc21f0425 0xe6214ec0f700da 0xc0603f82330122)) (q (w 0x18603082cb03a5 0x10b20e9c1d904a9 0x5d40bb4255813a 0x42603f810882eb) (w 0x5de1e383ed071d 0x71c0cb816106f9 0x2cc1a842cb838a 0x5403580a50733))) (q (q (w 0x48c0f540a5816e 0x7140cb833e816f 0x57c19e42cb8596 0xdda075c0eb066e) (w 0xd0a19bc239046e 0xebc1b6433d87b2 0xcfe146828b06d2 0xdea089c11305e1)) (q (w 0xcd21d7c239045a 0x4ea1e3c361002e 0xca09dc27301a2 0x2da019c2e705da) (w 0x27403440b784f2 0x74603781d08793 0xe8209dc2910275 0xd221d0c291051e)))) (q (q (q (w 0xdf21a0c34104ee 0xeb21a2c3450342 0x7140e3834502be 0xa3c1cd43458382) (w 0xfc407743498526 0xeb60af83b68737 0xe4e13382690725 0xe4c1ca826f073d)) (q (w 0xd5e16483568727 0x63c0c98137035d 0x64e0fc8356826f 0xb2405581e30299) (w 0xc4c18582d305ce 0x2f605e8237069e 0x6be1a681990701 0x4da0f1c043065d))) (q (q (w 0x28c17c413782fe 0x42e03f810a82ff 0x2a2082c07f0209 0x9cc20d40a980fe) (w 0xc4e0df842485f3 0x392197c23907a9 0x6f40ae40e584e6 0x6f6136829c82bb)) (q (w 0xa6a05bc235016d 0xa4c180426d851e 0xa7603f83268537 0xb2a0fac07f03e9) (w 0x6fc01941bb8376 0x39603f80e48067 0x9020dec1170379 0x5f418741bf8452)))))) (q (q (q (q (q (w 0xce13a803282fb 0x41a04fc09f00d1 0x9840574241858e 0x2be10c83a30176) (w 0xdea05dc1630625 0x9861d38391046a 0xb2e1c2823506e9 0x64a180c23506fd)) (q (w 0x8c41bb41938452 0xc061808396864f 0xd361c482290709 0xfda1bbc15f0625) (w 0x8bc1b4437b8042 0x97c175437f86ce 0xe06207836085d7 0x422193c327071d))) (q (q (w 0x8d41bc42d785ae 0xcd2193c327045e 0x4bc0ee437980b2 0xa21c7c1570666) (w 0x1241fa402980e6 0x126024841c8723 0xdea1cfc00907e9 0xcf41ac43a3807e)) (q (w 0xd841188368867b 0x9dc16880ac8463 0xd9a056c04f00de 0xd9a168c361046a) (w 0xbea1d3c36f04d2 0xdaa120c0cb0482 0xd7a192c361064a 0x73c089435f8262)))) (q (q (q (w 0x61e02781868227 0x7120e4c04f0391 0x13c0e341c5809e 0x70e02781c2838f) (w 0x5320c4c04f0311 0x13c1da414d809e 0xf2e02783ca876b 0xb8216fc04f05bd)) (q (w 0x13c19542e1809e 0xb2602782c88657 0xaf21d9c04f0765 0x13c19642bd809e) (w 0xf5602783f8865b 0xaaa198c04f0661 0x13c0a042ab809e 0xd5602783548283))) (q (q (w 0xdca14ec04f0539 0x13c1db4373809e 0xb1602782c4876f 0xc8a08ac04f0229) (w 0x13c0b54323809e 0xa6e027829a82d7 0x7d21ecc04f0831 0x13c1a241f5809e)) (q (w 0x4ee027813a868b 0x2f20c9c04f0325 0x13c1ab40bd809e 0xbae02782ea86af) (w 0x622027c04f0759 0x3400543ad85de 0x70e1e681c28017 0xa721f6c1970662))))) (q (q (q (q (w 0x10c06b43f18122 0xfde16182aa81af 0xcc21fcc15f0391 0x8cc164440d85d2) (w 0x8dc1dd440f851a 0x54c0e683a88777 0x42410b8318839b 0xb1c1ed811104da)) (q (w 0x14c0e382fb05e6 0x54c0ac804300a2 0xdc40e68365051e 0x7360cc81c88213) (w 0x8d409183ad0661 0x1fc14882c8842f 0x13e115804e8633 0x5ec0a0835505c9))) (q (q (w 0xbb401981870232 0xedc178829305ce 0x1fc09182350392 0x46601280b48067) (w 0x50613980d10539 0x71a0bdc2290661 0x57c16f4187879a 0xb9603f833085bf)) (q (w 0xe220d7c1af0711 0xd1a075c0eb0672 0x5320d7c1af02be 0xdc0c442ed82c6) (w 0x7120ccc1990673 0xa4c1b44347832e 0xeb608b83ba86ab 0x662176c22b05d9)))) (q (q (q (w 0x8a40f4419984f2 0x94e133825283d3 0x5f20c9c2690325 0x8dc056417d87ba) (w 0xeee13583ec815b 0x85a0e8c22f03a1 0x58c05e421784ea 0xce13a8032817b)) (q (w 0x7a20b1c17105ed 0xa2c129417184d2 0x2b608b80ac83d3 0xbaa08bc27703a1) (w 0x5c05e41d18516 0x100409881ee802f 0x36e08780da817b 0x2ea0f7c21906e5))) (q (q (w 0xd0a05dc275081a 0x61c16d41cd839a 0xf34198410b8216 0xb7a0c3c35d068a) (w 0x8d41ca422f81f2 0x27c10a423586fa 0xb5c0e3409f841e 0xd9414781110112)) (q (w 0x341e78371016a 0x55c1d581b702b2 0xea4015805302a6 0x8cc1f842158056) (w 0x8e418d815684a7 0x8dc1b383eb0256 0x8a41b3412b86a2 0xa441b6423986d6)))))))) (q (q (q (q (q (q (q (w 0xb7e147837085af 0xd82175c37906c9 0xb7a0afc36b02be 0x32c0834395855a) (w 0xa3c14c825d04b2 0xaea14cc3db05b2 0xd8a16cc0f70072 0x102c1b743a98762)) (q (w 0x1021e7c36b06ce 0x6405640418202 0xe40674019811e 0x2b60cb83b68073) (w 0xa02067c0910759 0x52420b838103b2 0xbc417581c68203 0x54080814d05ce))) (q (q (w 0xd9419a8161053e 0xd92080c1b50036 0xba41978281856e 0x9d405d833106d6) (w 0xfac03f835106c6 0xaa41b340bb8292 0x1400380250176 0xc6c00d8335002a)) (q (w 0xa3c0808370800b 0x1618d8417000a 0x39a00dc0fb00d1 0xbfc0cf83570306) (w 0xaac18281e703ae 0x5e205dc2bd05aa 0xc4207dc1350286 0x32c085410183b6)))) (q (q (q (w 0xbac10982590112 0xd940ac81010302 0xbec16381048203 0xb140e380cb0416) (w 0xbac12c83730222 0xd940ac807f0302 0xd8a085c36906e2 0xdbc085826b0352)) (q (w 0xdc414781008217 0x4041fe810a8203 0x91c15982b7051e 0x5cc0b682af06e2) (w 0x52418d84068203 0x42e123820f03ba 0x1fc168828f0591 0x4d60e482f106e2))) (q (q (w 0x9ac1578159042a 0xd94159836f032e 0x9406c4143856e 0x92c17580d98286) (w 0x92c06c4143856e 0x14c004805081b3 0x50c125802101b2 0x741f980b28013)) (q (w 0x3ec00483630496 0xe7c0048363056e 0x26125800906c6 0xeec1b181a50781) (w 0xfac02b8343051e 0xd940ac817302ea 0xdc4159836f056e 0xbac03f8009055e))))) (q (q (q (q (w 0x404085401d856e 0x724178840f06d2 0xd940ac826b032e 0xdc4159836f056e) (w 0x1fc0048351055e 0x10541db40d9803a 0x6841db410180fe 0x11c01f83e50686)) (q (w 0xb12085c36f00fe 0xd940ac807f0256 0xa3c00e8009056e 0x3641b182af06e2) (w 0xa8c08583f48257 0x36414783630256 0xadc1b282b302b2 0x36600e82af06e2))) (q (q (w 0xd8c1c0833f0775 0xfac0a6812101f6 0xb9c06c8361078e 0x9240ac81c705e2) (w 0xacc1b782b706ca 0x241a882af06e2 0xdb206cc01d00fe 0xa34145836905c6)) (q (w 0x9ac0cb8135076e 0x3ee1b8807f06c6 0x42c08082fd074d 0xdc41b780fb051e) (w 0x7406c817307d6 0xabc12483650012 0x260ac82b70566 0x5540208031001d)))) (q (q (q (w 0x52418d8043052e 0x102200ec12f00f2 0x72018c079050e 0xd9c20482010406) (w 0xd8c135827506de 0x1060b18364803b 0xa5c06080530399 0xa4c11382c905e2)) (q (w 0x5cc1b5815900fe 0x7c0db810881b3 0x53c0b780d906d2 0x7e00e83630082) (w 0xc40438009040d 0x55c09e80030846 0xe0978409029e 0x90c1e782ad06e1))) (q (q (w 0x564004836b02fe 0xdac0bf82428063 0xda4018814e8083 0x1fc1bf82c90616) (w 0xa41a8403186aa 0x792001c0030062 0xd9c0fc830b0242 0x7641b783cf02ae)) (q (w 0x73c16b8395000a 0xab4084402986d6 0x10240ee83cf000a 0xb24185816503ee) (w 0xdac0bf822d0052 0xccc0a781590012 0xc10a807f06a2 0xe1c8801d003e)))))) (q (q (q (q (q (w 0xd9419a819106d5 0x7603280668013 0xbf200fc3cd068d 0xacc1664029808a) (w 0x15c0d683408063 0x3741ae827906c6 0x71414c82f280cb 0x6e41cb811100ca)) (q (w 0xd8c1ae83b1032a 0x9cc1b680dd04f2 0xd7415a8277070a 0xd8c014806581ba) (w 0x3541b6406784f2 0x35603b8118810f 0x36609181970311 0xce207cc0f901cd))) (q (q (w 0x1f40f940fb8336 0x10c1eb407d810a 0x1a405082108203 0x34c08180850792) (w 0x40403a842903b2 0x622050c3510806 0x9ac056410387fe 0x20c00583e6815b)) (q (w 0x43404e80c9010a 0xd4403a82a10166 0x1a406981008017 0x2cc04e800b018a) (w 0xd4403a82a1021a 0x20c00d400b8806 0x34c02383d68037 0x2fc06180690806)))) (q (q (q (w 0x40a042c00b06a2 0x9ac198835705de 0xdbc04283630336 0x3cc00d80fd0686) (w 0xf5c0768355006a 0xdac034822701a6 0x1fc06380bf0186 0x100c050836906a2)) (q (w 0x1d4213400b8016 0x8e4005c3510016 0xc8a00dc23b045a 0xaa41b640758222) (w 0x27601b8342810b 0x28611583f70489 0xdb205fc0d306d9 0x9641b640c384ae))) (q (q (w 0x3260ec836c818b 0x772069c24f03bd 0x93c20140ed849e 0x406132836c81fb) (w 0xe4a081c1d306d9 0x93c1d04109849e 0x436127838e8217 0x35a024c24f0091)) (q (w 0x141b640d7849e 0x4661428412800b 0x1f4025802f0021 0x2cc00781f3027e) (w 0x1dc098840100a2 0xd62007c045004a 0x461b38369022e 0xeca017c0d104a5))))) (q (q (q (q (w 0x12e062835b04ba 0xd9203ec1970325 0xdc208bc34300ae 0x4ae14a81238222) (w 0x4be1b280ad06dd 0xda41b581ef06e1 0xdc07c413186ca 0x3e60d183fa806f)) (q (w 0xcca09ac0c9010d 0xeac0db413d8192 0x4d606e8134827f 0x3240388101013d) (w 0x99c0d083b480e3 0x40609b818e813f 0x21a09bc225041d 0x974061414383b6))) (q (q (w 0x4440e841498196 0x49e09c8126829f 0x29a055c07f0155 0x1fc07340a780fe) (w 0x38e03f80e281cf 0xed2074c07f01d1 0x1fc1e5413980fe 0x55e03f82e082ab)) (q (w 0xb220b1c07f0655 0x1fc15e416580fe 0x5be03f832c82db 0xaaa0bac07f07a9) (w 0x1fc1db417980fe 0x60e03f82c48303 0xf6208ac07f0229 0x1fc0c9418980fe)))) (q (q (q (w 0x5e03f80168323 0x13a0c9c07f06ad 0x1fc192404f80fe 0x6a603f83ba834b) (w 0x5ea0d6c07f042d 0x1fc0c3417b80fe 0xe603f8038830f 0x28205dc07f0175)) (q (w 0x1fc05640a180fe 0x4be03f812e815b 0x1f203ac07f00e9 0x1fc025407d80fe) (w 0x6e603f83ee8097 0x27a01bc07f006d 0x9a413d407f80fe 0xe613c8038813f))) (q (q (w 0xda07dc26b01f5 0x9a406c403784d6 0xbe139802e81b3 0xd620e4c2050445) (w 0x9540e441cd8276 0xf4404a82b300c6 0x18e08e8169043e 0x2cc077808300d1)) (q (w 0x2cc1c1801c80d3 0x1cc01280b100d2 0xda200ec043056e 0x8541b040258122) (w 0xdac116822b06a2 0x14c21083ea80d3 0x1a2039c0570686 0xde403980230362))))))) (q (q (q (q (q (q (w 0x1ce04481408047 0x7d4045808f02a1 0x23e0b682c7020e 0x942058c03501cd) (w 0x142030c1bd00c2 0x3be0228053082e 0xd4202ac0550669 0x20c1e44097812e)) (q (w 0x4ea041c0b3016a 0x31c1a840b38246 0x13c0e5814c816b 0x3bc1b2836102be) (w 0x5ba063c2e505d2 0xd2a05dc0bb0582 0x16419d80570182 0x41e03580e680b3))) (q (q (w 0x4760ea834706f9 0x60eb800105fd 0xd8a09dc3b906c5 0x5060ca819707f6) (w 0x71a040c0c90101 0x20409e414d82b6 0x7f409183e08103 0xe7209ec1c1036a)) (q (w 0x71208ec347023a 0x5340ae811b033a 0x8340e780c28237 0x23406d821b04ba) (w 0x10140c9408d8526 0x8ac1c440c380d6 0x6ac0c7414d86ea 0xd3c17a82ec82a3)))) (q (q (q (w 0x1641c340ab8156 0x63c0ca813880b3 0x576076833282b7 0x47e08f812503fd) (w 0xf3409c83470275 0xac09f412585ca 0x43c016809a8057 0x3aa016c0af0152)) (q (w 0x9840c381830746 0x2a60cb804e8137 0xd4208ec11d06c5 0x65c0a7400f801e) (w 0x75408980868277 0x6401c80008227 0xb54104806f016e 0x60b7830302da))) (q (q (w 0x76c17e803f0689 0xb1c1674087810e 0x7e00f82e4816f 0x83c18f81450365) (w 0x86413641458666 0x61e210835082d3 0xd42049c09306a1 0x28c04a407780ee)) (q (w 0x6760518352812b 0xc32010c02106a1 0x4a41a841ab8146 0x6c605183328253) (w 0x4320d9c26306a1 0xd7c1a8410d8146 0x72e1ef83508393 0xd420e8c37b06a1))))) (q (q (q (q (w 0x3541a841d3842a 0x18e051806281ab 0xd42041c08306a1 0x741a841d7883e) (w 0xae0158350803b 0xd42051c0a302b9 0x9fc1a8409b8136 0x126024835082bb)) (q (w 0xa9a0ecc0ef06c5 0x14401a81ad0076 0x7640298313002a 0x22c087810483b7) (w 0xb1c18a80f500c2 0x5b40b7815505aa 0x32c14d406181a2 0x2bc046c10f011a))) (q (q (w 0x30e09080c2815f 0x8a403e81d90305 0xa0c0e1831c80fb 0x6c4015410f83f2) (w 0x4c16c402b81da 0x2641d280d906ee 0xbbc11f81d901ea 0x28403e830b05d2)) (q (w 0xc6417281f90306 0xa441b5815f06c2 0x984032836706ca 0x872009c36f0056) (w 0x29a009c01301da 0x2ec169808b0172 0xae03781f902da 0x1f60098005027d)))) (q (q (q (w 0xca204cc34706c5 0xd8c0b58113014a 0xec0608033066a 0x7e41178343078a) (w 0xd941b5815f06c2 0x98403280dd06ce 0x76a03ec07d0026 0x45a050c2e505d2)) (q (w 0x14c00280510076 0x4e1b7801300fa 0x4a019c1970065 0xee15c8013855e) (w 0xd3402b83bf0685 0x93408f405780a6 0xd0c0d0813880fb 0x39c031803500fa))) (q (q (w 0xa3c0b682d506ca 0x1f2052c06f06e2 0x29419e803f00c6 0xbc40e9809901ba) (w 0xd9c01d806502ca 0x4c1b8828f06ca 0x18c11b81d280c7 0x1140ad406386ce)) (q (w 0x1161688371051e 0x194022801f06c5 0x4c1b8828f06ca 0x4a2022c06305a2) (w 0x74419a400d801a 0x28401a809d02c2 0x74c1688361035a 0x23a031c36703b2)))))) (q (q (q (q (q (w 0x65c0c981fb0222 0x1f60ec828f046e 0x140a9817305d5 0x22c082408f8146) (w 0x6b400c80e10576 0x3d4088808f06c2 0xb1c01c807d01ee 0x1bc11b816d05aa)) (q (w 0xd9c1b8828f00c6 0x65c01d801300ca 0xdbc1b2804503b2 0x38a00cc1b50027) (w 0xc5c04f82f90292 0x73c0b682d502ca 0xc0c0fc806f03ce 0x1740c3403982de))) (q (q (w 0xd0c0cd83a88077 0x1160c881950076 0xd9c022803b0679 0xadc1b580dd0026) (w 0x6540c640458026 0x3a408a8035030a 0xb54068825f03d2 0x5c4090831502da)) (q (w 0x69a02ec16f0606 0x1740158363007e 0x5c40908039067a 0x3741b3837100de) (w 0xc0c00c80130412 0xae022806502de 0xac1b582b70025 0xac15b82388057)))) (q (q (q (w 0x6416f40138026 0xab4009c36f0026 0xae02b82608033 0x1941b3800106c1) (w 0x512000c013072a 0xd82022c0ed0032 0xd9402bc36b03aa 0x11402ec16505e2)) (q (w 0x116009839500ca 0x64022814504c1 0xbc402b401981da 0x61c1a1404582ca) (w 0xe040bd82ef0332 0xd9c1b2836b03a6 0x14c009839500ca 0x28c00c81d901de))) (q (q (w 0x6415a80128033 0x1940e9805c8033 0x15e11c8013072a 0xd9c00283bd03d5) (w 0xc0c00c81b1039e 0x1940ce800582de 0x18e009839500ae 0x19402b819d00b9)) (q (w 0xad40318013072a 0x61c08b40578026 0x18e02b805d80a6 0x19400983950009) (w 0x76400c800100c6 0x15c015806300ae 0x4c1598013056a 0x1602d81868003))))) (q (q (q (q (w 0xe62009c15d0001 0x1dc15081c90232 0xd8200cc0010802 0xdbc1b2836b0152) (w 0x4c14883630057 0xd0a02bc019059a 0x3441b181630076 0x1a4031c36f0522)) (q (w 0x6a200cc01900ae 0xd940e9806902be 0x6414881d906de 0x64077806280af) (w 0xd8a00cc06900ae 0xabc00783710276 0x64000836f06ca 0x6600c82b700ba))) (q (q (w 0x15e1b2834706dd 0xd40358127036d 0xb54068815705f2 0x8b403a837102da) (w 0x18e000829106d6 0x54411080730425 0xdc4031833d007e 0xbc402b836300ea)) (q (w 0xdbc1b5822d0632 0xa4400c82cd01ba 0x6d403a8370807f 0x641b7836b045a) (w 0x56417b403f807e 0xbac0d481a500c7 0x7641b2819700d2 0x1be12f806080cb)))) (q (q (q (w 0xc64190813d00c9 0xb341b7829100d2 0x6541e1403f807e 0xdc412f806105ba) (w 0x40f08209055e 0x2641488319062e 0x64166831905e2 0x1861b2836f007e)) (q (w 0x504157814f06e1 0x641b2806107d2 0x186000836f007e 0x184032c2b7007d) (w 0xfe157803e80c3 0xd92034c0270219 0x65c03740238046 0x824148836506e2))) (q (q (w 0x8c166836f03b2 0x1840f08019007e 0x409a80650002 0x3aa011c2ad0033) (w 0x7140e381af0182 0x48c08282db079a 0x641598136807f 0x62a030c17d0046)) (q (w 0x3cc12e828903da 0x73c06880e504a2 0x5bc18a816d05aa 0x3c000406584e6) (w 0x1bc1d7806480df 0x3e40d1818f006a 0x1840008019072a 0x403980d480c3))))))))) (q (q (q (q (q (q (w 0x84a032c019072a 0x1960328073812a 0x17401f808901a9 0xe54009814d01a2) (w 0x1cc00080190046 0x894030801380ca 0xfe00c82b30046 0xfc0a3806f0025)) (q (w 0xacc01f814700e6 0x9540e540138032 0x4e03480130126 0x3741f181230399) (w 0x6415980130046 0xc3a009c019056a 0x400c80c90206 0x600c82b30026))) (q (q (w 0x9c000800d012d 0xd9404d811c801b 0x5dc0b282f101ba 0x41398291001a) (w 0x5dc059400d855a 0x45a006c00d0002 0x34009c2eb0182 0x40bb80b3036a)) (q (w 0x33c11e82a4801b 0xdac1b4812d0022 0x5b416980dd06ce 0x5d4184816f0606) (w 0x4148827302ee 0x2f41b1400d801a 0x34c0da81d30056 0x9cc0008291001a)))) (q (q (q (w 0x6d4009400d855a 0xda2006c0b3001a 0x34008c36b044e 0xa44017400d8002) (w 0x36006800106d2 0x6606e80010286 0x8e01a8107012d 0x21a013c0dd0285)) (q (w 0xd9400680dd03a6 0x4008816505e2 0x74c015402f859a 0xbe166802f06c6) (w 0x2201ac0290031 0x65c056802b00c6 0xd941b7803506c6 0xbc0d582e5079a))) (q (q (w 0x25a004c2cd0002 0x400c82a100ee 0xa9411e827c8033 0x37c0e7825d0312) (w 0x374025825b018a 0x5d41848165062e 0x94c0658091044e 0x7640778365032e)) (q (w 0x641b78059059a 0xdac0008009001a 0x26156800106aa 0x4150802300a1) (w 0xc840b4402380a6 0xda41b5834902ca 0x241b880010022 0x46158800980ce))))) (q (q (q (q (w 0xdc0cd80c301f5 0xae01d8343067a 0xcd402081bf0059 0xb610c809102fe) (w 0x30419e8039015d 0x341b78371005a 0xb4c190830b02f2 0xdac0ba830902da)) (q (w 0x6ac1a4816506d2 0x6406e80010022 0x3415a8008801b 0x14175400980ce) (w 0x361578008800b 0x41bf40118166 0x4600080270022 0x594178834706c9))) (q (q (w 0x3c1b1802b06de 0x5b416a801106de 0x2401882e505de 0x374000800d0692) (w 0x9f4099807a801f 0x46c1b081410302 0x6f406d82bf060e 0x2411d80d104be)) (q (w 0xc5c178801103c2 0x33416a81650642 0xd240b682c70122 0x6600683710002) (w 0x400683490249 0x1b405840278022 0xd8c15f819f05fa 0xb54190801f011a)))) (q (q (q (w 0x24406681750612 0xbc408d816d058e 0x64013836102ca 0xdc400083490022) (w 0xda41b78281001a 0x3c00080090062 0x8c002833c801f 0xac004803101ba)) (q (w 0xb5400880dd06de 0xc417282ef02da 0x400683490012 0x5b2002c00f03b2) (w 0xc40028369016e 0xdc400083490012 0x1600482b3001a 0xda4118823303a5))) (q (q (w 0xd64000c0050002 0x35a001c003000b 0x9bc0c1400980d6 0x6c0af800b06ce) (w 0x41b583590522 0x124002400d8006 0x360068364801f 0x684028805b0685)) (q (w 0xdbc0278015078e 0xebc1b08291018e 0x140238003001a 0x56079839a8023) (w 0x42400cc0fd0009 0x105402740118022 0xe54002804706c2 0xd9a008c0030022)))))) (q (q (q (q (q (w 0x44137800501fa 0xebc14880448023 0xd8c1388003001a 0x361b2836b0022) (w 0x6cc07880bf0105 0x4607f80430542 0x43a00dc00d000a 0xdbc1b383c5002a)) (q (w 0x11c001815f074e 0x9041fc4015800a 0xfcc0ca812b01e2 0x11c156818f06e2) (w 0x140018361072a 0xcc1b74015802a 0xc1b0815f06ce 0x8e00a8363001a))) (q (q (w 0x57c1b382750305 0xd8c001801b075e 0x560118395002a 0x2041aa40238052) (w 0x5400d83af025e 0x57c0118363001a 0x6e00083590006 0x3403882ad0261)) (q (w 0x57c0008359002a 0xd941b5801b0006 0x56002801d001b 0x78a00dc04303ad) (w 0xa3c0fe401d80be 0x7e400e8335002e 0xdac1b0836706de 0x3400bc1c10006)))) (q (q (q (w 0x3415a8005002a 0xcd41e380aa8047 0x14006801d02fe 0xb9417483610046) (w 0xebc0bc83d30586 0xb7a00ac003002a 0xdac00680150562 0x9ac0a58362802b)) (q (w 0x54002801d86de 0x3600682b50046 0xd6402981e305d6 0xd6200ac00d0002) (w 0x6a00bc001002e 0x34000835900a6 0x78a00ac015002e 0x341ac801780a6))) (q (q (w 0x9ac14e401b8002 0x32c1b7802506aa 0x1e400380f1010a 0x14c01e841101fa) (w 0x2c00183af03b2 0x340008359002a 0x3402a8342800f 0xbaa003c01b000e)) (q (w 0x4a00ac359002e 0x1e0068007056a 0xabc003400d8566 0x2d407f8398802f) (w 0x6e00280070042 0x6ec1c580750719 0x42c001816505e2 0xb2c09d83008043))))) (q (q (q (w 0x3c1b18021046a 0x3b40f881090006 0xbc40dd40218036 0x424001832702ca) (w 0xd9400783630522 0x28c007c01b0042 0xa4403f83428037 0x3041b78003066e)) (q (w 0xda400481b88043 0xb4c0018337078e 0xcdc084829102da 0x141b280210006) (w 0xadc00c800f0036 0x1a004c013000e 0x260068009056e 0x402006c3370021))) (q (q (w 0x11c1cd8167009a 0x15c1b1400f800a 0x340b282f1001e 0x260018009000a) (w 0xe9c004801705bd 0x7a004c007056e 0xdbc1f4836505be 0x52c1b1800b0006)) (q (w 0x140038009055e 0x1400e80088007 0x5400382b70006 0xacc00382b70002) (w 0xe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2399910 : (runProg 5 (evenMask 217) (s2399910,get4 s2399910 0) p2399910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h32 h79 h95 h96 h101 h105 h109 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have good : Claims4 f s2399910 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z2681,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u82 Z1000 82),(R Z3094 u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1430,Z3784,Z1430,Z1430⟩,⟨(R u110 (R u98 Z2160 98) 110),Z4120,(R u110 (R u98 Z2160 98) 110),(R u110 (R u98 Z2160 98) 110)⟩⟩,⟨⟨(R u79 Z334 79),Z2787,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u82 Z1115 82),(R u63 Z3240 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1746,Z3873,Z1746,Z1746⟩,⟨Z2242,Z4166,Z2242,Z2242⟩⟩,⟨⟨(R u67 Z546 67),(R Z2881 u64 64),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1212,Z3333,Z1212,Z1212⟩,⟨(R (R Z1877 u33 33) u45 45),Z3923,(R (R Z1877 u33 33) u45 45),(R (R Z1877 u33 33) u45 45)⟩,Z2435⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2978,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1344,Z3620,Z1344,Z1344⟩,⟨Z2020,(R (R Z4067 u32 32) u96 96),Z2020,Z2020⟩,Z2594⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2700,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1023,(R Z3121 u123 123),Z1023,Z1023⟩,⟨(R u29 (R Z1471 u13 13) 29),Z3803,(R u29 (R Z1471 u13 13) 29),(R u29 (R Z1471 u13 13) 29)⟩,⟨Z2195,Z4137,Z2195,Z2195⟩⟩,⟨⟨(R u67 Z345 67),(R u63 Z2811 63),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1153,(R u63 Z3246 63),Z1153,Z1153⟩,⟨(R u67 Z1781 67),Z3881,(R u67 Z1781 67),(R u67 Z1781 67)⟩,Z2257⟩,⟨⟨(R u67 Z558 67),(R u128 Z2902 128),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R Z1234 u96 96),Z3341,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1958,Z3934,Z1958,Z1958⟩,(R Z2460 u64 64)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z3023 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1367,Z3686,Z1367,Z1367⟩,⟨Z2040,(R (R Z4074 u32 32) u96 96),Z2040,Z2040⟩,Z2619⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z2748 u119 119) u125 125),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u29 Z1038 29),(R u63 (R u29 Z3137 29) 63),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3831,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4154,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨Z397,(R u63 Z2820 63),Z397,Z397⟩,⟨(R (R Z1179 u95 95) u119 119),(R u128 (R u127 Z3293 127) 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u67 Z1792 67),Z3885,(R u67 Z1792 67),(R u67 Z1792 67)⟩,(R u110 (R u109 Z2356 109) 110)⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2934,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u29 Z1248 29),Z3540,(R u29 Z1248 29),(R u29 Z1248 29)⟩,⟨(R (R Z2006 u101 101) u111 111),(R (R Z4019 u32 32) u96 96),(R (R Z2006 u101 101) u111 111),(R (R Z2006 u101 101) u111 111)⟩,Z2499⟩,⟨⟨Z952,(R u63 Z3030 63),Z952,Z952⟩,⟨(R (R Z1393 u95 95) u123 123),Z3758,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2046,(R (R Z4078 u32 32) u96 96),Z2046,Z2046⟩,(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨Z316,Z2755,Z316,Z316⟩,⟨(R u18 Z1089 18),(R (R Z3200 u46 46) u64 64),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u34 Z1723 34),Z3860,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2230,Z4158,Z2230,Z2230⟩⟩,⟨⟨Z528,(R u63 Z2826 63),Z528,Z528⟩,⟨Z1186,(R u128 (R Z3316 u96 96) 128),Z1186,Z1186⟩,⟨(R u98 Z1828 98),Z3909,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u110 (R u109 Z2363 109) 110)⟩,⟨⟨(R u14 Z792 14),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u82 Z1316 82),Z3591,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2011,(R (R Z4035 u32 32) u96 96),Z2011,Z2011⟩,Z2525⟩,⟨⟨(R u67 Z963 67),(R u63 Z3037 63),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1404,Z3763,Z1404,Z1404⟩,⟨Z2059,Z4109,Z2059,Z2059⟩,Z2652⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2682,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u82 Z1007 82),(R Z3096 u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1446 u96 96),Z3787,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2179,Z4122,Z2179,Z2179⟩⟩,⟨⟨(R u79 Z335 79),Z2795,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1129,(R u63 Z3241 63),Z1129,Z1129⟩,⟨Z1763,Z3874,Z1763,Z1763⟩,Z2252⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R Z2883 u64 64),(R u79 (R u67 Z555 67) 79),(R u79 (R u67 Z555 67) 79)⟩,⟨Z1214,Z3335,Z1214,Z1214⟩,⟨(R u110 (R u98 Z1942 98) 110),(R (R Z3925 u32 32) u96 96),(R u110 (R u98 Z1942 98) 110),(R u110 (R u98 Z1942 98) 110)⟩,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u82 Z906 82),Z2992,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1363,Z3641,Z1363,Z1363⟩,⟨Z2021,(R (R Z4068 u32 32) u96 96),Z2021,Z2021⟩,Z2614⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2704,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u29 Z1025 29),(R u63 Z3125 63),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u29 (R Z1473 u13 13) 29),Z3826,(R u29 (R Z1473 u13 13) 29),(R u29 (R Z1473 u13 13) 29)⟩,⟨(R (R (R Z2217 u105 105) u111 111) u123 123),Z4139,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R (R Z2217 u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z346 79),(R u63 Z2814 63),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1154,(R (R u63 Z3247 63) u64 64),Z1154,Z1154⟩,⟨Z1789,Z3882,Z1789,Z1789⟩,Z2258⟩,⟨⟨Z609,(R u128 Z2905 128),Z609,Z609⟩,⟨Z1235,Z3488,Z1235,Z1235⟩,⟨Z1979,Z3935,Z1979,Z1979⟩,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z917,(R u63 Z3024 63),Z917,Z917⟩,⟨Z1369,Z3706,Z1369,Z1369⟩,⟨Z2042,(R (R Z4075 u32 32) u96 96),Z2042,Z2042⟩,Z2620⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z2750 u101 101) u119 119) u125 125),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1053,(R u63 (R u29 Z3139 29) 63),Z1053,Z1053⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3832,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2222 u105 105) u111 111) u123 123),Z4155,(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R (R Z2222 u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z2821 63),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u128 (R u127 Z3295 127) 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 Z1811 34),Z3886,(R u34 Z1811 34),(R u34 Z1811 34)⟩,(R u110 (R u109 Z2357 109) 110)⟩,⟨⟨Z777,Z2935,Z777,Z777⟩,⟨Z1265,Z3543,Z1265,Z1265⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z4028,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩,(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨(R u67 Z960 67),(R u63 Z3031 63),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1394,Z3759,Z1394,Z1394⟩,⟨Z2047,Z4103,Z2047,Z2047⟩,(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z2762,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,⟨Z1100,(R (R Z3201 u46 46) u64 64),Z1100,Z1100⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3861,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2233,Z4161,Z2233,Z2233⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),Z2859,(R u79 (R u67 Z543 67) 79),(R u79 (R u67 Z543 67) 79)⟩,⟨Z1189,Z3317,Z1189,Z1189⟩,⟨(R u98 Z1836 98),Z3913,(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u63 Z2388 63)⟩,⟨⟨(R u79 Z808 79),(R (R (R Z2964 u105 105) u123 123) u125 125),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u82 Z1323 82),Z3595,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2013,Z4039,Z2013,Z2013⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R u18 Z985 18),Z3071,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1423,Z3764,Z1423,Z1423⟩,⟨Z2068,Z4110,Z2068,Z2068⟩,Z2656⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z2697 u114 114),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u82 Z1009 82),(R u128 Z3114 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u29 Z1469 29),Z3789,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2185,Z4135,Z2185,Z2185⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R Z2805 u114 114),(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,⟨Z1135,(R u63 Z3243 63),Z1135,Z1135⟩,⟨Z1777,Z3875,Z1777,Z1777⟩,Z2253⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R Z2884 u64 64),(R u79 (R u67 Z556 67) 79),(R u79 (R u67 Z556 67) 79)⟩,⟨Z1215,Z3337,Z1215,Z1215⟩,⟨(R u98 Z1943 98),Z3928,(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u82 Z907 82),Z2995,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1364,Z3670,Z1364,Z1364⟩,⟨Z2031,(R (R Z4070 u32 32) u96 96),Z2031,Z2031⟩,Z2615⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z2722,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u29 Z1032 29),(R u63 Z3126 63),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u29 Z1507 29),Z3829,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2218 u105 105) u111 111),Z4140,(R (R Z2218 u105 105) u111 111),(R (R Z2218 u105 105) u111 111)⟩⟩,⟨⟨Z357,(R u63 Z2815 63),Z357,Z357⟩,⟨Z1155,(R u128 (R u127 Z3291 127) 128),Z1155,Z1155⟩,⟨(R u67 Z1790 67),Z3883,(R u67 Z1790 67),(R u67 Z1790 67)⟩,Z2259⟩,⟨⟨Z610,(R Z2908 u119 119),Z610,Z610⟩,⟨(R u29 Z1236 29),Z3496,(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨Z1983,Z3936,Z1983,Z1983⟩,(R u128 Z2481 128)⟩,⟨⟨Z922,(R u63 Z3025 63),Z922,Z922⟩,⟨(R (R Z1389 u95 95) u123 123),Z3716,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2043,(R (R Z4076 u32 32) u96 96),Z2043,Z2043⟩,Z2623⟩⟩,⟨⟨⟨Z300,(R (R (R Z2752 u101 101) u119 119) u125 125),Z300,Z300⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z3177,(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z3837,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2223,Z4156,Z2223,Z2223⟩⟩,⟨⟨Z512,(R u63 Z2823 63),Z512,Z512⟩,⟨(R (R Z1181 u95 95) u119 119),(R u128 (R u127 Z3296 127) 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1826 98),(R (R Z3903 u32 32) u96 96),(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u110 (R u109 Z2358 109) 110)⟩,⟨⟨(R u14 Z788 14),(R (R (R Z2959 u105 105) u123 123) u125 125),(R u14 Z788 14),(R u14 Z788 14)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z3579,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4029,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z961,(R u63 Z3035 63),Z961,Z961⟩,⟨Z1398,Z3760,Z1398,Z1398⟩,⟨Z2053,Z4105,Z2053,Z2053⟩,(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z2781,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u82 Z1103 82),(R u128 (R u110 Z3217 110) 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 Z1735 98),Z3863,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2235,Z4163,Z2235,Z2235⟩⟩,⟨⟨(R u79 Z544 79),Z2872,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1192,Z3327,Z1192,Z1192⟩,⟨(R u98 Z1837 98),Z3914,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R u63 Z2390 63)⟩,⟨⟨(R u79 Z810 79),Z2965,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1341,Z3596,Z1341,Z1341⟩,⟨Z2016,Z4044,Z2016,Z2016⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R u82 Z997 82),(R Z3092 u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1424,Z3765,Z1424,Z1424⟩,⟨(R (R Z2089 u33 33) u45 45),Z4112,(R (R Z2089 u33 33) u45 45),(R (R Z2089 u33 33) u45 45)⟩,Z2665⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z2699 u114 114),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u82 Z1011 82),(R u128 Z3115 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u29 (R Z1470 u13 13) 29),Z3800,(R u29 (R Z1470 u13 13) 29),(R u29 (R Z1470 u13 13) 29)⟩,⟨Z2191,Z4136,Z2191,Z2191⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u63 Z2808 63),(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,⟨Z1151,(R u63 Z3245 63),Z1151,Z1151⟩,⟨Z1780,Z3880,Z1780,Z1780⟩,Z2256⟩,⟨⟨(R u79 Z557 79),(R u128 Z2899 128),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1218,Z3339,Z1218,Z1218⟩,⟨(R u110 (R u98 Z1948 98) 110),Z3931,(R u110 (R u98 Z1948 98) 110),(R u110 (R u98 Z1948 98) 110)⟩,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u82 Z910 82),(R u63 Z3019 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1366,Z3680,Z1366,Z1366⟩,⟨Z2039,(R (R Z4073 u32 32) u96 96),Z2039,Z2039⟩,Z2616⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R (R Z2747 u101 101) u119 119) u125 125),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u29 Z1037 29),(R u63 (R u29 Z3128 29) 63),(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R u29 Z1509 29),Z3830,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),Z4153,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z396,(R u63 Z2817 63),Z396,Z396⟩,⟨Z1156,(R u128 (R u127 Z3292 127) 128),Z1156,Z1156⟩,⟨(R u67 Z1791 67),Z3884,(R u67 Z1791 67),(R u67 Z1791 67)⟩,Z2275⟩,⟨⟨(R u79 (R u77 Z761 77) 79),Z2912,(R u79 (R u77 Z761 77) 79),(R u79 (R u77 Z761 77) 79)⟩,⟨(R u29 Z1247 29),Z3531,(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨(R (R (R Z2005 u101 101) u111 111) u119 119),Z3938,(R (R (R Z2005 u101 101) u111 111) u119 119),(R (R (R Z2005 u101 101) u111 111) u119 119)⟩,Z2488⟩,⟨⟨Z935,(R u63 Z3029 63),Z935,Z935⟩,⟨(R (R Z1392 u95 95) u123 123),Z3722,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2044,(R (R Z4077 u32 32) u96 96),Z2044,Z2044⟩,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨Z310,Z2753,Z310,Z310⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R Z3199 u64 64),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R u63 Z1571 63),Z3858,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2229,Z4157,Z2229,Z2229⟩⟩,⟨⟨Z522,(R u63 Z2824 63),Z522,Z522⟩,⟨Z1182,(R u128 (R u127 Z3298 127) 128),Z1182,Z1182⟩,⟨(R u98 Z1827 98),Z3906,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u110 (R u109 Z2361 109) 110)⟩,⟨⟨(R u14 Z790 14),(R (R Z2960 u123 123) u125 125),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u93 93),Z3589,(R (R (R Z1286 u73 73) u81 81) u93 93),(R (R (R Z1286 u73 73) u81 81) u93 93)⟩,⟨(R (R (R Z2010 u101 101) u111 111) u119 119),Z4030,(R (R (R Z2010 u101 101) u111 111) u119 119),(R (R (R Z2010 u101 101) u111 111) u119 119)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨(R u67 Z962 67),(R u63 Z3036 63),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1403,Z3762,Z1403,Z1403⟩,⟨Z2056,Z4108,Z2056,Z2056⟩,Z2647⟩⟩,⟨⟨⟨(R u67 Z333 67),Z2782,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u82 Z1109 82),(R u63 Z3238 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3866,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2240,Z4165,Z2240,Z2240⟩⟩,⟨⟨(R u79 Z545 79),(R Z2880 u64 64),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1211,Z3328,Z1211,Z1211⟩,⟨(R u98 Z1839 98),Z3916,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z812 79),Z2966,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1343,Z3613,Z1343,Z1343⟩,⟨Z2019,Z4048,Z2019,Z2019⟩,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨(R u82 Z998 82),(R Z3093 u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1428,Z3774,Z1428,Z1428⟩,⟨(R u110 (R u98 Z2154 98) 110),Z4113,(R u110 (R u98 Z2154 98) 110),(R u110 (R u98 Z2154 98) 110)⟩,(R Z2670 u50 50)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2399910 ok2399910)
