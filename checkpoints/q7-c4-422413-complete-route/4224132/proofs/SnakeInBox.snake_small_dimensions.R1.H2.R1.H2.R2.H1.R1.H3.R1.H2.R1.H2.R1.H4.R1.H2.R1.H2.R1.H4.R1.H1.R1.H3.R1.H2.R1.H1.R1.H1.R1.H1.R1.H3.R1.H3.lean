import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138550679928886) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 15638012103) (lf 1121530463204868280)) (node (node (lf 43432789794827) (lf 16107044960) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622125) (lf 7852433491) (lf 3309875)) (node (lf 47832446984199) (lf 101717107957927) (lf 68725987057749) (lf 3482023)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 13429788191944442740780) (lf 11677319198))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 6241755211) (lf 139104597410012)) (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 1761367) (lf 3227973)) (node (lf 101715094462601) (lf 66524816023593) (lf 16309346531) (lf 83572547584016)) (node (lf 53328528793625) (lf 105565600006318) (lf 132507057856721) (lf 11677319203))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234443) (lf 1504246261309063182) (lf 3547567)) (node (lf 5570224147) (lf 133603213615283) (lf 66526963769431) (lf 3424599)) (node (lf 32437539397651) (lf 9150449853405433594024) (lf 127558852821158) (lf 85772107743256)) (node (lf 319523) (lf 696397) (lf 134156727763122) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 126458199326806) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 132505178546321) (lf 3522847)) (node (lf 86321931657363) (lf 12416622771) (lf 1117012018962530504) (lf 3359079)) (node (lf 1286173) (lf 35738222026805) (lf 136905372803241) (lf 10469228572)) (node (lf 1876141) (lf 127008023060679) (lf 9150688575524852891828) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 15638143177) (lf 942171)) (node (node (lf 43433863536647) (lf 15435874405) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446959) (lf 7852499029) (lf 3473719)) (node (lf 118209782161559) (lf 1515577) (lf 68725987057693) (lf 3309941)) (node (lf 10551681742394114621454) (lf 139101174472877) (lf 16980484301) (lf 548894))) (node (node (node (lf 10134610055) (lf 15369502784) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 7315628109) (lf 1139544861982818492)) (node (node (lf 97316510998665) (lf 138555109113976) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607889) (lf 1540278906820018198) (lf 3162439)) (node (lf 119309428007049) (lf 136902151184567) (lf 893029) (lf 95667175669776)) (node (lf 53328528777241) (lf 1441187618913452064) (lf 132506990739632) (lf 12483584058))) (node (node (node (lf 1812062219) (lf 737358) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 53331750412365) (lf 3375385)) (node (lf 12013707411) (lf 133603213598867) (lf 53332287332377) (lf 3277145)) (node (lf 32437673615379) (lf 4094124059) (lf 66528037642343) (lf 102264782405656)) (node (lf 1368227) (lf 1876169) (lf 68727597867093) (lf 16912769148))) (node (node (node (lf 86321394720907) (lf 138552827412566) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 131955422724240) (lf 3309861)) (node (lf 954862087519248530) (lf 12416622741) (lf 6241869899) (lf 3539303)) (node (lf 86322065875085) (lf 35738221977629) (lf 9150634525732254580904) (lf 105563585773596)) (node (lf 30239724216359) (lf 117661167575174) (lf 1693419988130267224) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 1663051) (lf 8389566557)) (node (node (lf 96216999387271) (lf 16643981413) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 14832804051) (lf 3350935)) (node (lf 1253401) (lf 35737953558569) (lf 121510263619740) (lf 3424633)) (node (lf 1288046537603203086) (lf 7084401006900703232156) (lf 132507057627309) (lf 786462))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 13758980237) (lf 3227907)) (node (lf 7674638256168252850316) (lf 8855301943827497320592) (lf 118761685926086) (lf 3359055)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 1941733) (lf 9664315408)) (node (lf 53328528744465) (lf 12953526449) (lf 7852679219) (lf 14362001443))) (node (node (node (lf 5033517067) (lf 16107044942) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 62128917192783) (lf 3244315)) (node (lf 14161207443) (lf 3825639475) (lf 103972048106303450790821912) (lf 3473761)) (node (lf 50031738740763) (lf 12685107379) (lf 108807751488355205353373736) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 136905641320661) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 15435874394) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 50033618214931) (lf 3309867)) (node (lf 47830836387863) (lf 16443154581) (lf 6107586587) (lf 3178861)) (node (lf 121508719763613) (lf 68723839311901) (lf 15906463915) (lf 10469769244)) (node (lf 56628540203047) (lf 5973286983) (lf 136905641238745) (lf 117659958689846)))) (node (node (node (node (lf 1543577607) (lf 136351925076026) (lf 1543577607) (lf 1543577607)) (lf 3825541129) (lf 13758980235) (lf 8389369917)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 16443449557) (lf 3506497)) (node (lf 101715094462613) (lf 66524279136297) (lf 1585320401323032608) (lf 3187075)) (node (lf 35736342749213) (lf 1581231) (lf 1657386792527921232) (lf 16107044894))) (node (node (node (lf 92919001325703) (lf 737347) (lf 92919001325703) (lf 92919001325703)) (lf 102816082665643) (lf 15906611405) (lf 3350935)) (node (lf 1812111379) (lf 63225610002451) (lf 1777753) (lf 3539279)) (node (lf 17044376608787) (lf 136902151184553) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 106113677893785) (lf 581699) (lf 134706483585203) (lf 1335392))) (node (node (node (lf 13624254603) (lf 14362034262) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 62128917192777) (lf 3408159)) (node (lf 7748434236364146507923) (lf 3825639445) (lf 119311441666201) (lf 3162467)) (node (lf 85772310036618) (lf 103916399648923) (lf 136904835915977) (lf 131951596797976)) (node (lf 1417385) (lf 56630687899719) (lf 134706483601589) (lf 11677728814))) (node (node (node (lf 25840603766799) (lf 16912449626) (lf 25840603766799) (lf 25840603766799)) (lf 11879702699) (lf 133605092909203) (lf 3506479)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 53332555817037) (lf 3285391)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 129757540335786) (lf 136349911810076)) (node (lf 127005338443943) (lf 5436416009) (lf 136905574121688) (lf 126456051843126))))) (node (node (node (node (node (lf 155659) (lf 105565599039546) (lf 155659) (lf 155659)) (lf 127005875298439) (lf 13490512009) (lf 1024115)) (node (node (lf 43433863536651) (lf 16241279072) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688749) (lf 6241853525) (lf 3326259)) (node (lf 100615582834835) (lf 12416639143) (lf 53332555767837) (lf 3506545)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 16980517101) (lf 12214255646))) (node (node (node (lf 9597689991) (lf 12885639232) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 6241787981) (lf 139104597409980)) (node (node (lf 114908697059469) (lf 138554572243056) (lf 114908697059469) (lf 114908697059469)) (lf 106114751733905) (lf 1540279456911474758) (lf 3260741)) (node (lf 101715094446217) (lf 66524816023577) (lf 1089997568963535010) (lf 85771570872336)) (node (lf 35736342749201) (lf 1581121) (lf 132507057856689) (lf 11678277678))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 12550791339) (lf 1504246261309030414) (lf 3211535)) (node (lf 3422773267) (lf 133602810945683) (lf 53332287348761) (lf 3473751)) (node (lf 50029725442067) (lf 1531963) (lf 127558852591782) (lf 10200793112)) (node (lf 352291) (lf 11953940565911115726914) (lf 133605831098546) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 131955422757064) (lf 3178789)) (node (lf 117108257235091) (lf 12685058227) (lf 977398781112287384) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 132506789159081) (lf 10940022812)) (node (lf 1876149) (lf 118210990497927) (lf 9298276040562678857908) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 12482986042) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14564270217) (lf 942139)) (node (node (lf 43433863667727) (lf 16107044965) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 6241820693) (lf 3506487)) (node (lf 118209782145159) (lf 35737953558581) (lf 139103053717661) (lf 3342709)) (node (lf 1288047087694594070) (lf 139101174472861) (lf 16980484269) (lf 639006))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 12416524425) (lf 14027432139) (lf 3162371)) (node (lf 6493974569610265067656) (lf 7084346957107568115856) (lf 119311441748167) (lf 3162443)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 958565) (lf 100065222246416)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 132506990543024) (lf 12885426211))) (node (node (node (lf 2885804043) (lf 786510) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 62127843434573) (lf 3424537)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 66526963769417) (lf 3318163)) (node (lf 50029859659795) (lf 3959840811) (lf 62129454243913) (lf 105563317338136)) (node (lf 1400995) (lf 1745101) (lf 68727597867061) (lf 100067235512366))) (node (node (node (lf 95118293049483) (lf 786522) (lf 95118293049483) (lf 95118293049483)) (lf 15906218125) (lf 1728595) (lf 3326245)) (node (lf 1237015) (lf 16443187381) (lf 51133398212635) (lf 3228009)) (node (lf 121506572230805) (lf 68723839311925) (lf 9150666052578913616040) (lf 10469621788)) (node (lf 56628003282983) (lf 126457260597382) (lf 1693419988130267192) (lf 105565330604086)))) (node (node (node (node (lf 89070240874630) (lf 126456320278586) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 50033081294923) (lf 8389566525)) (node (node (lf 95667176464522) (lf 16644874360) (lf 95667176464522) (lf 95667176464522)) (lf 132503030849709) (lf 16443416787) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 53332555800609) (lf 3449251)) (node (lf 1318945) (lf 9298023808193998979228) (lf 139104127393965) (lf 827422))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 14832771277) (lf 3285391)) (node (lf 7674638256168252850312) (lf 8855301943827497287824) (lf 118761685926038) (lf 3440975)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 2007269) (lf 117657408552976)) (node (lf 53330676293657) (lf 106115557171377) (lf 7718330419) (lf 14362632278))) (node (node (node (lf 9597722763) (lf 16241279054) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 53331750412305) (lf 3391773)) (node (lf 12013756563) (lf 4094074931) (lf 136903762043093) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 12685107371) (lf 136905372803303) (lf 10201284632)) (node (lf 1384611) (lf 1630279) (lf 136905641320629) (lf 11677581358))) (node (node (node (lf 918828891648401546) (lf 16107044954) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 3359023)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 6107521051) (lf 3244397)) (node (lf 121506572181645) (lf 95509714816837451367415836) (lf 15839543498) (lf 15369207836)) (node (lf 56628003266567) (lf 7047028807) (lf 136905641238713) (lf 12214550582)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 13691871370) (lf 68727329235005)) (node (node (lf 82209907429036952849072140) (lf 136354877866086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849681) (lf 16443482325) (lf 3522881)) (node (lf 119307280507029) (lf 66524279136281) (lf 1585320401054597152) (lf 3219847)) (node (lf 53328528793629) (lf 1532087) (lf 1657386792527921200) (lf 16241279006))) (node (node (node (lf 110511187370119) (lf 786499) (lf 110511187370119) (lf 110511187370119)) (lf 11745468587) (lf 14832738445) (lf 3449251)) (node (lf 3422724115) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3244369)) (node (lf 17044376608779) (lf 136902151184537) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 106113677893777) (lf 614467) (lf 133605898215603) (lf 1876131))) (node (node (node (lf 10403045515) (lf 14362083414) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 62128917192721) (lf 3440927)) (node (lf 15944596496403) (lf 7852204085) (lf 136903762043033) (lf 3228003)) (node (lf 102265051635858) (lf 12550824107) (lf 136904835915945) (lf 133051108442136)) (node (lf 1482921) (lf 56630687948871) (lf 139104933028053) (lf 11677769774))) (node (node (node (lf 43432789811215) (lf 827488) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 117661972979858) (lf 3522863)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 68725987057755) (lf 3375473)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 15168258218) (lf 138548935098396)) (node (lf 127005875314855) (lf 7047159881) (lf 136905574121656) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 14564335817) (lf 1024091)) (node (node (lf 25840603750407) (lf 16643981408) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622121) (lf 7852466261) (lf 3359031)) (node (lf 118207768879251) (lf 12282290327) (lf 68725987057741) (lf 3539313)) (node (lf 18144022454287) (lf 139101174472885) (lf 16175177933) (lf 12482723870))) (node (node (node (lf 11208302727) (lf 12885688384) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 7315529805) (lf 139104597278908)) (node (node (lf 97316511015049) (lf 136355683172466) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607913) (lf 1540279456911474710) (lf 3293509)) (node (lf 119307280490633) (lf 101717107974297) (lf 827491) (lf 9663922192)) (node (lf 53328528793617) (lf 35738222010417) (lf 132507057660081) (lf 12214255651))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 11745452171) (lf 1504245711217672206) (lf 3490065)) (node (lf 10134659219) (lf 133603213631667) (lf 66526426882073) (lf 3490135)) (node (lf 32437539397643) (lf 4094124083) (lf 127008761233574) (lf 95667712540696)) (node (lf 417827) (lf 1679561) (lf 2007157) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 133055269191766) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 114912656949392) (lf 3227941)) (node (lf 99516339658901) (lf 16443154611) (lf 1117012018828214424) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 136904835670185) (lf 95667980976156)) (node (lf 1026919682631073954) (lf 127007083520135) (lf 2039929) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 12483035194) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 15638012041) (lf 745531)) (node (node (lf 81605370651179753903570950) (lf 16241279077) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 62126769446957) (lf 7852433429) (lf 3522871)) (node (lf 819738705199775878) (lf 31339772813337) (lf 139103053652125) (lf 3252619)) (node (lf 1288047087694594062) (lf 139100905971869) (lf 139104396091597) (lf 14362001438))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 14832738507) (lf 3187075)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 119311441748119) (lf 3244363)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 1876195) (lf 102264245534736)) (node (lf 53330676293661) (lf 1441187618644951072) (lf 132506722107568) (lf 12886237248))) (node (node (node (lf 5033287691) (lf 827470) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 53331750412361) (lf 3490073)) (node (lf 10403111059) (lf 8929043885775664726162) (lf 53332287234073) (lf 3375457)) (node (lf 32437673615371) (lf 3959840795) (lf 66527500755017) (lf 10201096216)) (node (lf 1466531) (lf 1876173) (lf 112434676543674628493180980) (lf 102266258800686))) (node (node (node (lf 112710479093899) (lf 827482) (lf 112710479093899) (lf 112710479093899)) (lf 8707709976289488486540) (lf 50033618231379) (lf 3162411)) (node (lf 17044108140563) (lf 12685058197) (lf 6241869851) (lf 3309929)) (node (lf 121506572230797) (lf 35738221912093) (lf 15906660555) (lf 117658213859356)) (node (lf 56628540153895) (lf 1646665) (lf 1693419988130136120) (lf 12214362166)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 50033081278475) (lf 8389501021)) (node (node (lf 95667176464518) (lf 16912449637) (lf 95667176464518) (lf 95667176464518)) (lf 106114751783081) (lf 14295916693) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 66524816023607) (lf 1585320401323098192) (lf 3506553)) (node (lf 18144022470681) (lf 1581243) (lf 9298240007367613317292) (lf 1875998))) (node (node (node (lf 7305658333200028598407) (lf 639043) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747488267) (lf 15906513101) (lf 3293443)) (node (lf 7674638256168252833928) (lf 1466419) (lf 118761685827734) (lf 3457359)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 1892455) (lf 9664413712)) (node (lf 53330676293649) (lf 106115288670369) (lf 134706483716307) (lf 737315))) (node (node (node (lf 10403029131) (lf 16643981390) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 62127843434513) (lf 3522845)) (node (lf 14161240211) (lf 7852171315) (lf 119311441764505) (lf 3514795)) (node (lf 102814874558611) (lf 12685107355) (lf 132506789404873) (lf 10201333784)) (node (lf 1417379) (lf 47834058006599) (lf 139104664576213) (lf 117659421818926))) (node (node (node (lf 918828892453707914) (lf 16241279066) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 133605092925651) (lf 3440943)) (node (lf 30238650327059) (lf 1499191) (lf 1810525) (lf 3309933)) (node (lf 121508719730837) (lf 106115557187741) (lf 15839543466) (lf 131951865233436)) (node (lf 56628540137479) (lf 5973352521) (lf 136905641107641) (lf 12214599734)))) (node (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 1679437) (lf 139104664527069)) (node (node (lf 82209907429036952849072136) (lf 138553901154406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 14832803989) (lf 3547567)) (node (lf 101715631349911) (lf 35737953542169) (lf 1859683) (lf 3416479)) (node (lf 18144022437905) (lf 1532079) (lf 1657386792527724592) (lf 16643981342))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 15906480269) (lf 3482023)) (node (lf 1812127763) (lf 133602945179827) (lf 66526426882133) (lf 3342675)) (node (lf 32437673631771) (lf 136901614182553) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 106113677861009) (lf 680003) (lf 134156727894226) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 14362124374) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 101553310987325458780586000) (lf 3473695)) (node (lf 29139004497941) (lf 4094074901) (lf 136903762026649) (lf 3309923)) (node (lf 102265051635850) (lf 846779546229620890) (lf 128108608430249) (lf 136349643374616)) (node (lf 1876137) (lf 56630151012359) (lf 139104933028021) (lf 15369355310))) (node (node (node (lf 43433863553039) (lf 1876064) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 1744981) (lf 3162419)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 53332555816989) (lf 3441009)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 1941613) (lf 286750)) (node (lf 127004935774343) (lf 14027399367) (lf 136905573990584) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 12482887738) (lf 1138823) (lf 1138823)) (lf 8486322024707362447522) (lf 15638077641) (lf 1024059)) (node (node (lf 43432789794823) (lf 16912449632) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 5973385237) (lf 3424567)) (node (lf 118207768879239) (lf 828762948696850582) (lf 53332555702301) (lf 3178869)) (node (lf 17044242358287) (lf 106115557073053) (lf 16175177901) (lf 12885426206))) (node (node (node (lf 13355786375) (lf 12885729344) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 5436448781) (lf 139104060407996)) (node (node (lf 97317584773263) (lf 138554706460786) (lf 97317584773263) (lf 97317584773263)) (lf 132503030800529) (lf 1540279456911376406) (lf 3342661)) (node (lf 119309428007061) (lf 136901614297269) (lf 860261) (lf 10939924496)) (node (lf 53330676293663) (lf 35737953509409) (lf 132506990739664) (lf 12482723875))) (node (node (node (lf 1812045835) (lf 14362001486) (lf 1812045835) (lf 1812045835)) (lf 12550758539) (lf 1712209) (lf 3293461)) (node (lf 10403094675) (lf 133602945163411) (lf 66526963769429) (lf 3539287)) (node (lf 50029725442059) (lf 4094124075) (lf 1908841) (lf 100065759117336)) (node (lf 811043) (lf 1745097) (lf 66528306159701) (lf 16912449571))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 131955422757008) (lf 3260709)) (node (lf 117108525703317) (lf 12685090997) (lf 6241869907) (lf 3506535)) (node (lf 121506840682651) (lf 68723570860061) (lf 8855486620552901755048) (lf 102265050841116)) (node (lf 1368103) (lf 127008023044231) (lf 66527500640313) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 8560262142083443769480) (lf 2072701)) (node (node (lf 96216999387275) (lf 16242221170) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 14564368595) (lf 3277117)) (node (lf 963870385950048390) (lf 66524279136309) (lf 138553297895628) (lf 3375481)) (node (lf 1288047087694561294) (lf 139100905906333) (lf 139104396091565) (lf 737310))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 15906480331) (lf 3195139)) (node (lf 7674638247921714299016) (lf 8855234388183685070992) (lf 118211661586583) (lf 3342667)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 1908965) (lf 105562780467216)) (node (lf 35736342700049) (lf 12953559217) (lf 1990771) (lf 639011))) (node (node (node (lf 2885902347) (lf 15435874382) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 62127843434569) (lf 3522841)) (node (lf 12013723795) (lf 1482805) (lf 66526963769369) (lf 3440993)) (node (lf 50029859659787) (lf 3959775259) (lf 108807751456828358694338600) (lf 10201186328)) (node (lf 1859747) (lf 1876181) (lf 139104933028083) (lf 105564793733166))) (node (node (node (lf 95118293082253) (lf 1876058) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 47834460741651) (lf 3244331)) (node (lf 30238650343447) (lf 16443220149) (lf 6107586635) (lf 3342697)) (node (lf 121506840682637) (lf 68723839311917) (lf 15906660523) (lf 10469720092)) (node (lf 30239724199943) (lf 5436416071) (lf 1693419987324829752) (lf 12214452278)))) (node (node (node (node (lf 1006706695) (lf 133053390143546) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 12175256454401242972170) (lf 8389500989)) (node (node (lf 95667109314694) (lf 16913309820) (lf 95667109314694) (lf 95667109314694)) (lf 97318524493969) (lf 14832836821) (lf 3473729)) (node (lf 84122774184073) (lf 31339772715033) (lf 1585320401323098144) (lf 3539321)) (node (lf 18144022470673) (lf 1581239) (lf 1974385) (lf 15435874334))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 10994520700901422022666) (lf 14027432077) (lf 3326211)) (node (lf 1204243) (lf 32439284424723) (lf 118211594469526) (lf 3490127)) (node (lf 1269787) (lf 106115288604825) (lf 1612345848116297798) (lf 9664462864)) (node (lf 88521223381137) (lf 869298094524989600) (lf 134706483716275) (lf 1335386))) (node (node (node (lf 11476770955) (lf 16912449614) (lf 11476770955) (lf 11476770955)) (lf 4094009357) (lf 62128917192781) (lf 3359007)) (node (lf 14161436819) (lf 4094107701) (lf 136903762043081) (lf 3539297)) (node (lf 102814874558603) (lf 103916399648939) (lf 132506789404841) (lf 126454038577176)) (node (lf 1482915) (lf 56630151028807) (lf 139104664576181) (lf 11677679662))) (node (node (node (lf 1171471) (lf 16643981402) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 133604958691475) (lf 3457327)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 53332555817045) (lf 3342701)) (node (lf 121508719730829) (lf 139101174472891) (lf 15839346858) (lf 133051376877596)) (node (lf 96218610196615) (lf 7047094345) (lf 136904835801273) (lf 12214640694)))) (node (node (node (node (lf 4764852231) (lf 12885540928) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 5436448843) (lf 139104127525053)) (node (node (lf 79724190736521) (lf 133057014022256) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607917) (lf 9003002018649834406036) (lf 3178821)) (node (lf 119307817394327) (lf 66524816023605) (lf 13060808269526108487714) (lf 3383707)) (node (lf 35736342749209) (lf 1499311) (lf 1657386792259289136) (lf 16912449566))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 1504246261309063238) (lf 3514795)) (node (lf 3422740499) (lf 102816485367955) (lf 53332287348809) (lf 3359063)) (node (lf 50029859676187) (lf 7084382990303170461848) (lf 127558852821190) (lf 138548129792016)) (node (lf 105563922071704) (lf 811075) (lf 134156727894194) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 15369683030) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 132505178579089) (lf 3490079)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 136903761928345) (lf 3342691)) (node (lf 102264984453258) (lf 1548349) (lf 136905372803273) (lf 138548666662936)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 9298276040563618513076) (lf 126455514972206))) (node (node (node (lf 25840603750411) (lf 15435874400) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 5973385299) (lf 3277107)) (node (lf 47832447049751) (lf 12416639155) (lf 68725718605853) (lf 3457393)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 68727060930605) (lf 1335326)) (node (lf 127005875364007) (lf 14564270279) (lf 136904768684216) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a455c5290b01 0x1cba456c28b0522 0x22b645687290512 0xf42457c451087d) (w 0x1c7c37048b1880a 0x195e38f86569167 0x22de0c588b58d26 0x1b8c45cc7130ce9)) (q (w 0x21fc2a488849177 0x15242678756917b 0x230638f8692917f 0xeb434dc6410d35) (w 0x1b8c389865a9187 0xeb431f8698918b 0x1c4c38848c78cbe 0x17ac465c6951193))) (q (q (w 0x1bf2467c3ad119b 0x2032468c7110e26 0x101427248d382a2 0x235e290853e91ab) (w 0x19ca46cc4d907a1 0x1c4c36748db8e3e 0x237e28d88dd8e22 0x69c28d48e18bda)) (q (w 0x23962a485e891c7 0x63c473c6570d99 0x23ae38f870e91d3 0x23b631d87110bd9) (w 0x1c3a477c71f0d99 0x18f437248f19166 0x19ce460867291e7 0x15aa460c8eb0d09)))) (q (q (q (w 0x10ac45848eb8446 0x23de38f86fa91eb 0x1bca47cc6410cc1 0x160433288fb8e1a) (w 0x160447d86a091fb 0x1b5432248fb8786 0x23fe0f882708c8b 0x1bea480c5b50ae5)) (q (w 0xa241d6490391b6 0x21cc27e8774920b 0x19dc380865c920f 0x1e0412187849213) (w 0x243608384b49217 0x1cda487c1510319 0x167a488c1a70346 0x1bec1d6851b0bce))) (q (q (w 0x4a489c6930d9a 0x19f248ac1cd0592 0xc5417b467d8e32 0x246617585e2922f) (w 0x246e1fe84050969 0xfaa48ec8f70dc1 0x24240c6491f87fa 0x684077818e9243)) (q (w 0x249617082ca9247 0x249e12e825f0c45 0x1a82494c5830b4d 0x136c2ff492b8e1a) (w 0x24be2e785c0925b 0x24c61d588b5031d 0x24ce41983751035 0x24cc1c583811005))))) (q (q (q (q (w 0x24d63d980129267 0x1a6449bc6d50da5 0xeac49dc5191273 0x24fe38086b4927b) (w 0x19e435bc6d50d6d 0x250e31d86869283 0x6244a2c8e70a31 0x202c302881a8313)) (q (w 0x1ede3db8012928f 0x4a4a4c7c90025 0x1ee400947ad8f5a 0x1ea63d480128f73) (w 0x19ac1e186390d4d 0x236626a88d89297 0x19da4a6c9390755 0x1a5c13a86778c7a))) (q (q (w 0x14cc1c88622929f 0x25460f081e30a62 0x56e0ae800d02b5 0x5761e887bb0025) (w 0x17b2342c71f0d09 0x1a1434947bb9196 0x1a2a4aac2fb12a7 0x197c17d89578c7e)) (q (w 0x14c4299862092b3 0x257638986c092b7 0x2586253895f8cb6 0x1c3c4b1c71f0d7d) (w 0x259e4a1865a92cb 0x25a62cf86410e09 0x25ae32f895705f9 0x19ea4b6c67504e9)))) (q (q (q (w 0x257435946418c82 0x219a4b7c443094e 0x25c641087f1062a 0x1fd43f884c10ffd) (w 0x25d64b186cc92e7 0x1e4231fc63f0cbd 0x221232fc787127a 0x25de3fa8825062a)) (q (w 0x199c15d86330cfd 0x217c3d981e48c67 0x1ece34f83c28cff 0x25e629885330c45) (w 0x1f2644b87c903c9 0x18e60e886390cd5 0xb661e182d90d4e 0x1b32335c5cf0bf9))) (q (q (w 0x15da44bc27511b6 0x23f40e8497b8486 0x25f62e785be91fb 0xeaa4bfc5210ae9) (w 0x1c7c3584981929e 0x17e24c2c6cd1307 0x24fc32e49878b9e 0x262e2c685aa9313)) (q (w 0x1a1a4c6c8f30d85 0x5d407446879172 0x63a074c2ed093a 0x1c4c35942ed92c2) (w 0x1e344b7878a9173 0x263e2a4853a92df 0x211a4c8c8c7031d 0x1b0435a84a70886)))))) (q (q (q (q (q (w 0x196c32e863b0c7a 0x4a31dc96f031e 0x14cc2de46b58f46 0x24240c746c18a5a) (w 0x724104496f84ea 0x16a420385688413 0x14cc2fd49938b56 0x10242d649958a5e)) (q (w 0x18f437f4997880a 0x15da4cdc59f1333 0x13043f2499d80c6 0x13fc435499f8faa) (w 0x15da27fc771110e 0x17ba4d0c25d04d2 0xeb24d1c59911a2 0x240c2cd49a5850e))) (q (q (w 0x7640ef8340934f 0x81e10f82069353 0x26ae3f981f110e1 0x9da4d6c22d081d) (w 0x1c6431546878d0e 0x7440028663135f 0x26ce2a385ea9363 0x17b22e3c5c70bd9)) (q (w 0x19cc1d549b5899e 0x18ac002467384e6 0x23042f7462b8c5a 0xd7c1d4462d85f6) (w 0xc4c18a875c9183 0x1f2c18a87ce936f 0x26ee18d85ec9373 0x14f24dac31b1369)))) (q (q (q (w 0x14b429149bd83e2 0x18f43444523839e 0x17402f857a937f 0x270618a83ac80bb) (w 0x1ac24e1c5830ae9 0x18f434b48f791ee 0x27162e286208c7b 0xeb431ec63d0dfd)) (q (w 0x17141af8624938f 0x272e2c186209393 0x9ca4e6c3150f0d 0x254c17c49a7934e) (w 0x26fc37249cf8752 0x15f42e286228dcb 0x27460f882f6937f 0x14da4e9c49b0c4d))) (q (q (w 0x1c6435549d58a8e 0x1f8414387388d57 0x2766137828913af 0x1bea4ebc8ad13ad) (w 0xc6c41849db92c6 0x277e38986e293bb 0x27860178033096d 0x15a24f1c49707a1)) (q (w 0x27962d385ab0452 0xe424f3c49907a1 0x12441e849e984c2 0xacc0ec82b093d7) (w 0x14ec37282fa8563 0x17f411685668567 0x25a433d49ed8bf2 0x25a637e859e8cf7))))) (q (q (q (q (w 0xf0c00289af0d3d 0x1ac1c38178935f 0x74e0e9801293df 0x16fa4f8c40707a1) (w 0x252c0e849f38a3a 0x27d624c86209297 0x27de3e583130e89 0x146a4a6c94d0a2d)) (q (w 0x1b5438149f988b6 0x243646c890c93f7 0x145a4fec49b0b79 0x135c2fc49ff8986) (w 0x8b42fe4a018aca 0xffc2594a038bf2 0x18943f34a05896e 0x13d42e2861b140f))) (q (q (w 0x18ce31981d08c37 0x2ba504c2d50b62 0x1292505c4330876 0x283e0c58a0d92be) (w 0x62a508c8e70a2d 0x10544d74a1381e2 0x14842de4a158826 0xbe44b3818e942f)) (q (w 0xb9c13481e49433 0x286e2fe8a030c42 0xea21b8c3710751 0x17142f44a1d8f76) (w 0x287e29f85bd0a8e 0x288625389750a35 0x11741e1892b0d75 0x11c423689ae88bb)))) (q (q (q (w 0x239e473851a8d77 0x1ec229892b831a 0x289609e818a9447 0x152426788df0bdd) (w 0x2c4011804291bf 0x27ec3694043816a 0x146c4c2843e93f7 0x255e4ab86c4944f)) (q (w 0x1f9a514c96705f1 0x1292515c7e10b06 0x198435f818b09e2 0x1b5c366869d0e3e) (w 0x62a516c0ff0cc3 0x11442cc4a2f91ce 0x3fc4b0818a9463 0x18142a48a2a92c3))) (q (q (w 0x1502515c6e70a6e 0x113428d4a338aae 0x82610e8208946b 0x28de36e851f0a6d) (w 0x1d9251cc60d0f99 0x13ec27e87e70702 0x13d427d8a071477 0x28b65168516940f)) (q (w 0x175451ec6050fcd 0x1a9e35383c2947f 0x28ca520c0370255 0x28ce0f2859503fa) (w 0x28b2521c1090e89 0x1e0451c81a1140e 0x152422889a2940f 0x28b61628a389347))))))) (q (q (q (q (q (q (w 0x13542e080cf021a 0x291625b84b10932 0x281c3a284dd13d9 0x12e44f64a078fba) (w 0x1744503c7dd140e 0x160c51e4a478f96 0x1f645168a471493 0x14da523c5d10b82)) (q (w 0x15242288599123a 0x28ac36a86c4923b 0x1f2c3c080ff094e 0x29243f046c587b6) (w 0x28fc2de851d123a 0x2452515c57d07b6 0x28ac3ea4a4b848e 0x1f5452387d90fca))) (q (q (w 0x1f5c3e983eb148a 0xfac2584a2b8fbe 0x23944688598948b 0x291e3ef87e10a92) (w 0xdc636b869b06e1 0x1a32526c19b0f01 0xc4259468d8d3a 0x18143eb4a4f8962)) (q (w 0x1f2c08584b694a3 0x268c48e831b07a6 0x1f4c3ec87450fca 0x293c25c84d509a6) (w 0x1f942c18a069347 0x1f7c3e587d30d8a 0x1f542e08a2d0fb2 0x17542de851d1346)))) (q (q (q (w 0x1f7c51585830fc2 0x27b44cf46c58afa 0x1f743ec86c50972 0x17542de851d1346) (w 0x15f451585830fc2 0x1f5c52887e70fbe 0x1f842288a468d8b 0x16644fd85149347)) (q (w 0x148451f85bc940f 0x1a3417e46c58d8a 0x1b1636287d69457 0x28f2516ca4f1489) (w 0x291e1e88a458b12 0x1672362c7dd0d8a 0x1b143eb4a4f88a2 0x123c24989ec8d8b))) (q (q (w 0x1b143ee8a4507a2 0x16644ed84a294a7 0x1f4c4edc45107b6 0xf4423a87d5133e) (w 0x294c3f28549148a 0x11ac2be87dd0fc2 0x29243ec87df0d8a 0x292607f818a948b)) (q (w 0x1a7a522ca450fad 0x1a7e1e186d90e32 0x173435286cb0e11 0x152429b4a538786) (w 0x150410f85fe94ab 0x9242bd4a578ab6 0x296e17f85be94b3 0x29762ad81fb0a81))))) (q (q (q (q (w 0x123c2488a1b0c49 0x286e2c485cf07a2 0x28f2350c6a10785 0x1e8c3ee86c51436) (w 0x1f745234a1b8fae 0x150401983e8947b 0x128a52fc53f148f 0x1bfc1e987010d86)) (q (w 0x15ac11185990a8a 0x1f4c2288a5f0a8e 0x28f423a87d5133e 0x1b14235857d0fba) (w 0x286c3f08a450a42 0x14fc47585448dff 0x1f6437f87d68e03 0x23ae20d8a588dff))) (q (q (w 0x1c1f482050a89 0x79415e82c111d6 0x16fc2908a5f0aae 0x16141e884750926) (w 0x1f743d186ff0b0e 0x1b1652285210d8a 0x28e237fc5cf0c41 0x188c2e088eb86a2)) (q (w 0x1b1430287e70b9e 0x66c4a24a1b8fae 0x152c3658a36947b 0x6c00286bb0c6a) (w 0x128c253841508e2 0x1ac435f88af0886 0x1b3436a871f0dce 0x11441ed85150da6)))) (q (q (q (w 0x152e1118566882b 0x28de25389750a29 0x12c425b810909c9 0x1a9635283c2948b) (w 0x19a429b86cb07ae 0x84c2de81d10a3a 0x167c2e285c90b96 0x1b9c38188e50bde)) (q (w 0x15fc36986d50e2a 0x11442a48a070a2a 0x15fc27d87d68aff 0x1f643e98a2d0972) (w 0x1f7c3ed87a10fa2 0x1f843ee83d1083a 0x178a2e4ca1b0fca 0x172e2de85c305ca))) (q (q (w 0x267c27d857f0fa5 0x10743ed87a10fa2 0xf443ec87df0fca 0x17243ee8a1b0fc2) (w 0x13a4457457f8fae 0x1c4c36686b30a2a 0x114437086e30e3e 0x25a612a89688b93)) (q (w 0x1bc438885810e26 0x171438c85e91346 0x147428f85bd0db2 0x16bc3ed87a10fa2) (w 0x1f8422887df0a92 0x15242e485368b03 0x2712388c7e10fbe 0x1c3c28a88e509ea)))))) (q (q (q (q (q (w 0x91c2bb49a38d9a 0x4c20c860d0f9a 0xf4c25b8107020a 0x12e427285810e22) (w 0x1e8c3ec87d3145a 0x1f741e8841d0d8a 0x27162bf8a1b0fca 0x1f4c1ed85810e21)) (q (w 0x1f9420e87df133e 0x27143ec87d50fae 0x1f741e8857f0fae 0x95447d457f9436) (w 0x167c26584c70b03 0x1f4437d89a30b32 0x1c463f385490fb6 0x133c25981050e89))) (q (q (w 0x15840f248fb8972 0x10cc17189a10b4e 0x1bfc2e08623085a 0xd4c51c49a38b9e) (w 0x10ac21985770c4e 0x18143f389a313ca 0x1f741e886c50f46 0x261428c457f8afe)) (q (w 0x28523d1c07b0882 0x1534010847108da 0x14dc29e843f0946 0x1c7c37386b10d7e) (w 0x28dc36986cd0daa 0x1f5a358c3db0a2a 0xd6c51c457f8afe 0x1b4e47586228d7f)))) (q (q (q (w 0x15fe3eb8a3f0afd 0x127a38fca510fcd 0x1b4c3f3449f81ce 0x15fc2e086c50c0a) (w 0xdc428b457f8fae 0x15cc032841a86e3 0x29543f046d38aea 0xc8c52148eb8fbe)) (q (w 0x1b8a4d1c7cf1372 0x18843f346e39172 0x1f4435884f509f6 0x1b8245cc7db0f42) (w 0x151c2d446e191de 0x27161ed88ae91df 0x14842e186bf0fad 0x15fe362857f12fe))) (q (q (w 0x63235fc9650945 0xf4c2214a1580f6 0x28e618983ac9437 0x812194c3290bf9) (w 0x72410542058392 0x178629985e08417 0x922166c1cd0599 0x14cc2ef42498396)) (q (w 0xb2e0e682ca8bbf 0x178a48cc5331231 0x14bc2b345e38a66 0x15ae297856a8acf) (w 0x15a22cac5310b29 0x73449245698a5e 0x275e1d189d6924b 0x1732103c1c9040d))))) (q (q (q (q (w 0xee41ef45cd8a56 0x105e1dd841687bf 0x153a11bc1c3046d 0x149c2a8454f8a4e) (w 0xaee0e282ba8aa3 0x147a239c3bd08e5 0xd7c30d451f838e 0x28262958a088c37)) (q (w 0x28ca1dec3bd0d75 0x130435846bb8016 0x18d631a80048d63 0x1231bc6370009) (w 0x18c4002462f8c5e 0x18c633181d0800b 0x742331c66503a1 0x19a40e846658cce))) (q (q (w 0xf0e35183c283a3 0x192a329c71d0ca5 0x1b54326464b8e26 0x193e34e864e8c9b) (w 0x1b6232ac69d0ca9 0x1c6435446678e32 0x19b638c866c8cd3 0x1b6a317c71b0c5d)) (q (w 0x1c34375469d8e1a 0x1638680048d47 0x1a82331c70d0cc5 0x1be433246a18e1a) (w 0xf0e37c83c28ccb 0x18d2323c6cb0c8d 0x1b2c35246358d96 0x1a0e34886828d4b)))) (q (q (q (w 0x4a31bc6910c6d 0x75c00941c98392 0x73e0e7801283af 0x4a0e5c1cb0025) (w 0x75400941cd839a 0x1a463bf801283ab 0x4a354c7c30025 0x1d8c00946cb8f7e)) (q (w 0x4e39380128dab 0x792005c00b03c9 0x440f2400f801e 0x14941df851e8023) (w 0x147e0e28a0883cb 0x288a292c0611339 0x14c435d46d9834a 0x1afe35f88e48d77))) (q (q (w 0x11ea101c2030595 0x1b6e06b81cd07ce 0x1bae007800b0399 0x16aa37cc3650751) (w 0x1a6c1d5470d8872 0x1c6631a86808e27 0x1c6e2f689650949 0x279238ec13f1491)) (q (w 0x12444fe47278b1a 0x16fc24985c28ec7 0x1efe4c4818c8eff 0x1c021b7c36f0c71) (w 0x35c23d47c387a6 0x232e46585ee92cb 0x9fc2a3899d875a 0x1ad24fec5ab0b4e)))))))) (q (q (q (q (q (q (q (w 0x282600780110016 0x27ca3dfc7bf0881 0xf9c35a49f3856a 0x28ce34d83a89447) (w 0x282238dc0f30e35 0x28fe3ee83330672 0x10fa521c8b50751 0x1e0247bc59911ee)) (q (w 0xe043124a518316 0x15ec12f859494b3 0x298e07584b494c3 0x1c6a532c57d0b31) (w 0x1a94376471b8636 0x299e2c186d28ddb 0x1c3c1d489c90bd9 0x272636389630d36))) (q (q (w 0x29a61d6863d0b3d 0x12da535c2ef0c4d 0x10b42b94a6d805a 0x279422388b894df) (w 0x147429085b50fbe 0x15fc36287e50fba 0x28263ee8a089173 0x2822538c1ad1299)) (q (w 0x10cc4e54a7384c2 0x29d629085b513ca 0x29de27a8a3b0c4d 0x14841238a230e01) (w 0x11e436287dd12fe 0x175c5044a238afe 0x27942d389cb0aae 0x15d4215842d047e)))) (q (q (q (w 0x1b143ee86d30ae6 0x29ee00f83de94f3 0xaa42a389b90bdd 0x142c28683d094fb) (w 0x175423a849e94ff 0xb6c10988fc893f 0x281c2f7859f04aa 0x27d2540c8e50a92)) (q (w 0x6cc3a249f5892e 0x2a160d983a89507 0x2a1e1f085550a7d 0x1b4a544c3e10a7d) (w 0x14845434a8b878a 0x10041fe85a6950f 0x16ac20385a8951b 0x110453d843e951f))) (q (q (w 0x2a462a388d694f7 0x15ca549c5210b95 0x1f0c4574a958a42 0x15cc3698411078a) (w 0xb6c2e647c38a42 0x11d42de48af8bde 0x22bc2f44a978baa 0xaf42eb85be915f)) (q (w 0x13400d86369533 0x1af400dc443087e 0x128c25380c108e6 0x11ce1c1800e8183) (w 0x110c21f804d082d 0x1af621880ac809b 0x1602528c0eb14a1 0x15242cc859f0852))))) (q (q (q (q (w 0x2a6e1e984b48b03 0x272a54ec6390ddd 0x24e428b4a9f8b8a 0x1b5a551c3a91543) (w 0x10242584a339466 0x2a962bf83e111ae 0x1aba553c25d0491 0x1044220401b8036)) (q (w 0x16641e98a909553 0x1b444b189990946 0x11ac50f4a918d9a 0x129c25288c907a6) (w 0x238c4e480ff0d9e 0x1f3c4dc8781034e 0x14841cd83950f96 0x151420085409393))) (q (q (w 0x175c2b18a72943f 0x272c4948627151e 0x111c22887e10b06 0x2aae2c1862694e7) (w 0x178a538c36514e1 0x24044e54aad85de 0x1ac43ef49018b06 0x29cc36989c90a3a)) (q (w 0x1f443ed858314ee 0x29ce1e287d70f42 0x11b428a88dd115d 0x11b6302860909ce) (w 0x1b3c3148a3b0a29 0x276c4ae85c50afa 0x1c1c23684a30d7e 0x172429b81e50cce)))) (q (q (q (w 0x27243ef83db0a92 0x15fc53987e108a2 0x18243f1860d0f9a 0x11b63eb86050fce) (w 0x1f9453988b914f1 0x18343e6899f0faa 0x18143f386090fc6 0x13a428a45c98fae)) (q (w 0x257449f86cf087e 0x1f32314c4a30d86 0x18243f1860d1392 0x1f8422886050fce) (w 0x267c3eb87e50b92 0xf6c3ef46bf8faa 0x1f8422886290d7e 0x1f94236846b0b92))) (q (q (w 0x11b63eb899f0faa 0x272c2da8a8b14f1 0x69c4fe45c98b06 0x26e43588781088e) (w 0x14841ca87df0f9e 0x160c1cd86d30a3a 0x1f5c3d087d10fb6 0x1f0c30e85bc8d7f)) (q (w 0x104c4e247c38a42 0x260c3e187df082a 0x1f8422885150d9a 0x1f742bf83c50d7e) (w 0x1f943d087d10fb6 0x18343e6899f0faa 0x18143f386090fc6 0x105623684f50fae)))))) (q (q (q (q (q (w 0x148454a842d0da5 0x1ca43878a7c8d7f 0x114c4b189290b56 0xf6c31484a3088e) (w 0x160c1cd86bf0fbe 0x18243f1860d0f9a 0x1f0e3eb86050fce 0x1f7c35f857d1521)) (q (w 0x114428a862907b6 0x105423587c30fc2 0x1f8c4cf87d50fca 0x11b427a87d70c12) (w 0x11b61f384b4882b 0x12c23e1c3e30969 0xf0445748b9951a 0x18e437b870b1156))) (q (q (w 0x17bc12a821305b6 0x2664464859f11ca 0x145450386d10d9e 0x25140c542db8a92) (w 0x101420489288def 0x22e62c188b9133f 0x11443d087db05b5 0x22ba4e2c7e10fbe)) (q (w 0x1a9437e87091192 0xb6c27c84f70b02 0x104c34f49c98a92 0x152448e88f703ca) (w 0x23341d4441388a2 0x1f3c4dc819b0d3f 0xd7c1c083770eca 0x23de31086270b8a)))) (q (q (q (w 0x4243c084130afa 0x12c4259874507a6 0x272425c84c7099e 0x1f7c3f0854908a2) (w 0x15fc55283ed1172 0x1f5c3d087d10fb6 0xb6a48ec7e30fce 0x18243d087db14ee)) (q (w 0x18143f3860d0f9a 0x23dc3c049b988a2 0x277c4b449db8212 0x104c475c8eb1156) (w 0x7944ed84b507a6 0x1a943a286dd0dea 0x12e426584c7099e 0x1f7c20e85491372))) (q (q (w 0x1f7451186c507a2 0x114423a87d10fb6 0x105448e85c90fc2 0x1f8c30287e70fca) (w 0x1f5c30687cd0c12 0x175c16085be92d3 0x15742c58a091373 0x14841f088d70da6)) (q (w 0x186c28c49db878a 0x268c0d383a90bd6 0x1c1434d83950f9e 0x1bf44648703126e) (w 0x13b42898a508c37 0x1a41c0817e8a27 0x6943b2872902ae 0x144c28c8193149a))))) (q (q (q (q (w 0x1c1438188f9126e 0x18343e6857d0b32 0x23dc3c086050fce 0x243408486b50f02) (w 0x18343e687dd096a 0x1f8c23c86050fce 0x1d1425c87d70c12 0x16d43694513899e)) (q (w 0xf4c209857d0c42 0x15244e484c70a26 0xf141f689db0fbe 0x17243f0845112d2) (w 0x1e843e887db123a 0x18343e684150fca 0x18143f386090fc6 0x29d41e845138fae))) (q (q (w 0x1f742bf8a7908ea 0x16d431145c98b06 0x144436983810e53 0x17241e283c71172) (w 0x195c52845c98b06 0x1e04388813f0336 0x143425c8765096a 0x1f7c1e882db083a)) (q (w 0x15fc51186c508ea 0x1f943d087db0fba 0x1f8427a87e30fce 0x1b4c30d8a648e23) (w 0x91c0ab835d0b76 0x11e448687810d6a 0x133c25884b50e8a 0xe042a482db0972)))) (q (q (q (w 0xf1c4ed85110fbe 0x1f6c3ee8711078a 0x13d43eb87e50f42 0x1f8c3f385c90fc2) (w 0x1bd40f288ea85b7 0x107420986a50dba 0xf442a484cb098e 0x288c23a87df138a)) (q (w 0x1f443ed87dd0afe 0x18343e686050fca 0x1f8422886090fc6 0x188c2db86d28c37) (w 0xe04123815706ba 0x1ad423c88fa8deb 0x131c209857d0dea 0xf8c28887df138a))) (q (q (w 0xf141e383ed13b6 0x114416d83d30c36 0x1f443ed85c90fc2 0x1f9c30687cd0fca) (w 0x1f5c30487e30c0a 0xb6e28984f5082a 0x11ea1f6c7290da5 0x148a209c41b001a)) (q (w 0x160c49486d30aaa 0x144e1bf8a08882b 0x1eca16dc2db0fb1 0x8122e4c04d0d56) (w 0x186e2a0853f0066 0x150452b85ff0606 0x161422f85a68607 0x1bd62af83d08d6b))))))) (q (q (q (q (q (q (w 0x1c4626b84d307a1 0x297a394c5591511 0xf423d0c53f07fe 0x22c226ec4df09ba) (w 0x28223edc4970866 0x16241e847e585ce 0x162c1bf86268fcf 0x17741bd862491d7)) (q (w 0x23ee19385fc91ef 0x17fa48ec38f0c4d 0x160c2b085a9044a 0x268e54187ce92d3) (w 0x1f8e3f186090fad 0x1f823e5c0f30f95 0x271622384511252 0xffc3d084ab0afd))) (q (q (w 0x23ea4e4c8d70a42 0x1afc37f48fb8ba6 0x1462362c5590d8a 0x3bc0c549db93f6) (w 0x174c16085c09447 0xea41cd89f69477 0x18343e683770f9e 0x6a428b86d70d36)) (q (w 0x13d4286835f0eca 0x1d1437f86230fae 0x1f7438884db0b12 0xb6c2e784b90fb2) (w 0x14da3b2c7e30e3e 0x16fc361851d11e6 0x11ec1ed80d70946 0x15fc3ef846b091e)))) (q (q (q (w 0x12e42a384090d8a 0x1f2a3e7c7d50b9e 0x170426f8745058a 0x139c51b846b0afe) (w 0x12e430686290f9a 0x27244e287df07b6 0xb6c2e787d90f9e 0x1d943ea87e30e3e)) (q (w 0xcd44d142c58fae 0xc0a2bfca09147e 0x1bc05543038a42 0x188c1c085108c53) (w 0x276a3a2c5cf0dfe 0x15f42c585990afe 0x27b41e283c70e8a 0x1f5c30687cd0d8a))) (q (q (w 0x17f450187d90fba 0x165c2e785f90a8e 0x1f8c16287d908a2 0x188a2bfc2db0e3e) (w 0xb9c28946c58b1e 0x18343e685830c46 0x173c2fe8a030fae 0xb6c38f87e3058a)) (q (w 0x1f92289c57f0fc2 0x13d437f862504d2 0x173c50185fd0a26 0xb6c3f182c50e3e) (w 0x16f44b285be858b 0x144e290872885b7 0x159a2bfc6670c61 0x97c12446678452))))) (q (q (q (q (w 0xf1c2ed89ec8e3f 0x1d962c586228e53 0x14423e5c8dd0a2d 0xa3c31c47cd878e) (w 0x3fc0c747cf851a 0x1f7622389288fb3 0x278a3efc02b0409 0x17442de47e3885a)) (q (w 0x154c18147e588ea 0x18c4061862a8607 0x267c4fa83d091bb 0x230c36b49658b06) (w 0xf141e584e09347 0x272617182ca938b 0x1c224edc42d13d5 0x27ec28d46a58d4a))) (q (q (w 0x17fa4fac59913d7 0xf424fbc55b067a 0x27ec2cf4a37886a 0xb1616287d2947f) (w 0x188a3e9c0ef1431 0x10e42d34a4d8bae 0x49c0c14a5187a2 0x1c06290870094cb)) (q (w 0x722539c9770bd5 0xb6253ac02f01a2 0x84c1298427090e 0x1e0a0b2c16502c6) (w 0x14241b84253834e 0xdc619187fe85b3 0x109e4c18a1b0969 0x2a8a243c5210af5)))) (q (q (q (w 0x18da50dc4cf0646 0x18c253bc149029a 0x29c253cc281050a 0x117c4c54a7d89fa) (w 0xa0414281d09317 0x126424785bc9507 0x11ea548c5211513 0x3c41764aa5891e)) (q (w 0x2abe0fc854085db 0x1102558c5850b55 0x1a944574985930a 0xe040aa817c8d4b) (w 0xa242a4899c9567 0x17bc478853a933b 0x5fc063818291e3 0x8bc2068042818f))) (q (q (w 0x9943134043816a 0x11443f74ab584c2 0x2a542908a60956f 0x2ae620483d094c3) (w 0x2aee16085d30b7d 0x173255ec13f0319 0x1a0438482bb0c0e 0x136c3aa468185aa)) (q (w 0x1d82384c31312ee 0x277c29c49778356 0xb3617282cc957f 0x2b062588a750969) (w 0x15142a381e70c59 0x1b9429e4ac38a7e 0x19ee33d82748dcb 0xeb2232c42b08c9)))))) (q (q (q (q (q (w 0xb94165495592aa 0xfaa562c5c30b7a 0x2b1e25b84b307fe 0x2552564c24d1361) (w 0x88c10249558626 0x1d4a29fc53f0a8a 0x1c243fa4acb8366 0x15ec38f85728e13)) (q (w 0x2b361f083d08e3f 0x7ae0f981eb1361 0x189431184390a21 0x224e4ca889283e7) (w 0x12d251cc2891471 0x2a6a567c4090802 0xb42a24a9b8972 0xf8425a4ad18056))) (q (q (w 0x2b560f8887e95a7 0x36e0a180db02c5 0xd6c2ba858b0dd5 0x17e449282e10a5e) (w 0xb6a0a1c5fd1406 0xd6c2ba85310e22 0x17ea56bc5cf0b7e 0xb2c49281e31572)) (q (w 0x35c0a18ad71573 0x50e2e785bf0b7a 0xb8c2bc83570595 0x16243108623085a) (w 0x162c1bf862286af 0x2494170852f0dd6 0x2b5e2fe8a030bf2 0xd5c56b8a890285)))) (q (q (q (w 0x173c2df85bd01ae 0x8942d685948287 0x10242fd833f03b2 0x14c426e83d111ea) (w 0x2aec1ca85750af6 0x35c0a18ab906b6 0xd5e54485bf0b7a 0x10be2ba842f0af5)) (q (w 0x91429f84ab07d1 0x1b6c2a248f5800e 0x77c12481cb0402 0x23d406b835b0596) (w 0x76c1e285850ace 0x35c217835b0596 0x16ac2a285668db7 0x924255827904f6))) (q (q (w 0x15cc20c842b05b6 0x76c0ef85fb0db6 0x10bc1ad82cb124a 0x16f406b8357078a) (w 0x269a13dca890b7e 0x22c39243578512 0x1e439844ab80fa 0x1cc236dc4ab0f16)) (q (w 0x23d62cf845b08a2 0x208a4d3c45113e9 0x2b543fa49f58c0a 0x11444c2851a9573) (w 0x2b5607f84a4930b 0x1cba56bc0710169 0x2b664128787034a 0x1e3a56dc08b0f19))))) (q (q (q (q (w 0x15d256ec7530342 0xfa429f4adf8b0e 0x1f941ce841b000e 0x10bc56f89ed07a2) (w 0x1bac492823f0af6 0x14bc50185fd05c2 0x16f406b827b0bf2 0x244456c47e58b7e)) (q (w 0x2862570c193016a 0x22b447a4ae381fe 0x264247ac82d104a 0x19744cc88f513ae) (w 0x1e3a47acae1031e 0x23d44ebc79f0c0a 0x47405a82c50db6 0xe54567833f01d6))) (q (q (w 0x10342a38309073a 0x1f941e382db080e 0x50c2ba826b04ca 0x1bac492823f15be) (w 0x14bc50185fd05c2 0x16f406b827b0bf2 0x1144220411d8b7e 0x1144144881e84d7)) (q (w 0x1e1a13dc5990b36 0x1aa23f2c81f0116 0x1aa6447800f0016 0x2044007800b0f51) (w 0x2b963ca800e91eb 0x1a42573c7950015 0x1b32572cae715ca 0x4447a4427884e)))) (q (q (q (w 0x1e540088ae491eb 0x3c00887ac95cb 0x2462573c8290016 0x17b2574c5bf0efe) (w 0xc041a04aeb8f96 0xfa2180c21f05c2 0x14842a24aed943e 0x20ac1ed882095df)) (q (w 0x2bce290854095e3 0x178257ac49108f5 0x162c2ba45e193a6 0x177e2f085de93a7) (w 0x1786229845b10a1 0x2bde27d84fd0ef5 0x2be643b84cf0ea5 0x1d9a2b4cacf0ad1))) (q (q (w 0x110257dc80d09fa 0x160c2d44afd9306 0x2c0623c8ac695ff 0x2bdc3b7850910f1) (w 0x2bde2e786228a13 0x1d2581c3db0fdd 0x2c1605580b3086e 0x1a4227fc50909fd)) (q (w 0x15da284c091011e 0x1e0403e82730466 0x2c260da8790960f 0x10d420385a108c5) (w 0x29fc21985108b43 0x161c2bb4b0b8936 0x17f4204854a961b 0xf14234454b8bf6))))))))) (q (q (q (q (q (q (q (q (w 0x114428c446788ce 0x2c3e2a4859a88d3 0xa9c5724b118512 0x16dc2914b138542) (w 0x1e6c304878e962b 0x160c53589ca962f 0x188c585862694d7 0x260c5548b069617)) (q (w 0x146436b86cd0c82 0x1e043c386db036a 0x111c13f8293053e 0x1184392878b0f22) (w 0x163c31384f5151e 0x2aa41308a8e9553 0x18343c74aa98b1e 0x2c2c1bf8b078f0a))) (q (q (w 0x2aa62c787951552 0x2c662ee837b0c45 0x1f6c4944b1b8b06 0x2c762b0879512d2) (w 0x1a6449b87dd0a35 0xeac13f85a88fbb 0xe043b081ad0fba 0x12e42c1862706be)) (q (w 0x1e1a3eecb1d0ac2 0x25a43c887dd072a 0x188a3eecb1b15ca 0x1f7458349698b06) (w 0x2c6e23083d08fbb 0x189258ec27f1185 0x296c08e4b1f871a 0x10242b54a5b8a42)))) (q (q (q (w 0x1d822fbc5f7045a 0x29fc3c7879114fa 0xe6c3c287950dfe 0x1e7a53ec3970f0e) (w 0x12e453e8b218c0e 0x1e04144839b0f0a 0x1e641cb8787073e 0x16fc29089ec94fb)) (q (w 0x2c2658487249647 0x2c82592c6070f09 0x1e5453e8b230b9e 0x235a53ec39b0f0a) (w 0x1c7a591c40907fe 0x7ec0fc82cb001a 0x292c57285570a82 0x2a542bd8a6104be))) (q (q (w 0x15ac30d4a4b8a42 0x2c1a593c1d90476 0x2423d435b86b6 0x11e43484b2987d2) (w 0x2a2c5944b2b87ce 0xd6c2e1877f1656 0xd6e290857100ca 0x11144a0c94104e9)) (q (w 0x2bc1ca84ab115a 0x3402e80590596 0x7e43c0841b0822 0x1e64572821d03f6) (w 0x172c17285830b16 0x79c20985bd0b86 0xff41f08403143e 0x1e2c1e98795078e))))) (q (q (q (q (w 0x14841ad842f0aea 0x2a5c302879e85cb 0x1e3c20d800707d2 0xd6c21782e507a2) (w 0x292a172c5210f2a 0x11d454b85bd0bb2 0xd6e29083cb0efe 0x114414481ad0cbd)) (q (w 0x1e4427f878706ce 0xbc40c083970ec2 0x186c15e85bf05de 0x10e43c081db0ad6) (w 0x1e1a1b3c7990f3e 0x2bc1cb84ab06ae 0x15042a38229045e 0x2b942df82cb03f6))) (q (q (w 0x16243cc83670bc6 0xd6c1e88585086a 0x15c1f487810f0a 0x1741228061048e) (w 0x1e2c3ca8007001a 0x8cc54a825f0afa 0xd5e29082e50af6 0x2cac1ad87e70b95)) (q (w 0x2a54290879507ce 0x16242e5435b85ca 0xd9e29083d11652 0x1e7c35d82c11649) (w 0xf2c2bd8a9504be 0x1a92209c5210efe 0x1c3c2cc844f0896 0x128c36189631332)))) (q (q (q (w 0x12540988743098a 0x15ac2de822d08d6 0x183c2c185d50f32 0xd9c23e8a910826) (w 0xfa42a380270062 0xd5c1ad878d14be 0x16bc3c987890f2a 0x1e743c583d30a42)) (q (w 0xd5e1728a950afa 0x9c436d827f015d 0x114c3c8435b84ee 0x2bc39284ab0886) (w 0x16fc2eb8b2086cf 0x874572861b057a 0xd6c33c86b706ce 0x91c02b87810f0a))) (q (q (w 0x1e2c1e9805d048a 0x15ec1198a9504be 0x100c20083fd05ca 0x14841ab8a1f03ce) (w 0x1d0c262871a80af 0x11ac53a80cb0262 0x1e0c38f82c90b86 0x2b9410f81fb03f2)) (q (w 0x15ec54a825f0bae 0x1c7a0fcc5c50a42 0x1c6c3c181ff0736 0x32c0988743098a) (w 0x172c48c846b14ea 0x1a4416d85c503f2 0x100c50f878d00ae 0xf1c1ff83e107ca)))))) (q (q (q (q (q (w 0x1e543ce82e506ae 0xaf408e40578a42 0x249c4bf40cb8b7e 0xaf452e8ae50b16) (w 0x14842e781430b7e 0xf4202bc05713ae 0x2982098c5850aaa 0x175c098856b078a)) (q (w 0x16fc3bf85d30263 0x2a5429f8ae5057a 0x1c03282450482 0x14842a282230f2a) (w 0x1a420fcc05711ae 0x16fc12480d70402 0x7ee2e98abb0b7a 0xb0434882010491))) (q (q (w 0x9062de85bf01ae 0x7ec12085d90261 0x1e5412f857115ca 0x235c29085450446) (w 0x922098c1f900ae 0x9c20ffc1ff0736 0x2fc15d867d14f2 0x190434682fb05ee)) (q (w 0x1e1c18a85eb0e2e 0xd0c3c9877d072a 0x151c2d787810492 0xb3c11981e711ae) (w 0x7fc3c1879d0b8a 0x7e40ef81fb0482 0x7ee29080570a8a 0x7ec13786071215)))) (q (q (q (w 0x77c12085d70f3e 0x7e402b85210a8a 0x154c53e853e83f7 0x11ec2f180090ab2) (w 0x8ec09884930b72 0x235c11181fb15ca 0x7fe29080570a8a 0x35c101c2030d21)) (q (w 0x17c456081fe81af 0x35c2df877f0bc6 0x2b94307823f03f2 0x14842a2822303f6) (w 0x14fa06bc05711ae 0x15141018009058e 0x80e27a862683ff 0x173c0988a8b0ad5))) (q (q (w 0x170c2df80d70f3e 0x8fc0fc823b03fe 0x151411181fb15ca 0x90602b88d70a42) (w 0x1e7c1208aa90b55 0x8fc0ff85c301ae 0x7ec572825b0476 0x151411181f90262)) (q (w 0x35e02b88d70a42 0x175c2df82c1160d 0x1514111858b15ca 0x35c2ba805711ae) (w 0x12d202bc9d70a42 0x13143aa40d7860a 0x130c44241318982 0x1d42098c1310eba))))) (q (q (q (q (w 0x4c4433885b099e 0x1d3c26188468263 0x12c42008a2c83f3 0x7fe479853883f7) (w 0x189c02a843d00e5 0x2b9211dc17d0306 0x1e6a120c2a5053e 0x654511405780ae)) (q (w 0xaf61cd8784848b 0x2c7a172c9111611 0x18343f942f78bae 0x22c3f743058fd2) (w 0xd6e2c4862686af 0x1fcc1b3c6051001 0x100e55b87fa87cb 0x4d2209c08b0321))) (q (q (w 0xd5c0c7444f81ca 0x124e228851a88fb 0x279a24ac08b1309 0x1f6c5858625086a) (w 0x6b449e44ab880a 0x137419a844e89ff 0xf141e584e28aab 0xb961728ad88ae3)) (q (w 0x1a022dcc0110dd5 0x135424f45f18b62 0xe8e1d18708893f 0x1ca22e5c6c10b95) (w 0x26542a5465f879e 0x15560f185548a97 0x2520f5c1c103d5 0x127a049c093000e)))) (q (q (q (w 0xf1420a40958a16 0x127e0d98a1a882b 0x1a06443819b0ef5 0x16fa35dc81111e9) (w 0x29b22f1c77f0bc6 0x148452346c18052 0x114c39f46eb91ae 0x10ac20d470990ae)) (q (w 0x1c7e29886d28e37 0x16a2394c52d079a 0x1e2a3bdc52f0a62 0x1b8c221478187b6) (w 0x150450f856a8fcf 0x22742a488a891eb 0x15cc03282489217 0xecc31149118aea))) (q (q (w 0x153e54e854e9233 0x17ea1dec3d90779 0x115442542ef85de 0x10bc2ca44558e6e) (w 0x2bb42a2493d8aea 0x1f2e3e585ee930b 0x177e2c785df0d89 0x2c0078011039d)) (q (w 0x440e449958a5a 0x1996332868e93cf 0x18da347c5490bd5 0x278a09cc13b0272) (w 0x286e25984b707fe 0x288e2ed84970bf9 0x18b2060c3db0181 0x291e18d84c501e6))))))) (q (q (q (q (q (q (w 0x292e193832d1329 0x2976008800b0395 0x297e42781f10fdd 0x2986152856115fd) (w 0x224c2ff84ab0b59 0x2c2c2d54a6d8bca 0x176c1e8858d14eb 0x224c536855f12d2)) (q (w 0x22ec13a45db8bca 0x22ee45d853894db 0x243c09ec13d0edd 0x72c4e1490f831a) (w 0x44007800b14fb 0x14cc2ee8a8b932a 0x176c14f8a6112d2 0x29f64ca8a7c8bb7))) (q (q (w 0xe242f288931515 0x176e53085db070a 0x1542449c5cf0bf5 0x54409e46ed8dda) (w 0xccc19c8a7c827b 0x9244e14a618bb6 0xccc19c89950686 0x188a53ec26f0bb6)) (q (w 0x29f44088a8b86ee 0xccc530800b0a66 0x29862c185db0672 0x14cc297891915fd) (w 0xce42c18a61001e 0x2bfa48cc5db0666 0x2464008852f0766 0x188c2ed83330672)))) (q (q (q (w 0x160c48c80110a66 0xece2ed83390666 0xccc1d983991411 0x2bfa1d9c5db0672) (w 0x3bc3a845f38be6 0x17cc311491981fe 0xecc1c4829f0bb6 0x7c415943b38b06)) (q (w 0x4400587b88567 0x6a439045db801e 0x15403945f38356 0x1fc2504c18302fa) (w 0x246648c874701e2 0x6760ce81a10e6d 0x1aa22edc87d0bb5 0x7c44b746a98022))) (q (q (w 0x1ffc0f8889a94c3 0x11a404588e894fb 0x2a76045844491d3 0x3fc17d4aa987b6) (w 0x2b660cc8790956f 0x271e14489c71621 0x245c29c85c513e5 0x23244a189df0bd6)) (q (w 0x274e11f89d293e7 0x2b963c8808b1095 0xeaa576c23304e1 0x67c1d44b098512) (w 0x41c0e54b1f8626 0x22c4b74b21820a 0x1a0e341870a964b 0x2ca6299852f0bf1))))) (q (q (q (q (w 0x22b64ec88ad1059 0x110a4ecc2250559 0x1e43c64b2b87b6 0x2cbe2288846965b) (w 0x2cc642d81a70f19 0xdba599c69b1509 0x1f3c385436b86d6 0x1404353436f8b9a)) (q (w 0x132c51a45018a0a 0x1f3e14487d48e17 0x28d618c830f0c71 0x24d256dcadb108d) (w 0x22c4234b3582aa 0xcae1958994966f 0xfa259cc9710759 0xfa650f854515a2))) (q (q (w 0x19fa59dc14d0c55 0x10042d34b3d80de 0x1dfc23d440193ca 0x3ec315477f8b86) (w 0x2d062ab8afe967f 0x167428c857d0405 0x1a5c34c8999126e 0x26ce2e289b28407)) (q (w 0x21625a1c45b10b5 0x211a5a2c8090c1a 0x218a5a3c733142a 0x9742ba4b498b06) (w 0x2d2e24c86248aeb 0x29d25a6c5cf0c49 0x117c3694a75951e 0x14f41f98550969f)))) (q (q (q (w 0x10e41e843f38a72 0x2cea2a8c5ab132e 0x3d459f4b3b8292 0x2d460f283f2967f) (w 0x50a5a9c4cb0a29 0x16341e84b558a42 0x2d6613f827496af 0x2d6e042807f0c69)) (q (w 0x16aa5aec5d50c49 0x24643c64b5f8b06 0x154624b855096c3 0x26125b1c90904e5) (w 0x9942bb49858a42 0x164437a4b6584b6 0x2c6a2c8c5ab0b5a 0x16462c886f588be))) (q (q (w 0x2c6e15382a10cfd 0x2d9e17582e70c45 0x19ac44984090ccd 0x2d342048a7e8ccf) (w 0x2a625b4c66b1126 0xc245194a998a42 0x2dae192844e9467 0x21d24fac9f51065)) (q (w 0x1c6415d4b6d8c06 0x22a427d88768e33 0x270614389c096df 0x16002865102a5) (w 0x9da0a9c2470395 0x24260c786519212 0x1c660e280c30e31 0x28a607f8a291491)))))) (q (q (q (q (q (w 0xdca5b8c4b91299 0x139c50743738cca 0x2dce03c89308ccb 0x26f25b6c60516d9) (w 0x11345104b7587b6 0x2dca1eac3d5097e 0x10340204b73850e 0x1cc4228873896ef)) (q (w 0x182445345e18bc2 0x273a398cb6d10f2 0x138a5b6c31301e6 0x17f42fd84970812) (w 0x2de603883d08bf7 0x1d1a1abc3570f05 0x1d2a1b8c9b706e2 0x1d0a4dbc9b713ba))) (q (q (w 0x2776250891901e6 0x63a56fc23f15bd 0x2df60788b7b8116 0x17f252ec00f14b9) (w 0xb6a5bfc5dd066a 0x13f45084b818b9e 0x2cfc3d9471d8e3a 0x223c3544a1180fe)) (q (w 0xa1c03e86728d53 0x2e162238b5e9707 0x11a2527c289149d 0x28c25c3ca4f13f6) (w 0x11a24fdc46913f6 0x21ca51fc451147e 0x24125c4c775027e 0x1a9a5c5c4691272)))) (q (q (q (w 0x1462281c5070a06 0x18e25c6c937170a 0x2e3e1d486a706d2 0x2caa5c8c8f91579) (w 0x21e24a0c1f11282 0x149c2f44b938c0e 0x8742d4452b8a56 0x216407f87f2972b)) (q (w 0x18ac10c8630972f 0x254e4a98ab68433 0xeb2332c4ed0cc9 0x145a5ccc1a712a6) (w 0x2cd2330c6610cca 0x111c056466582ae 0x2e6e037817e966b 0x1fa25cec04f0009))) (q (q (w 0xe3c5cd4b9f82a2 0x2e8e072812a9743 0x2e96072838d02f9 0x2d3a5c9c60d1725) (w 0xf425a7cb5f0b06 0x160c53a4095812a 0x2bda5d3c77b14eb 0x1ee25d4c58b071e)) (q (w 0x4ca5d5c15702aa 0x1a1c17e4bad805e 0x2d4e2268b528d0f 0x2ebe19a85d30bf9) (w 0x3064c189630181 0x2ec618a84c10bdd 0x2ece24b849d0259 0x2ed6451860510e5))))) (q (q (q (q (w 0x19fa5dbc7db02f5 0xc5442a437986f2 0x2a7c50e4bb98fde 0xe3c1c686ba943b) (w 0x1dae0d6876a9777 0x1ef4445883f1295 0x2ef613280aa9297 0x129a5dfc9330ed1)) (q (w 0x22ba1dec4a5077a 0x66c3b448af8a9a 0x2f0e12d8a5c9783 0x66c4874bc58452) (w 0x21243c7876f0116 0x1a3c40c4bc79016 0x2652347c813102a 0x2af25e4c389070a))) (q (q (w 0x1c8a5e5c4fd128a 0x1dfa5e6c19b034a 0x1a043cf477f8b72 0x2f344bb87248d03) (w 0x201c045878492ef 0x251e5c98946979b 0x1f225e7c4511795 0x229a5e8c6bb0c0e)) (q (w 0x205a453c60b0c0e 0x229e453881b0c06 0x21c25e9c6050e69 0x2f4c39f4bd58c0a) (w 0x65e0cb877097a7 0x189238ec19b0e39 0x6cc41645fb8bf6 0x183440b4bd78eb2)))) (q (q (q (w 0x6843a548178c12 0x182c43a4bd9834e 0x1d0a5edc8171016 0x1d225eec1a70366) (w 0x1d6a5efc7530c1a 0x19823adc7530c12 0x1dfa330c0f10986 0x1eda3bfc011132a)) (q (w 0x2f86008800f0016 0x2f8e0d0819b0e81 0x2f8c3a181a90ec1 0x2f961ed889897c7) (w 0x2f9e3a784cf10a9 0x2f825e7c08b179d 0x133c40c4be190de 0x1d040d8872297d3))) (q (q (w 0x2fa43a445f38be6 0x6940d887428e47 0x1c940d087208e83 0x1f439a47258e82) (w 0xa2c13a47419092 0x1d0643987350e82 0x2fa63ac81a90ee9 0x2fae0dd829d076d)) (q (w 0x2fb61c3838317c1 0x138a4bec5b912f9 0x224c3358a890aca 0xbb61ed82ec9513) (w 0xbb25f7c5831221 0xed40c142ed8116 0xed61c3806b04da 0x8c25f5c38717d5)))))))) (q (q (q (q (q (q (q (w 0x1ac0c04bf18ac2 0x6061da8061070e 0x11ca1dac3cb09c9 0x114c39d43cb870e) (w 0xd7c0be447390a6 0xdd40dd83b689cb 0x1b342298afc97e7 0x2fd6123857a95fb)) (q (w 0x279a5fbc91b1615 0x21224f3c00f0016 0x62c0458bcd02a2 0xe243b24bf9831e) (w 0x201c30688488ecb 0x1de25fec45117f7 0x21544508877179e 0x152e2e7854a979f))) (q (q (w 0xaba57dcafb1015 0xf2c1db4bff84ca 0x4fc4054c018372 0x167a602c7671807) (w 0x301e2a4845b0516 0x21a2490c92104e5 0x6e41db4c098c06 0x130c4314c0b86ea)) (q (w 0x9bc4564c0d8eb2 0x277617a89dc915b 0x264a5ddc3811775 0x149c2a749938ef6) (w 0x177e0ef85de8a9f 0x16425b9c1a316e5 0x14ac352459183c2 0x15463bd85508d4b)))) (q (q (q (w 0xb622c8c2a10b21 0x66c5e542d9835a 0x303e22984409797 0x21ca12fc25f14b9) (w 0x21c439a8877180e 0x1e063c08796980f 0x3046396860d0e69 0x2caa078c0f11449)) (q (w 0x13044064a25927e 0x65c3c848099012 0x20320cbc9770e6e 0x1dc23e5c8190f96) (w 0xf4c5314977832a 0x204c306887094c7 0x14c42dc85be9827 0x30563b28623132a))) (q (q (w 0x228443184c11101 0x30664048818982f 0x295260dc1a513f1 0x72c49e4c1d87a6) (w 0x307e191899c927b 0x2f665ec8bdd0f0d 0x2cc0578069037d 0x6c60d8872e97bb)) (q (w 0x308640181b30e91 0x207a611c39b128d 0x18444a64c2595e2 0x129c5a246118c26) (w 0x207a613c0eb0212 0x195c0c74c2988a2 0xa24228808b1226 0x110c4c189129857))))) (q (q (q (q (w 0x2122616c4510116 0x1144429c8530c12 0x200c3068822985f 0x2c1c6158bfa9863) (w 0xb141cb80eb1862 0x27ac2cf4c2b8736 0x15241448bfd13d7 0x2c1c6168bfa97fb)) (q (w 0x13045a284b507a6 0x304c1448bfd0972 0x30ac16283971862 0x69c5834bfd8736) (w 0x6c43a54c2b9862 0xe5c6158bfc8363 0x18343db4bfd8736 0x6dc09547b78f52))) (q (q (w 0x2f043c34c2d81c2 0x205430688729783 0x2ff461ac39b1867 0x30de045885097fb) (w 0x2fea61cc03d001d 0x1b344b184a707b6 0x11d42e04c3b9826 0x30fe0db8178987b)) (q (w 0x2f040d681a70ec1 0x2f060d386908ec3 0x310640f81a70f15 0x310e41581a70f2d) (w 0x2ff25e0cbc10f59 0xfc0564bfd873e 0x18341cd8818988b 0x21da5fecbfd10ee)))) (q (q (q (w 0x1e72623c8190c1a 0x13e43534c49834e 0x313601e80ae9897 0x18ac38388af0f65) (w 0x1e9c15e80fd01ee 0x2a0a295c52b100a 0x1c9c1e84707863e 0x270c12e85de8e4f)) (q (w 0x270c2f145df97de 0x73c0e581d7039a 0x313e216841a915f 0x2fea40bc39b102d) (w 0x24a40f284470d62 0x17a431a85470dba 0x30ec46480fd01ee 0x171427a85170d9e))) (q (q (w 0x304c30486230c4e 0x18343d38805101e 0x1ac602289470b06 0x3dc1d486350e0d) (w 0x1b5c61d869b01fa 0x1c1e0228517129a 0x18d438b8a830e25 0xc7c07e80f70a56)) (q (w 0x13b427c8a1d141e 0x1c1c27a84e709ee 0x181402286b106be 0x20144078c130c12) (w 0xb1430682bd0f4e 0x2bfa07ec947073e 0xc242a383070412 0x1b3c46485ed0bd2)))))) (q (q (q (q (q (w 0x189c2e284f50a2e 0xc1a295c5830c46 0x264c358c223045a 0xcaa389c58315fe) (w 0x9841838bef16ce 0x40c29587130412 0x2f7c07e87b7058e 0xe5c6188b450cc2)) (q (w 0x251c15e839f0b06 0x2fda07ec60d17fa 0x151c5ef89290212 0x23242f685e90646) (w 0x171427a85170d9e 0x251c2c186230c4e 0x117c04a8390857b 0x2a3c60881db03b2))) (q (q (w 0x9fc14385ab1326 0x30c424f894d17be 0x2561af89470b06 0x82618382090e25) (w 0x2f7c58a832b8212 0xe3c184832317de 0x13d457d89cb143a 0x3f415e835f012a)) (q (w 0x183440883971862 0x2ff44a3839f058a 0x12d448f840081fb 0x306439181098212) (w 0x20442c180fd0972 0x183440b839b128e 0xe6c5ed40fd97fa 0x1fc07b89b08803)))) (q (q (q (w 0x24840c58321010a 0x9fc34d88f9075a 0x29fc28b8a8f0dae 0xd84313876f09ea) (w 0xd1c1a4836506c6 0x1ed4436883906be 0x13d450e40f790de 0x1ac2295c323093e)) (q (w 0x2bfc4c982c70206 0x2534383827f0f6e 0x2c1c1cf82c50b06 0x251c2958bdf168a) (w 0x2574613410397fa 0x2fec5fc83db0cb6 0x1ac65a28b0701d6 0x1c1e4e1825d17dd))) (q (q (w 0x1c1c58a86b10411 0x272c3138a1d0612 0x14ac5ef810309ea 0xe5c4118b4501ee) (w 0x21c43da886d1072 0xe7c16285831016 0x3de5fe8947160e 0x2f7c58a83090655)) (q (w 0x13d429589cb143a 0xaf404a835f0e0e 0x21bc1cb882301ee 0x2ff44a3839f058a) (w 0x2be40848b44812b 0x160c04a84b90982 0x21bc200839b128e 0x20ba04acbfd01fa))))) (q (q (q (q (w 0x2c7436b40f78c12 0x40e24b8a2c81fb 0x4260da81b30e41 0x20ca07bc0f71045) (w 0xe6c61542098c0a 0x143a04ac095072e 0x69c41442bd8ec6 0x175461e432b8f2a)) (q (w 0xb1c23c85c28803 0x14bc29885a6858f 0x2414144894e8a57 0x1ac64ee8b608a5f) (w 0x18aa389c1f1122d 0x22620a0c141028a 0x24f20a2c7fb0e26 0x74c47a41d583aa))) (q (q (w 0x73c0ea41c98392 0x2cc131807483ab 0x5143f04263815a 0x1c862a987a08e27) (w 0x1faa391c9b70fd5 0x1e1c3f2882b14c2 0xb401484b48ec7 0x1d540ce87908fc3)) (q (w 0x3104425419d8e4a 0x1e3c0d388228e4b 0x1e3c0cc876e902f 0x26de5658822927b) (w 0x143a38fc52d0e3d 0x14624eec3c5078e 0x1f6229807d15fa 0x4243aa81af0e6d)))) (q (q (q (w 0x6be40b886a8213 0x1afc29084390579 0x114c4a28a14857b 0xa9c1508be08e6f) (w 0x1c36219870c928b 0x283e219843913c9 0x1c3250ec3990589 0xb2a541c42d16ca)) (q (w 0x7b417d4acb88f2 0x2ca44f641ed8632 0x68407788e893db 0x16fc1998aca95f3) (w 0xca619485fd0b7a 0x21ca565c2490aed 0x1e7a57dc84908a2 0xf8c4864afd834e))) (q (q (w 0x209456c8770962b 0x33c2e147618ec2 0x4b2067c4b3158a 0x2a3a562c0e1020a) (w 0x2a5c2884ad98b06 0x2c7635f85210872 0x1f325b0c60d10d5 0xdc50547cd878a)) (q (w 0x12d448783eb00ee 0x1b5c13f80eb11f2 0x11a42a48a3f0dee 0x1d4c393887308a2) (w 0x4f439b849f1822 0x1dbc438878f06ca 0x183442488771046 0x124428883cd0866))))))) (q (q (q (q (q (q (w 0x13d458e87cd145a 0x127e5b08b930686 0x1b5c0758a2b0fe5 0xad425a81e701ae) (w 0x16fc1f08a1f08d2 0x18744248a7f10e6 0x148430685310b06 0x35e5c984f50d7e)) (q (w 0x1e62393c60d10dd 0x3042487c78b08a2 0x3ac4a2893100f6 0x9fc25a835f071a) (w 0x22e456c8a8d07da 0x18c2546c8490b06 0xd2459d83a9063e 0xf7425a80eb0dee))) (q (q (w 0x1b4c28e8a5507a6 0xa3c14685990afa 0x28fc34d88b31332 0x152436b86cd0da2) (w 0x2a34439845108d2 0x21dc41188710f1e 0x20e443687b51092 0x13d43938a7f0c1a)) (q (w 0x35c5c9850d0686 0x1f0a06bcb61093e 0x76c1c8410b8216 0x283c2488510893f) (w 0x4240d84599945a 0x89411382a7026a 0xe340ba838f132a 0xf4445c8ad907da)))) (q (q (q (w 0x64c2c186d30e3e 0x113a0bac50b0a1a 0x88c18085b9007e 0x16fc1728bd911ae) (w 0xf842a2858b0c3a 0xf240c986bf0a42 0x2d8430688168363 0x173c52d40d781ae)) (q (w 0xb9c4d083908603 0xd0c3e681f313b6 0x12443358b290b9e 0x220422a8a688e4f) (w 0xd241d447c3904a 0x11a437b86d70d36 0x208c439878f08a2 0xc245b0860d1092))) (q (q (w 0x2ea44ca4a5b81d6 0x2f6419a832f0286 0x157c5678a5b16c2 0xc040fd872714fe) (w 0x280c594866b09ea 0x2e4c06b85cf0bf2 0x241431e827a81af 0x1f34394859883f7)) (q (w 0x14fa13dc5830d7e 0xf8450f84b5005e 0x240c3a0432f8a42 0x28f45e34599980e) (w 0x1dbc43984510f1e 0x9ec306884910d6 0x35c1cc82c509ea 0xf4213dc3431726))))) (q (q (q (q (w 0x160c38f83ed1172 0x7742998c148e4f 0x1f9c52a41dd83c6 0x1e3c438808b08a2) (w 0x212443b886b10e6 0x33c1e9851d0c1a 0x1c9c1a182c50962 0xe2c0ee83d1065e)) (q (w 0xe6413d850d0a16 0x28c2067cb9301ae 0x188c459857d0df6 0x78e28e85b50a72) (w 0x1d061658925089d 0x1d042df861d07d9 0x16640dc803f03c6 0x2be40f885490ea6))) (q (q (w 0x21cc3c787f310e2 0x1834424887710d6 0xf4419780cf08f2 0x142c1c5872703ba) (w 0xb1427a827b0a1a 0xd0c5c980d70732 0x2652067c0d7072e 0x280c19483330eca)) (q (w 0x35c06785cf0cd6 0x207a067cb930686 0x2c7450740d78ed6 0x254428881dd8f9a) (w 0x2e4c06784970686 0xca638f896484f7 0x33c5c9827b0a1a 0xfb61cf87f284f7)))) (q (q (q (w 0xb1434d83a9062a 0x29c428b82890dae 0x1dbc43981ad06ca 0x183443b882310d6) (w 0x9ec06784b909ea 0x237c591887086cb 0x11444db87530646 0x21ac4398a7f11b2)) (q (w 0x21bc42488771046 0x9ec1b2850d0c1a 0x77213dc0cf1726 0x2a021b2c9650a1a) (w 0x2c742888871083a 0x26643da886d0c1e 0x145436788c90da2 0x21ac27a884908a2))) (q (q (w 0x23944df8a068b33 0x29fc59188710a92 0x1b3c46485990716 0xd9443984510a2a) (w 0x21bc424887710d6 0x2e4c27a827b0c1a 0x9ee06784970972 0x145406b845117ad)) (q (w 0x10cc2a840d78a2e 0x6a44a6827f0a22 0x21ac27a84b90ede 0x173c24b81f306be) (w 0x9ec26d87531726 0xfb22ccc823019e 0x1a6c1628a850626 0x253443986d70512)))))) (q (q (q (q (q (w 0x12e4411859901ae 0x1d4c3b781a906be 0x7cc306886b09b6 0x13d45c985cf092e) (w 0x58a1f6c0cf04f6 0x13406e83dd0282 0x1bc437986ab0cc6 0x28c451f82551156)) (q (w 0x19544c189990a8e 0x1b5c36686d11126 0x1144234820d0672 0x1d941c2887317c2) (w 0x21c40d483ed0766 0x212443587530ede 0x183441c886d0f6a 0x14440f9841d06be))) (q (q (w 0x125c30784f5163a 0x9ec26d8b930b9e 0x1c7c53f4141819e 0x135c0a083dd8a1a) (w 0x33e5c980cf04f6 0x1e743ff813f0489 0x1fea0a0c75d0ef2 0x2602122c7590626)) (q (w 0x114c3d1427b83e2 0x20340d3878487db 0x3ec00245999006 0x5540e7461d81ea) (w 0x20941d187c28e3f 0xf9c10085448747 0x6cc5508a388403 0x207c42887ef0e9e)))) (q (q (q (w 0x55c38f45459096 0x1d061448a3e8e3f 0x302a1f6c1a507d9 0x1244081475d866e) (w 0x10e4216897a8207 0x1de61ce89468ed7 0x143a3d1c31513e5 0xaf44ee8103141e)) (q (w 0x242c0d38a3e8fcf 0x20cc443879f0512 0x13d43028bb510ae 0x1de416287e7057a) (w 0x143a3bcc947072a 0xf3e3bc83cd079e 0x1c342bb827f15d9 0x22ec3bcc42d0872))) (q (q (w 0x181444e880103e2 0x169c2b985470a3a 0xb1421684390866 0x1fea3f3c50f0ed6) (w 0x27b2481c89903e2 0x11a24a8ca2d0b6a 0x9c433c893715fa 0x215c4a885790466)) (q (w 0xc4c5c545798512 0x136c2bc49518366 0x20040f889510ebe 0x215c419889d110e) (w 0x13d43f38605176a 0xb142168439079e 0x40c28789470ed6 0x251a1e7c9dd057a))))) (q (q (q (q (w 0xf3e61183cf072a 0x19d428e8547157d 0x10cc3bc85730b4e 0x26022bcc42d0872) (w 0x205c0458b870c2e 0x185e41182890f1e 0x7c430b857910e5 0x202c27a876b0fae)) (q (w 0x15e4081850e8af3 0x277415e886b10e2 0x1fcc06788791092 0xf3c4058395079e) (w 0x33c405839b019e 0xc4c59942bd879e 0x7cc3a486d706be 0x12e424b84db0a2e))) (q (q (w 0x20343b381ad09ea 0x132c34d8b8e879f 0x1b5c146828f098e 0x15242348a3f0f96) (w 0x13d420e81dd102a 0x203c40387a71022 0x1d9c0d68819100a 0xaf458e8813101a)) (q (w 0x40c288450f819e 0xaf43e68b1d0a1e 0x20643f48803062a 0x151c4fd450f819e) (w 0x15f40d888d7102a 0x1afc59183e1150e 0x204453f880709ea 0x1bf20d8c2bd019e)))) (q (q (w 0x1524144859f0f46 0xe8414c8bba8af3 0xdca30bc72715b2 0xea435fc68f05be) (w 0xa34147869b1192 0x11a451f86d70d9e 0x69c30b88150a92 0x201c3d3860f0f0a)) (q (w 0x1fa44018315101e 0x13d440981611032 0x14344088a7f0a16 0x203428781b1057a) (w 0x50f819e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,6775144348107096136484854834585618),(33,70427603630808318149271692),(38,100957481194278136622710854),(43,15503081502),(46,15167774859),(62,29319845682389375690997777),(73,11678122127),(74,9150620989088540336225),(96,562165413741641321675455296180960576946210),(99,8117414157133615882380),(101,1121530463943147701),(103,133605495595067),(107,871582330290336960695197466712),(109,703177750965524787600633831443),(116,121508719665298),(120,86441406101644783734988825),(123,16241918016),(126,1589867979603378208),(129,1035949424760234184),(132,83572547919905),(133,972895730502393991),(142,1121530463943147702),(152,136353804386393),(156,123615100178952994481725446),(158,85765866643483),(160,86447346507247450219020379),(161,1139547611231699126),(162,6288141257870824601636739226157103),(169,102815814008966),(173,12483526811),(174,7822338331537795268742),(178,212523165492200682788326650029407069528578917757329434),(186,42041764588985551893544737552772898849),(192,584374196584054767858239045771),(196,240188175866838093827227697166),(203,10470162465),(206,10201727009),(215,12885639201),(216,5030639290388327471957419238858849),(228,74962256293718157952106630),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,1135039057291722886),(235,99515601338502),(238,5132063721434494065049480413683868),(241,344406135228991139393765127051661093232678),(242,23757471843),(245,2089335797133173826439968242941962),(246,11437526317883373985814),(249,1139544860371943580),(252,963853889651286094),(253,3894502450994833706587220494114848),(255,1914087023150120998),(256,1040455773166362759),(257,794833976715789493584905240608),(258,819750800968704134),(259,1035929631336022183),(260,138551350747200),(261,1035927981531652230),(268,16616688727486171559200521059907477510),(283,1342104577746755594),(285,626464157735231702525732356240),(288,1085473625149415454),(290,8855256894083166642233),(292,837765199746654346),(297,819708462857895969),(303,1067478468093370536),(305,515044717463179285298995609736),(309,12322934001327489499150),(317,255035295351214087569393582094),(344,1080969475564880016),(345,31435871654542306642878486),(349,11289920815357093109778),(350,138554774364375),(354,1425454),(355,1094498968694874259),(357,837769598330101906),(358,1103514961828012178),(364,4612122915974116999197),(365,1099011914909532372),(370,12886081569),(374,255042247670909137507758366745),(375,1121523863249158325),(379,1139544311152943261),(384,1139547611231740089),(385,9187573055923462799534),(386,12483739702),(404,139104395927756),(405,125906967076897),(407,73450766910246506678632622),(427,100059182391311),(429,139102986543292),(434,626472622245421638799985418455),(435,138550679658550),(437,123617277192009961460531234),(439,20605407258874308076646580062158987298),(440,1116992773347090489),(441,2515266397298923014271456770277404),(444,64684505060910222651138134),(465,39881241688803720646914647126614343712),(473,139104932995265),(474,1117012018358452376),(478,465523393786755840861655188370248951742470),(481,14794739153262386675778),(485,8412584596254762442891),(487,344407132494813708912009607040960177848375),(490,3579060206902842753046),(494,139103053611165),(495,12027736550504451858438),(498,16912924726),(500,1040455773099180175),(502,3579082724901046706193),(505,891425031574052344718489354278),(512,1139544310817661106),(513,1080963972637270070),(521,10551893420373029634070),(522,1139543762806636745),(523,1486237360156401674),(531,106695673542787255820214286),(535,15168282794),(551,65288783476248604570755208),(554,79172421288017),(558,2028478670243140771177216585777168),(562,114912589840528),(563,16107839632),(564,12987016787981905813536),(566,1040450275608019079),(569,1089950282312065105),(574,86444910960509036817276950),(579,133606166577322),(585,12987016787981637378080),(586,279803768576604378913216659487),(591,7084401006900166336668),(597,1139536064614637756),(622,1121521666105114777),(626,8117288054694580748349),(639,29319845686888028388589597),(640,123315045737123898500644930),(641,123314123386407213708361757),(644,788210208870621214),(647,74962366929140559709159606),(649,1121529913381937353),(655,4316799350066922192914),(657,16242229475),(658,15838961803),(661,16175112400),(663,34154552733070276633559054),(671,8523413684433464967302),(674,594269254011623474709043724335),(677,76473745663680668939780263),(679,297137347494716228791800496162),(680,1085489020795486384),(682,75263159357832243644145800),(691,1080992019110232232),(692,9150634525731381903510),(693,1117024664621220008),(696,119311374590104),(698,129757540229293),(700,4928925149332817768761874012561446),(703,13097638680886774136866),(704,500916249596007452038377671161135122415682),(712,1121528812594897041),(714,1135039063399170220),(716,105565598990369),(720,15906709713),(732,1026919683100868776),(739,13872496542212319518776),(740,55497297287835200326191574136708972610),(741,9298276039463033012434),(742,13724936101522781667380),(749,98967590600800),(751,76473708765689471380701358),(752,131951059804241),(753,9298276039463032750258),(760,1819518576525467666),(761,702645114417979425),(763,131957033476281),(765,76473745668169972097417368),(776,37783248837967956473675808),(781,8560329705972183711912),(782,14955153735231813122057846981862285322),(788,53199119357155448965939336),(789,14351864145614343323654),(790,36573843362457421347078166),(791,14499438098204019736582),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,64680778336666088972140558),(798,3023169),(799,3514655),(800,3547439),(802,3514641),(803,3318037),(805,3449113),(806,3514649),(807,3547417),(808,1292558934397468686),(809,3416349),(810,3547421),(811,3383583),(815,9335174029561080512725),(816,3579078225696647274521),(817,14647165183078376472610),(818,7896048723000072126550),(819,76473745663680668939780273),(820,3187015),(821,1139547611231617208),(822,3186987),(825,19647258394225192691040270),(827,3481903),(829,34155991687194967395319822),(830,3186995),(831,963869287847886934),(832,138548935098401),(833,3055923),(834,3383607),(835,16624574905800796888285198),(838,3547447),(839,931005871798895159290219675704),(840,80273610948638),(845,3547457),(846,3252579),(847,36574286156377732552261664),(848,14647165200672710262850),(849,3252585),(850,62476231120297846563851675032787419202),(851,15052993570294320398402),(852,1089970077414260850),(853,3187019),(856,963870386016411671),(858,132506722082961),(859,3514703),(861,837768498281513018),(862,62871706699349633019265160),(863,281379259157627926092768140398049644469248166937772060),(864,118211594018951),(866,1139544862318100653),(869,1080944184179867760),(873,15839543500),(874,702641815480746012),(876,3579064710499651502097),(877,9664061455),(880,2941281),(881,2941263),(882,1400676115538296870),(885,1094502268303753416),(886,2434166482744992868098160277864488),(890,1085492868750647441),(891,29319845686869884500394006),(892,11806208973589243494429),(895,1139547611231781084),(896,74962367014717751138255046),(899,9335137993064728445102),(900,1134986279256858705),(901,12987052816778052313120),(902,132505983885488),(904,1121521666105204940),(905,6288141257870824840332470433357874),(908,282270278373146871828672757766),(909,14027415690),(910,29319808829440772280672285),(911,1022419930287661190),(912,9187564043226314383574),(913,9150449851754151936057),(914,12885540897),(915,76473524293730840067276988),(916,229),(920,2064626),(923,29319845682366284873023505),(928,279805884528888647386187292704),(930,76473745663678468708729019),(941,16241590296),(942,7121285482350571135129),(944,12886179873),(945,569510453225519528251844984854),(946,139104597057709),(957,16175112368),(959,8966144558197707735208),(960,126449676247070),(976,1044962122311344342),(977,1042418959786412277015595376678),(980,837749804301860922),(982,864771402066083904),(985,14315123807345938333762),(987,102264380407942),(988,80273610948704),(989,1445722008624758840),(991,24181431311140196295327758),(993,594269252609454754521879543840),(996,1135006073687965820),(997,614074478373497843486298669088),(998,14832705692),(999,7895990152011029422129),(1001,16926990841650492131713038),(1004,10551929453568162258958),(1005,125359158403281),(1006,1139547611097038878),(1007,819750800968704143),(1008,118761685377159),(1009,1026942225639629000),(1010,105557411618831),(1028,963872582959571002),(1035,105559626563617),(1065,1982542),(1097,1139547611231748280),(1099,1589797059895279630),(1107,16913416378),(1109,1639378441399271468),(1110,1080969473349263407),(1111,9150679567770338803846),(1112,1026940026280878284),(1113,3383655),(1114,2629919),(1115,1445673074652561430),(1116,1139543211306008777),(1117,1364647868610920486),(1118,1117019159009239136),(1119,69518842983037269615321177),(1120,1441255788969918496),(1121,1950094376537817120),(1122,2941215),(1123,1292568830941724704),(1124,3449209),(1125,1445722007819452472),(1126,1445722008624889912),(1127,36574286156377732283760672),(1128,3088753),(1129,837722313356206107),(1130,1117012018828288152),(1131,133606233923782),(1132,1026940026482163865),(1133,3383599),(1134,16616688715106468934918845048620662790),(1135,299615645461932312132019552281),(1136,36574286124865180886564896),(1137,12986944725439260139551),(1138,13872496542763753201752),(1139,1292586425275514912),(1140,279803768724178316658479456278),(1141,139102986395821),(1142,1896081971361808440),(1143,132506990280809),(1144,36573843430029008950460454),(1145,3481959),(1146,9150666051479267508390),(1147,1139547609687875765),(1148,3547423),(1149,1121529912375042229),(1150,307042076661049923723839471650),(1151,11142297321521979711530),(1152,9335147008512400974026),(1153,8855473083357954695207),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,14206428078128464511811598),(1157,9298276032309361516649),(1158,8412683683694915035271),(1159,131947905556510),(1160,1062973769357050028),(1161,1020099166546597742856454406176),(1162,1094477525801844870),(1163,11437526296992653131814),(1164,963870386016215063),(1165,118211527385238),(1166,1139540462862180509),(1167,126457864577158),(1168,14508844018487257410519054),(1169,10551974489564368805902),(1170,837771247731761298),(1171,139104596893867),(1172,139104396050640),(1173,29319698112917294823981070),(1174,1121523864993988761),(1175,1139547611231568050),(1176,19647258394216945615552526),(1177,851266649557827642),(1178,963850593868234838),(1179,3514721),(1180,2892097),(1181,1445708812874547232),(1182,85767947296801),(1183,3481935),(1184,255041945181199821217651351566),(1185,3449143),(1186,1085466478122246234),(1187,2064570),(1188,1134987379708313724),(1189,594245071879327059109264850984),(1190,29319845722916825407553568),(1191,1445681871819423758),(1193,11843201539279130247199),(1194,19647073926779507122053142),(1195,2810167),(1196,1292563883072208918),(1197,16980418780),(1198,3449175),(1199,2810143),(1200,26599578080272879938953242),(1201,3383639),(1202,1139543212178481356),(1203,2547999),(1204,139104597450940),(1205,1292563332980850710),(1206,1891538234929102862),(1207,14508844000472858901004302),(1208,9150548936445525671993),(1209,1117010367546597430),(1210,2892119),(1211,702614320642777113),(1212,16980418748),(1214,626472924476817994559859818664),(1215,133606502359210),(1216,19647258394225192422604814),(1217,3383631),(1218,1094501717406695558),(1219,1139547611231748312),(1220,2744607),(1221,1139543210634641553),(1222,2941271),(1223,13208413754460270542886),(1224,19647110820264355939139598),(1225,9150670557827942449320),(1226,124806650757288),(1227,132505715417264),(1228,3481969),(1229,1914091971019407408),(1230,299615645461891771489036132384),(1231,139104395927753),(1232,13557538989),(1233,1589806406348177440),(1234,11806208971939372072977),(1235,34156139369260888915304480),(1236,1116998273120780461),(1237,1035927975893524519),(1238,65289669010057027776749704),(1239,2028448957264014187361744988487686),(1240,2028404384168011861222355525255174),(1241,1693488165703065656),(1242,13872496542762679066649),(1244,1139544311555645621),(1245,13872496542762075086873),(1246,13208332681418425950255),(1248,96718529974000387191210001),(1249,139104396001450),(1250,136354006221005),(1251,299615645646426766220542205984),(1252,851282596369686674),(1253,139104597450972),(1254,864757652734271518),(1255,19647258430258388293386262),(1256,11437445227251558137903),(1257,139103389049005),(1258,1612416766616289350),(1259,2064414),(1260,8855301948225745174700),(1261,1026942225236975816),(1263,3449191),(1264,118211594215559),(1265,1026942225639637192),(1266,74962293209726508034818248),(1267,1026919682631073959),(1268,7084401006900703273116),(1269,34155991763778153507848224),(1270,9187577558973267247304),(1271,58337054090517623562469515),(1272,1049464071731683532),(1274,16913006656),(1275,1121523315305160857),(1276,12987016787981636993041),(1277,34156139369260889183739936),(1278,596758433233301074223644999712),(1279,12986944727638752886809),(1280,1121530462063894697),(1281,136905573990569),(1282,118211594494102),(1284,544755279439118145865691332752),(1285,8154384215269987958920),(1286,1292581477406097430),(1288,136126905203972540194504757103782497804303),(1289,10551929440923711389721),(1290,10551893412126692425745),(1291,134156727935186),(1292,16926990841650492131688462),(1293,8412710711340798935190),(1294,1581102),(1295,127008761258150),(1296,29319698144468883111936022),(1297,1139547609755197624),(1298,15680196381248863199246),(1299,29319698112943136233275424),(1300,26296202859679909463449626),(1301,1950088878576943126),(1302,1035946675981140168),(1303,29319698112917294823981078),(1304,13577312604388730871887),(1305,1589872377649922080),(1306,123617129618052973334986786),(1307,1067478470241165512),(1308,96718234826095207838384153),(1309,1121529911972421813),(1311,34155991763780352463994912),(1312,55616491349509745386070151),(1313,1292568831210225696),(1314,74961333870937287085834423),(1315,4464580488031405129753),(1316,10551929453568162258970),(1317,1121521114201645228),(1318,1139544312226742453),(1319,111225344855148633803726895),(1320,72846340947973834312122568),(1321,2515308503280075497729613917339700),(1323,1121523315976634537),(1324,1139544860908806301),(1326,1026919682631098536),(1327,1035927975088218151),(1328,255032272593907155633241767950),(1329,118761684787223),(1330,544759208448090440205664985228),(1331,139104396001484),(1332,34155991687204313848217632),(1333,139104395952309),(1334,1616818657659502606),(1335,129757540491469),(1337,931005870027791519697861410912),(1338,1139543212178243760),(1339,123615100291544634567647238),(1340,117269494144196338226946082),(1341,827042477460455760500823244872),(1342,9150620988537844391975),(1343,1139536064882999453),(1345,132505983885485),(1348,626472924476808980763803721880),(1349,1139544861982597307),(1351,132506990485680),(1352,133606166700245),(1353,76171477315283916290687186),(1354,133606502359242),(1355,1139544311555875029),(1356,1139544311891157173),(1357,118207567044679),(1358,12322780866295170981919),(1359,139104395952245),(1361,29319845722916825407619104),(1362,119311374639250),(1363,851282595832750218),(1364,100949106358957323512569887),(1365,139104395952316),(1366,1135043461982617789),(1367,1044962122311000233),(1368,132505111470256),(1369,76472675500278829288685715),(1370,139102986313901),(1371,11437373169657520111647),(1372,1035927976296177703),(1373,1121529913046163637),(1374,10551947455322220896270),(1376,972895730300936330),(1377,571996609764109550677930729494),(1378,65289927079803932852248712),(1379,1035946125889290374),(1380,16616688737389691836617105506075492358),(1381,8707773032181896937610),(1382,8523422700980582056135),(1383,128107534688406),(1384,127008760782983),(1385,1040450275608436886),(1386,12617969311018801094687),(1387,62871706577752443885592712),(1388,139104395796656),(1389,117653515919375),(1390,83569394008097),(1391,132506319282349),(1392,62871226962395530910769183),(1393,26296202859679909463449614),(1394,6442835983),(1395,864790096045736000),(1396,9298276039463032791218),(1397,36574286124867380446691360),(1399,133606166544550),(1400,8486466149785069477952),(1401,133606233923750),(1402,121510397894802),(1403,1139547611231781052),(1404,279803768724178321057532600345),(1405,131947905630289),(1407,139104396050608),(1408,8966153565944704819334),(1409,819711762869313590),(1410,435806883542358030672054009992),(1411,1523742),(1412,11806425149670160719904),(1413,9335115476167445512380),(1414,132504708554922),(1415,13577348635934797389872),(1416,111225640025577860217970735),(1417,1085466478122246174),(1418,8412683683695116361863),(1419,1982494),(1420,1139547610761617589),(1421,8892294512816187121750),(1422,9335147003014909976732),(1423,11806208974138932191257),(1424,968367938397724810),(1425,133606166700233),(1426,23878056036510077672480790),(1427,614090803558139179633424572587),(1428,16711983320),(1429,12322888959833724805134),(1430,963817602411536399),(1431,963832449174519889),(1432,117653516066849),(1434,5903611203607747166289),(1435,963817602411651087),(1436,6490985156112635803088851235635232),(1438,64684172933940255078326358),(1439,117570471175457090184601610),(1440,1139543212379472041),(1441,963832448436281361),(1442,14362820694),(1443,86446091957475161168666650),(1444,1139541012214841430),(1445,1139531666568159420),(1446,1139547611231649980),(1447,1139543212043927697),(1448,7302553929377092452842147573727270),(1449,12987052816778924777545),(1450,1139547611231740086),(1451,9335137999114659856584),(1452,1360184397399375886),(1453,122406174417886809864421391),(1454,1139544311153205436),(1455,139104395854000),(1456,786491),(1457,1292559484488859662),(1458,13557440685),(1459,139104060121269),(1460,76473745663674069051441309),(1461,65288746582760457151651976),(1462,26296534923593984359268377),(1463,1135043453593067613),(1464,65587804796810836253736992),(1465,2398346971400487747601),(1466,108202661326189092844003375),(1467,1049431081818857606),(1468,8412670170694258139277),(1469,10551893420373096783894),(1470,86441406191725022686732313),(1471,1139547609419391129),(1472,9335174031210079502548),(1473,23878683284360327426474001),(1474,139104395591761),(1475,279807093454708262015361998880),(1476,1080949679992332315),(1477,279803768724178326555694850080),(1478,129666629291634549750202400),(1480,15975290212992829071374),(1482,1085497268139008167),(1483,963870381855465495),(1484,240186664156269352916145717279),(1485,66497856833787026402918545),(1486,1825580289944846965891783660290054),(1487,6863008500583537827867),(1488,76472675437228434505547921),(1489,55617266144289887205113992),(1490,76472675473257231524511897),(1491,139104395690160),(1492,1139547611231264925),(1493,842259452384034912),(1494,65288783413198209518993543),(1495,1121529912375025817),(1496,113643491624268673533354039),(1497,8154420235271450837128),(1498,16913399920),(1499,564566249851307184059699069068),(1500,1116992768381034553),(1502,71635238106271946609098888),(1503,7084400972808057208860),(1504,7084207325725359611937),(1505,1026919682966642856),(1506,1049464069583937707),(1508,1139535513248047272),(1509,3579078221848289452046),(1510,102258474082319),(1511,614090800790650130382580875295),(1512,1135009372759752872),(1513,16912613392),(1514,15436062822),(1516,105563317608481),(1517,1982650),(1518,515041091275998237371667669128),(1519,12483493912),(1520,98967590600794),(1521,85772108308513),(1522,8855473044873370263623),(1523,1116976276981882958),(1524,8855139800492855271457),(1525,869295894763380881),(1526,869298643206905946),(1527,9335137993064527020204),(1528,75264524430413293931511944),(1529,7121285486749087408273),(1530,124258371461259),(1533,1523790),(1535,8855504605810728960144),(1536,564558995374124356240726499467),(1537,837701418608730139),(1538,837755296490446875),(1540,138552827338838),(1541,7121285486749087408281),(1542,8855401009271242760281),(1543,12322861933837510909966),(1544,12483428368),(1545,15436562534),(1546,76473561196214090502406312),(1547,1117024663345430617),(1548,1117010367815032890),(1549,12987016787981636984849),(1550,13208765039629923311714),(1551,299615645461891771488432029721),(1552,7084387477404552478753),(1554,1035945574924869696),(1556,864753257372328000),(1557,105565599309857),(1558,55616380669045303061651592),(1559,133048491057233),(1560,12886425664),(1561,16107651184),(1562,16107626608),(1563,1080925486374445071),(1564,68915413320603656676008073),(1567,56825306493165181198278796),(1569,1035933474257379361),(1570,62871558931738411075223692),(1571,16644522104),(1572,1116958684795641889),(1573,1010189298781447905145468289090),(1574,62870636635067122243977356),(1575,14832722058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11443c28bcd1795 0x144416281dd102a 0x202c40881030732 0x1d9c3e6880d100e) (w 0x143c06782bd163a 0x1bf6591832e8c2f 0x23a423480eb084d 0x4640bc442788a2)) (q (w 0x2d4055891b00b6 0x1a433d827f076e 0x1cb401f8ac50f52 0x136458a8427034a) (w 0x2f3457c87490372 0x204c0f885490f0a 0xb1440a84510dfa 0x201c27a83990e4e))) (q (q (w 0x143440688190fd2 0x33c4088a7f0a16 0xaf428786170716 0x9845c686988a1f) (w 0x2d9c1af83910752 0x27b4184858315ee 0x1d9c1e781ad0cd6 0x173c40684f50f9a)) (q (w 0x27ec40a43cf9006 0x151c2af857d1842 0x19ac2fc8b67066a 0x2ea43888a01132a) (w 0x13d41e7850d14fe 0x173c40687e91022 0x58a1e7cb550286 0x18ac331814701ba)))) (q (q (q (w 0x22ac0fa86f10de6 0x28fc4d3853904aa 0x83419c88930a8e 0x6a432a88b301b6) (w 0x1b5c366835f1792 0x14540f98749083a 0x12e424b84db0e22 0x13d43e6876713da)) (q (w 0x202c3d388110c1e 0x14742e78805101e 0xecc40a84511026 0xccc60a40db901a) (w 0xe2c5008b6901bb 0x2d541e780db14fe 0x1fa428785cf0286 0xaf40678811100e))) (q (q (w 0x51e4ac8b7a81b7 0x20c05f84c7135d 0xbec2a685170112 0x1e8c49b8275122e) (w 0x1a5434c88db0d0a 0xc540f883ad0d26 0x22658e82bc8107 0x297c48287a30d29)) (q (w 0x58e42785490fde 0x21420d4c5490f45 0x58e42a8bb902c6 0x2d4c1b484c71295) (w 0x1a5436783a90a2e 0x9c3f08a0a83eb 0x17b2013c4b507d6 0x2fc01384b90a3e))))) (q (q (q (q (w 0x250c0a282fb01d6 0xa1414081f51192 0x7c4041827f115a 0x1dd444c8881062a) (w 0x228444587bd107e 0x9e0b1841d09ea 0x1a54041c1f10f45 0x2e2c482887f117a)) (q (w 0x2f3c3ce40bf862a 0x13d401380bf110a 0x9e0b187cd019e 0x1fec0fac5490e81) (w 0x1ffc12ac7f50ff2 0xf340ee8163004e 0x40c1ce8511058a 0x22406d82bd09ea))) (q (q (w 0x1bca013c7610f9a 0x28c40f288ab0d3a 0xa0c45989990a72 0x11a451f86cd0da2) (w 0x7740f8882d0a92 0xe7428882c5083a 0x183c2d784f50206 0x207c41487cd057a)) (q (w 0x1d8441288311056 0x22406d80270fd6 0x7943728144804f 0x18d41ae86dd056a) (w 0xf4c022824702ae 0x136458a84b50d96 0x3d450d875908f2 0x51c07580ef01f6)))) (q (q (q (w 0x20fc44c879903e2 0x13d418a80bf0f7a 0x22c44b40bf8b5e 0x29f43ce828908d2) (w 0x9520a2c8a1110a 0x1bf40b18145017e 0x13d4393839d058a 0x25e453f850b0a1a)) (q (w 0xaf401380db0702 0x5166248884817f 0x25b20b1c2530fe9 0x7c4144808b0352) (w 0x6a643f88810f22 0x243c3cc81f10af1 0x1bf40d481a71886 0x58c393839d058a))) (q (q (w 0x29fc05f8725028a 0xe04285850d12f2 0x2fe15e802701b6 0x2be421384d90e95) (w 0x1c9c41687870fca 0xe04285850d09ea 0x20a453f8825103e 0x36c1ce82c5057a)) (q (w 0x58e01380bf0fd6 0x1741fe81e30961 0x19ec13f80ab15c2 0x5d441684510a92) (w 0x1a4197882b03e2 0x2b1416287ad0fca 0x136458a803f073a 0x64c172878717b2)))))) (q (q (q (q (q (w 0x1fac4128a7f02c6 0x2fc414881f1062 0x9c06d83810a1a 0x9e06d8395057a) (w 0x25f205fc2250ccd 0x4241d14163932a 0x28fc4164175904a 0x22b40ba85f3129a)) (q (w 0x26020bac4b90a8a 0x209443f81f10212 0x169a0d4c8ad0fea 0x10c0ba41e38ac2) (w 0x2e443c341758a8e 0x253436b88230ed2 0x22b436d81a901ae 0x5d4449822b016a))) (q (q (w 0x1d840df81e3017e 0x265450184b909b6 0xdec1bf84330876 0x7cc288835f0c3e) (w 0xe7416287cd0206 0x2242e780db09ea 0x22615e80270286 0x1c443358a0301b9)) (q (w 0xddc54589790872 0x9c2e780db0112 0x6243cc4089857a 0x1d8c3e185e103f6) (w 0x3ac17288ad0db6 0x59c0b68acf0086 0x2764162835d026e 0x26541ce82c1066a)))) (q (q (q (w 0x13d40a1858b0ade 0x2da41848a010afa 0x157c2ac85a10a8e 0x173c28687110bf2) (w 0x3741c0897914fe 0x25e453f8b691402 0x143428583810e8a 0x36c01385cf0112)) (q (w 0x7d440a4027857a 0x204c081851103ba 0x20343e68b1d035a 0xaf427a839f058a) (w 0x20644038811004e 0x10e06787671006 0x205419185490f95 0x12e41b287491842))) (q (q (w 0x254409810b162a 0x143453f880d0362 0x9c15e84f50086 0x33c40c88031022) (w 0x9c1cb80270736 0x2f3411986728087 0x10b4386857704fe 0x27b41448b708113)) (q (w 0xd7c30f8089102a 0x6b408181f30a22 0x1d9c40687cd163a 0x33c40185cf09ea) (w 0x10c013839f058a 0x23ec35d4089857a 0x2ea453f87111402 0x22440885cf0a1a))))) (q (q (q (q (w 0xaf40218027019e 0x9e013839b072e 0x9fc03b81e704f9 0x1a341d6818f05f6) (w 0x1ba2021c69b11f2 0x1ac43c140899456 0xbfc49240cf9232 0x36e0f8868681af)) (q (w 0x12a206ec95f0951 0x2b8c3c5410387b6 0x1fe2085c8470fde 0x59e430879715c6) (w 0x21820bac70d07a1 0x6263c687f114c2 0x63a0d4cb2d0e65 0x9642a741b180f6))) (q (q (w 0x220a0eec59f0b3a 0x8e413641e388a2 0x7ee531844283eb 0x1a9a11cc06902f5) (w 0x146a129c4c9099a 0xe7c16242559272 0xaf645a818c84fb 0x1bec28c84290b39)) (q (w 0x110a17fc4570d9a 0x10ac23143238116 0xcce4c4826a865f 0x1e6a101c2030759) (w 0x2d8c0c74365834e 0x10f421c818286ef 0x47e27183d1023e 0xe8e5bd845111cd)))) (q (q (q (w 0xf3624580b9135d 0x11c12b80190431 0x26c04e818d017a 0x6616b8079031e) (w 0x13c01082111591 0x63413a8273017a 0xb5c47c8641031e 0x840278636808f)) (q (w 0x63413a8273017a 0x22c32b88db16f6 0x26e10d854e8043 0x1a6c1d680470755) (w 0x44c05c818a808f 0x1bd4056409d81da 0x2f607381690173 0x2e608b80e70171))) (q (q (w 0x142c53f86f51889 0x8461ca8bda81db 0x2d210cc365105e 0x1c6212bc12d0fb6) (w 0xc543fe4365829e 0x5ec09280b4879f 0x864441412580e2 0x95622882548433)) (q (w 0xaea20ec8f9031d 0x148a213c5cd0d06 0xdfc36986a91682 0x2b6422f8b0b06f6) (w 0x1cec44f858316be 0x223c13f82870512 0x1dda21ccbdb0e62 0x2c2c27e843d8702))))))) (q (q (q (q (q (q (w 0x223c22384610a32 0x196c4a18ab688c3 0x11ac4b184a488c7 0x132606e81908917) (w 0x13360a8813f177d 0x99e13082670169 0x297226cc7dd0f39 0x17f41738a0304ba)) (q (w 0x1d2c07987ea8a1f 0xdc61b887228a3f 0x106a2a6c39d0589 0x163c48e454f801a) (w 0x2f640cf88248af3 0x17361128afe8b43 0x1dc22fcca8307a1 0x17f6412880d0df2))) (q (q (w 0x17ce2f981091049 0x185e2b9842b0da5 0x270c541825d0c4d 0x67c4aa46358b1e) (w 0x2cfc0c5465581de 0x2272341c19900fe 0x2ee440f46b197aa 0x1b960cf8a128dbb)) (q (w 0x224c55e89711485 0x58441083930332 0x13cc42c419986be 0x23e44c1818d0882) (w 0x69c28c86d70d9a 0xe743ea878d0116 0x26942a64393888e 0x1e340d4818c8de3)))) (q (q (q (w 0x1be61ca8b448de7 0x145a37ecb311042 0x137459c470d89f6 0x8ec059807104fe) (w 0x111c27a88690306 0x216c51785170e1a 0x216442f81350972 0xa401c81d906aa)) (q (w 0x195c36686930cca 0x4dc3c680eb0316 0x2d141ca88210dfa 0x21841488b0e8477) (w 0x15942ae886310ce 0xe7415845658ac6 0x1594118840f0b4a 0xac62be88210e66))) (q (q (w 0x9fc223859d10c5 0xac405580ad017a 0x199401c885f0afa 0x62205ec169072a) (w 0x211c4b8808b13ee 0x9fc14b83ad0faa 0x62c32b86930156 0x208437e81370f1a)) (q (w 0x1cdc42342b182d2 0x1ccc313886909f6 0xd5442c80bd0562 0xc4014802f0072) (w 0x62c32e89990cca 0x1bf409b878d01d6 0x2f608d816b072a 0x189c158c60510d1))))) (q (q (q (q (w 0x13ec2c488688acb 0x2b439988470e6e 0x2f41e88565086a 0x39c0b4816b10b6) (w 0xd5442c885f0476 0x2d1433280290072 0x2f637e81370f1a 0x944169860506e5)) (q (w 0x20841d483ad05f2 0x1a4c05e8309066e 0x62c32d86571286 0x1bf43d8885d01d6) (w 0x4dc1a1878d02c2 0x8345a287f110b2 0x12e4386885a817b 0x216211dc6cd0dfa))) (q (q (w 0x2d2c27045a58c0a 0x1e32391c3ff14fe 0x4b2393c6fd168e 0x1c9c055872302d2) (w 0x217c0c68077006a 0xd5409b878d0dfa 0x8945a286650072 0x1cca391c33d043e)) (q (w 0xe437e80ab0de2 0x1a4c11283091042 0xa445a446f18cae 0x1cde41086fd075a) (w 0x1bd43ea890510c5 0x1cdc39980b50122 0x5a40b586270de2 0x17b425c812d01ce)))) (q (q (q (w 0xeb4128837305be 0x195c46486930752 0xcf443387230cb6 0x1ec442e8309044a) (w 0xd0c0b086fd10be 0x199401c820d06aa 0x16944348821017a 0x2d2378cb45072a)) (q (w 0x111c391c8631636 0x1f5442388e3149e 0x1cde3c6809110b6 0x216c2c689f910c5) (w 0x12e437e885f09ba 0x219c4b885ec8e77 0x1cdc399873b8e76 0x195c46489990d9a))) (q (q (w 0x1dc0c6865b0cba 0x76c09b878d0dfa 0x4cc25c81691042 0x189c2be86250b8a) (w 0x2f4378812b02d6 0x169443486650072 0x1cde5a28355072a 0x12e4366870f0e75)) (q (w 0x1cec32b87268e77 0x189c09981370e66 0x4ac0b586250b8a 0x199401c80bd0de2) (w 0xe542d2886906aa 0x101451b4727968a 0x189c39b8727015a 0x4cc073816902d6)))))) (q (q (q (q (q (w 0x169443486f10256 0x199442f8039017a 0x19fa01ccb4506aa 0x2f60728169177a) (w 0x17d62fa82eb0681 0x9942c988b10169 0x217c07281690cfe 0x219c4b888ec84cb)) (q (w 0x47c0c584df0cb6 0x17d4132812b01d6 0x1bf442f85c50932 0x230a08fc4b9026e) (w 0x137436b827f12e2 0x5b42868517016a 0x47c31284f50fb6 0x199401b86fd10be))) (q (q (w 0xac425c882110b6 0xe41aa88590f1a 0x2f4096411f968a 0x6340c5807701d6) (w 0x4b2132c1370dfa 0x2cc0b484998052 0x218a2c9c037016a 0x1bd404886f18f9e)) (q (w 0xdc42f80e7017a 0x60c1758b3c8e4f 0x13d43128727026a 0x9fc2c984470a32) (w 0x1c9e41080370dfa 0x4cc09a80290179 0x21a439383ad0612 0x195c34986cd0c0a)))) (q (q (q (w 0x1e3437e811f04ca 0xdc01c835510b2 0x208442d8b450cca 0xa459a86f6817b) (w 0x1dc59a411f81d6 0x195c49b818d0a32 0xc241d686930d32 0x21a427d811f0266)) (q (w 0x1bf40b4816b0c4e 0x199401b8859026e 0x3ac45b83ac823f 0x47c09a812d0612) (w 0x199401b81370dfa 0x21a449b870c823f 0x17d41d686230d32 0x12e441086fd0612))) (q (q (w 0x21a40b6862684cb 0x195c223823b015a 0x3ac014818b145e 0x216409b878d0dfa) (w 0x2d14332803706aa 0x8ee25c80bd10b6 0x8ec095816b0ac9 0x21643c6811f04ca)) (q (w 0x199401b803906aa 0x2f4410885b168a 0x7d437a86f0823f 0x3940b4867f016a) (w 0x199401b885f01ce 0x188c158416984fe 0x216411d812b0bea 0x47c0b48665006e))))) (q (q (q (q (w 0xd5401c8821017a 0x189c434416b968a 0x2ac37b816d09f6 0x164c0758029088e) (w 0x9fc0b4816b025a 0x1bf441080bd023e 0xd5442c81370f1a 0x2d1433280370072)) (q (w 0xe65a2839510b6 0xe205ec37d06f1 0x28c5db411f836e 0x19f430182ba8147) (w 0xb4c12883730c62 0x195c05b86930752 0x63c50c8991021e 0x4b418480eb0052))) (q (q (w 0x1bf43d8885d026a 0x8340b083430fe2 0x1e345a283951042 0x13b442c416980ee) (w 0x2e2c4898657031a 0x111c37a88630512 0x2d442387d510ce 0x23c184833d044a)) (q (w 0x43c0e9813300d2 0xe5441086fd10be 0x39c03b878d168a 0x216c01e816901c2) (w 0x103c5bc416b836e 0x13b45ce416d816a 0x195c5bd818d01ea 0x244c46d8b8b04e6)))) (q (q (q (w 0x111c37a88630512 0x894116886702da 0x211c0998309067a 0x244014802d0faa) (w 0x5a4073816b002a 0x1bf442f88370f62 0x6dc0b083430fe2 0xe54410803d10b6)) (q (w 0x5a603b878d168a 0x1a4c24480210d4d 0x219c4b883ad0bda 0x218c58d812509ba) (w 0x1134228844909ea 0x1c5c28d8517088e 0x1ec442e80470dae 0x6dc37e885f106e))) (q (q (w 0xe5441081db10b6 0x49625c811f168a 0x102409580e709c1 0x28c2d6416b845a) (w 0x6dc0b58231024e 0xcf45f8416d807a 0x9fc144886302da 0xac3ea8847024a)) (q (w 0xf442f80910052 0x47c5a283951042 0x117c05a416d80ee 0x39c37a41f580e2) (w 0x1c5a11dc1b70146 0x5ac2f780eb083a 0x25c411d85ad0a8e 0x217c0fa84dd10ce)))))))) (q (q (q (q (q (q (q (w 0xe5401e81b70dfa 0x12e403b811f168a 0x2aca0b5c78d02d2 0x1b5c434851709ea) (w 0x1f5414480470c22 0x1ec442e85ed073a 0x5f211dc6fd106e 0xea428b835f09ea)) (q (w 0x1c5c38a869b126e 0x38443389710476 0x14c03881d309ba 0x216c0db86fd10be) (w 0x47c5a283951042 0x5a40b684b900ee 0x8ee0b588630f1a 0x1a6c0478b090fa9))) (q (q (w 0x38436b835f03a6 0x1f6c05188e302fe 0x218c11d80b5088e 0x6dc37e885f02d6) (w 0xe54410803d10b6 0x5b425c811f168a 0x211a047c78d02d2 0x9fc14b87d5024a)) (q (w 0x1e3403b8169011e 0x1bf4597851a811f 0x2cdc02340a390b6 0x1ec442e80a30dae) (w 0xe5441086fd106e 0x1f5413f878d168a 0x17fc4b840a3852e 0x49641086fd120a)))) (q (q (q (w 0x24142cf83090a8e 0x5a641086fd0512 0x7dc01a81190461 0xf440e9840707fa) (w 0x1c620b5c0e701c2 0x12400e82df0b62 0x63c47082f905f6 0x3ac1d48867145e)) (q (w 0x4d40968309067a 0x20dc0b482c502d6 0xd0c3f886fd10be 0x1b5c34688f90d36) (w 0x111c47186d11332 0x5a65a283951042 0x25c407384e50751 0x1f6c20284dd07a2))) (q (q (w 0x238c36b869b02d2 0x2ac223806900e2 0x1bf442f80a30166 0x208401e885b036e) (w 0x1e3408f8b45072a 0x25c446040a3811e 0x217c3ed84dd02fa 0x15320b4c8210dfa)) (q (w 0x4b4075816b96f6 0x1b5c34d88f902d2 0x1bd447180e7108e 0x2c6c0fa80b3088e) (w 0x1bf442f80a310c6 0xf40ed885b036e 0x47c5a283951042 0x2372051c08f0f1a))))) (q (q (q (q (w 0xbec00e804905a6 0x23e4346818f05f2 0x13d428c86f70dae 0xea41af825102fa) (w 0x18dc6254169875a 0x7402480c3000a 0x62c17c82fb0a32 0x195c3428937031e)) (q (w 0x111c0b486930d32 0x219c05984cb098e 0xc2419e822501d6 0x1ec442e8135025a) (w 0xd0c3f886fd106e 0x83442d81b702c2 0x2d141ca8821007a 0x12e4047878d023e))) (q (q (w 0xff401a416d8146 0x1a403881d307a2 0x464112821f0156 0x384073803d036e) (w 0x8c403889f0806b 0x195c5bd41f78156 0x1f5409288470d26 0xbc0fb82970452)) (q (w 0xd409980eb021e 0x1bf442f86f510c6 0xf45a28395036e 0x28c25c808f0f1a) (w 0xd60b680e101ce 0xf44018c031081d 0x1a4038813303a6 0x2cc05682250452)))) (q (q (q (w 0x5b407380e1006a 0x217c04780a30972 0x2d1201ac03d036e 0xc245c5403d873a) (w 0x218c4238133011f 0xfc05686f50fb6 0x19c410842d07a2 0x24d4087823d072a)) (q (w 0x5fc07380e109ea 0x1bf442f806f02f2 0x2d1401a80bd10b6 0x6dc01e80390faa) (w 0x145c07e80b28147 0x3f627a84b90fb6 0x195c0c586090009 0x2644349807f010a))) (q (q (w 0xe4c4234125875a 0x2194092827f0166 0x3ac06882eb0b82 0x25c407e812d089e) (w 0x217c41b87b10aaa 0x216c0b083430dfa 0x10ec27a87d50f1a 0xe5441080b702fa)) (q (w 0x5e40348935057e 0x6dc01c867f01ca 0x28c5a28035017a 0x48406c40d1807a) (w 0xf4424d849105e6 0x24d415f80d1007e 0x5f40bc843b00d2 0x217c051867f01ca)))))) (q (q (q (q (q (w 0xe45a28035017a 0xa140b440a3836e 0x146436b869b075a 0x211c045899081a3) (w 0x34422380b304fe 0x217418483311042 0x1fc437e88370f62 0x13d407587d50f1a)) (q (w 0x28c01b806f0cfe 0xf401c817902fa 0x2d1401a80bd036e 0x25c407e40d190b6) (w 0x34422783951042 0x10ec037867f0aaa 0x1bf442f817d02f2 0x2d1401a80bd10b6))) (q (q (w 0x28c01b81b70072 0x218c474884681a3 0x1bc0bf80b909ea 0x3ac06880e50cfe) (w 0x1e3442d86fd10be 0x1f545a28035017a 0x2e60db803d0072 0x218c423808f1041)) (q (w 0x1f6c37a829d0266 0x5fc05680ab09ea 0x39c072867f00de 0x23e0db86fd10be) (w 0x19fc19880fd1041 0x4ac096806f0612 0x2e4047817d02f2 0x1bf442f80a3006e)))) (q (q (q (w 0x2d1401a80bd10b6 0x6dc01e80390faa 0x183c60482ba8073 0x83c31883730cfa) (w 0xea417c82fb04a2 0x15544108971075a 0x27c33f8395059e 0x5f40bc843b00de)) (q (w 0x2dc07089430d26 0x1994087865b0cae 0x21740758029031e 0xd0c3f886fd0f62) (w 0x2f43c681b702c2 0xe403b8b45006a 0x85c3098372807b 0xeb41d485ef04a2))) (q (q (w 0x1b5c367869b1192 0x219c410851715d6 0x155419884b90612 0x19fc096812b059e) (w 0x13d421d806f013e 0x1ec442e817d02f2 0x6dc0b083430dfa 0x2d1401a80bd10b6)) (q (w 0x1c8a01ec03d0072 0x1102047c44708a2 0x23e44c1818d09e6 0x146436b86cd013f) (w 0x1bd443140a38dfa 0x11c13f8289016a 0x211c04785190dae 0x217401b80910faa))))) (q (q (q (q (w 0x1bf442f88370f62 0x18740c640b780ee 0x28c36b88f9031e 0x1bf441b87b10a32) (w 0x28e5a283430fe2 0x218c052803f02e9 0x211c0518451011e 0x208405b8935008a)) (q (w 0x1bc0bf84f5072a 0x39c07080e50cfe 0xe403b811f007a 0x216c01a80bd0f1a) (w 0x2d1442f8161036e 0xe617382ee806b 0xf60ed81df0559 0x1952047c7a114ad))) (q (q (w 0x2b6c3ea40a38512 0x63409d8b3e814b 0x20dc3d8878d0312 0xdb431887f10dfa) (w 0x1d4431f80350eda 0xc4c188830b0cf2 0xa2429782751302 0x1bf43d8885d1042)) (q (w 0x1f543f881f10a6a 0x2de0528b45072a 0x14bc4c08b430031 0x2d143c683951042) (w 0x1bf441b87b110ba 0x9d433c863f0c8a 0x7c405b87330516 0x6605287d50fe2)))) (q (q (q (w 0x195c01a8abd0ed9 0x24144c88693019e 0x1bf442c8b5512e2 0xa243c6801910c2) (w 0x21a43ea86f91042 0x1e343ea8b370b4a 0x33c18989908033 0x1e343f886fd0ea2)) (q (w 0x21943048858806b 0x146200cc019014b 0x13d442d80b788b6 0x6a402386d70e66) (w 0x20dc3c6885d0032 0x1bf441082890f62 0x1bca05cc6f90faa 0x1db432b80fb0272))) (q (q (w 0xd7c1c0891316e6 0x21a4364862709a2 0x18541fd83c30d4e 0x167c24184290afa) (w 0x306c22d80b70b3a 0x1c1408880b910b6 0x6a402380350dae 0x208414480190e66)) (q (w 0x21745a2878d0df2 0x1fc437e88370f62 0x665a2839d0faa 0x233a01ac4dd0c01) (w 0x16ac2d3827f0a8e 0x63c07d81388173 0x24ec4e040bd831a 0x111c37a873310b6))))))) (q (q (q (q (q (q (w 0x1bf431380b909ea 0x3f62c180d190be 0xc244b885611125 0x1be4052801910c6) (w 0x219c4b880d08223 0x1b1457b85c50baa 0x218c3f8837f0b1e 0x1be441080a50032)) (q (w 0x3465a2839d0faa 0x1754433897101f9 0x218c3f885c50b9e 0x1be441080a50032) (w 0x3f65a2839d0faa 0x47e24880d508f5 0x6443180fd12d1 0x16a44cb8b5681fb))) (q (q (w 0x261c2e08225091e 0x4962e785611126 0x2c6c0d4819910b1 0x6443185cd15fe) (w 0xe743ea878d014a 0xdec33f83810eda 0x1be407e80d1168a 0x155c04188608277)) (q (w 0x494433813b0a8e 0x19fc08883a90d2a 0x3f41af837b06a2 0x20841ce87d501a2) (w 0x217c3f886fd0df2 0x2d14052801910c6 0x642d288688033 0x12ec25f86a68033)))) (q (q (q (w 0x11bc00d804c8107 0x258c06084a30782 0x146c366860d1306 0xb744d8401b87b6) (w 0x44c10a801704a2 0x63c08a83ad013a 0x5540ab86ca809b 0x13602683a8814b)) (q (w 0x30640c83151005 0x2052068c0ff0fd5 0x264a07ec87302a2 0x9c2088c1d90b1e) (w 0x18f452741258512 0x5a62ba86268277 0x5b649083490ce5 0xd1c1a782bd0755))) (q (q (w 0x1d20bac08b02da 0xa240ba418980a6 0x66621586bc82eb 0xd7209dc13b1611) (w 0x8a449441a9859a 0xf1458a41d396be 0x1aa43048be083ef 0x8562748440841f)) (q (w 0x214c23982178a32 0x11c36b42318c12 0x8ee045828908d2 0x17141cd83cf0171) (w 0xdec58c8623114a 0x74c5af82a10d52 0x1ae436b823108c2 0x1f045ed8439008e))))) (q (q (q (q (w 0x22c304888d1082 0x8c6398858310a6 0x8c411ec39501ed 0x13cc135423197b6) (w 0x1b3447c8983031a 0x8c444f84690dae 0x8c6429808b0c12 0x13fa128c39d17b5)) (q (w 0x74c3bb844709fa 0x189c354835f0702 0x1cc45ed858311d6 0xb1421c888310ea) (w 0x167444f426584a2 0x9ae398857d0b06 0x78e44f81e310a5 0x78c3988a6b04c9))) (q (q (w 0x13f421e862683c7 0x1b5c382851904d6 0x10e443a873117b6 0x1e6c0d38251058a) (w 0x214a0f1c1e31106 0x9ae02382658116 0x10e43cd81a703c6 0x21043e08251058a)) (q (w 0x2f6c11e8883111a 0x220c118887483c7 0x1e6c0f182c509ea 0x78e10c8bdb073a) (w 0x2f6c1bd837f041d 0x67c3e942198e62 0x8f657f88728463 0x278a118c3130461)))) (q (q (q (w 0x4be095812f0816 0x1c6a145c44b082d 0x1674439405f80be 0x10442bb857d0b06) (w 0x78c30487310882 0xac622888de852f 0x2c6443b83150171 0xb141328272857b)) (q (w 0x9961198b1704a2 0x137428b84f506b5 0x21dc2ff886b0972 0xeb451c83150eb6) (w 0x78c304886f0e62 0x84407b8251058a 0x236c3498679126e 0x1ae43828296857f))) (q (q (w 0x21b40458451008e 0x78c30487b51072 0x3dc58b8251058a 0xafc13288530422) (w 0x182443989d9035e 0x944156822903c6 0x1824435827f0422 0x14940d4426583c6)) (q (w 0x2d943118c4f001a 0x99411f858b156a 0x18243f9873117b6 0x1bd415e41a983c6) (w 0xaaa132c86f128a 0xaae0e984150bf2 0xaac223851910d5 0x214c04580470dae)))))) (q (q (q (q (q (w 0x20e4436886f0e62 0xb140f186090f6a 0x84407b8b1704a2 0x171413284f504fe) (w 0x160c31389690936 0x1cc45ed81af0352 0x18243f9821101ee 0x110442941a983c6)) (q (w 0x1cd4223841100f2 0x160c4a281d30aee 0xb140f186090e62 0x2a72132cb1704a2) (w 0x9941e988730516 0x13c43882970a86 0x63435781f10466 0x22c01089810ce6))) (q (q (w 0x94416287b51072 0x8a41bd87f3162e 0x260c32b8219043a 0xeac34b89990d26) (w 0x2f6c3988381127a 0xd7c13f81e30c12 0x214c10880f70352 0x15dc02c8c4e8043)) (q (w 0x8fc2c588eb04da 0x17742c480348353 0x83a01ac3351632 0x1d6c01a82190352) (w 0x8457f88730146 0x94416281f1162e 0x21bc3f9821101ee 0x2f6c39881e30c12)))) (q (q (q (w 0x22c5368b74806b 0xbf42d9885303e2 0xcf44968859172e 0xa24051875b006a) (w 0x3dc58b8aff10e6 0xb140f880210422 0x78c30487f304a2 0xc4c17d40358e62)) (q (w 0xe9c0c741a981de 0x1ba432088f904ea 0xbf417d85b30a72 0x136c25a421d83e2) (w 0x8740758b9704cb 0x6a43ad88530116 0x3dc58b80350a8e 0x94416281f10422))) (q (q (w 0xd60f186090fe6 0x2e5c07782650eb5 0x18243f98b1701d6 0x2dec42941a983c6) (w 0x18244358817043b 0x2c5c12882c503c6 0xd4345863f0422 0x87416240358352)) (q (w 0x18fc0d78b1704a2 0xb140f882fb0d16 0x84407b831504a2 0x6a60f186090fe6) (w 0xa1c03c894f1349 0x151c2a4823c843b 0x131c2128a10847b 0x271c2978a690996))))) (q (q (q (q (w 0x2d3c4398289133a 0x1ed441c886d10d6 0x7c418a821d0e6a 0x21dc0d481af047a) (w 0x1cc429a8523006a 0x3dc58b8251058a 0x78c30487f30422 0x4e434140358042)) (q (w 0x2f428380850f66 0xfec32b876f0a06 0x80c53486930702 0x1ed441c886d120a) (w 0x83a05ec4830512 0x1d6c43b89f711ee 0x23ac05e8313062a 0xb143988bdb09ea))) (q (q (w 0x205c07b8b1704a2 0x12e40f186090422 0xc441fd81dc817b 0x2c242cf830b062a) (w 0x1b4434d8999075a 0x1ed405e85190dae 0xb1407b828910e2 0x1824108881704a2)) (q (w 0x9ac36b40bd83c6 0x205c61780bd0a36 0x2c5c3da883910da 0xb1410880f70512) (w 0x18243f9803504a2 0x78c304886b03c6 0x2d0410c8b0a817b 0x21cc2c18b5f15b2)))) (q (q (q (w 0x1cc401a8871017a 0x840f1860910de 0x2d042918616806b 0x2d7c56c8b0b0432) (w 0x182443787310b06 0x6ba010c02103c6 0x2f60f186090422 0x1ae4191845110d5)) (q (w 0x20e4436808b008e 0xd41e98b170f6a 0xb1401088730512 0x84407b80bd04a2) (w 0xe6c42981e30c12 0x6f405a402197b6 0x3fc06e87d8806b 0x3763ed8550817b))) (q (q (w 0x2f643aa85a10f21 0x4e6606888081ef 0x6a65bd89891539 0x1d8417281570471) (w 0x22c3cb41dd8326 0x80e195887c83c7 0x83e2f084551101 0x26a108c407065d)) (q (w 0x3cc253421987ee 0x233448242398986 0x99626088e484a3 0x146a135c4c10a2d) (w 0x22c023426d8982 0xa1c03c827a8517 0x2bc01b81be84f7 0x14c412f40b18162))))))))) (q (q (q (q (q (q (q (q (w 0xa5e4ff85fc84bf 0xaae1518337076d 0xaaa156c5cf0b79 0x65407841bd837a) (w 0x6560d1821c81e3 0x279206ec77b01b9 0x25e4585421d8a56 0x68e0d1827a8557)) (q (w 0x3b213dc1a10cc1 0x69c11d40ed836e 0x2562f280948477 0x143a0fbc3c903ed) (w 0xcc400542bd9652 0x31408742bf866e 0x123405d8426818b 0x26ec08982f905aa))) (q (q (w 0x193c26280f30636 0x258c38786c70d1a 0xdfc1bd8994859b 0xb76199818e859f) (w 0x40a16fc9cd0f05 0x4f4601410381fe 0xbce1ed81a885df 0x1d5218dcc211019)) (q (w 0x1b4a197cbe312ee 0x2f142d343338b2a 0x10bc2c286170b56 0x1d4c07787f2868f) (w 0x56c02a818286ab 0x2e542a0415b82be 0x544403436d8aae 0x170a1bcc78b1092)))) (q (q (q (w 0x57a1bec4790592 0xb4438c439380b6 0x64c0bf8760874f 0x221445e8a728783) (w 0x51441843c39102 0xb7e16f879c828b 0x2282060c0c10fd1 0xf3e3fd882d062a)) (q (w 0x20b21fec34714cd 0x20ac418874b0562 0x1bfa158c825103e 0x30b2134cb4d04d2) (w 0x1c446c4407820a 0x21545f38c1e882b 0x107642788510e9e 0x221a213cc370f31))) (q (q (w 0x362214c86b0c0a 0xd9c4d540d9820a 0x5f221cc6b103e2 0xf6c251415b82b6) (w 0x15cc12f857a82fb 0x110c371898e84bf 0xbf44ab84a8887b 0x11565f288508897)) (q (w 0x116e3fc80ff0f2d 0x261a22fcaa70aed 0xf241e2802112ca 0x2942230c9470abe) (w 0x82237c4970fb6 0x35c4974473804e 0x15dc62789db001a 0x160c594866b057a))))) (q (q (q (q (w 0x2a9206bc5cf12d2 0x9e42e08249001a 0x1f8c4f4857705c6 0x2e04130852d14fe) (w 0x25a406b849701ba 0x173c1d984610b06 0x35e2398021128e 0x9e6437860d1021)) (q (w 0x64c0d580b51821 0x14e437389370a2e 0xf442a3822f0876 0x125c3ed88930357) (w 0x7c405f83390972 0x26544f68c130a3a 0x2d540a18305058a 0x13d41cb8399070a))) (q (q (w 0x29fc3b7886b01ae 0xaf601085cf04f2 0xe42b38a9916a9 0xaf41c841db83b6) (w 0x35c0ed827914fe 0x1f8c4d042bd8042 0xaf4493897f13da 0x173c13c80d70c1a)) (q (w 0x145a15ec61f0042 0x6b425c88931466 0x25fc61889ed0ace 0x173c0ec89270eca) (w 0x7c40d541ad8042 0x12e43ed8c130a3a 0xb1444986671446 0x280c5aa8143060a)))) (q (q (q (w 0x1aec1cb83990672 0x1d9c40681ad0722 0xd7c30f81db057a 0x9e453f80d709ea) (w 0x197a0d5c0210b9e 0x7cc24b8491142e 0x35c13c8a7f0356 0x26520d5c0210b9e)) (q (w 0x6b6156892f05c2 0x3cc29b898d0951 0x9c5fd8b4507b6 0x50c1828bdf0a3a) (w 0x304c2a38327066a 0x6b423581ab0ab2 0x280c0b180210b16 0x9e63e681aa835b))) (q (q (w 0x137c5bf833d02c5 0x6b44c342ad8792 0x173c0d583c916d2 0x8457b82790b16) (w 0x3dc0218c30835b 0x2dd41628399160e 0x129c36386c311e6 0xc145fd80f307b6)) (q (w 0xb6c28e856f1496 0x6b425c84d7168a 0x162c60982ad17be 0x9e45b483090602) (w 0xf1c01085cf15ee 0x1702021c1ab0792 0xea415a86930916 0x2d40798109139e)))))) (q (q (q (q (q (w 0x5dc5ef83051862 0xce4112839102e2 0x842e78163065a 0x187c5b3830906be) (w 0x1dc407887908213 0x195c49b8517101a 0x2d1425c86930d32 0x6c25340f189ae)) (q (w 0x20ac40f8c2508a2 0x1eac366830112c6 0xa5c416881d1006 0x16bc07883a90bfa) (w 0x2d1425c83090042 0x99c2f940f189ae 0x2a8c3aa41718326 0xe240b880f10e96))) (q (q (w 0x102c5a28109071e 0x12e426f840509ae 0x6ac1e480d709ea 0x35e021830906be) (w 0x280c0b1838f0f99 0x842e78b6701ae 0x10c30f81ab0792 0x35e204866a8087)) (q (w 0x840d580431126 0x30a44164043928e 0x162c4d08af681e3 0x5c622888148213) (w 0xbb2065c5d30195 0x32c12f41778342 0x22604485388357 0x304c18280f303e2)))) (q (q (q (w 0x24ba0d6c2b517be 0xc6a133c0d501a6 0x30c45ef81b316c2 0x1a4c245892e8367) (w 0x6cc5b683a9056a 0x2f7c1828c3101e6 0xd7c1848339065a 0x2d1426e84b9169a)) (q (w 0x1bfc2c48a030e22 0x10c4ad80210b9e 0xc4c4e74279928e 0x3cc1cc8c310366) (w 0xd7c0d68305058a 0x156c2a38b45169a 0x2f7c49782b50a3a 0x224c20483d1091e))) (q (q (w 0x137438882791512 0x173c37f85891406 0x251c021895b0042 0x2c1c1768bfa81e7) (w 0xe5c1cf81b3058a 0x156c5ef8c1301e6 0x1c445a282791126 0x256c50184b909ba)) (q (w 0x251c37f85890b9e 0x76a079c0430042 0x58c173803901ae 0x2d344ad858301e6) (w 0x10c4a382690dfe 0x2c0c22d40398042 0x1e0425284a315aa 0x2c3c42a40438946))))) (q (q (q (q (w 0x35e2ce8451109e 0x3ce249897502f9 0x1eda0d6c039188d 0x6ce007800b0022) (w 0x145c28d844d0a01 0x5961fa816483b7 0x9e61ed80ff0565 0xa5e09982e90259)) (q (w 0x2ca09ec13d1809 0x173c50141898312 0xaf65cf87f2855b 0x3092170c2ad02c5) (w 0x642171c3d30e02 0x23e44ae84a909e2 0x145a174c6b90d66 0x24580416582ca))) (q (q (w 0x5a62c5816885db 0xab459482e702c5 0x12ca0b1cb4d0cd6 0x287a180c47509aa) (w 0x14841f08b231582 0xc9e2858b5c8637 0x114c03d8a250cb9 0xe7440141b18362)) (q (w 0xcd61fc83cc865b 0x17e480805f16bd 0xd7415a8c250895 0x181409b84f1099a) (w 0x20841cd87eb01fe 0x19b400182368673 0x84c12586310c66 0xbf417d827505a2)))) (q (q (q (w 0x196c32e89430cee 0x1dc11983390322 0x18343d588270b5e 0x7c4410878701fe) (w 0x2bbc415839b0fd6 0xd9219cc02b005a 0x18fc17d819105a2 0x36c33a86791286)) (q (w 0x3fc19c81f104ee 0x30c4306839b0fd6 0x5440e85af00ee 0x20ac41088230f0e) (w 0xb14015802d15de 0x6c41cd80d0802b 0x207c39781a51862 0x208400a8091104a))) (q (q (w 0xac0168aef1056 0x54419640158f0e 0x244397881f0db2 0x12d425c88230f0e) (w 0xb441280150052 0x1da41c089f481a3 0xf020a8c823027e 0x6c641480f7082a)) (q (w 0x17c48683710561 0x1b0441480a100e2 0x27d401380d10126 0xac0168aef002a) (w 0xdc402f82b08143 0x2840bf81b7014e 0x5440d889f5169a 0x1e1c09b813f0ed2))))))) (q (q (q (q (q (q (w 0xa425a86c11046 0x5401380d10126 0xac0168aef0736 0x19dc5ac805e8127) (w 0x634495865d01e2 0x1b043c3807713ea 0x209401484b50972 0x1fac0f88015004e)) (q (w 0xb4577882b0736 0x24c06882c50056 0x24e1c0835a80bf 0x1d8407b88d90412) (w 0x12d4411882900be 0x54013802d0052 0x9a40b140159862 0x160c5378a66805b))) (q (q (w 0x2861178b7680bf 0x29e5488b2307a1 0x1e61438079008d 0x3463cc81a71101) (w 0x27aa09fc3251745 0x2d8440641518512 0x1d4c302875e82c7 0x1034117856a8363)) (q (w 0x95612a89048413 0xf1c26984751459 0x1d545238884864b 0x3bc5bd432d8fea) (w 0xdfc2c786268673 0xf6c26084a686cb 0xfec2f386ec8723 0x109447e43c18436)))) (q (q (q (w 0x29ec00084168793 0x172433486ab07be 0x131c28385810f66 0x24dc28d85190e16) (w 0x1a5c34c89831332 0x872000c4510d26 0x17021efc3c50b1a 0x821fac49b0922)) (q (w 0x13e43d943fb95de 0x50c010440589ee 0x22042a4832c8287 0xcb64428ab910fe) (w 0x7a455b821304e9 0x197433b865b1286 0x19d44ae83bc83d3 0x102615585aa8427))) (q (q (w 0xaaa206c5c30041 0x1032155c5ab151e 0x244220ac46b0a3a 0x24bc010443b872a) (w 0x9e01386fe8897 0x4d2176c2ed0041 0x8b6104856b045a 0x70c0e281c10d0d)) (q (w 0x2a4c2ec8a16838b 0x116e4bf8020889b 0x32a230c60510ad 0xb04010447b8a42) (w 0xb0e16180208583 0x82244c5d70041 0x1704010448b8b7e 0x12ee29080208947))))) (q (q (q (q (w 0x8225fc9150041 0x16ec01044c58b6e 0x13462da8020899b 0x82269c5cf0041) (w 0x11d401044d78baa 0x11de23b802088eb 0x8223cc4790041 0xb2401044df8ba2)) (q (w 0x13862d785228593 0x82272c5cb0041 0x2a5c01044fb8dfe 0x13fe46b802089fb) (w 0x82280c5130041 0x2a5401043038606 0xb6e16d80208a07 0x82283c7010041))) (q (q (w 0x2aec010411d823a 0x144e57480208a1f 0x82290c5e30041 0x2bdc01045238dd6) (w 0x14b644980208a57 0x82298ca3b0041 0x2d3401045379372 0x150e33580208a83)) (q (w 0x822a8cb550041 0x285c0104487890e 0x157e2d788a68aab 0x822a5c54b0041) (w 0x100401042c7858e 0x15962d785de8803 0x822b3c8af0041 0x1e8c010456b9752)))) (q (q (q (w 0x2fe05f80208ae7 0x822bac77f0041 0x16bc010458d95e6 0x9a613480208b27) (w 0x82133c2670041 0xb8401041098212 0xbde17b802085c3 0x82065c0cb0041)) (q (w 0xdf401042ad855a 0xb8e171802086fb 0x820d5c1ab0041 0xc6c0104327864e) (w 0x29e05380208637 0x8200ac0150041 0xc04010402d805a 0xc9619280208603))) (q (q (w 0x822cac9850041 0x293401043f587ea 0x9e01380208b43 0x822d2cbaf0041) (w 0x11ec010444d889a 0xc1418a81ac8043 0x21ac260887688f7 0x31c0af817e8b4f)) (q (w 0x16c64b581908b5f 0x8662ce82190b35 0xed22cec451144d 0xe543f543b5878a) (w 0xd5c04f45b3834e 0x146436b86cd0fde 0x111c3f983050b66 0x27e3fa84f50f06)))))) (q (q (q (q (q (w 0x16d65be84c311cd 0x1fd43c185b30609 0xb9e17383408b67 0x17c313825d1385) (w 0x14cc244836d0b72 0x9840884341881a 0x14ce14f82aa86db 0x29d22dbc2e50b1e)) (q (w 0x16de2db82a103c2 0x16dc1c783890ec1 0xe3c2c7852a8b6f 0x18c1ae81628b77) (w 0x111c38d89370a32 0xc541d680b90d32 0x1cbc03e881e8173 0x2e620880b9104a))) (q (q (w 0x221439e807d10a9 0xb144e184c50172 0xa841498bc30822 0x77c53a8b6504fe) (w 0x16ec2db81e103b2 0x188c2e2862709ea 0xe3c299858f071e 0x1f34204407d8b1e)) (q (w 0xe2414f858f0c4e 0x202438e87848173 0x643b3880b101a 0x1f405c41d985ea) (w 0x78618a869e8173 0x444155825d08b5 0x153c165425d8b1e 0x10cc28883f50212)))) (q (q (q (w 0xbd412e826916be 0x4261a1807d03be 0x188c24d8a830a21 0x42413081df8c4e) (w 0x782084c07d0b1e 0x189c40c826111de 0x9762db858f06ca 0x12444b4855506d9)) (q (w 0x974541851109ae 0x77a12ec10900fa 0x163c12e880306fe 0x2e608480b900fa) (w 0x2e4295837f0071 0x116c08840b98b1e 0x1b142c78261124e 0xdfc01c80b90b8a))) (q (q (w 0x2e605c85c50d8a 0x1f405c835f03bd 0x115c28a407d8b1e 0x160c1c685a08173) (w 0xa8403780b48213 0xa9c2b185ac8223 0xfc08481110022 0x80c07b8a7f0dea)) (q (w 0x77e285819305ca 0x80e1c582a9174d 0x4bc19883370021 0x5e4066897904bb) (w 0x80c0ce807301c2 0x14340ef838b0b6e 0x1dca066c00d0326 0x77e43e87950336))))) (q (q (q (q (w 0x1bd41e8803f0069 0x18343b340358552 0x262a101c76f072a 0x18340ec42698552) (w 0x9740ecc105072a 0x66c071886b110a 0x77c1978203006a 0x64c0cb826900ea)) (q (w 0x16cc1d985b7001a 0x80e0668761072e 0x38c12e81d90f1d 0x13643c88be3006a) (w 0x77c13480750406 0x65c1cb85b30b6e 0x64c00680cd0ec2 0xafc01b8134819b))) (q (q (w 0xcc419b800e81c7 0x4d41c28c3883b3 0x38c34881d9076e 0x622071c497093a) (w 0x1bd41e88035007e 0x3343c88be301c6 0x65c13482a903be 0x38e3b085b70326)) (q (w 0x16a4007822f0269 0x187c074838501ba 0x1b5206ec1d9076e 0x2c12074c7b90336) (w 0xdc01a8bb30052 0xcbc06e807501d2 0xaa413485b701c6 0x64c3b0819703be)))) (q (q (q (w 0xaa453a4035819a 0x1ee40d2801280eb 0x2c15283b68027 0x5e40728013057e) (w 0x64c0af807500e6 0xe541c5850d019a 0x43a009c5b7006a 0x394097807388e6)) (q (w 0x76406e82a5001e 0x3340c98013000e 0xe5c2db80350a1a 0xe2c03a819c8027) (w 0x4e0098075806a 0x4d4071c2eb12d1 0x2b9c1c680e5133e 0x4440d38ad9054e))) (q (q (w 0xd417280f7007e 0x41c3dc40e98326 0x6260b98069025a 0x5e40838bab0725) (w 0x176c1c680e5052e 0x62457080ed054e 0x64c07b803f0222 0xf4417286f501d2)) (q (w 0xd4285850d019a 0x168c01840ed8026 0xa5c2278b67021e 0x33415385db16d6) (w 0x64c01a803f0222 0x4b401487b88063 0x2b84059817300d2 0xfc0c980ed0062)))))))) (q (q (q (q (q (w 0xb9437a80e901ee 0x142c28680cd07a2 0xf444cf8013006a 0x4e01a850d0a16) (w 0x142c286899f07a1 0x126404b4029806a 0x2cc0b980690a12 0x38c2274031816a)) (q (w 0xa40188b13071a 0xb9407b86f5007e 0x4c1e880cd0326 0xa601a850b0a1a) (w 0x113c097803b00e5 0xf4412080e50662 0xafc3484031872e 0xc201dc0dd076e))) (q (q (w 0x1d42db803b133e 0x4c1e880290716 0x143428580cd0326 0xe2c4bc4013806a) (w 0xd4009887d0656 0xa61ca8b068027 0xc60038acd0a7d 0xd63b7819b10d5)) (q (w 0x166a01dca0d031d 0x2c2414486971332 0x86c16b8372807f 0x2414584815104b2) (w 0x1b5c34d8451149e 0x1ce24986d11332 0x221203ac1f91095 0xc541d440cd96de)))) (q (q (q (w 0x38e27a846881bb 0x1ee2074c3990875 0x152433d40ed9782 0x6e40bd412f83e2) (w 0x1e140d0874882a3 0x272455684a282e7 0xe5c239815b0716 0x135426d81b902ae)) (q (w 0x6261c5894682f7 0x6e40bc819786ea 0x5ec39488d900da 0x43408784ad0236) (w 0xeda0bdc397000e 0x89c605819d8312 0x1c08681210372 0x1ca41e541df872e))) (q (q (w 0x1a41cc82ae83f3 0x30040fc817900d6 0x4340dc812103be 0x77e3948397000e) (w 0x77c09a89ef03b1 0xe5c003810d0372 0x5fa0efc72902f6 0x6e4035820388e6)) (q (w 0x2fec0f8843c8437 0xc146098c33035a 0xf4420783d307c2 0x1b4233820f072a) (w 0xb1436d847302fe 0x3c0de8229052a 0x6e408783b70436 0x39408b811902f6))))) (q (q (q (q (w 0x1c08681df01ce 0x45e0cb8729072e 0x30ca0bdc1570311 0x121c0d68c13025e) (w 0x1b6c1078397060a 0x4be1db827f058a 0xcdc0de83b7052a 0x11cc0c041978372)) (q (w 0xabc5ff812f0232 0x55c03081970372 0x11cc0ad412f80c6 0x4ba0efc1190303) (w 0x6e40ef83b70732 0x43408b815702f6 0x4be1cb8007021e 0x48609083b10155))) (q (q (w 0x2fac00780e50301 0x16c0dc812f0242 0x1840bd819700aa 0x43408b806302ae) (w 0x1ca41cb8007021e 0x16e2b0892c80ab 0xcdc15283950339 0x14940bc41178372)) (q (w 0x168c22788d900da 0x1ca407280070142 0x11bc03681828143 0x1c020844f11b2) (w 0x2822020c72901ca 0x28402083c508e6 0xaa414f800f01ca 0x1ca40fc81b91802)))) (q (w 0x18c0308b0c8083 0x4640ec806b02f2 0x15408b81f90082 0x1c087810d0372) (w 0x7d2020c729072e 0xd1a02ac1bb0552 0x1ca41e840618e52 0xd7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3579438404525023395843753461996332013001637917),(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,139104395960353),(10,105562713940032),(12,14362787926),(13,1271282688770091462077457424766480533688680471),(16,16711999669),(19,139104932954327),(20,1581086),(22,139104932823256),(24,4685801187413691864390695929626763),(26,85767947034655),(28,2039994),(29,26599578134303431016497166),(30,1080969475833340078),(31,34156139369243294849949728),(32,869281049879920779),(33,12618608874393092939858),(35,71946493676246668789299004826024402958),(38,239478555724302879372056982676053456799775627191435274),(42,8892253987565024190600),(43,15503081502),(45,9187564034427402395801),(46,15167774859),(47,139104396001501),(48,132506319429812),(53,14228750536),(57,1382800026556064457905028199057750219362140188),(58,117657945448526),(60,8782530966338704681682979587874833),(62,139104395567159),(65,123314123386405015691821122),(68,31435871780642546117820438),(71,9187523510829668024489),(73,1139531665762640029),(74,1035928528602734689),(77,297137347494716231541116469282),(78,708186330525489717430808944659),(79,995410428828237871),(81,34154552728566677006180377),(82,8855279414832968810608),(83,127008895606988),(88,515041091276016251770177159303),(91,12987016787981905428497),(92,12987016787981905887309),(94,26297162157928485549760526),(95,9335174029561080193193),(96,9150449853955188408377),(98,963870385950072966),(99,8117414157133615882380),(101,16711958709),(102,138555109081181),(103,117659959230487),(104,131948912058401),(107,111230326025496487961305136),(108,64987511238522682488291475),(109,31131869222130632009891854),(110,11806461178467179749408),(113,12987503185538090393632),(116,129757540262060),(118,864771402066083873),(120,1080969470195408960),(121,279805582297415733729571758112),(123,12886147105),(126,1080966172666748955),(129,103366957998188231465033759),(132,139104395632797),(133,64684246315537051739750414),(136,72845455256526777952116872),(142,136905574072502),(143,121510397894811),(146,11142342363015744405542),(152,136353804386393),(156,1080981568514555993),(157,279807093454649707523289243680),(158,102265050619931),(159,55315034689386229911437448),(160,86447346507247450219020379),(161,139104932872374),(162,136352327729185),(163,195611453197918226425913270294),(168,66498041229166870657138828),(169,102815814008966),(173,66497856892333821558685842),(174,7822338331537795268742),(177,1523808),(178,263423613855556575829800482028499307750227404151562266),(179,569517102317698549896393785358),(180,139103389319341),(181,10552379826725038841878),(182,160950038534037874867708354574),(184,8855274878243026100282),(185,837753100084658209),(186,34155069282443334821085215),(187,255044967790932804961032200217),(190,12618036865563303231567),(196,106115557179549),(202,2398328957002448101393),(204,7564079388915934544008),(209,31132238202052500856758289),(212,23879015370789649801011222),(213,136904365916328),(214,1523832),(215,12885639201),(216,16912678936),(217,1026922981702860968),(222,869298093518168209),(226,247723820377620494),(228,74962256293718157952106630),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,139104395853993),(234,1135039057291722886),(235,99515601338502),(236,8412584594056007590027),(237,8276094665860160089353458796740640),(238,8117432186374928293921),(240,36574286156377732552253472),(241,1035883994690215951),(242,23757471843),(244,86743637538542289527496718),(245,2089335797133173826439968242941962),(246,11437526317883373985814),(249,1139544860371943580),(251,118210990121095),(253,100953275899579284265820174),(255,1914087023150120998),(256,1040455773166362759),(257,7932946716396520423564),(258,819750800968704134),(259,1035929631336022183),(260,136355549880457),(261,1035927981531652230),(264,131957033410763),(265,412439344547089440561368749610893110755334),(266,12322843926036474355726),(267,871610736541923756916582121486),(268,61146921975065661993044060364001869858),(270,9150670557827942711496),(278,614090803631881119930512515220),(280,2398324455051618361358),(283,1342104577746755594),(284,12618009843414642122777),(285,18777373921610477701906416211834716191),(286,9334845201358951080026),(290,8855256894083166642233),(292,837765199746654346),(296,299616552525263421529146122272),(297,123314123386405014953541657),(298,279803768576604373966018437152),(299,37887480728195765903539943364824760456),(303,124258371403944),(305,515044717463179285298995609736),(306,113643491678320666228826199),(307,139104932290707),(309,12987052816778924843040),(310,12987052816778589241376),(316,257522661221303457866307723295),(317,436899197472727065),(318,1499182),(325,71946493708433412669367604883407241247),(331,7969808679346279465096),(342,139104932790441),(344,614090803521092542702476001312),(345,31435871654542306642878486),(349,11289920815357093109778),(350,837769589873172507),(351,8412584594056007590023),(352,12550840499),(353,12148170899),(354,1425454),(355,124259243843731),(356,12550824083),(358,6957173539756478022558477596229657),(359,1139535512979595432),(364,4612122915974116999197),(365,134155586945236),(366,279803768244540444497489870862),(367,1116998272918429726),(368,9335174022963070927020),(369,614090803447404671996309069888),(370,12886081569),(371,9150449855604658192552),(372,101250895091998261088796686),(374,126458266828947),(375,837755294678491163),(377,255041945144283810672975011862),(379,139102986346653),(383,15200626076826045120544),(384,118211795427478),(385,1121528813870317742),(386,12483739702),(397,127008023060618),(401,12322785372643577421855),(402,136904634458325),(403,139102516641949),(404,139104395927756),(406,614090803521047506708350033967),(409,1135039062660972716),(410,136128400686889749762659555718424179056646),(412,86441110935733452277014553),(416,76473598080718681052823762),(426,819738701105192983),(427,100059182391311),(429,139102986543292),(434,1139543211641364653),(435,138550679658550),(437,123617277192009961460531234),(439,20605407258874308076646580062158987298),(440,1116998272919207993),(443,14508844018487257410486286),(444,12482887707),(446,124259243876499),(456,103367622153040725921095702),(457,102264984453263),(465,279803768576604364068803043350),(467,282270278373169389826809610246),(474,136354006147224),(478,465523393786755840861655188370248951742470),(480,277330306792439746886575341625),(481,931005871798895162593184219232),(484,307042076661072441721976324130),(486,16617236399593237087901235419493253126),(487,9150666030035837517881),(490,3579060206902842753046),(494,139103053611165),(495,9335169526511208890573),(498,16912924726),(500,1040455773099180175),(502,3579082724901046706193),(505,891425031574052344718489354278),(509,15503769766),(510,1139543212178555060),(512,139102651064498),(513,1080963972637270070),(514,117269494288334069109948482),(515,64986551913254707258335368),(518,15168323762),(521,10551893420373029634070),(522,11946188883),(523,1486237360156401674),(526,5030631862443314122602504318738464),(531,131948911910927),(532,2064480),(535,15168282794),(540,1135033562148757543),(542,299615645461855750389538013198),(549,139104932741298),(550,9298276032866097447093),(554,1080990361923018823),(557,15839584426),(558,2028478670243140771177216585777168),(559,8707773033831969702026),(560,16912179278),(561,10588822942266880737311),(562,114912589840528),(564,12987016787981905813536),(566,1040450275608019079),(569,1810647),(570,14430150867),(571,14295916691),(572,14430134419),(573,102266795728953),(574,86444910960509036817276950),(579,15503802538),(580,16980549813),(581,16376414386),(585,12987016787981637378080),(586,279803768576604378913216659487),(591,7084401006900166336668),(593,16376283314),(597,1139536064614637756),(605,1892579),(607,102816350814342),(612,26297162157915291007500302),(614,15235440819),(616,16443531475),(617,16980582645),(619,16980549845),(622,1121521666105114777),(623,16712114389),(624,15436898419),(626,1135043460707549394),(637,139104932954332),(638,139103389278421),(639,15571148998),(640,136904701567177),(641,15839584458),(643,9150666051479401988294),(647,136904365793461),(649,1135043460707328178),(655,7084369463005371957271),(656,1135043460707287218),(657,127558852722888),(661,139104932954300),(662,139104932921528),(663,34154552733070276633559054),(664,136903292051637),(667,139103389049013),(671,8523413684433464967302),(672,139104932823228),(673,139104932790456),(674,594269254011623474709043724335),(677,9335174029561080250535),(678,1531950),(680,139104932913334),(682,16376455378),(687,16912957555),(690,76473708761177622731669619),(691,1117025208538054790),(692,9150634525731381903510),(693,139104932438173),(696,119311374590104),(697,127243907094936548807204902),(698,1026938374865649832),(700,1139543211641249949),(703,13097638680886774136866),(704,500916249596007452038377671161135122415682),(710,15571148966),(712,1121528812594897041),(713,115),(714,127007955665030),(716,105565598990369),(718,34155733468823776722993184),(722,136903694655641),(723,136345482371159),(727,66497856892333821558620298),(728,16624574865262352122691598),(729,12214255649),(730,240186664709775253519741476889),(732,1026919683100868776),(739,13872496542212319518776),(749,98967590600800),(760,1819518576525467666),(763,131957033476281),(765,76473745668169972097417368),(779,15839543505),(781,8560329705972183711912),(788,53199119357155448965939336),(789,14351864145614343323654),(790,36573843362457421347078166),(791,14499438098204019736582),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,1139543212044165293),(795,15089733908562725388294),(796,15089887040847405711394),(797,64680778336666088972140558),(799,3514655),(800,3547439),(803,3318037),(805,3449113),(806,3514649),(807,3547417),(808,1292558934397468686),(809,3416349),(810,2398324453952576544793),(811,3383583),(817,14647165183078376472610),(822,3186987),(827,3481903),(829,34155991687194967395319822),(830,3186995),(832,138548935098401),(834,3383607),(838,3547447),(839,931005871798895159290219675704),(845,3547457),(846,3252579),(848,14647165200672710262850),(849,3252585),(850,62476231120297846563851675032787419202),(851,15052993570294320398402),(856,16913317990),(858,132506722082961),(859,3514703),(861,837768498281513018),(863,281379259157627926092768140398049644469248166937772060),(864,118211594018951),(869,1080944184179867760),(873,15839543500),(877,9664061455),(878,1116998272918601785),(880,2941281),(882,10551929459065653248025),(890,1085492868750647441),(894,14362001441),(899,9335137993064728445102),(900,1134986279256858705),(901,12987052816778052313120),(902,12987070831177367224352),(904,1121521666105204940),(905,6288141257870824840332470433357874),(908,282270278373146871828672757766),(909,14027415690),(911,1022419930287661190),(912,9187564043226314383574),(914,12885540897),(916,229),(942,7121285482350571135129),(944,12886179873),(945,569510453225519528251844984854),(960,126449676247070),(985,14315123807345938333762),(987,102264380407942),(989,1445722008624758840),(991,24181431311140196295327758),(996,1135006073687965820),(1001,16926990841650492131713038),(1004,10551929453568162258958),(1005,125359158403281),(1007,819750800968704143),(1008,118761685377159),(1010,105557411618831),(1110,1080969473349263407),(1113,3383655),(1114,2629919),(1116,1139543211306008777),(1117,1364647868610920486),(1118,1117019159009239136),(1119,69518842983037269615321177),(1122,2941215),(1123,1292568830941724704),(1124,3449209),(1125,1445722007819452472),(1128,3088753),(1129,837722313356206107),(1130,1117012018828288152),(1132,1026940026482163865),(1133,3383599),(1140,279803768724178316658479456278),(1144,36573843430029008950460454),(1145,3481959),(1146,9150666051479267508390),(1148,3547423),(1151,11142297321521979711530),(1153,8855473083357954695207),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,14206428078128464511811598),(1157,9298276032309361516649),(1158,8412683683694915035271),(1160,1062973769357050028),(1165,118211527385238),(1167,126457864577158),(1169,10551974489564368805902),(1170,837771247731761298),(1172,139104396050640),(1173,29319698112917294823981070),(1174,1121523864993988761),(1176,19647258394216945615552526),(1177,851266649557827642),(1179,3514721),(1180,2892097),(1183,3481935),(1184,255041945181199821217651351566),(1185,3449143),(1187,2064570),(1188,1134987379708313724),(1190,29319845722916825407553568),(1193,11843201539279130247199),(1194,19647073926779507122053142),(1198,3449175),(1199,2810143),(1200,26599578080272879938953242),(1201,3383639),(1203,2547999),(1207,14508844000472858901004302),(1209,1117010367546597430),(1216,19647258394225192422604814),(1217,3383631),(1222,2941271),(1224,19647110820264355939139598),(1225,9150670557827942449320),(1226,124806650757288),(1228,3481969),(1229,1914091971019407408),(1233,1589806406348177440),(1236,1116998273120780461),(1237,1035927975893524519),(1238,65289669010057027776749704),(1241,1693488165703065656),(1242,13872496542762679066649),(1246,13208332681418425950255),(1249,139104396001450),(1250,136354006221005),(1253,139104597450972),(1255,19647258430258388293386262),(1256,11437445227251558137903),(1257,139103389049005),(1258,1612416766616289350),(1259,2064414),(1263,3449191),(1264,118211594215559),(1267,1026919682631073959),(1274,16913006656),(1275,1121523315305160857),(1278,596758433233301074223644999712),(1279,12986944727638752886809),(1282,118211594494102),(1290,10551893412126692425745),(1292,16926990841650492131688462),(1294,1581102),(1295,127008761258150),(1296,29319698144468883111936022),(1300,26296202859679909463449626),(1303,29319698112917294823981078),(1304,13577312604388730871887),(1306,123617129618052973334986786),(1308,96718234826095207838384153),(1311,34155991763780352463994912),(1312,55616491349509745386070151),(1314,74961333870937287085834423),(1316,10551929453568162258970),(1321,2515308503280075497729613917339700),(1323,1121523315976634537),(1324,1139544860908806301),(1326,1026919682631098536),(1327,1035927975088218151),(1330,544759208448090440205664985228),(1332,34155991687204313848217632),(1333,139104395952309),(1339,123615100291544634567647238),(1340,117269494144196338226946082),(1342,9150620988537844391975),(1357,118207567044679),(1358,12322780866295170981919),(1359,139104395952245),(1362,119311374639250),(1364,100949106358957323512569887),(1365,139104395952316),(1366,1135043461982617789),(1367,1044962122311000233),(1368,132505111470256),(1371,11437373169657520111647),(1372,1035927976296177703),(1374,10551947455322220896270),(1377,571996609764109550677930729494),(1379,1035946125889290374),(1381,8707773032181896937610),(1384,127008760782983),(1385,1040450275608436886),(1386,12617969311018801094687),(1387,62871706577752443885592712),(1388,139104395796656),(1390,83569394008097),(1391,132506319282349),(1394,6442835983),(1395,864790096045736000),(1400,8486466149785069477952),(1402,121510397894802),(1405,131947905630289),(1410,435806883542358030672054009992),(1411,1523742),(1412,11806425149670160719904),(1415,13577348635934797389872),(1416,111225640025577860217970735),(1423,11806208974138932191257),(1424,968367938397724810),(1426,23878056036510077672480790),(1427,614090803558139179633424572587),(1429,12322888959833724805134),(1439,117570471175457090184601610),(1442,14362820694),(1448,7302553929377092452842147573727270),(1453,122406174417886809864421391),(1455,139104395854000),(1456,786491),(1466,108202661326189092844003375),(1469,10551893420373096783894),(1473,23878683284360327426474001),(1474,139104395591761),(1475,279807093454708262015361998880),(1476,1080949679992332315),(1483,963870381855465495),(1484,240186664156269352916145717279),(1485,66497856833787026402918545),(1488,76472675437228434505547921),(1489,55617266144289887205113992),(1490,76472675473257231524511897),(1491,139104395690160),(1494,65288783413198209518993543),(1496,113643491624268673533354039),(1498,16913399920),(1505,1026919682966642856),(1509,3579078221848289452046),(1510,102258474082319),(1512,1135009372759752872),(1513,16912613392),(1518,515041091275998237371667669128),(1519,12483493912),(1520,98967590600794),(1524,8855139800492855271457),(1526,869298643206905946),(1527,9335137993064527020204),(1529,7121285486749087408273),(1530,124258371461259),(1533,1523790),(1543,12322861933837510909966),(1544,12483428368),(1545,15436562534),(1547,1117024663345430617),(1548,1117010367815032890),(1550,13208765039629923311714),(1554,1035945574924869696),(1557,105565599309857),(1560,12886425664),(1561,16107651184),(1562,16107626608),(1567,56825306493165181198278796),(1569,1035933474257379361),(1574,62870636635067122243977356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2432036c72911b1 0x1ca400840a18e52 0x3e394800e8023 0x1c42005c7290015) (w 0x1ca43ed410f8e52 0x48639484dc822f 0x16e2097c7290a0d 0x1ca425541798e52)) (q (w 0x6063948a5c82f7 0x95a0cbc7290de9 0x1ca42ba419d8e52 0x6ee3948bc28373) (w 0xafa0efc72913cd 0x1ca417041f58e52 0x6ce39481b283f3 0xff2107c72905c5))) (q (q (w 0x1ca4053421b8e52 0x89e394844c814f 0xc20ecc72903b1 0xcd408a40318e52) (w 0x20e2120c4230226 0xe7412bc8050c1a 0x9fc1af8ba684bb 0xc541d680dd04d3)) (q (w 0xf7454f81e08527 0x2e9c56c854706be 0x2fba0f0c5830b52 0x12ec303884500fa) (w 0x20d214ac34304ba 0xa9649f829f953a 0x181442285370435 0xa5440284bb1072)))) (q (q (q (w 0x20d454e8788852b 0x1b9c35b83bb0772 0x7c41dc83bf0a7a 0xa5441e825d0fa2) (w 0xaa60d3883a852b 0x1a5c1dd83b90549 0x20fc14482a9075a 0xc543c482a5852a)) (q (w 0xee414f42ab9086 0x20d214fc9830776 0x151c2cf883b08a2 0x6a441a42af925a) (w 0x1d34157883701fe 0xaa41528a390612 0x20fc14483bb0772 0xa7c37d8693052a))) (q (q (w 0xaac40e87890fa2 0x95c1ca87d1103a 0xe6c402425784ba 0x20e412b87ed0c1a) (w 0x97653581de84af 0xa56040814f0319 0x211a14fc1970b55 0x632152c74f0dca)) (q (w 0x68444342a9918e 0x67c18981468557 0xce445a8b1e855f 0x78c52f419f833e) (w 0x23540df826283c7 0x13f403542638142 0x72a15fc5890ade 0x7dc25982cb88f2))))) (q (q (q (q (w 0xb861e2806d1642 0xb8e15783951059 0x3bc3cc875910a2 0x1fec17087590f32) (w 0xc6c12182c51206 0x189a121c39b048e 0x2ed415f847306a6 0x1241d342438486)) (q (w 0x29243ec82fd156e 0xafe12b88f90d1a 0x2de0da89a3016d 0x95c27c84f714a5) (w 0x13bc27984c8836b 0xb8604582e9088a 0x122a155c2ab0f3d 0x79c25d858d1366))) (q (q (w 0x232417c82fb056a 0x29c56942e99286 0x11b416542eb80d6 0x17dc09542cb8966) (w 0x5e40c98aaf045e 0x30cc593859d1222 0xb0c06483d30682 0x12dc2aa816317f6)) (q (w 0x11e41be82c7081a 0xed425c8411078a 0x9c21780650596 0x13f417585890a06) (w 0x18d412e40c98976 0x13fc09783fb0aae 0x9c06481cb07ce 0x10bc2818065085a)))) (q (q (q (w 0x13f417583c50b12 0x33428b40278976 0x19e446489370bd2 0xa1c5e940658cea) (w 0x194138827f015e 0x64c218842913ea 0xbc409585030c2e 0x144c2c283950b8a)) (q (w 0xb041da812f0916 0x251c11f81810a1e 0xc6c1008027058a 0x151c56884b9000e) (w 0x7f401281e709fe 0x29c217823307f6 0x1961f384bb08da 0x29c17584750965))) (q (q (w 0x251c1be8152815f 0x194057842f004e 0x17c53540278976 0x89c244855480bf) (w 0x32626f84a2815f 0x62a02fc05f0435 0x2962066c2f912ce 0x106c131857b09a2)) (q (w 0x11cc2478007072a 0x10bc26886208257 0x65439c812b0b12 0x90c239854b079e) (w 0x12d40328207176a 0x944f080330056 0x1e640f38c35005e 0xe54416839d058a)))))) (q (q (q (q (q (w 0x13fc257840c804b 0x81411180270976 0x30d41ce80250416 0xeac0b283a8804b) (w 0x195c32986930d9a 0x109c55e8bcb0cb2 0x1dd45c48881120e 0xb141af83810ec2)) (q (w 0x222c3de839d06ba 0xe54416879910e6 0xda406e403384ae 0x1a8c33181e507e6) (w 0xa0411b866f0d3a 0x1a4c13a8277050a 0x197432b89df0cee 0x240c2138abd0cb6))) (q (q (w 0x121c16288990257 0x18c3ba8761073a 0x1e644168033014a 0x21cc1218045072a) (w 0x1ef423c86cb176a 0xd0c61a87fb1116 0xe7409582c480c7 0x20b405287750ec2)) (q (w 0x2ed443983950066 0x1ef402282470f32 0xd0c61a87fb1116 0x240c17140339132) (w 0x1e641ce8759058a 0x214417680eb020a 0x103425d80330d96 0x30d43fd859300c6)))) (q (q (q (w 0x260413f80b08067 0x1ce42bb871b0862 0x1c44c89030346 0x1e643fd882d084e) (w 0x1b040138bb50b12 0xe04310876109a2 0x2ed42398589085e 0x41c0fb830100d6)) (q (w 0x1e64416819f0eb2 0x90c1ae839506be 0x30d43fd839d058a 0xfea031c8510066) (w 0x3bc15740a587ce 0xb1405089030eb2 0x5641c0839d06b6 0x1c61a87fb0f32))) (q (q (w 0xe5441680330012 0x9401980a5176a 0x96239806310a2 0xf8c035809302b1) (w 0x2ed42398401004a 0x18c0198009000e 0xce54e8798804b 0x14f428e8bf50822)) (q (w 0x23cc1ce82c51206 0x3ac17c8689127e 0x214461a87fb158e 0x9416481cd056a) (w 0x24fc01940639132 0x104416287130d12 0x18c2668bf5073a 0x30d41ca882d079e))))) (q (q (q (q (w 0xb240e682b510a2 0xb445083d3004a 0x11cc5da83eb07fe 0x162427e80308067) (w 0xc61ce845b0976 0x9fc3ac84471899 0x9d411884410e72 0x21443cc8427032a)) (q (w 0x1c4c3448677127e 0x22841e7841100b2 0x50c02e8bf5001e 0x240c41687fb13a6) (w 0x16661a8031058a 0x43450c811b03b9 0x1fec0758799084e 0xc2429683ce80bb))) (q (q (w 0x23cc29c854700ba 0x12c407582fd0d12 0x16428e84cd158e 0xad43fd82c51206) (w 0x73401888990582 0xe5461a80250592 0xc40198473073a 0x90c01282c9039a)) (q (w 0x1aa018cc35176a 0x41c0fb830106b6 0xb1421382310eb2 0x9415a8c350ff6) (w 0x2ed41ca882d0f32 0xd44018839d08e6 0xbc0524025804a 0x344416402f80ca)))) (q (q (q (w 0x241c5f485168063 0x6d2019c8810272 0x17b428b870d05aa 0x195c1f788c90d9a) (w 0x25845178a290cb6 0x69c02cc0ff1492 0x1fec445882d079e 0x94619405d9142)) (q (w 0x18e23c80d8804b 0x1602032c2570c6d 0x95c350409384ae 0x29612b87b28143) (w 0x18aa058c2570d4d 0x95c31740d184ae 0x46e12b8a7681b3 0x7aa095c2570d49))) (q (q (w 0x95c5ad412f84ae 0x54e12b8b3e8273 0x1c62002c2570009 0x95c023415984ae) (w 0x59612b8252808f 0x1320bcc2570799 0x95c11d404d84ae 0x68e12b845c833f)) (q (w 0x6a041c2570105 0x95c145401b84ae 0x72e12b81da836b 0x1e20edc2570781) (w 0x95c000407984ae 0x77612b84048003 0xbba0f5c2570481 0x34020416182c2))))))) (q (q (q (q (q (q (w 0x76e29381da8083 0x16d2100c47315e9 0x130c0bb42058342 0xae406880a482ef) (w 0x2e8a052c2f90b8e 0xa8c14e87c903ea 0x20cc01b80710156 0x1a040d281a70e7e)) (q (w 0x1ac3cf8193110e 0x1d7c180894903ee 0x34c25142078556 0x3840c18151155a) (w 0x1cfc419807108e6 0x221c34081a5034e 0x2814259806b09b6 0x64c10380d388f2))) (q (q (w 0xaac3af83010f3e 0x1e7c0c980d282a3 0x34e155875f0602 0x251c4998a6517e5) (w 0x7c433d827f0c1a 0x1144017889d1216 0x215c23988011146 0x1c41cb8055058a)) (q (w 0x69c39f88330122 0x136c4438681034a 0x25243f0802300da 0x21e40a8807701a6) (w 0x1e7c0c982ab0ebe 0x5c27c81788047 0x44c28b851b07f2 0x1a2c3268937022a)))) (q (q (q (w 0x1f4c17c80cd0092 0x7aa02ac0ef0342 0x145c28d8017029e 0x24dc08a818b1246) (w 0x3bc0d0864d0c7e 0x37c32385f0802f 0x68408980bb091a 0x2940ac40bb85aa)) (q (w 0x53c00e84f907ee 0x62c49185170a36 0x192432786570dae 0x17bc17d82d50176) (w 0x5c38a868b136a 0x133c0d080ef00aa 0x1e7c0d38832802f 0x1bc1c78182803b))) (q (q (w 0x2963dd83ac80ab 0x77205dc7050b3d 0x110400f83f101a2 0xa540a584eb087e) (w 0x41c01b8296803f 0x34e073806a81a3 0x2f7a06fc1a10051 0x203206fc0df072a)) (q (w 0x37c089cb61072a 0x45625d861a81bf 0xa8c0de875d0311 0x246c0ae414f81be) (w 0x2cc0ec81f500e2 0x48c08c86290156 0x4661db815b01ce 0x15607080550021))))) (q (q (q (q (w 0xe4c0bf8069012d 0x56c08c81270fc2 0xe641db833100aa 0x4a425940558716) (w 0x16bc61f819d01aa 0x414070801100de 0x8042594011801a 0x45c56b40d582b6)) (q (w 0x56c06a806d0252 0xe4c5cd899481ab 0x80402a81190a42 0xcec06a81270966) (w 0xedc1988011124a 0x1043db4055872e 0xcc40088055020e 0x53c0c980df076e))) (q (q (w 0x2fb430686ba8023 0x53c0088383070e 0x41c5204011872a 0x2a423980c68083) (w 0x11cc0c14055880e 0x10402a81d700d2 0xe540d9833101ca 0xa740a7819301be)) (q (w 0xe0c5e840558022 0xa7402a83750716 0x58a008c14f0022 0xd202ac3950336) (w 0x441ca87670c1a 0x3a2008c02900aa 0x1aa02ac5890976 0xe5460840a987c2)))) (q (q (q (w 0x440898029034a 0x2cc21b80aa8023 0x894130800a8053 0x26b2055c0b502fe) (w 0x1bc035800b07c6 0x1f84056406f80e2 0x441728193006e 0x3da063c01101ee)) (q (w 0x39c03740d58022 0xdc0688133025a 0x31c06a810705ca 0x443b080110326) (w 0x31e621887e80df 0x4fc02082e70305 0x444153800b01ca 0xdc05a84db020e))) (q (q (w 0x1d8403680710326 0x106008806f05ca 0xc1c12484cd085d 0x57c2d780ab04c2) (w 0xac00480070736 0x2b404880b5007a 0xb943b080710326 0x9d42b986748057)) (q (w 0x1dc2a481f1002a 0x5401380c6802b 0x104018802b0b66 0x51408386c108e6) (w 0xb1405a827f09b6 0x64c01b80ad0122 0xb943b0806d00e2 0x4407b806f0022)))))) (q (q (q (q (q (w 0xae00882e4802b 0x44015803701ed 0x10d40cc85768057 0x34409982250376) (w 0x1f840fb806b0052 0xac083812d01ce 0xb9400a876101ee 0x58a015c1930022)) (q (w 0xf600880379856 0x8e0118605035d 0x1d84003803d0702 0x10600880f7020e) (w 0x41c00386270045 0x1b408b8041086a 0x4407b802b002a 0x7600e8886802b))) (q (q (w 0x80a011c10505d9 0xf40c9815700d2 0x55407080628057 0xf400a80ed097e) (w 0x56008876101ee 0x6bc1c086050039 0xf43b080150056 0xa2008c01105ca)) (q (w 0x162427d40158452 0xa60498468803b 0x1052015c51d13a9 0x7c45ba82fd056a) (w 0x10622389fc807b 0x17a031c01b1441 0xe8c16240698976 0x1c6469886a80df)))) (q (q (q (w 0x2460e181c104ed 0x1f62049c29b053d 0x19436f40ab88c6 0x118442440ad83ca) (w 0x356034894681a3 0x3ac07f80271689 0x15e417b899481bf 0x396306880681c3)) (q (w 0x30ca073c1530c61 0x13a43df40d581aa 0xb145e6819f09da 0x1e9c4068451073e) (w 0x3a65fd860d101e 0x202c076c17504f9 0x124a074c0e91092 0x1acc0c58469003e))) (q (q (w 0x37c174865b0d9e 0x1fa4060880d08a2 0x183440787a71032 0x7e07280d501d2) (w 0x196c06e83490315 0xc5406f82e90d2a 0x7c40588770fe6 0x7e61880d501d2)) (q (w 0x7c0d7860d0b32 0x287c069822c803f 0x34e05384bb0b1a 0x35622485050a31) (w 0x18e406fc1650395 0x9f2072c0d5063a 0x24dc13640e9833e 0x622886990002))))) (q (q (q (q (w 0x1a52082c08b04f9 0x14a4518410785d2 0x131c0e541118a4e 0x2c606a870b0162) (w 0x1ef2089c0fb031d 0x2da08cc1c1024a 0x9641e440b78522 0xc841d28b0f0b3e)) (q (w 0x65a091c549063e 0x272c60881d309ae 0x11cc1f680e1024f 0x4a64a3880700be) (w 0x1f40f082990365 0x5f4403412d8742 0x306413586cd12c6 0x304c0d68129168a))) (q (q (w 0x201a094c80d003e 0x3a63d3880f01d2 0x1a6c46486bf01b9 0x28fc36b86cf051a) (w 0x201c3d3880f08d2 0x2e945d081b3041a 0x1d2460881b708e6 0x1fa40608017016e)) (q (w 0x5844a3813701d2 0x3f42a487a7101e 0x13b427884f30252 0x304c0d6813d1016) (w 0x3cc4034017803e 0x304c00b8b451832 0x13cc09480fd003e 0x4f440584ed09e2)))) (q (q (q (w 0x2e0c0934017901a 0xde423982c501c2 0x2de4a3839f00be 0x42405b812d0579) (w 0x2de0d6813d128e 0x2dc43980ed06f1 0x3863068349069e 0x12e40f28c1d0969)) (q (w 0x232408d85ef0dbe 0x1a5407580fb1166 0x11ec06e89cf0d26 0x21cc2a480e1057a) (w 0x304c0d68593016e 0xd3c1a4834d003e 0x18ea05bc60d0f6a 0x1c42d384470036))) (q (q (w 0x22c0b6827f16be 0xe7c1bc82c507b6 0x2d1430687b5069e 0x11ec4e7401b928e) (w 0x18a070c2bd172e 0xf6c03885a715f6 0x2d14070801b06f2 0xd341a487b5016e)) (q (w 0x7c60980170c1a 0x1b3413540178b26 0x18e03c86b88037 0x272c31384d10e0d) (w 0x232c1d440718b06 0x106c1508aca816f 0x114c1ef85ab1822 0x25410b8007088e)))))))) (q (q (q (q (q (q (q (w 0x24fc366880d0b06 0x2f340c6865d0cae 0x202c40c839f058a 0x48c1d54095900e) (w 0xaa432b87050d26 0x2f34144818d008e 0x25440a839f058a 0x206c40c87a7101e)) (q (w 0x285440340959026 0xc041d080930e5a 0x3ac0778b450e92 0x1a4c32b818b1492) (w 0x24e3f485830526 0x15f434788d11461 0x152431286270b8a 0x3864098819102a))) (q (q (w 0x132c4cc89370051 0x2dc34b8699098e 0xa6228854901ba 0x2de403847301c1) (w 0x2dc5a28c1900b1 0x206c407802906be 0x205404a87e91016 0x203440388131032)) (q (w 0x25406088190126 0x7c40d8593002e 0x117c003891e80b3 0x874035842b148a) (w 0x272c31388b909ae 0x11cc1cf858300e2 0x1c0768c34800f 0x24a2003cbfb128e)))) (q (q (q (w 0x30ca015c05f0056 0x2cac223802b01da 0x196c32e89df127e 0x2fec1ed8947031a) (w 0x1c5a281051826 0xdbc619400797f6 0xa4c2f5848506c2 0x1a4c11e85ef01ba)) (q (w 0x196c32b827f1192 0x6b44a3818d0552 0xae306886d0f6a 0x2e9c4c981e1093d) (w 0x1c603e85830536 0xd8c14780e70199 0xa4534834506c2 0x183443687b515f6))) (q (q (w 0x1c461981630a92 0x1ec04082c51822 0x6b44a38bfb0116 0x1c182847b0056) (w 0x5c02c801f1826 0x183c4a340078b26 0x1e01b8c31000e 0x1b4c52b858703bd)) (q (w 0x12ec2c68061014e 0x201a00bc5530042 0x74087401f82e2 0x21c0894021805a) (w 0x23e40fd818e8053 0xae36689830dae 0x1ab422183d70141 0xb7432e8417127e))))) (q (q (q (q (w 0x96c5d34037831e 0x16638389c317de 0x2a2030c55900d5 0x13f429f816900aa) (w 0x251c01784bb0732 0x21ca02ac473072e 0x21e4034839900de 0x21ac2d388490c0e)) (q (w 0x1bc40a40718c1a 0x201c4a380690732 0x3fc0388c19101a 0xc1401c8055168a) (w 0x27140534055872e 0x6441a5865080df 0x1f7c05940718b62 0x23d4108829d0412))) (q (q (w 0x6f412f81b9022a 0x2b7416d8c110912 0xd41c58327034a 0xe4306894702c6) (w 0x440c983970976 0x251a01ac39900aa 0xd425d805980b2 0xc245d640358732)) (q (w 0x13fc561853f0412 0x306403783d307f6 0x201c01c81ad05c2 0x16cc07f81931016) (w 0x5cc00886fd072e 0xb1402a8035101a 0xe6425d80590976 0x1560e380ac806b)))) (q (q (q (w 0x26ac2a488bb04ed 0x1546098c33035a 0x7fa02cc0fb030e 0xbf4042868900aa) (w 0x6b44d580db0a92 0x16403dcc131866 0x5340a4834d069e 0x24aa02cc60d0c16)) (q (w 0x2bec045843d1536 0x8d402a407d9092 0x277c33b853904ee 0x2060c6865b0cba) (w 0x58c0d689ab00f9 0x3fc5a28c131866 0xb1402c860d01d6 0x1f61cb80350732))) (q (q (w 0x21403f82b700a9 0x152403882fd0a72 0x304c61981ad1356 0x62c32d894313be) (w 0xb141cb805900fa 0x183430580350732 0xb1202cc397060a 0x3fc01a839900f6)) (q (w 0xe5c2d980110dfa 0x53402c860d0c16 0x1ee1a7834d0292 0x2fea03ec03510e1) (w 0x1f40f880710116 0x16cc00886fd01fe 0xe64162807b072e 0x2aaa02cc0590c1a)))))) (q (q (q (q (q (w 0x251c09e84730716 0x21e1cb8b9700f7 0xc145fd808b01b5 0xb1401a83971826) (w 0x18341a6834f010e 0x2041d7823c810f 0x3d42c1808b0c4e 0x2fec23989ab01f6)) (q (w 0x304c1828947035a 0x182c3068035072e 0x2063068397172e 0x2fec4d5808b00e1) (w 0xe5c038c60d060a 0x21c1628081006a 0x1f202cc0590732 0x6141a6834f01b6))) (q (q (w 0x4437e80ff0c1a 0xb141cb80590b66 0xd4038407d8732 0x16cc00886fd01fe) (w 0xe64162839700b2 0xb440ac405980fa 0x7c404282fd05f6 0x13cc40540498092)) (q (w 0x12d425c84951256 0x7c5e6843d07a6 0x3ac07f8b45100e 0x205401c8819101a) (w 0x1fa41cc82c503e2 0xd402c8813072e 0x62c024818e80e3 0xda03ec8f90d1a)))) (q (q (q (w 0x120c210805109d2 0x23a41d1890905ba 0x1c4403801f179a 0x7c440a880d101e) (w 0xe5c3f48399058a 0xde01a80591026 0x1b0c49f83231439 0x201c00f839107b6)) (q (w 0xe440c80351026 0x1fa400886fd01fe 0x1644068037072e 0x157c1cc8564803f) (w 0x85a01bc03909c2 0x9fc4058947170a 0x19dc49f86cd04ea 0x2f340c6865d0cae))) (q (q (w 0x1ec1cc82c503e2 0xd440980ff168a 0x7c40683970fd2 0xaea028c059100e) (w 0x19f417e82370006 0x196c31889430cda 0x2424125830f0632 0x2f34592814716f6)) (q (w 0xdc1cc82c503e2 0x1e9c407880700a2 0xe5c3f480351026 0x7c02c80391032) (w 0x30c16886328007 0x7b417e82fb0496 0x1a3413b82750826 0xe44363864111f2))))) (q (q (q (q (w 0xb140f88807179a 0x1bf41cc80ff0b26 0x1e9c40780030022 0xe5c3f480351026) (w 0x16401c8819101a 0x23406c86428007 0xd62b1806a803f 0x25a01bc1cf0391)) (q (w 0x9bc181405184de 0x1c6137861a80b3 0x45203dc26f0a7d 0x4437e408184de) (w 0xe0018b06810f 0xe0018007160d 0x1e260804104d9 0x1062b585a503f1))) (q (q (w 0x72010c4730041 0x10602081210a1a 0x1a001c0390005 0x1a01cc2931272) (w 0x8840384007926e 0x1c625d82090b1a 0xa5c4d4821f03bd 0x156c047408d8266)) (q (w 0x24e2be8218811f 0x15f449b80e309f5 0x256584813b0d32 0x14ac27a857d170d) (w 0x25604a835f0a82 0x1e1c3c887990f16 0x28623b80c8812f 0x29e5528af50059)))) (q (q (q (w 0x2a60e781cd0915 0xa056c0d501bd 0xe5400140b38686 0x3062a68002816f) (w 0xa061c2c10005 0x8fc00140c986f6 0x3561238002819b 0xa06cc4bf0005)) (q (w 0xd7400140db86b2 0x3861c0800281bf 0xa071c0b3046d 0xd4400140e78736) (w 0x3b61a9800281d3 0xa079c37f0005 0x14dc00140fd8a62 0x160598004820b))) (q (q (w 0xa084c71f0005 0xb3c001410f97ea 0x4564e980028227 0xa08dc0b30c65) (w 0x2cc166412395be 0x4a61be8002824f 0xa096ca590005 0x2cc039413386ca)) (q (w 0x4ee05982be80e7 0x122001c16b0005 0x2cc03e40498166 0x226c081885480fb) (w 0x10c4b984c10f3a 0x44442640438032 0x21dc30288a88167 0x4ec01486dc8207))))))) (q (q (q (q (q (q (w 0xa607f868d156e 0x21da088c9530751 0x274444e413b8282 0x23fc0f1413d9002) (w 0x496144812504e6 0x14444800110fd 0x7c40f780f5009e 0x14bc4c882a914be)) (q (w 0x70c3078315120a 0x16a000c0c10512 0xf4254404f867a 0x70c08c87aa807b) (w 0x264413483a880b7 0x4fe33880e28233 0xea20a0c56f01bd 0xa0414280e506d6))) (q (q (w 0x1a4c36680e5815a 0x38e07182768293 0x5365bd895f0721 0x29e4097866d01c5) (w 0x190404880470502 0x3c42618a2081c7 0x2094612874b0a3e 0xf6c01e412f8942)) (q (w 0x138c2058b04829f 0x3cc08981f9017e 0x32626981f30192 0x32407081410c45) (w 0x2a406c80510142 0x50c2a880210182 0x14c05a405189a6 0xab4115817b17ba)))) (q (q (q (w 0x3a42fd833f017e 0x3405380fd0896 0x134c2a8802100a2 0x1fd404a87fa801b) (w 0x19c03b8a190216 0x15bc06f82b501b2 0x188c0b783090ada 0x6fc070812d0bf6)) (q (w 0x50c060809709a6 0x3dc00c812f019e 0x3600685510042 0x24c4184835f0bf5) (w 0x134c36d88ad1322 0x14606080f7012e 0x241406d83090bf5 0x1b3405380330896))) (q (q (w 0x4240c586570d26 0x134c006813704ce 0x1440a180c1012e 0x33c07b8019025e) (w 0x1d1a006c5510042 0x28640b387f502ee 0xab425c85450116 0x1894184833f09ea)) (q (w 0x30404b84d30bf6 0x3f407b8019019e 0x112c074844b056a 0x2405385510042) (w 0x37a004c021001a 0x30c07e856f023e 0xb4089833f0c46 0x50c2698543055a))))) (q (q (q (q (w 0x242b88328801b 0x260738021001a 0x30425d83e100f5 0x8606b83c2801b) (w 0x1a5434b88c91332 0x341588289120a 0x135c2be858900d6 0x30431286270b8a)) (q (w 0x432016c02506e2 0xce25d80270252 0xa2401f80d71179 0x94445f80a4807f) (w 0x15f431085c50786 0xd7c070813b007e 0xa24239802d007f 0x1a5446486930cae))) (q (q (w 0xac448286971332 0x241b880250066 0x82016c0c101ee 0x189431385c50afa) (w 0x1a4c32b8289007e 0x1a5c4cc86951192 0x3dc1b882b1120a 0xb401784730182)) (q (w 0x11f2010c0250012 0x129c36388f90052 0x165403d81e707a6 0x164c06084bb00ae) (w 0x240c05540298032 0x9543cc84270ff6 0xdc4158832d083a 0x17bc42a402d81ee)))) (q (q (q (w 0x258c47c870f16f6 0x151c1e984a70d8e 0x2c0fe858d07f6 0x15c0148105022a) (w 0x33c098802d0976 0x164c06080210032 0x8607b800906e2 0x22e42bb819708c9)) (q (w 0x135c26880ed03a6 0x4cc4e58627132a 0x160c02f847314d6 0xce0178032805b) (w 0x207c3a581771055 0x46201fc787104a 0x2dec04586570d26 0x212413d884a80a3))) (q (q (w 0x8e2029c0510e9e 0x1e0c3c0879d024e 0x14c30787430f22 0x640678069007e) (w 0x30407b8021005a 0x2600483710b26 0x20ac07781f1028d 0x863c387eb103e)) (q (w 0xfe19c8a5f0145 0x22010c0210e95 0x3c4102400981ce 0x14e412881f0e96) (w 0xa9404e82d90009 0x1d3c03a885704f6 0x2b9432b864b0f5e 0x1a5403f80850116)))))) (q (q (q (q (q (w 0xa2448289910d26 0x522002c0cf0032 0x1fec3ec89910cae 0x1d6444587bd1146) (w 0x14213888110a2 0x116a002c0cf0032 0x93416b89990126 0x24c432e81c10466)) (q (w 0x22c5bd8b2506ee 0x17e06082890a6a 0x19e3a783130fdd 0x14033805f0489) (w 0x15c00480c100a6 0x164c01980cf0032 0x1c8402c407581ee 0x12ec06085e500ea))) (q (q (w 0x1402940598066 0x196a002c0f70032 0x207c418800305d2 0x14e2c980570fd6) (w 0xf1c00585570a45 0x12ec09184e5015e 0x1ebc026874e8017 0x1a6c47c864f109a)) (q (w 0xec363807f0116 0x14c005846b094a 0xdc40988029000a 0x2406080f700b2) (w 0xcc067801900ae 0xba43fd40058b26 0x264432d82891142 0xce060808b16f6)))) (q (q (q (w 0x1fbc42a81071209 0x304029803310a2 0x14ba019c59300ae 0x1fba026c08b0872) (w 0x195c026874f007e 0x844eb89050d26 0x3dc06080050012 0x10e4592403f804a)) (q (w 0xc4c1b3404d8182 0xa2402681b106aa 0x13603380250182 0x14e3a183130f05) (w 0x2401f89f5009a 0x2b201fc0f7000a 0x2424366824b0c72 0x3bc0f886570ec6))) (q (q (w 0x844918317061a 0x1d2c41987e51056 0x209c41287eb103e 0x8607b87870f56) (w 0x1d5c44480e51139 0x26440a38ab903e2 0x195c36686930116 0x394400404d96f6)) (q (w 0x1343fb87f50e8e 0x19dc34986cd0122 0x26445bd865d0cae 0x3bc0d8404d8116) (w 0x2004302835480b3 0x166060804d00b2 0x1b7c37789b516a1 0x1a4c1d4836b0c26))))) (q (q (q (q (w 0x1a1414286e90e2e 0x3bc17d865500fa 0x1fbc52f884f10ae 0x21343d7884b0e9e) (w 0x165c060859300b2 0xbec342814880b3 0x1644eb407592aa 0xf9418981b080b3)) (q (w 0x8407b803f00b2 0xfe0608009000a 0x44436b861913fd 0x297c427885700fa) (w 0x134425874f0fde 0x1d2026c0c10b26 0x1e0c3cb879f03e2 0x1e4c3a1878b0f22))) (q (q (w 0x136060804d0efa 0x304189814f0ead 0x1664ef895d1286 0x1fd43a381770ff1) (w 0x3045bd865b00b2 0x33c026806700a6 0x3dc010803f0032 0x39c00280090182)) (q (w 0xf142ad8522800b 0x32c06683330302 0x22f42b940098976 0x1fd455c887f110a) (w 0xe43ce40218182 0xe62c187830f22 0xfe24a84f31255 0x14aa002c0b70009)))) (q (q (q (w 0xab40fc81130b16 0x25ba026c0050b4a 0x2ae457288810512 0x297a029c791104a) (w 0x1665cc89910116 0x22643ec88c51379 0x19e3cc842708aa 0xc228899b0cb9)) (q (w 0x92c185857e8007 0x2424592814703ca 0x19c07f87d903d2 0x1ef442889031116) (w 0x164c3cc882d084e 0x250c01e40678182 0x1f432d86c70dd2 0x207c4158c250fb2))) (q (q (w 0x3fc2c980c10fca 0xa1c14f872a807b 0x26a03ac0c104fe 0x24c41bb8941049a) (w 0x11441ea8003038a 0xc2c14480ff0116 0x1a140248a488007 0x3fc2c980c10cae)) (q (w 0xdac04185168093 0x1a4c17f8b090c32 0x25bc03e86d70092 0x213c42687af10ae) (w 0x164188800314be 0x19c01e80530512 0x1794060859301fe 0x11ac00540038032))))))))) (q (q (q (q (q (q (w 0x164c02b80290076 0x10640d5400b8032 0x4a44fb806b03aa 0x1426d8501005e) (w 0x18404040298976 0x304004808f085e 0x12ec08e84df0052 0x253402940098aa2)) (q (w 0x19c01e80ff0512 0x1fea014c0190182 0x1fac3fa87ef033e 0xd7c01487a50fee) (w 0x162404b84f50a56 0x12e426d8121003a 0x140608143009a 0x1ae410b401d8012))) (q (q (w 0x22c22881b50056 0x22543e3887910ae 0x18644c040298512 0x1144015843908d2) (w 0xa406882890116 0x27d400284db0182 0xa64eb8429004a 0x275c014800307c9)) (q (w 0x752001c01d0012 0x2625d802f0252 0x7647484e905b9 0xa6060802701d6) (w 0x6407f84c10745 0x3043f2881f0052 0x208c3f5859300ae 0xc412882d1062)))) (q (q (q (w 0x1ac06a842e8053 0x4a427e800d006e 0x17a006c4bb005e 0x3fc01986dd062a) (w 0x3400c859300ae 0x100c5e580728057 0x1fbc3f9835712e6 0xac3d287f70fea)) (q (w 0xa42c980570182 0xae001800d0c1e 0x1fec1e780ff0065 0xc00680190056) (w 0x6a2006c59300ae 0x43c1e980d10822 0xbc00480eb00f6 0x2625d80c1004e))) (q (q (w 0x3fc01983150205 0xa400680090032 0xf94001859300ae 0x12e401f4009801a) (w 0xf4c00e80eb096a 0x1f9440f80f1087a 0x36060882b03e2 0x1b5c56a84e704d5)) (q (w 0x3fc260807d0d8e 0x20ac411800d0032 0x164c3f588251062 0x3600180090182) (w 0x7653e8b2510a9 0x22c3428a5f05f5 0xc5448289910d26 0x760608289003a))))) (q (q (q (q (w 0x6d40cf86b90429 0x21dc42a808b08a2 0xa2444887c5110a 0x212404580008053) (w 0x13b40cf40018182 0xa2429782a914be 0x241434b89990166 0x1fc09c813e8057)) (q (w 0x35c12780010056 0x844cc805b024a 0x1a4c34a869711b6 0xa240148315120a) (w 0xc00e80f50182 0x2ea000c00d0012 0xa243f78403036a 0x1ffc2a487f70f4a))) (q (q (w 0x3400087f50ff2 0x600180090182 0x362a485730d29 0x1e5c3ce890503e2) (w 0x43c3878305be 0x606080090006 0x2ac27680490035 0x2264481801900ba)) (q (w 0x305c4398881079e 0x1e6401287fb1142 0x1ac200dc0c10b26 0xc544828439001a) (w 0xf944fa80c10206 0xc004801b0002 0x45c0e9400181ce 0x14ac27d804d0226)))) (q (q (q (w 0xb82001c5830286 0xb400c8af101fe 0x1a441187eb103e 0xb82004c0c10002) (w 0x21dc42a80ff07b6 0x6406087ff1136 0x360348003005a 0x14434c80071095)) (q (w 0x160c07f83150526 0x135c04f89ca800f 0x30413f807516be 0x13bc021401b8b06) (w 0x11c35c86c71552 0xc01680190036 0x1fe43fa87f70f4a 0x1fcc06083570fde))) (q (q (w 0xb400c800d000e 0x400480690182 0xe40168018800f 0xc003878705be) (w 0x1ae460740038002 0x15dc5e9841100f2 0x2f8406685870b22 0x30404587b510da)) (q (w 0x10440318440800f 0x16442bb870917a6 0x1f1c3e480cd0b0e 0x22c0038605112a) (w 0x13c060842901a2 0x136c2d28017064a 0xc00089f5000a 0x107c23f81da800f)))))) (q (q (q (q (q (w 0x2cac05e84a70a76 0xbcc35c86c70dd2 0x1f404583db028e 0x3fc21c86b101a2) (w 0x165c2c980070032 0x400b80c10006 0xc4eb800307ca 0x24fc54e80d0800f)) (q (w 0x16340f382fd0d12 0x104400782b50aae 0x12bc08780af081a 0x3ac03d856707a6) (w 0x304013802f0252 0x2a004c4bb0246 0x40c06884c10116 0xc00080c10852))) (q (q (w 0x6407f8019000e 0x1c00180010012 0xd2004c00307ca 0x2c2005c5ad1562) (w 0x154032853d0dc2 0x7dc1e98567008a 0xc04036806b096a 0x4f2006c593000a)) (q (w 0x1a3407180dd05a6 0x15429e86e90d36 0x7dc1e98567008a 0x304036806b096a) (w 0x164c0028301062a 0xa9c005400f912a 0x51c0758301032e 0xc540ca8bd3000a)))) (q (q (q (w 0x32005c0c10872 0x3c30287b510da 0x3ec00585690d6a 0x51c5e980eb01ea) (w 0x1ac406881950116 0x1401184290872 0x2e0608103062a 0x40c358814d01a1)) (q (w 0x2c00c80ff0852 0x406089f507ca 0x275c00380090006 0x12000c0e70006) (w 0x157427f40038082 0x6bc17083d3041e 0x454082872515ce 0x4406084bb00d2))) (q (q (w 0x21c07f87610006 0x52c0c840078002 0x224374811b11f2 0x28d436f81e50a72) (w 0x2b52004c30f0632 0x2574132812b0902 0x116422b86751192 0x24141867b04ea)) (q (w 0x7c42a4862d0b26 0x2607f84c10182 0x11c429c898d15a9 0x74436f813903ca) (w 0xc3c18c8593146a 0x3fc06081f10c5a 0xef427380b88017 0x1c0c4b1893715aa))))) (q (q (q (q (w 0x23fa006c0ff0df6 0x167c12784250426 0x2c141800d161e 0x1524004808500fe) (w 0x2606084c101fe 0x2e2c180130c4d 0x1c0638009035d 0x21c3d58827104a)) (q (w 0xc400181450c1e 0x43b080e10016 0xfa400a80d2800f 0x2625d80050b1a) (w 0x87c04680c50269 0x4142ed800903fa 0x12ec0378071022a 0x440c980050182))) (q (q (w 0x384005800305ca 0x68a002c0010ec2 0x2664588859f084a 0x9e41ec8689097a) (w 0x22f415982fb0c5a 0x21ec00280c71572 0x1c0d383150512 0x16cc172809901fe)) (q (w 0xc40018145010e 0x43b080e10016 0x12c00f40058182 0xf6c320827511fe) (w 0x23c438b810101f2 0x7c42a48bb10c5a 0x1e5c16f82890982 0x1df43c380570f22)))) (q (q (w 0x5140058031000a 0x1d8406080e10006 0x16cc17280990b26 0x27d4001c001010e) (w 0x69c0018428800b 0xc4eb8001000a 0xb701ce 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h79 h95 h97 h103 h109 h112 h117 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4049,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u98 Z1828 98),(R Z3123 u128 128)⟩,⟨⟨Z315,(R Z4137 u112 112),Z315,Z315⟩,Z1184,(R u34 Z2125 34),Z3560⟩,⟨Z532,Z1369,Z2341,Z3830⟩,⟨Z722,Z1536,(R Z2778 u53 53),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z382,Z4163,Z382,Z382⟩,Z1224,Z2170,Z3635⟩,⟨Z599,Z1412,(R u117 Z2525 117),Z3895⟩,⟨Z784,(R u95 (R Z1600 u79 79) 95),Z2897,Z3981⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u117 Z1059 117),(R (R Z1982 u47 47) u55 55),Z3339⟩,⟨(R u1 Z421 1),Z1268,Z2229,Z3719⟩,⟨Z624,Z1442,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),(R (R Z2961 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2056,Z3467⟩,⟨Z486,(R u82 Z1316 82),(R Z2270 u112 112),Z3784⟩,⟨Z671,Z1501,Z2691,(R Z3940 u79 79)⟩,⟨(R u82 Z912 82),Z1780,Z3015,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,(R u98 Z1839 98),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z319,Z4141,Z319,Z319⟩,Z1191,(R u34 Z2134 34),Z3577⟩,⟨Z548,Z1394,Z2345,Z3848⟩,⟨(R Z746 u47 47),Z1541,(R u117 Z2787 117),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R Z3228 u125 125)⟩,⟨⟨Z391,Z4167,Z391,Z391⟩,Z1228,(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z611,Z1427,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z790,(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4104 u103 103) u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2013,Z3432⟩,⟨(R u65 Z440 65),Z1280,Z2236,Z3729⟩,⟨Z630,(R u61 Z1457 61),Z2652,Z3924⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2977,Z4016⟩⟩,⟨⟨⟨Z275,Z4123,Z275,Z275⟩,(R u82 Z1120 82),(R (R Z2062 u103 103) u112 112),Z3495⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),(R u61 Z2284 61),Z3792⟩,⟨Z702,Z1512,Z2697,Z3946⟩,⟨Z922,(R (R Z1794 u97 97) u103 103),(R (R Z3092 u59 59) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z1852,(R u61 Z3183 61)⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,Z1202,(R u98 Z2148 98),Z3613⟩,⟨Z565,Z1399,(R (R Z2377 u109 109) u112 112),Z3860⟩,⟨(R (R Z750 u31 31) u47 47),Z1547,Z2795,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u98 Z1938 98),Z3321⟩,⟨Z403,Z1232,(R (R Z2217 u111 111) u123 123),Z3680⟩,⟨Z615,Z1432,(R u98 (R u82 Z2586 82) 98),(R Z3906 u103 103)⟩,⟨Z795,(R u95 Z1637 95),(R u61 Z2919 61),Z3995⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4110 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),Z2019,Z3445⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),Z2247,Z3761⟩,⟨Z634,(R u95 Z1474 95),Z2673,Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2994,Z4020⟩⟩,⟨⟨⟨Z288,(R Z4127 u109 109),Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),Z2077,Z3524⟩,⟨Z519,(R u82 Z1334 82),(R u61 Z2295 61),Z3810⟩,⟨Z713,Z1516,(R u117 Z2736 117),(R Z3952 u112 112)⟩,⟨Z935,(R u34 Z1801 34),Z3111,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z984 18),(R u117 Z1888 117),(R u61 Z3187 61)⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,Z1215,(R u98 Z2157 98),Z3618⟩,⟨Z594,Z1403,(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨Z780,(R u127 (R u95 Z1588 95) 127),(R (R Z2880 u55 55) u64 64),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4083 u109 109),Z175,Z175⟩,Z1051,(R u98 Z1948 98),Z3328⟩,⟨(R u1 Z411 1),Z1251,Z2223,Z3688⟩,⟨Z619,Z1438,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),Z2948,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4114 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2028,Z3462⟩,⟨Z455,(R u18 Z1302 18),Z2258,Z3765⟩,⟨(R (R Z666 u79 79) u109 109),Z1479,Z2681,Z3936⟩,⟨(R u82 Z906 82),Z1754,Z3001,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z308,(R Z4132 u109 109),Z308,Z308⟩,(R u95 Z1157 95),Z2106,Z3542⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2331,Z3823⟩,⟨Z718,Z1532,(R (R u117 Z2751 117) u125 125),Z3959⟩,⟨Z950,(R u34 Z1812 34),(R (R Z3118 u123 123) u128 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4050,(R u1 Z12 1),(R u1 Z12 1)⟩,Z963,(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z316,(R Z4138 u112 112),Z316,Z316⟩,Z1186,(R u34 Z2128 34),Z3561⟩,⟨Z541,(R u95 Z1372 95),Z2342,Z3831⟩,⟨Z723,Z1538,(R u117 Z2781 117),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4069 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z383,Z4164,Z383,Z383⟩,Z1225,(R (R Z2191 u47 47) u59 59),Z3637⟩,⟨Z605,Z1413,(R Z2538 u97 97),Z3896⟩,⟨Z785,Z1606,Z2898,Z3982⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u117 Z1064 117),(R (R Z1983 u47 47) u55 55),Z3384⟩,⟨(R u1 Z423 1),Z1271,Z2230,Z3721⟩,⟨Z625,Z1447,(R (R Z2645 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R (R Z2058 u103 103) u112 112),Z3488⟩,⟨Z489,(R u82 Z1319 82),(R Z2271 u112 112),Z3787⟩,⟨Z694,Z1502,Z2692,Z3942⟩,⟨(R u82 Z914 82),Z1781,Z3017,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4055 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u98 Z1840 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z320,Z4145,Z320,Z320⟩,Z1192,(R u34 Z2135 34),Z3578⟩,⟨Z558,Z1395,Z2374,Z3849⟩,⟨(R (R Z747 u31 31) u47 47),Z1542,(R u117 Z2788 117),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1010 82),(R u98 Z1932 98),Z3317⟩,⟨Z400,Z1229,Z2198,Z3661⟩,⟨Z612,Z1428,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z792,(R (R Z1630 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4105 u103 103) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z2014,Z3434⟩,⟨(R u65 Z441 65),Z1282,Z2240,Z3756⟩,⟨Z631,(R u61 Z1465 61),Z2653,Z3925⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2978,Z4017⟩⟩,⟨⟨⟨Z281,(R (R Z4124 u109 109) u112 112),Z281,Z281⟩,(R u82 Z1121 82),Z2064,Z3496⟩,⟨Z512,(R u82 Z1329 82),Z2285,Z3795⟩,⟨Z704,Z1513,Z2699,(R Z3949 u103 103)⟩,⟨Z924,(R (R Z1795 u97 97) u103 103),(R (R Z3093 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4059,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),Z1854,(R u61 Z3184 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4150,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1212,(R u98 Z2151 98),Z3614⟩,⟨Z588,Z1400,Z2448,Z3861⟩,⟨Z777,Z1552,Z2799,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z1942 98),Z3324⟩,⟨Z404,Z1233,(R (R Z2219 u111 111) u123 123),Z3683⟩,⟨Z616,Z1433,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨Z796,Z1643,(R u61 Z2930 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4111 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),Z2020,Z3452⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),Z2252,Z3762⟩,⟨Z643,(R u95 Z1475 95),Z2678,(R Z3930 u109 109)⟩,⟨(R u82 Z901 82),Z1746,Z2995,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4129 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2089,Z3536⟩,⟨Z522,Z1337,(R u61 Z2296 61),Z3813⟩,⟨Z715,Z1525,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3954⟩,⟨Z936,(R u34 Z1802 34),Z3112,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3196⟩,⟨⟨Z377,Z4156,Z377,Z377⟩,Z1218,(R u98 Z2160 98),Z3619⟩,⟨Z595,Z1404,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨Z781,(R u127 (R u95 Z1592 95) 127),(R (R Z2881 u55 55) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z176,(R Z4085 u112 112),Z176,Z176⟩,(R u117 Z1053 117),(R u98 Z1949 98),Z3333⟩,⟨(R u1 Z414 1),Z1260,Z2224,Z3691⟩,⟨Z620,Z1439,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),Z2958,Z4004⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4115 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2031,Z3463⟩,⟨Z460,(R u18 Z1303 18),Z2259,Z3769⟩,⟨(R (R Z667 u79 79) u109 109),(R u95 Z1484 95),Z2682,Z3937⟩,⟨(R u82 Z907 82),Z1763,Z3003,Z4026⟩⟩,⟨⟨⟨Z309,(R Z4133 u112 112),Z309,Z309⟩,(R u95 Z1166 95),(R (R Z2112 u97 97) u109 109),Z3543⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2332,Z3826⟩,⟨Z719,Z1533,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3960⟩,⟨Z952,(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u98 Z1836 98),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z317,(R Z4139 u112 112),Z317,Z317⟩,Z1187,(R u34 Z2131 34),Z3572⟩,⟨Z542,(R u95 Z1384 95),Z2343,Z3832⟩,⟨Z726,Z1539,(R u117 Z2782 117),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4070 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z385,Z4165,Z385,Z385⟩,Z1226,(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z606,Z1423,(R u34 (R u18 Z2551 18) 34),(R Z3897 u79 79)⟩,⟨Z786,Z1617,Z2901,Z3983⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,(R u117 Z1065 117),(R (R Z1984 u47 47) u55 55),Z3397⟩,⟨(R u65 Z434 65),Z1274,Z2233,Z3722⟩,⟨Z626,(R u61 Z1454 61),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2965,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4121,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R (R Z2059 u103 103) u112 112),Z3491⟩,⟨Z497,(R u82 Z1323 82),(R Z2275 u112 112),Z3789⟩,⟨Z695,Z1503,Z2693,Z3943⟩,⟨(R u82 (R Z916 u66 66) 82),Z1782,Z3071,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u98 Z1841 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z322,Z4147,Z322,Z322⟩,Z1197,(R u34 Z2137 34),Z3579⟩,⟨(R Z559 u79 79),Z1397,Z2375,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1545,Z2793,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u98 Z1936 98),Z3318⟩,⟨Z401,Z1230,Z2200,Z3665⟩,⟨Z613,Z1429,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z793,(R (R Z1631 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z3988⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4106 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z2016,Z3437⟩,⟨(R u65 Z443 65),Z1285,Z2241,Z3758⟩,⟨Z632,(R u61 Z1466 61),Z2655,Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2990,Z4018⟩⟩,⟨⟨⟨Z282,(R Z4125 u109 109),Z282,Z282⟩,Z1126,Z2065,Z3517⟩,⟨Z513,(R u82 Z1331 82),(R u61 Z2286 61),Z3799⟩,⟨Z706,Z1514,(R u117 Z2732 117),Z3950⟩,⟨Z926,Z1799,(R (R Z3094 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u18 Z982 18),Z1867,(R u61 Z3185 61)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4151,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1213,(R u98 Z2152 98),Z3616⟩,⟨Z590,Z1401,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z778,(R u127 (R u95 Z1583 95) 127),Z2805,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4079 u103 103),Z139,Z139⟩,Z1037,(R u98 Z1943 98),Z3325⟩,⟨Z405,Z1235,(R (R Z2221 u111 111) u123 123),Z3684⟩,⟨Z617,Z1436,Z2594,(R Z3908 u109 109)⟩,⟨Z797,Z1649,Z2946,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4112 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2021,Z3458⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),Z2253,Z3763⟩,⟨Z650,(R u95 Z1476 95),Z2679,(R Z3931 u112 112)⟩,⟨(R u82 Z902 82),Z1751,Z2997,Z4023⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4130 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2093,Z3539⟩,⟨Z524,Z1341,Z2329,Z3816⟩,⟨Z716,Z1529,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3957⟩,⟨Z937,(R u34 Z1810 34),Z3113,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4065,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z1905,Z3220⟩,⟨⟨Z378,Z4157,Z378,Z378⟩,Z1222,(R u98 Z2161 98),Z3620⟩,⟨Z597,Z1406,Z2488,Z3875⟩,⟨Z782,(R u127 (R u95 Z1594 95) 127),(R (R Z2883 u55 55) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,Z1057,(R u98 Z1950 98),Z3335⟩,⟨(R u1 Z417 1),Z1265,Z2226,Z3706⟩,⟨Z621,Z1440,(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2033,Z3464⟩,⟨Z471,(R u18 Z1305 18),Z2265,Z3773⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1498 u125 125),Z2683,Z3938⟩,⟨(R u82 Z909 82),Z1765,Z3004,Z4027⟩⟩,⟨⟨⟨Z310,(R Z4134 u112 112),Z310,Z310⟩,(R Z1178 u119 119),Z2117,Z3553⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2333,Z3828⟩,⟨Z720,Z1534,Z2753,(R Z3961 u79 79)⟩,⟨Z953,(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z965,(R u98 Z1837 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z318,(R Z4140 u112 112),Z318,Z318⟩,Z1190,(R u34 Z2132 34),Z3575⟩,⟨Z547,(R Z1391 u123 123),Z2344,Z3842⟩,⟨Z735,Z1540,(R u117 Z2783 117),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),(R u34 Z1918 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z387,Z4166,Z387,Z387⟩,Z1227,(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z607,Z1424,(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z787,Z1623,(R (R Z2906 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4103 u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u117 Z1069 117),Z2011,Z3418⟩,⟨(R u65 Z437 65),Z1277,Z2235,Z3724⟩,⟨Z627,(R u61 Z1456 61),Z2647,Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2968,Z4015⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,(R u82 Z1119 82),(R (R Z2061 u103 103) u112 112),Z3493⟩,⟨Z498,(R u82 Z1325 82),(R u61 Z2282 61),Z3791⟩,⟨Z701,Z1510,Z2696,Z3945⟩,⟨Z917,Z1792,Z3091,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),Z1850,Z3177⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,Z1200,(R u98 Z2145 98),Z3602⟩,⟨(R Z564 u79 79),Z1398,(R (R Z2376 u109 109) u112 112),Z3858⟩,⟨(R (R Z749 u31 31) u47 47),Z1546,Z2794,(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u98 Z1937 98),Z3319⟩,⟨Z402,Z1231,Z2211,Z3670⟩,⟨Z614,Z1430,(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨Z794,(R u95 Z1634 95),Z2912,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4108 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2017,Z3439⟩,⟨(R u65 Z446 65),Z1288,Z2242,Z3760⟩,⟨Z633,(R u61 Z1467 61),Z2671,(R Z3928 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2992,Z4019⟩⟩,⟨⟨⟨Z287,(R Z4126 u109 109),Z287,Z287⟩,Z1129,Z2068,Z3521⟩,⟨Z518,(R u82 Z1332 82),(R u61 Z2293 61),Z3800⟩,⟨Z712,Z1515,(R u117 Z2733 117),(R Z3951 u109 109)⟩,⟨Z934,(R u34 Z1800 34),(R (R Z3096 u59 59) u64 64),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),(R Z1877 u53 53),(R u61 Z3186 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4152,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1214,(R u98 Z2154 98),Z3617⟩,⟨Z593,Z1402,(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨Z779,(R u127 (R u95 Z1586 95) 127),Z2859,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,(R Z1048 u53 53),(R u98 Z1944 98),Z3327⟩,⟨Z406,Z1247,(R (R Z2222 u111 111) u123 123),Z3686⟩,⟨Z618,Z1437,(R (R Z2615 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z814,(R Z1658 u128 128),Z2947,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4113 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1093 18),Z2025,Z3460⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),Z2257,Z3764⟩,⟨Z652,Z1478,Z2680,Z3934⟩,⟨(R u82 Z903 82),Z1752,Z2998,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z300,(R Z4131 u109 109),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2100,Z3540⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2330,Z3817⟩,⟨Z717,Z1530,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3958⟩,⟨Z949,(R u34 Z1811 34),Z3117,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4067 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u34 Z1906 34),Z3223⟩,⟨⟨Z380,Z4162,Z380,Z380⟩,Z1223,Z2166,Z3632⟩,⟨Z598,Z1407,(R Z2513 u53 53),Z3881⟩,⟨Z783,(R u127 (R u95 Z1597 95) 127),(R (R Z2884 u55 55) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,(R u117 Z1058 117),(R (R Z1979 u47 47) u55 55),Z3337⟩,⟨(R u1 Z420 1),Z1267,Z2228,Z3716⟩,⟨Z622,Z1441,(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4117,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2053,Z3465⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),Z2269,Z3774⟩,⟨(R (R Z670 u79 79) u109 109),Z1500,Z2690,Z3939⟩,⟨(R u82 Z910 82),Z1770,Z3013,Z4028⟩⟩,⟨⟨⟨Z314,(R Z4135 u112 112),Z314,Z314⟩,Z1182,(R u34 Z2119 34),Z3559⟩,⟨Z531,(R u95 Z1368 95),Z2339,Z3829⟩,⟨Z721,Z1535,Z2768,(R Z3962 u79 79)⟩,⟨Z961,(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
