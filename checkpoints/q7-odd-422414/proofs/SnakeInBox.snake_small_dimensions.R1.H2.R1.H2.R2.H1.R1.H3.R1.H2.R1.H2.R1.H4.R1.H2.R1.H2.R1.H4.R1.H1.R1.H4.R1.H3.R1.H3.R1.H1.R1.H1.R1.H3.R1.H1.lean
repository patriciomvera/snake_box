import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436636262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16443220149) (lf 120410684874907) (lf 3359035)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 103916399599773) (lf 61029942616163) (lf 3309941)) (node (lf 434221) (lf 14564335817) (lf 13577312605488510992464) (lf 131951596797976)) (node (lf 12684992653) (lf 132505178595473) (lf 14020088513050675347548) (lf 16241680498))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 35737953558569) (lf 123709890977949) (lf 3359055)) (node (lf 121506572230805) (lf 4228309023) (lf 66527500755017) (lf 3359103)) (node (lf 56628540203047) (lf 1679437) (lf 134156727894194) (lf 126454307012636)) (node (lf 96218677297294) (lf 1089990970819895490) (lf 778303) (lf 105565330604086))) (node (node (node (lf 936845489248256136) (lf 136354072559706) (lf 936845489248256136) (lf 936845489248256136)) (lf 106115288604825) (lf 6510338127) (lf 3408225)) (node (lf 10671538318) (lf 1663171) (lf 109412288176133265261412394) (lf 9664225296)) (node (lf 11342766217) (lf 1695823) (lf 8121147495) (lf 123155906297886)) (node (lf 132504104607919) (lf 118211661586583) (lf 3293443) (lf 123157785346106))) (node (node (node (lf 100066162573463) (lf 16644874360) (lf 100066162573463) (lf 100066162573463)) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 6509797393) (lf 56630151028807) (lf 8855504637150434525356) (lf 10200834072)) (node (lf 129204361732267) (lf 1712209) (lf 16712016089) (lf 1335363)) (node (lf 133603213631667) (lf 119311441666201) (lf 3326245) (lf 126456722931776)))) (node (node (node (node (lf 92919001391241) (lf 16107724912) (lf 92919001391241) (lf 92919001391241)) (lf 93696104730989123407757334) (lf 120410617757850) (lf 3522875)) (node (lf 50031738707987) (lf 139101174472861) (lf 108203214782563847118798886) (lf 3424633)) (node (lf 1482915) (lf 1663051) (lf 16175177905) (lf 86871887822876)) (node (lf 61026049810471) (lf 132505178546321) (lf 16980549853) (lf 100067235512366))) (node (node (node (lf 96217938927759) (lf 14631485530) (lf 96217938927759) (lf 96217938927759)) (lf 66524279136281) (lf 139103322218701) (lf 3162451)) (node (lf 990895282651873428) (lf 4362575921) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 127005875314855) (lf 6241787981) (lf 2007157) (lf 136349911810076)) (node (lf 35737416622121) (lf 7852499029) (lf 2072801) (lf 119858981978166))) (node (node (node (lf 5570453523) (lf 126458870415456) (lf 5570453523) (lf 5570453523)) (lf 1531963) (lf 6375989279) (lf 3514795)) (node (lf 4362330141) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 15637815465) (lf 43435743043599) (lf 7986798647) (lf 128653464518686)) (node (lf 132504104607889) (lf 118761685827734) (lf 3514795) (lf 128655343566906))) (node (node (node (lf 101715094462613) (lf 133056342933606) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860085) (lf 8634112179769926238370) (lf 3309933)) (node (lf 6510092313) (lf 127008023060679) (lf 7584211023) (lf 102264782405656)) (node (lf 1053937981860438178) (lf 62128917192783) (lf 8389615723) (lf 1753251)) (node (lf 1482805) (lf 9150593986187708924056) (lf 3408175) (lf 136352327729216)))) (node (node (node (node (lf 109962438312073) (lf 16913031292) (lf 109962438312073) (lf 109962438312073)) (lf 101717107859607) (lf 68725718605853) (lf 3473729)) (node (lf 120409073885339) (lf 4362592315) (lf 127558852821190) (lf 3219847)) (node (lf 1482925) (lf 58829979607051) (lf 63228563054643) (lf 105563585773596)) (node (lf 91277957943849737030778894) (lf 1728595) (lf 1139544861982818492) (lf 14362722350))) (node (node (node (lf 95668115996815) (lf 16644751480) (lf 95668115996815) (lf 95668115996815)) (lf 106115288719541) (lf 139103053652125) (lf 3391835)) (node (lf 2080595991) (lf 12953526449) (lf 8855486620552901755048) (lf 85771570872336)) (node (lf 1035927981128999074) (lf 15906480331) (lf 68727597867061) (lf 100066161770526)) (node (lf 62125695688721) (lf 14295916693) (lf 2040001) (lf 128655075131446))) (node (node (node (lf 116560313417877) (lf 138553498501216) (lf 116560313417877) (lf 116560313417877)) (lf 94905178124558541550665754) (lf 12986944728738600517712) (lf 3342691)) (node (lf 6509813785) (lf 1679561) (lf 68727060930667) (lf 126453501706256)) (node (lf 1400875) (lf 114912858300615) (lf 66528306077785) (lf 138549069316126)) (node (lf 32439284441139) (lf 66526426865689) (lf 3440927) (lf 138550948364346))) (node (node (node (lf 119309428007049) (lf 133056611369066) (lf 119309428007049) (lf 119309428007049)) (lf 68723839311917) (lf 860261) (lf 3441009)) (node (lf 319523) (lf 7047028807) (lf 7449960495) (lf 113259898847256)) (node (lf 4094042157) (lf 123709085573325) (lf 8255332443) (lf 1335397)) (node (lf 7852236853) (lf 51133398278219) (lf 3522863) (lf 1753283)))) (node (node (node (node (lf 112161729937549) (lf 13825253454) (lf 112161729937549) (lf 112161729937549)) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 119859250970779) (lf 4228341815) (lf 127008761233574) (lf 3441021)) (node (lf 1368103) (lf 981897982156300482) (lf 111830139851395168316571698) (lf 119857237147676)) (node (lf 792729753094504590) (lf 133605092925651) (lf 974943) (lf 128654538260526))) (node (node (node (lf 114908697059465) (lf 126458467762266) (lf 114908697059465) (lf 114908697059465)) (lf 136902151184567) (lf 9298167940976811278492) (lf 3342685)) (node (lf 86441664369572064459407374) (lf 614467) (lf 61030076801067) (lf 95667175669776)) (node (lf 7046832169) (lf 15906611405) (lf 139104664576213) (lf 13087522846)) (node (lf 106114751783085) (lf 14832803989) (lf 1135043461647171776) (lf 105565599039546))) (node (node (node (lf 100615985504407) (lf 16107044965) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 15101272273) (lf 3539303)) (node (lf 1946361873) (lf 1876173) (lf 110016382146554406048989228) (lf 136349106503696)) (node (lf 58827831894059) (lf 936862535504150670) (lf 13872496543863466033208) (lf 12483584058)) (node (lf 92487031301390908245950482) (lf 119311441764505) (lf 3178789) (lf 14362869824))) (node (node (node (lf 972878684850651272) (lf 136355548954736) (lf 972878684850651272) (lf 972878684850651272)) (lf 106115557187757) (lf 1908965) (lf 3359091)) (node (lf 1368227) (lf 14027399367) (lf 1974385) (lf 10201374744)) (node (lf 11611234445) (lf 132505178595529) (lf 8255135803) (lf 15704342563)) (node (lf 16443154611) (lf 104576584825607806998102042) (lf 3522871) (lf 15033983072))))) (node (node (node (node (node (lf 1589410) (lf 15704342595) (lf 1589410) (lf 1589410)) (lf 1499191) (lf 120960977617098) (lf 3391803)) (node (lf 32437673615379) (lf 139100906021021) (lf 65427989127239) (lf 3342709)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 13577312605488510992432) (lf 133051108442136)) (node (lf 15906349229) (lf 123709085556881) (lf 14020088513050675347516) (lf 16643981347))) (node (node (node (lf 25840603750411) (lf 133054732320846) (lf 25840603750411) (lf 25840603750411)) (lf 35737953558553) (lf 139103053766813) (lf 3408207)) (node (lf 121508719730843) (lf 4228243487) (lf 66527500754985) (lf 3383707)) (node (lf 88859811120682653817520134) (lf 5436448843) (lf 134156727763122) (lf 128653330300956)) (node (lf 1450033) (lf 1089990970954113218) (lf 14093861976347205419070) (lf 13087719478))) (node (node (node (lf 936845489248239752) (lf 138553095848026) (lf 936845489248239752) (lf 936845489248239752)) (lf 136902151184537) (lf 6510338079) (lf 3440993)) (node (lf 87421510402190) (lf 1728707) (lf 109412288176132714901618730) (lf 13087408144)) (node (lf 15637749927) (lf 52232238784587) (lf 8121147447) (lf 10604027934)) (node (lf 132503030849681) (lf 118761685926086) (lf 3350935) (lf 12483076154))) (node (node (node (lf 117659959230615) (lf 16913309820) (lf 117659959230615) (lf 117659959230615)) (lf 1548349) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 6510092317) (lf 56630151012359) (lf 9298240007367613317292) (lf 10939990040)) (node (lf 129205167038635) (lf 62127843434573) (lf 136904835801273) (lf 1597603)) (node (lf 837769598330101922) (lf 136903762043033) (lf 3162407) (lf 128655746220096)))) (node (node (node (node (lf 110511187435657) (lf 16241942642) (lf 110511187435657) (lf 110511187435657)) (lf 93696104730988573316399126) (lf 1810525) (lf 3309885)) (node (lf 50031738707979) (lf 9298023808194401697964) (lf 108203214782563847118569510) (lf 3449251)) (node (lf 1417385) (lf 50033081294923) (lf 16175145137) (lf 10940022812)) (node (lf 91277957943850287122169894) (lf 132506252353681) (lf 16980484317) (lf 102266258800686))) (node (node (node (lf 113810124972175) (lf 15034138720) (lf 113810124972175) (lf 113810124972175)) (lf 66524816023593) (lf 123709890863261) (lf 3195219)) (node (lf 990895282651873420) (lf 4362543153) (lf 136905372803303) (lf 3506559)) (node (lf 127005875364007) (lf 7315628109) (lf 68727597867123) (lf 138548935098396)) (node (lf 62125695688745) (lf 14564368595) (lf 2072769) (lf 123157516910646))) (node (node (node (lf 99516339658901) (lf 128657893703776) (lf 99516339658901) (lf 99516339658901)) (lf 33539064422427) (lf 12913153249393756454942) (lf 3162467)) (node (lf 6509813789) (lf 1646787) (lf 129758144315562) (lf 123154966773776)) (node (lf 12416524425) (lf 100949364644900102929465414) (lf 2039929) (lf 131951999451166)) (node (lf 8855301943827497320616) (lf 118211594469526) (lf 3547567) (lf 131953878499386))) (node (node (node (lf 119309428007063) (lf 136354877866086) (lf 119309428007063) (lf 119309428007063)) (lf 68723570860077) (lf 8929260084949279064226) (lf 3285391)) (node (lf 6510092305) (lf 127008023109831) (lf 7584210991) (lf 105563317338136)) (node (lf 1053944578930204834) (lf 62127843434513) (lf 8389615707) (lf 14631067738)) (node (lf 3825639475) (lf 1794139) (lf 3440943) (lf 138551351017536)))) (node (node (node (node (lf 2885902347) (lf 14362984526) (lf 2885902347) (lf 2885902347)) (lf 101167352135846) (lf 68725987057749) (lf 3522881)) (node (lf 120409073901723) (lf 4362592311) (lf 127558852821158) (lf 3375485)) (node (lf 1876141) (lf 120410416455883) (lf 111830139851395719213367378) (lf 10469531676)) (node (lf 97318524510351) (lf 12470404363979179180050) (lf 1007711) (lf 123156980039726))) (node (node (node (lf 113261375783055) (lf 123159932829786) (lf 113261375783055) (lf 113261375783055)) (lf 101717107974297) (lf 9298167940976811344076) (lf 3473755)) (node (lf 2080595983) (lf 106115490054320) (lf 9150666052578913616040) (lf 86871082516496)) (node (lf 1384489) (lf 13758980237) (lf 112434528969722038816768052) (lf 102265185058846)) (node (lf 62126769446957) (lf 14832836821) (lf 1974497) (lf 131953610063926))) (node (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 94905178124558541550600218) (lf 123709890961617) (lf 3359079)) (node (lf 4362330129) (lf 1745097) (lf 68726792478797) (lf 128652524994576)) (node (lf 32438747504683) (lf 114912858300559) (lf 66528306077753) (lf 11678277678)) (node (lf 63225878454323) (lf 66526963769417) (lf 3490079) (lf 12885450816))) (node (node (node (lf 972861642219094152) (lf 136355146301546) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311901) (lf 893029) (lf 3457393)) (node (lf 352291) (lf 5973352521) (lf 7449927759) (lf 14362542104)) (node (lf 7315267629) (lf 132505178595533) (lf 8255332411) (lf 1876131)) (node (lf 12416622771) (lf 104576584825608357357961290) (lf 3162419) (lf 14630469699)))) (node (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 123709890978005) (lf 3293509)) (node (lf 1286173) (lf 4228341807) (lf 1908841) (lf 3473789)) (node (lf 30239724216359) (lf 1053955576194228418) (lf 134706483585203) (lf 123155772080156)) (node (lf 96768768688294) (lf 133605361377491) (lf 974911) (lf 131953073193006))) (node (node (node (lf 792713258540826760) (lf 128657491050586) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107875993) (lf 9298154428528259072156) (lf 3211615)) (node (lf 87421577519247) (lf 680003) (lf 58830516477995) (lf 100065222246416)) (node (lf 7046897705) (lf 14832738445) (lf 9150688575524852891828) (lf 113260301500446)) (node (lf 106114751783081) (lf 119311441748167) (lf 3162371) (lf 13087752250))) (node (node (node (lf 118208171548823) (lf 16108003440) (lf 118208171548823) (lf 118208171548823)) (lf 103366643826858) (lf 123709823844560) (lf 3342697)) (node (lf 4362313753) (lf 1876181) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 90067113590792198824411146) (lf 114363102478478) (lf 13872496543862660726840) (lf 12885426211)) (node (lf 102816619602099) (lf 123709622509769) (lf 3227941) (lf 119859653066816))) (node (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 1941733) (lf 3391859)) (node (lf 1400995) (lf 14564270279) (lf 62129856946281) (lf 15369175064)) (node (lf 15906218155) (lf 114912858284177) (lf 2072701) (lf 15704809578)) (node (lf 12685090997) (lf 121510733439179) (lf 3178809) (lf 1597541))))) (node (node (node (node (node (lf 2617368583) (lf 15705071722) (lf 2617368583) (lf 2617368583)) (lf 93696104730989123407855654) (lf 120960977617050) (lf 3440955)) (node (lf 32437673615371) (lf 106115557138589) (lf 65427854876743) (lf 3252619)) (node (lf 1384611) (lf 15638143177) (lf 13577312605488510795824) (lf 136349643374616)) (node (lf 1433647) (lf 132505178579089) (lf 14020088513050675216444) (lf 16644333688))) (node (node (node (lf 25840603750407) (lf 136353267253326) (lf 25840603750407) (lf 25840603750407)) (lf 66524816023607) (lf 139103322218709) (lf 3457359)) (node (lf 121506572181645) (lf 1581121) (lf 66528037642313) (lf 3408255)) (node (lf 100617059377319) (lf 6241755211) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 35737416622125) (lf 6241853525) (lf 2072825) (lf 113261912113206))) (node (node (node (lf 5570224147) (lf 15033213024) (lf 5570224147) (lf 5570224147)) (lf 9150449853405433594024) (lf 6376087631) (lf 3473761)) (node (lf 2080612377) (lf 1859779) (lf 129758144512202) (lf 113259361976336)) (node (lf 12416589993) (lf 44535523139599) (lf 7986896999) (lf 15369224222)) (node (lf 106114751766673) (lf 972895731106496662) (lf 3449251) (lf 15369453626))) (node (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 4362280977) (lf 12027736542807803314182) (lf 7584211051) (lf 95667712540696)) (node (lf 129205167055019) (lf 53331750412361) (lf 1121530463204868280) (lf 13825064995)) (node (lf 1089971177462849698) (lf 123709622493337) (lf 3326251) (lf 131954281152576)))) (node (node (node (node (lf 109961364504713) (lf 16643981379) (lf 109961364504713) (lf 109961364504713)) (lf 101717107957927) (lf 68725987057755) (lf 3350935)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 108203214782563297027211302) (lf 3539321)) (node (lf 1482921) (lf 58829979639883) (lf 1990771) (lf 100066027552796)) (node (lf 91277957943850287122169870) (lf 8855446076609906966728) (lf 139104664527069) (lf 105564793733166))) (node (node (node (lf 113811198713999) (lf 1876182) (lf 113811198713999) (lf 113811198713999)) (lf 66524816023577) (lf 139103322218653) (lf 3342675)) (node (lf 990895282651824268) (lf 11806208975238779568176) (lf 136904835915945) (lf 3539327)) (node (lf 819750800968704162) (lf 14027432139) (lf 66528306159669) (lf 10603487262)) (node (lf 35737416622097) (lf 14832804051) (lf 2040049) (lf 15369420854))) (node (node (node (lf 117108525703317) (lf 131956428636256) (lf 117108525703317) (lf 117108525703317)) (lf 32439015923739) (lf 1843297) (lf 3195235)) (node (lf 2080579601) (lf 1679555) (lf 129207784521898) (lf 9664503824)) (node (lf 15637881001) (lf 100949364644900102929465358) (lf 66528440393817) (lf 133051511095326)) (node (lf 8855234388183685070992) (lf 1777753) (lf 3383707) (lf 133053390143546))) (node (node (node (lf 101715094446217) (lf 138553901154406) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860061) (lf 8929278099347788546210) (lf 3375473)) (node (lf 10625756967207180632080) (lf 1035941177416278210) (lf 7449960551) (lf 10201096216)) (node (lf 1053944579064422562) (lf 62128917192777) (lf 8389615675) (lf 15033172003)) (node (lf 4094107701) (lf 52233044189267) (lf 3457327) (lf 13825065027)))) (node (node (node (node (lf 95118293082253) (lf 119860592590926) (lf 95118293082253) (lf 95118293082253)) (lf 101167352135830) (lf 68725987057741) (lf 3547567)) (node (lf 102265185861787) (lf 4362592303) (lf 1044962122311188646) (lf 3391869)) (node (lf 1876149) (lf 129207314784459) (lf 111830139851395719213367346) (lf 13087506460)) (node (lf 97318524477583) (lf 12470512450370236071954) (lf 1007679) (lf 15369355310))) (node (node (node (lf 113261375897743) (lf 14630559834) (lf 113261375897743) (lf 113261375897743)) (lf 106115288719529) (lf 8265136760400524181660) (lf 3490139)) (node (lf 2080563215) (lf 1597507) (lf 1925227) (lf 9663963152)) (node (lf 3825541159) (lf 14832771277) (lf 139104933028083) (lf 105563719991326)) (node (lf 62126769446953) (lf 16443449557) (lf 1974465) (lf 136351656640566))) (node (node (node (lf 30238650327059) (lf 15704342629) (lf 30238650327059) (lf 30238650327059)) (lf 94905178124557991190806554) (lf 15101305049) (lf 3424615)) (node (lf 6509813777) (lf 1876169) (lf 68727060930637) (lf 131951059927056)) (node (lf 58827831877675) (lf 114912858267791) (lf 13872496543863466164312) (lf 12215148598)) (node (lf 32439284424723) (lf 66526963769369) (lf 3522847) (lf 13087801408))) (node (node (node (lf 972878684850667668) (lf 138554169589866) (lf 972878684850667668) (lf 972878684850667668)) (lf 95509714830349899516968988) (lf 958565) (lf 3482023)) (node (lf 417827) (lf 7047094345) (lf 7449927727) (lf 119856968712216)) (node (lf 11879686315) (lf 114912858316945) (lf 8255266907) (lf 15435874339)) (node (lf 12685058227) (lf 104576584825608357357961242) (lf 3359031) (lf 14631329882)))) (node (node (node (node (lf 25840603766799) (lf 126457662455886) (lf 25840603766799) (lf 25840603766799)) (lf 35737953558581) (lf 123709890977997) (lf 3342661)) (node (lf 86322065875085) (lf 4228341791) (lf 66528037642343) (lf 3506557)) (node (lf 56628540153895) (lf 1053962173263995074) (lf 133605898215603) (lf 10469810204)) (node (lf 96768768688270) (lf 981902380739748034) (lf 909407) (lf 136351119769646))) (node (node (node (lf 936828446616682632) (lf 131956025983066) (lf 936828446616682632) (lf 936828446616682632)) (lf 136901614297241) (lf 9298167940976408625308) (lf 3318163)) (node (lf 10671571094) (lf 811075) (lf 109412288176133265261609034) (lf 102264245534736)) (node (lf 11879653543) (lf 15906480269) (lf 9298276040562678857908) (lf 14362591262)) (node (lf 97318524493969) (lf 119311441748119) (lf 3187075) (lf 113262180548666))) (node (node (node (lf 118209782161559) (lf 16242221170) (lf 118209782161559) (lf 118209782161559)) (lf 103366643826842) (lf 1859683) (lf 3359083)) (node (lf 6509797401) (lf 1026937276964864194) (lf 139104396091627) (lf 85772107743256)) (node (lf 90068884478223274941366282) (lf 114363102445710) (lf 16712114393) (lf 12886237248)) (node (lf 133602945179827) (lf 136904298930391) (lf 3260709) (lf 123158187999296))) (node (node (node (lf 32437673631771) (lf 136355683172466) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472891) (lf 2007269) (lf 3424627)) (node (lf 1466531) (lf 15638012103) (lf 62129722695761) (lf 126454038577176)) (node (lf 12685025453) (lf 132506252353743) (lf 68727329366109) (lf 16107044899)) (node (lf 16443187381) (lf 121510733439131) (lf 3277113) (lf 1876163))))) (node (node (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 93696104730989123407855638) (lf 120960977551514) (lf 3506491)) (node (lf 50031738740763) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3375481)) (node (lf 1417379) (lf 8560262142083443769480) (lf 13577312605488242360368) (lf 138548666662936)) (node (lf 25841409253391) (lf 123709085524113) (lf 14020088513050138345532) (lf 16912769148))) (node (node (node (lf 43433863667727) (lf 138552290541646) (lf 43433863667727) (lf 43433863667727)) (lf 66524279136297) (lf 123709890928797) (lf 3490127)) (node (lf 990878240020267148) (lf 35738356260913) (lf 66528037642281) (lf 3441023)) (node (lf 127005338443943) (lf 7315497035) (lf 133605831098546) (lf 133051376877596)) (node (lf 62125695688749) (lf 7852466261) (lf 2072817) (lf 14362787894))) (node (node (node (lf 5570256915) (lf 15369764960) (lf 5570256915) (lf 5570256915)) (lf 9150449853405299277976) (lf 6376087583) (lf 3490145)) (node (lf 2080612369) (lf 630857) (lf 129758144512170) (lf 14362476560)) (node (lf 11879653513) (lf 44535523106831) (lf 7986896951) (lf 126454441230366)) (node (lf 106114751733905) (lf 118761685926038) (lf 3482023) (lf 126456320278586))) (node (node (node (lf 5973155865) (lf 131956831289446) (lf 5973155865) (lf 5973155865)) (lf 68723839311931) (lf 133606435250403) (lf 3244397)) (node (lf 6509764625) (lf 118211393167559) (lf 7584211047) (lf 100065759117336)) (node (lf 837765199746654370) (lf 62127843434569) (lf 8389615731) (lf 13825761358)) (node (lf 1089973376486105250) (lf 123709622395033) (lf 3359023) (lf 133053792796736)))) (node (node (node (node (lf 109962438246537) (lf 16644595832) (lf 109962438246537) (lf 109962438246537)) (lf 101717107957911) (lf 53332555816989) (lf 3375425)) (node (lf 120407194837147) (lf 9298023808193998979228) (lf 127008828350631) (lf 3187075)) (node (lf 1876137) (lf 50033081278475) (lf 64329148555315) (lf 102265050841116)) (node (lf 91277957943850287122137102) (lf 8855378520966094717072) (lf 139104664395965) (lf 13087653934))) (node (node (node (lf 113811198828687) (lf 16242098290) (lf 113811198828687) (lf 113811198828687)) (lf 94298575369917379513745432) (lf 139103053717661) (lf 3359067)) (node (lf 1302559) (lf 12953559225) (lf 9150666052579048063176) (lf 83572547584016)) (node (lf 1035923583082487970) (lf 14832738507) (lf 68727597867093) (lf 10940039198)) (node (lf 62126769446959) (lf 16443416787) (lf 2040033) (lf 126456051843126))) (node (node (node (lf 116560313385109) (lf 136354475212896) (lf 116560313385109) (lf 116560313385109)) (lf 94905178124558541550665770) (lf 6510321753) (lf 3309923)) (node (lf 4362330137) (lf 1745091) (lf 1941613) (lf 15369109520)) (node (lf 8560118009301034123400) (lf 100949364644900102929432590) (lf 66528440295513) (lf 136350046027806)) (node (lf 1466419) (lf 66526963769429) (lf 3408159) (lf 136351925076026))) (node (node (node (lf 119309428007061) (lf 131957099724906) (lf 119309428007061) (lf 119309428007061)) (lf 68723839311925) (lf 827491) (lf 3408241)) (node (lf 1335331) (lf 1646665) (lf 7449960527) (lf 13087473688)) (node (lf 7315234859) (lf 62128917192721) (lf 8255332459) (lf 15033720928)) (node (lf 7852204085) (lf 52233044189259) (lf 3506479) (lf 13826023502)))) (node (node (node (node (lf 112710479126669) (lf 123159127523406) (lf 112710479126669) (lf 112710479126669)) (lf 101167352037526) (lf 68725987057693) (lf 3178821)) (node (lf 119859250954395) (lf 4362592287) (lf 127558852591782) (lf 3416479)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 111830139851395719213236274) (lf 113260167282716)) (node (lf 96218744414351) (lf 120410953392339) (lf 974959) (lf 126455514972206))) (node (node (node (lf 79724190736521) (lf 15369715802) (lf 79724190736521) (lf 79724190736521)) (lf 106115288719513) (lf 9298167940976811344028) (lf 3539291)) (node (lf 17044242358287) (lf 581699) (lf 61030211084331) (lf 10939924496)) (node (lf 3825606697) (lf 15906513101) (lf 136905641320629) (lf 10603749406)) (node (lf 62126769446929) (lf 16443482325) (lf 1843393) (lf 138550679928886))) (node (node (node (lf 30238650327047) (lf 15705350250) (lf 30238650327047) (lf 30238650327047)) (lf 103916399583387) (lf 15101305041) (lf 3457383)) (node (lf 6510092319) (lf 1745101) (lf 68727060930605) (lf 133050571571216)) (node (lf 32438747488267) (lf 114363102478534) (lf 13872496543863466164280) (lf 12482723875)) (node (lf 63225878470707) (lf 123709622509781) (lf 3277089) (lf 113262583201856))) (node (node (node (lf 972878684850667656) (lf 133057014022256) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115557187765) (lf 1876195) (lf 3506545)) (node (lf 811043) (lf 7047159881) (lf 7449731119) (lf 123155503644696)) (node (lf 12684992683) (lf 123709085573321) (lf 8255266875) (lf 15436374118)) (node (lf 12148170901) (lf 104576584825608357357895706) (lf 3424567) (lf 15033172035)))) (node (node (node (node (lf 43432789811215) (lf 128656685744206) (lf 43432789811215) (lf 43432789811215)) (lf 66524279136309) (lf 139103322218715) (lf 3211591)) (node (lf 103914386186389) (lf 4228309039) (lf 62129454243913) (lf 3539325)) (node (lf 30239724199943) (lf 1053962173398212802) (lf 134156727894226) (lf 15369207836)) (node (lf 96768768655502) (lf 1089988771796639938) (lf 909375) (lf 102266795671606))) (node (node (node (lf 936845489248256140) (lf 133055537627226) (lf 936845489248256140) (lf 936845489248256140)) (lf 106115288703129) (lf 6510338139) (lf 3375457)) (node (lf 10671571086) (lf 1630403) (lf 109412288176133265261609002) (lf 105562780467216)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 8121147507) (lf 119857371365406)) (node (lf 106114751783057) (lf 119311441649815) (lf 3195139) (lf 119859250413626))) (node (node (node (lf 118209782210711) (lf 16643981413) (lf 118209782210711) (lf 118209782210711)) (lf 103366643761306) (lf 63229100089443) (lf 3391851)) (node (lf 4362313745) (lf 1630279) (lf 9298240007368016167084) (lf 86871619387416)) (node (lf 102816082665643) (lf 113813011087502) (lf 136905641107641) (lf 1597475)) (node (lf 133603213615283) (lf 123709622509721) (lf 3309861) (lf 15369502784))) (node (node (node (lf 50029859676187) (lf 138554706460786) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 1892455) (lf 3539315)) (node (lf 1859747) (lf 13490512009) (lf 62129454063665) (lf 128653061865496)) (node (lf 15906250925) (lf 123709085573265) (lf 68727329366077) (lf 16107462768)) (node (lf 12685058197) (lf 121510733373595) (lf 3309881) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e32441c39b0785 0x1afa442c1b1036e 0x221644286b9035e 0xda427484410695) (w 0x139c274881c910f 0xadc15e84869113 0x3c407b84889117 0x223e18082dc911b)) (q (w 0x1e5a448c541090d 0x1e6a3cbc86709d6 0x1e5e3cb84e709ea 0x1d2a449c6a30ca5) (w 0x35c3a3489581ae 0x17ae34585ea912f 0x2266424849d109d 0x1d3a44dc3d50df9))) (q (q (w 0xf54380489d81ae 0x184a44fc879109a 0x226c42446138b96 0x1ec12e489b90d6) (w 0x228e34586889143 0x19c6344868b0ce1 0x1242452c0cf0e81 0xf8416e48a788ce)) (q (w 0x179e35185e69153 0x22ae14a82930f11 0x22b624e85410aa9 0x22be2e686a10b45) (w 0x18fa458c6a30d0d 0x1a8c35048b38d46 0x121c4498686916b 0x1504273849d115a)))) (q (q (q (w 0x18063518600916f 0x195a45cc05b0181 0x123624686578b8e 0x168c45ac8b50d0d) (w 0x22ee2a088ad09ce 0x100a2fac8b10be9 0xb1426248b1862e 0x35c3a448bd8582)) (q (w 0x230607486fe917f 0x1dee402877b0005 0x223a461c1430965 0x19b2447c35d065a) (w 0x231e35088c58d46 0xdee1ba837b05b9 0x199a2eac5cb0ba9 0xb2426d86190d0a))) (q (q (w 0x1866090818a89b7 0x168a464c5e70cd9 0x1f5400146ab8d56 0xa6c3c6475d8eba) (w 0x1e8415087349197 0x15d42bb87be919b 0x13942768866919f 0x223e447835e91a3)) (q (w 0x234e2a085430f5d 0x234c3da854910d5 0x23560ac818c91a7 0x235e06b80d30d95) (w 0x236614a82910f15 0x17ca46dc0fd0005 0x40c0ec85d90d1e 0x17ce112820483b3))))) (q (q (q (q (w 0x14f246ec2670559 0x9a42c141fd83fa 0xc041e448df8a62 0x231432948e185f2) (w 0x156c33885028ca7 0x150427684d1093a 0x228613188a0918b 0x1312471c12b0925)) (q (w 0x16c05e48e589ba 0x16402d87a691cf 0x1fc43b4800291d3 0x1e8c3aa800291d7) (w 0x1e1c40880028eab 0x16c1f0807291db 0x23be324864687c3 0x189a312c6750c49))) (q (q (w 0x17142fb46278c92 0x23ce14c873291e3 0x18fc47ac6a30c5d 0x1efc2b587d091ef) (w 0x181e2e4860691f3 0x18d247dc6970c05 0x1d6400146078c0e 0x1dac00147598f76)) (q (w 0x1d64048876b8fea 0x23fe47a869291fb 0x24063b787f90005 0x178416485c30c39) (w 0x24161bb82dc9207 0x2412483c2eb06ad 0x1a9c2d14905883a 0x10a421282dc8d4f)))) (q (q (q (w 0x10a61ec88a8884b 0x23aa454c5c70bd9 0x242e05e890980b6 0xa486c37105b9) (w 0x243e16e87738ee6 0x244616082c30805 0x1742489c1cf04a1 0x150c3d245d191e2)) (q (w 0xa7439a4915904a 0x19d435449178522 0x63c2f6c5a30bda 0x17c62e585f09233) (w 0x1a5c34a491b831e 0x17262e485d2923b 0x1eac3ee8225109d 0x247e017819c8ba7))) (q (q (w 0x45a490c5670b09 0xb223b4c82d0ed2 0x1e1c08b49238c2e 0x150c3a7478790c6) (w 0x170c2f049258e62 0xa4c39845c38206 0x3e407e82188bc3 0x24a6049876a924f)) (q (w 0x24ae15f82c30795 0x1d523c6c29f0f19 0x24be3ae892d8526 0x24c63d085430fd1) (w 0x24ce3d58543109d 0x188249ac5350a41 0x24de31f86218d46 0x17da318c6970c61)))))) (q (q (q (q (q (w 0x15e441d45eb8bd6 0x1422fbc8cf0f92 0x111c414409f813e 0x4ac0d048298e7a) (w 0x1fa424e87e4919f 0x126249cc5af0b66 0x122a49dc2bf058a 0x194c283448b893a)) (q (w 0x1d4c3c780028ca7 0x24ac49380028ea7 0xee405080508f1f 0x1fbc3b380028773) (w 0x249e22f87488ecf 0x7dc028493d8e9a 0x1dbc221872e83ef 0x11dc23e851e8edf))) (q (q (w 0x4be07c812e927f 0x250627684e710dd 0x250e13b81db04b5 0x1e6a4a2c5c70ce5) (w 0x1e624a3c86f09e2 0x1e664a384eb09ca 0x1c6c42884111065 0x11ec19b84e2928f)) (q (w 0x252e351865c9293 0x19c42ad494d8d0e 0x94a4a8c501129f 0x19f24a9c26d02b2) (w 0x1a8c33c467d8d16 0x2f2351c60f0cf3 0x9124aac05b0126 0xf124abc10b0222)))) (q (q (q (w 0x1f6a1e2c2bf0586 0x1a4a4acc6c901d6 0x19e4336495b9296 0x257e343855a92bb) (w 0x1a242c285c50d31 0x134424e89508b8b 0x17ac0c846898b3a 0x254634785ba8bd7)) (q (w 0x258608180010bb2 0x2f233dc6970cf5 0x5640c8496380a6 0x259e131858292cb) (w 0x16ee2de85bb0001 0x12fa2dec08f017d 0x13024b4c5cd0cba 0x2474337465d8cba))) (q (q (w 0x19762e6865c8cdf 0x5aa4b5c52b0a2d 0x1a5c2f4496d82ea 0x89438246038c06) (w 0x5643ce496f8446 0x38c38b49718f9e 0x24c20249738fae 0x25de20b858492eb)) (q (w 0x18221bcc37905b9 0x14c06145cb8b96 0x3fc23b846a8187 0x182613387d688d7) (w 0x9444bcc6010d25 0x25f624e855a92f7 0x18424bfc4dd098d 0x141a2e3c6730b8e))))) (q (q (q (q (w 0x89439a4611929e 0x240422187388ce7 0x1aca221c76f0006 0x198a3b7c70901c2) (w 0x4f40ce494f8cea 0x26060eb8250827b 0x197a4c1c1590981 0x11043b3465f8d2e)) (q (w 0x172c12749859202 0x2326464818c930f 0x2626480843f0ed5 0x262e16082c30811) (w 0x18a24c6c07b0179 0xa314c6170d1e 0x106c482498f901e 0x1e6c0d686d4920b))) (q (q (w 0x16644be41ad910a 0x82608c82088f37 0x1fa2442c4d10b0d 0xb9c1e4497d8452) (w 0x1344282499187b6 0x195634586549327 0x101a345c2eb06bd 0x107416e4995883a)) (q (w 0x26661d982dc932f 0x16124cdc2fb078d 0xf6c16e497b92f6 0xeb416e499d87ae) (w 0x26861fe80bc933f 0x1a324cbc41b132d 0xd441e1491b9236 0x24361bb890c86a3)))) (q (q (q (w 0xd661bf802b06b1 0xd5a4d1c02f06bd 0x246c3cd49a586fa 0x1e6e2d0859d0242) (w 0x24ec24881430259 0x203c114879b1002 0xf341ee87a30dde 0x24ac1e1805f00b6)) (q (w 0x1d4c16282bf0ec6 0x20240d8835f0036 0x1b0c4d18753134a 0xd6615f87f106b2) (w 0x1b8e37786e30005 0xd6616082c306b1 0x17362e686930b0d 0xb2400089510c2d))) (q (q (w 0x48432984888c2f 0x80429e4653893a 0x166432942018b1e 0x41400146538b3a) (w 0x1dac2228766820b 0x240e48181028f37 0x10e2234c47708d1 0x19da21bc43705ae)) (q (w 0xedc28f44398c92 0x246e18b83568cef 0xf2a4a8c4210809 0x6740d6499b9336) (w 0xcbc20249a58346 0x78429349a78812 0x168c45a85589353 0x26ae29f852b116b))))))) (q (q (q (q (q (q (w 0xfcc4d6c6310d49 0x10fc20689af8b46 0xc2c18786169363 0x26ce18d84028c2f) (w 0x14ee0fc851b0a75 0x18ba4dac09304b9 0x11422e6c3f30b9a 0x13a41b4834d126e)) (q (w 0x139426884bc8c5f 0xbfc00849378ad2 0xf9c1f282dc936f 0xc3403f83f687cb) (w 0x19d4319407f8aea 0x4402143e78cc6 0x15ac20683f68cc7 0x4f609e81a08ceb))) (q (q (w 0x3020a5c14b001d 0x10e432349b98056 0x191e0da85028873 0x2fa4ddc1e10a41) (w 0x129c32349bd811a 0x14a40e785228c8f 0x27061b48500937f 0x1a924e1c6a50b45)) (q (w 0x168c34ac6950d2e 0xb22352c5810d2f 0x1a4c2c1461d8c3a 0x1a844598450938b) (w 0x168c34a85868d43 0x271e2e586ac9167 0x14024e4c5a304aa 0x17e2338c8ad0ce2)))) (q (q (q (w 0x81c35685f98c2a 0x272e11486158b46 0x1a562d186950b05 0x10e6280843908a1) (w 0xf0a4e6c5f90415 0xf341e149cf85da 0x274e1b4850493a3 0x168a4eac12f0425)) (q (w 0x127444848c7918e 0x276611a821293af 0x276e280866f0b01 0x11422a6c54f0a9a) (w 0x230c24c49dd8c7e 0x157c10a48c38922 0x95604382548abf 0x121a258c1430961))) (q (q (w 0x21c1fb448788ba 0xf2c02e83e893bf 0x186c16449e18786 0x278e22e851e8c37) (w 0x147c29381f90a79 0x136e0b984da93cb 0xb22350c6a10b45 0x192431a42c98c52)) (q (w 0x18d64e385a28c53 0x1312324c3d7139d 0x18d412849c78632 0x279e03d83f48c6b) (w 0x26b62d189ad07e9 0x16124f4c2eb0785 0xb7c1a749eb92f2 0x11ae162846a93db))))) (q (q (q (q (w 0x79a234c0ff08d1 0x3e409641e781fa 0xe76161839c825b 0x792236c0ff08d9) (w 0xb0c1d041e581fa 0x59e07d81668743 0x5a20b5c0fb02d5 0xb0418c416981f6)) (q (w 0xe7e161839e8633 0x4c21d1c2c30745 0xafc176413181f2 0x3f607e81e285db) (w 0x14f20f1c47d03f9 0x3ec0b641fd88fa 0xc76160831c82db 0xc6a270c47b09c1))) (q (q (w 0xb0418f431b8582 0x12be23c84ae863f 0x138a259c4790965 0x11ec26f44e388f6) (w 0x14f62db893889bf 0x25b20d6c2a50359 0x11f429d493981f6 0x8061db82008a77)) (q (w 0x237a0aec0f302b9 0xadc17248df8ada 0x12a623884a885cb 0x1362299c4750a65) (w 0xaec1c944d988e6 0xe5615d83948727 0x48a0adc0f302b5 0x3dc231412381e2)))) (q (q (q (w 0x118607b846088c7 0x19d2232c0f708c9 0xa4446e4675887e 0x17ce14985f291bb) (w 0x26923c2c785131d 0x3d40ec496d854a 0x7662b6895281eb 0x1a224a9c56b1361)) (q (w 0xae430b46898b32 0x17362b585cc8c2f 0x2083c1070005 0x16fc00045c18b82) (w 0x16fe2ec81028003 0x40a2ecc5db0205 0x177c08145db8bba 0x112e31d844a8207))) (q (q (w 0x168a2eec6ad0b45 0x1a3c32545a38d52 0x178e34785e28bbf 0x18aa31dc6910c99) (w 0x1a44000462b8d22 0x176634285d88003 0x17022edc66b0bb5 0x18f430d45c18c7a)) (q (w 0x179630685e48c37 0xa07cc0f90005 0x3fc00141098212 0x3be077800281ff) (w 0xa07dc0fb0005 0x1dc4001460d8ec2 0x192e39780028c7b 0xa326c7770005)))))) (q (q (q (q (q (w 0x1dfc001466b8f02 0x1a3e38580028d0b 0x45a001c6b70005 0xaf423141178ec6) (w 0x118615e846088c7 0x118a15ec2bd08c9 0x11bc230446388de 0xaf623782bc88c3)) (q (w 0x11a2232c7fd0ee5 0x11dc2364469858a 0x11be1d7853a88db 0x3fa100c47d0401) (w 0x1d7c07740ff858a 0xad615a860c81df 0x45a29dc7fb0c79 0x1ce432541178ffa))) (q (q (w 0x18f6400864c8c1b 0x1a12325c80b0cd5 0x1c54347464d9012 0xe36180028cd7) (w 0x7622f9c5430be5 0x110431741d98536 0x1a1616f83568c5f 0x240a347c6310c45)) (q (w 0x128c48142f385e6 0x5dc0b444a18942 0x1412348c26104ba 0x92c26046a9918e) (w 0x19de1d686768d5b 0xebe29083af0a4d 0x97235bc07b017d 0x23fc1fb470b811a)))) (q (q (q (w 0x9b420880810b0e 0x1d7e31889c28e5f 0x149a3b0c39113c5 0xe44291476388ba) (w 0x73c1c887628ee3 0x1dce0aa89028ec7 0x1aa23bbc4d11165 0xcb420146a989a2)) (q (w 0x1e0634985848eff 0x1736268830d0b99 0x13343fdc17b09c5 0x1562459c4c50ffb) (w 0x14ac20882730b8a 0x19a22e2c5710a7e 0x24da334c4d90c36 0x14ac22f88ad129a))) (q (q (w 0x263e2688694929b 0x135626b84d51205 0x140226bc07b12c5 0x13442804903918e) (w 0x22ce18b88b292c7 0x2b24d2c391078d 0xb241ca49b1809e 0xe5618683f28593)) (q (w 0xc344d749e38722 0x1c17249af89de 0x27be477845085cb 0x1a8627483690d41) (w 0xb724f8c05b078d 0xfca4f9c42f0862 0xbb41e449f58722 0x27e6268858093ef))))) (q (q (q (q (w 0xfcc16f83910785 0xe841e149fb910e 0x136633384d893fb 0x199e03d839107e9) (w 0x8524ffc4610a29 0x16c1e44a0191b6 0xd34172834a9407 0x281623389e485cb)) (q (w 0x147a503c4670989 0xf2229cc5390732 0x1241c94a0980ba 0x282e33c85150a26) (w 0xc9619583250979 0xf0a195c5c30cb5 0x14ac4fc465b85d2 0x126417e8492941b))) (q (q (w 0x148c2c7825c941f 0x2846048825c8b1f 0x119c503832f138d 0x97c0fa81e4938f) (w 0x236c1304a1384c2 0x126c16f8490942b 0x6d411588dc942f 0x27d618489f49433)) (q (w 0x135411581b50559 0x161c2c285310a5e 0x13140b184e28457 0xba44fe4163899a) (w 0x14c4d24a1b85a6 0x28760f08212934b 0x131426683390ff5 0x287e04780bc8ff7)))) (q (q (q (w 0x124a510c01b017d 0x7cc0f34a23825a 0x27b2512c219042e 0x96a4f6c3c90036) (w 0x19f42894a2783ca 0x126c2484a298d4e 0x157e2af85209457 0x10e61b484d10871)) (q (w 0x27ee31088f513f5 0x16fa4b1c36912c5 0x1a1215ec2bd0bbe 0xac05f46858612) (w 0x28be1758490945b 0x2482518c17b02cd 0xb4c21a49218a56 0x6cc0da85c29467))) (q (q (w 0x128c08e8488946b 0x186c3408532823b 0x16040f883a70947 0xeec1ab46818b0e) (w 0xdce1b98378946f 0x3f21bcc31d120d 0xcbc4cf4a3983ea 0x28ee0e78520933f)) (q (w 0x28f624883051185 0x972501c4291405 0x181c1294a3f91b6 0x290e17388829483) (w 0x94a522c2e70785 0x1640604a478b96 0xc140a484b29493 0x14c429784d49497)))))))) (q (q (q (q (q (q (q (w 0x177c0f589fe949b 0x1294268892309aa 0x22b42c18413082a 0x14ac2c285590aaa) (w 0x18fc33c859b0b2a 0x190c4518641123a 0x27fe04083f483d7 0x1ed2527c3df0791)) (q (w 0x16c3734a51845a 0x29560b2826094a7 0x1ed43d383d514a5 0x1ed623384cc8f4f) (w 0x264a529c4170b0d 0x15a4442499389ca 0x277e2bc89de910b 0x295e215842705b9))) (q (q (w 0x28aa52cc0930811 0xeac28f4a2b88ba 0x70c0ce43b5876a 0xed623383b494b7) (w 0xe7252ec0e30f41 0x4c40d04a5f8756 0x24e40d0413d827a 0xcb418e4939833e)) (q (w 0x131c198831894c3 0x51c4db4a63899a 0x1ff24dbc03d007e 0x14823feca0708ce) (w 0x160229bc1df0a6e 0x1d8449b4a658aa2 0x1c6c06487408ec3 0x174c1f186f694cf)))) (q (q (q (w 0x25e444245d38446 0x14020ecc26d03b2 0x564464495d92ba 0x42c0b548c99326) (w 0x29a649c813d0262 0x149c28f81f901f9 0x2986530835c94d7 0xbb2536c0c10885)) (q (w 0x29be1e583c705f6 0x149a538c39b0a4d 0x29ce1cd851f03f2 0xe6c53980fd0a4d) (w 0x29d6095821694e7 0x68607d80f90341 0x268e15f82c11345 0x4b253bc02f0342))) (q (q (w 0x29e624884990286 0x1eaa53dc0e90de9 0x39436545d38ba6 0x29fe22e84c294fb) (w 0x97c130827703c9 0x133451884c49503 0x2a0e07580029463 0x2a16221802b1202)) (q (w 0x1d62543c0e90de1 0x29cc3254a8983ae 0x23ac545c0ff14e7 0x2a3e0738002951b) (w 0x110c4c2802b1202 0x2a4e17584989523 0x110c54889090dc5 0x9b420b897a9213))))) (q (q (q (q (w 0x19ac3c2852b03ae 0x23c2d88a8d0eb2 0x242c476807b0126 0x1d54542875d0b56) (w 0x24044c485930b42 0x1b8c3c78443130a 0xac547890911d6 0x24264808443130a)) (q (w 0x29b2485c0e30cd5 0x374335497b9212 0x16c37185bd130b 0x2a1617482dc94db) (w 0x110c4bd8a6d11d5 0x110e48489011312 0x1332484c2eb14f1 0x79c10a497b862e))) (q (q (w 0x2894097810d027e 0x144e22f8512827f 0x194a28bc67b0a2d 0x17c40c546538362) (w 0x28960eb82049313 0x11dc23c8a2f10a5 0x125e175849694db 0x155a546c12108c1)) (q (w 0xba41e44a918a56 0x2a5e46d8212952b 0xa640e88269049d 0x164c2cc85129533) (w 0x131c19884cc8a27 0x8401386b29537 0x1cec00e86c4953b 0x3743884a9d953a)))) (q (q (q (w 0x1cec06b87d6953f 0xdac2834aa1902e 0x22ac3c687a09547 0x1cd406a86be8f1b) (w 0xc544ca48ab8fba 0x265649480bc862b 0x2a9637a80d10e7e 0x1d44553c08d0179)) (q (w 0x103c383872b01a2 0xda42288aa5081a 0x10c46b88aa954b 0x2aae1b4834c9553) (w 0x99c4c3c9870bb9 0x24c1304aad8ada 0x23ce4798730955f 0x3ec558c0f90335))) (q (q (w 0x95c0ce4ab3822e 0x3ec46d825a84af 0x96c4f281e4956b 0x2ad40af82c3059e) (w 0x1d4c23280ff1566 0x1d5414f82990eb2 0x90415885ab055e 0x2ade11b823f0486)) (q (w 0x178646682970bc1 0xff4466c3ad0741 0x2ae6075874087fb 0xa5e30682970eb9) (w 0xebc0f14abb956e 0x2adc3ae41e38a42 0x2af602c80bc956f 0x2aea465c8cb0f71)))))) (q (q (q (q (q (w 0x119c24c4abf817a 0x7ee0fd825a9583 0x2afa1cec3ad0739 0x2adc1498abb11d2) (w 0x7ee0f981fa91d3 0x1caa496c92d156d 0x24b255fc40d081e 0x2a0a524cabb1492)) (q (w 0x16a44084a838052 0x202c1e685c51587 0x26a4028866b00e6 0xb3c494808d001e) (w 0x1e143ac82cb0586 0x2a0c48080ff020e 0xa4410d8a490052 0x8f411988e9156e))) (q (q (w 0x2aec49680590476 0x2adc14a875280a3 0x1643c7405180a2 0x8ec11980510ed2) (w 0x3ea028cabb125a 0x17c3c7423b9256 0x21041ea86f48b8b 0x232e46c88ca8ed3)) (q (w 0x118a46cc2990ea9 0xd2a474c5c30ca2 0xfa41e14a49861a 0xafc16785b70b62) (w 0x67407d82cb0586 0xc149875d037e 0xa55bc0510eaa 0x17c55b4abb8052)))) (q (q (q (w 0xc6a55bcabb0182 0x3ea562c409134e 0x2402563c0931316 0x1b8c0738ac98b6e) (w 0x2adc02885c5125e 0x2b2e049825e956f 0x16c455b85c50f19 0x1d4c14f87548f1b)) (q (w 0x1c6420b8842959b 0x14ac36b4abf957e 0x17145664acf8db6 0x32c3d54ad1956e) (w 0x240204ad38b6e 0xa84569870c95ab 0x45a569c5e10c1a 0x3844804ad78376))) (q (q (w 0x6fc00180e18b6e 0x2b6412b82b295b3 0x95e566875d017e 0x285256cc92d0cd6) (w 0x64c12f8277022e 0x19aa0c9c1b90376 0x2b344978abb01c2 0xa4c3718ad901c3)) (q (w 0xaca0ddcad30eaa 0x24bc0c98a1584f6 0x24b40dd8acd011a 0xa84306492d8dc6) (w 0x24b456cc75515a7 0x24b44de8ad8925b 0x64c15941bb8376 0x2b4403180bc8327))))) (q (q (q (q (w 0x24bc13d80bf0326 0x6ec0328acd011a 0x24b60b28a628327 0x38605f819301c1) (w 0x1dc2531c1650999 0x2adc12b47718a52 0x19456680bb00c6 0x19ac49782a50376)) (q (w 0x2aea031c0e10326 0x19ac03180c101b2 0x18e0dd8acd0326 0x3863d482930fb5) (w 0x64e16882d30875 0x1eaa12bcabf128d 0x39c4a3c7410542 0x3444a34ab78b6e))) (q (q (w 0x18c2f081bb0b6e 0x6fc55b86b2928f 0x251c2f081bb159a 0x1ce407d41bb80c6) (w 0x251c56687391562 0xb72031c1bb00c6 0xbca0ddc383070e 0x5c409b81ed0652)) (q (w 0x140c2c185810a02 0xe1e275850685e7 0x1aca4a3c49d0a05 0x27fa55bc70901be) (w 0x19f428c49ff8af2 0x1b7c0748734957f 0x2b6e18683f6959b 0x10121c4c38905b9)))) (q (q (q (w 0xbb44fe4add8122 0x240e268890295bf 0x158c0a683050965 0x2b860ac84be8ac7) (w 0xc1618282fb114d 0x852256c4ad0925 0x15b42d14ae383c6 0x2b9e2d7844295cb)) (q (w 0x15bc22f848d0b45 0x20ac1ea86f2891b 0x2bae02f87d895d3 0x7e60fc851b03cd) (w 0x146e16982d7071d 0x852574cae91061 0x23aa0fcc3c703f2 0x19b4280478f8f1e))) (q (q (w 0x2bbe0f3821295db 0x16dc3a783d50e81 0x2bc639a86df0b62 0x2ba62d885c515d1) (w 0x4ac2b282fd0961 0x17c1e4821703f2 0x1fa43ec878d0b5a 0x1f7c37587dd07aa)) (q (w 0x1d720fcc3cd15d2 0x2bc40fc82fd8b6e 0x236414e82910492 0xf542d8879c83f3) (w 0x232c37285b70f26 0x7e614d824903f2 0x12c63c485c50f21 0xa407c82cb001d))))))) (q (q (q (q (q (q (w 0x49402880770182 0xf343aa8059042e 0xa640fc84b100a2 0xa1c15942998536) (w 0x1cf402e8a008963 0x14414c88f30e72 0x7e6124829d03f2 0x1d9a14cc1c50961)) (q (w 0x1aca258c0f91346 0x132a2b2c8d71572 0x13c446a46e582a2 0x11b6162846c8e7b) (w 0x297a3c4c2c301f1 0xd64221478d877a 0x1e46016875286b3 0x1d523c9c05f11d5))) (q (q (w 0x1594455479d846e 0x22ae161899e8acb 0x277a465c5a90885 0x13a44e048d5888e) (w 0x23ce2b68a9891af 0x236a03fc44500fd 0x150c08e499f8586 0x174e15285d2823b)) (q (w 0x2a8a4e0c4e91555 0x15dc57049df89d2 0x297e48889b29403 0xb224f2c93f13c9) (w 0x15b439742c98576 0x28362b78a0c8e5f 0x2aa2251c4750945 0x15d44d74a99815e)))) (q (q (q (w 0x10e62208438935f 0x293226ac47309a9 0xa445564a4d88e6 0x128623884a09547) (w 0x1232481c4e51205 0x13c4464448d89da 0x2a962208aa49193 0x236a554c3190989)) (q (w 0x11044e04aab822e 0x28062788a009383 0x26aa4b1c4ef12c5 0x110435049ab8ace) (w 0x26be22289ae8d43 0x240a21cc4ef0871 0x151424649038ad2 0xffe1ff831c891b))) (q (q (w 0x2ab642880cb0e55 0x2ae61d781fd0a41 0x2aca570c45f0911 0x1cba574c2350462) (w 0xcb418c4af1861a 0x2bd6148875c95e7 0xa443ec4af78b6a 0x2bee2d88af495f3)) (q (w 0x2bf62498a0f0965 0x3ea57fc5b70e81 0x2aaa580c19b1276 0x34159814f02ee) (w 0xb2c0148059095e 0x84c0ee88db0c1a 0x360cd819f042e 0xa743068ad111d5))))) (q (q (q (q (w 0x2bec57b829d001a 0x3646c8af51602 0x12fc26885ab0ea1 0x12742ad86871296) (w 0x1d3c3a3893d0e92 0x167c2cd85950e96 0x2bec57b81f9053a 0x79a0a7c21b15ea)) (q (w 0x2bd446c82310492 0x12bc3c98218895f 0x2c040b0814f11b2 0x2ba4006819b02a2) (w 0xaca0a7caf511b2 0x53c1098aef03ea 0x2bd446c8249001a 0x53e14e860c801b))) (q (q (w 0x22b40f581ef0579 0x22343c286431146 0x167c2cd84891116 0x3408c8afb03f2) (w 0x18f431f889304c6 0x2364006812b09a2 0x5cc09b88ed08e6 0xacc2cf85070a02)) (q (w 0x19144a28af50b56 0x21b424e8880826f 0x154c4bb872083d7 0x7ac3c28595093a) (w 0x340958afb026e 0x2bd415982630b56 0x4de320891d11b2 0x1dd439084d514a5)))) (q (q (q (w 0x127429785310ffe 0x156425384a503d6 0x228c09b87850ab6 0x16543208643123a) (w 0x4ac57d81f90b36 0xacc13185ab001a 0x3e209bc8d915ea 0x114420582571222)) (q (w 0x340fc85a1026e 0x4de57a85ab0b6e 0x84e14282871565 0x84c32681371201) (w 0x2bd457b82b30b6e 0x4de46c800d024a 0x30455d80e70dc5 0x16dc41542139592))) (q (q (w 0x144108821284af 0x23640068af5026e 0xda42584137829e 0x342db89010c9a) (w 0x2bdc57a814f026e 0x1d4a006c29b0ea6 0x59c26341378536 0x84e19584a88423)) (q (w 0x1b1214dc0f9152d 0x6fc35982bd94ee 0xa741b7836915ea 0x1d9a195c137001a) (w 0x4dc001836b14ee 0xa457580c08913 0x23641488489037e 0x205a244c137001a)))))) (q (q (q (q (q (w 0x302254c6cb06d6 0x2bfc48b44af8052 0xa7614e832b0912 0xcae2638a9b09c5) (w 0x1226434849d10f9 0x7e42cf859b0c21 0x7e614e800d0346 0x2b443ec82390f09)) (q (w 0xa760a788d90522 0x65610b81950181 0x4dc00688d900be 0x12c614887d9029e) (w 0x12c226ac05f15f1 0x1e4c495429d853a 0x16c43c244b191d6 0x65214ec29d0b2b))) (q (q (w 0x4dc00688d90562 0x65446c459b829e 0x6560a78137001a 0x127410c812b0fc1) (w 0x51412381f903e6 0x166c0ca821b00a2 0x4dc00688d90522 0x1354028c29d0a96)) (q (w 0x95a0cac14f11b2 0x16436386f301ce 0x53c46c805100be 0x3409b8195037e) (w 0x2bd40e0864c80a3 0x3609b800d00a2 0x250a028c30d0985 0x85209bc11102d2)))) (q (q (q (w 0x7840f1414f80ba 0x7ce1f384c2832b 0x7e655c812908d1 0x218a12bc42b1339) (w 0xa46430885d0a56 0x23b414ec52b0c95 0x76c55543e78f0a 0x135608b80f883b7)) (q (w 0x166e43d852b10ed 0xa8639f82a10f51 0x58a2cfc49d0aad 0x184616282c1059a) (w 0x264a320c39b0a3d 0x96a321c8850cde 0xbec4cc464583c2 0xbee1e383cb1256))) (q (q (w 0x131a337c0db0e11 0x76a363c32b02fe 0x85610a82170252 0x1bce2b386971241) (w 0x1dc61fa87710b09 0x1aac45786290d26 0x16dc22147758ad6 0x1bce29f86f28fff)) (q (w 0x1e062b588af0f01 0x2a5a415c1d7040d 0x16cc22148ad829a 0xf0c1fd835691b3) (w 0x245e22b844287f7 0x8e449ec0ff1571 0x13d427888649287 0x205c186883292ef))))) (q (q (q (q (w 0x294e2bb82529333 0xb0c15f83c311d5 0x2bd613e825a95d7 0x1f2257bc1510335) (w 0x1daa57cc5730ade 0x2bee3358901081e 0x1c22512c00d1449 0x292257fc081010e)) (q (w 0x18c403f4a4989de 0x2c061ea845080ff 0x10124c4c9890bb9 0x269e1cd89a705f6) (w 0xc0617c83011105 0x18d2572c00d15c9 0x33c37b4635801a 0x14243634b038e82))) (q (q (w 0xcf427144c7898e 0x4d40f78102867b 0xa8c306413588ea 0xc0c01c800e83df) (w 0x13dc278881e8073 0x14260a281ca8547 0x66a582c4d11401 0x2792106c25b041a)) (q (w 0x2c1e16282c3059e 0x2c2600680630f79 0x296a585c1e10a45 0x29041fb4a5b8052) (w 0x46457e43f78af2 0x104e209861a9483 0x26a230dc08d147d 0x116a586ca1d0f12)))) (q (q (q (w 0x1482587c40b079a 0x28ea588c52911b6 0x4ac54b4a3b8a52 0x2c4e0b3832a952f) (w 0x104a0cac1951619 0x193c2314413882a 0x14ac29888e8961b 0x634002812291d3)) (q (w 0x299422840058316 0x89c10f85c28247 0x22b64568afc8b87 0x22b2516c08d1459) (w 0x140a456c8e30256 0x2fa2bfc5570afe 0x25a434348e38052 0x29964a784be92d3))) (q (q (w 0x1aa62b484e50d51 0x16ea58ac27b0c35 0x49c2564b17810a 0x12b62ec84d8824f) (w 0x13942688a6515c9 0x291c2ee44d98ada 0x277e0db89de8bb3 0x1dc648e86310ee1)) (q (w 0x16ea2f9c1190be5 0x4640cd45bb80ae 0x103e20789fe948f 0x260600685731301) (w 0x15402b822712c1 0x64405b820a92c3 0x16fc0418b16816f 0x2dc135811f0236))))))))) (q (q (q (q (q (q (q (q (w 0x17c44e4824f11e6 0x15b42ee85cb0bf2 0x1542dd40b7801a 0xf4e1e984508b77) (w 0x342788159130d 0x299604b80be930f 0x145258bc60f0559 0x193c08184610a5a)) (q (w 0x9401185c08a5b 0x103404387708047 0x3404389130ada 0xc3446a40258ada) (w 0x5d40bf84ca8ee3 0xe161c2838882ff 0x20ba1c4c159049d 0xc344c1482f8a7e))) (q (q (w 0x294a489c4f70af2 0x180e0ac873d0c06 0x260e393852b0e55 0x2346468894110c9) (w 0x25062b4856b1075 0x294e206856b0b09 0x2c662b4856710e1 0x2c6e27784e51041)) (q (w 0x1b9a3c0c40d0f01 0x1baa528c96f14a2 0x67a4b7c96f12fa 0x3ea092c1bd024a) (w 0x15d443841bd822e 0x231c1c3497d8ae2 0x13d40908918918f 0x15d442549198a92)))) (q (q (q (w 0x1b6411286ba963b 0x274e0d789d28d77 0x1b2258fc2950eb9 0x982590c6db081a) (w 0x200a591caab037a 0xaee15d87f3135e 0x210a592c1cf0c69 0x4a45774b278ada)) (q (w 0x11d423885549653 0x1c342a187289657 0xb1415f8490965b 0x20ec2b7883e965f) (w 0x5c053483f92fa 0x2cc60a0821692fb 0x21ca593c579164d 0x14fc411497192e2))) (q (q (w 0x8cc0ee814e9047 0x2cce17a84a28467 0x82a59ac1511311 0x26405545eb8bd6) (w 0x151c0eb8634966f 0x2cee07187189673 0x2cf60e780530c29 0x20c23a6c56f0e99)) (q (w 0xd941e9482f905e 0x210c2ba887486cb 0x134441043d39282 0x8943c24831903e) (w 0x15043a349418eaa 0x6040534b3f8e9e 0x2cc403b41818516 0x73c2e186149663))))) (q (q (q (q (w 0x2d0606587108b87 0x235212ac15904a9 0x7ce278815903e6 0x6f25a1c8ff0b01) (w 0x15143d74b4582ea 0x48457047af8a8e 0x1f342bb8870968f 0x15bc43a487195f2)) (q (w 0x21bc2cf887295f3 0x167c3e74b4990ca 0x1e122cfc7c70f96 0x1e763ce8b4b8a86) (w 0x2d3642085430f51 0x2d3e3e7857710e5 0x2d4606580d50d61 0x1f425a9c56d0f91))) (q (q (w 0x1d425aac5770ad2 0x5644374aad955a 0x150c4404b578f96 0x15a43a84b598f6e) (w 0x4440e64b5b8e92 0x2d443b74b5d821a 0x2ce62b98b388edf 0xcaa47ccb2711f1)) (q (w 0x15b43c34b27837a 0x15b443f4b518eb2 0x159c3e64b5f8ae6 0x22123e6cb5f0fa2) (w 0x117c5004b5f8d26 0x235406a8b209403 0x3a43f24b618c52 0x3443754b638e02)))) (q (q (q (w 0x15e43744b6581ae 0x150c43c4b678dea 0x152437e4b698f66 0x1d343a446e78dce) (w 0x2b6e2ba8ada8e9b 0x1ed63da817b140d 0x281e38383d51101 0x97a5b5c1c90c99)) (q (w 0x20c42c34b6d811a 0x7141594831904e 0x2d4e5aa8b5296df 0x1552002c1530009) (w 0x1a9c45186a509fa 0x137626e821089fb 0x21fe58c8af910fd 0x2be65aa8b5310e9))) (q (q (w 0x741b781b11191 0x27a407f8a3c8363 0x2aac4a1436f85d6 0x28f41e449438462) (w 0x1f1c2a087ce9633 0x4340fc89d896a7 0x105c03e81d883f3 0x14fc2a0886883b3)) (q (w 0x21a62a2887c882f 0x21f643d89ab10ed 0x27661758a6d1631 0x1b6443981b110f1) (w 0x21d258cc7cf1102 0x27a25aac7d102b2 0xbac5368a3d0f12 0x27625b8cafd08fe)))))) (q (q (q (q (q (w 0x43459449d988fe 0x1af42688a009653 0x1b4c36a86d70db6 0x105c434886a9403) (w 0x21a623c8490882f 0x21e25b9c87d10f1 0x209243bc8770a7e 0x22bc4af48239046)) (q (w 0x2bb25bac49d12bf 0x22ec35088af0afa 0x15f61b48541093a 0xdba576c0d10c19) (w 0x13f4228436f8736 0x1b8a27ec6ab11de 0x2aac55c4b7795da 0x7643944b7981fe))) (q (q (w 0x29025bdc87910e6 0x56426c898908ba 0x16c4583829a89b3 0xa3614682b29483) (w 0x14b25bec05d11d5 0x40446f81d309a2 0x129c20985ff045e 0x1a4c33d8555094a)) (q (w 0x22bc4e184fd0d0e 0x13ac29f852b1356 0x1c1c38087030e0a 0x1be437086ed0dd2) (w 0x1743c741018f9a 0x104e29f864a83a7 0xa1414380ff164d 0x63c18b8a9c894b)))) (q (q (q (w 0x46427e88a91642 0x2bbc29f852b15ca 0x1b6436d86bd02fe 0x7345ae86d50dae) (w 0x68c3e681ef030a 0x178c00285da894f 0x4ec11785fb0bfa 0x1df443e859b0aaa)) (q (w 0x2cac2ee85f10f96 0x163e688af0d0e 0x4ee19e80ff0421 0x422108c29d09f9) (w 0x2b420582111022 0x165420980050276 0x68c3e681e90096 0xacc06a84a70532))) (q (q (w 0x11fc0808185094a 0x80c15281ef15da 0x290459485b50b62 0x14fc59a84c6800b) (w 0x192c07f87850232 0x68c3e6800515de 0x16c459484a50566 0x160f78a410b6a)) (q (w 0x142758b6b0da9 0x2ca425282b301aa 0x19aa002ca410b6a 0x16002813b8196) (w 0x19b41a78a17070d 0x63c2f785e70c4e 0x2764411802706d2 0x846417887700ba))))) (q (q (q (q (w 0x2d543bd84d90eb1 0x68c108898916ae 0x6143cc87cd0566 0x2ca42368afd0232) (w 0x134429f86948423 0x1e1432683e70f0e 0xa14143877b0c96 0x2ca43e6821104c6)) (q (w 0x11fc52085b10202 0x80c15281ef15da 0x6142da80050f32 0x1a4c4b382b28203) (w 0x134426c88af0346 0x1c9c38789830a7e 0x2ab439287290e46 0x143cc81010196))) (q (q (w 0x1f3459485b50b62 0x7bc22681851482 0x2bb406a86ae800b 0x1d402581e68203) (w 0x2904475805d029e 0xec40fb41e7879a 0x1740a783c700ea 0xf345bb81e711d6)) (q (w 0x2dec3e74005800a 0x17409f41e79102 0x1740978216827f 0xc5c5b086c883ef) (w 0x5fc55542118612 0x275425281dd0566 0x15f43628211020a 0x1af42a0856d0d56)))) (q (q (q (w 0x1b4436a86d90db6 0x16d43cb81ef01aa 0x142d88b07030a 0x6140fb88ea82ff) (w 0x7dc5be8b3083ef 0x14080817f079a 0x5d426341018ede 0x5fe25282b3039a)) (q (w 0x1dbc0bf810b1625 0x142da810108d6 0x7745554101830a 0x1274463417f93aa) (w 0x71c14641cd8a82 0x2bba0fbc10d0216 0xa64589412f825e 0x131a108c46b0b6a))) (q (q (w 0x4440fa82b302ce 0x8440fb89d5025e 0x140c28a4108d6 0x6c436841018202) (w 0x219c3e3886d10ca 0x1b542688946825f 0x3540d8c6db0da6 0x1504457866d03eb)) (q (w 0xa1c15981a3025e 0x7742da8b791632 0x2be40c285b113aa 0x261c36941dd92ee) (w 0x68c0fa42118d7a 0x7d62a088af0cda 0xacc13180d50421 0x2c640e7854103ea))))))) (q (q (q (q (q (q (w 0x16d42d8812f03f2 0x4be4bb8af903ba 0x4140bfc18502fd 0x4bc14c85b1160e) (w 0x4be080800503de 0x76439041dd8ede 0x219c3e3886d10ca 0x1c8c4c3870e83b3)) (q (w 0x98c0ec85410196 0x5fc0f381c50566 0x27540e785b50b62 0x61409781dd03ee) (w 0x4060808af9000a 0x140c2813f11d5 0x16306810116ee 0x2bb400282370dc5))) (q (q (w 0x134435240058b56 0x4be308829a8203 0x124a09fc1170535 0xa094c1290292) (w 0x4fc14c818f003a 0xacc0d185dd0be2 0x21fc0c2813704f6 0x4a457e81190f32)) (q (w 0xacc209812f08da 0x8dc2a5818504f6 0x4a613c8b6e803b 0x8dc50e8b0701f1) (w 0x762da801c826f 0x74368812f0361 0x1b5427588af0cda 0x14fc2b385b50346)))) (q (q (q (w 0x1dbc36d86d7142a 0x4dc06a823703de 0x142ca854b16ee 0x4a45be8214803b) (w 0x145bb8237003a 0x4a40ed89d4827f 0x263a094c185000a 0x2ab44c1872504c6)) (q (w 0x2854159887f0e46 0x1e5c09481c7025e 0x7409f84170b6a 0x2ddc11b80cb026e) (w 0x11340c285950a96 0x18342d5800503de 0x762a08852800b 0x20f2094c2c10535))) (q (q (w 0x1714475412f910a 0x3a002c005026f 0x21ca09fc0771662 0x41c4a141498a82) (w 0x5fe11a8239160e 0xec01f83030021 0x1274006895e8077 0x18f43c287590c9a)) (q (w 0x76619783fe8363 0x18320edc02f0c19 0x16c37141dd8176 0x3c6078813483cf) (w 0x94209ac2430f39 0x3412941ef801a 0x7de006824e83eb 0x28920fcc00d0e79))))) (q (q (q (q (w 0x111452442118a8e 0x85e21f840e842b 0x180a117c5471055 0x15dc1c44239801a) (w 0x84e2388212849f 0x19a2128c00d1191 0x3dc474425388e6 0x9e600683f681ef)) (q (w 0x261a146c00d0559 0x11cc256429d8aee 0xcf627b89d28607 0x9521c3c29f1231) (w 0x15e40f942558aea 0xe2600689c883e7 0x17aa1fbc00d0bb1 0x10fc01243ff853e))) (q (q (w 0x103e27389d6804b 0x251a117c00d045d 0x11041b2441389ce 0x11062228ada86cb) (w 0x3da127c00d049d 0x3412a40f788ea 0x10fe21f878084ab 0x7ba0bac17502d1)) (q (w 0x26ac0f54445839e 0x14564447192be 0x7ac2958488800b 0x11d60958afc83d7) (w 0x222443384f31041 0x5943088ab0894b 0x134422f8968894f 0x257c2388488895b)))) (q (q (q (w 0xbce179855688e3 0x122642484f3102d 0x2dca263c4e70c99 0x139c5ba447188e2) (w 0x12c4568829a89b3 0xafc16789e089cf 0x155c24e863c8a5b 0x155e20b864d07ce)) (q (w 0x28bc549814316e1 0x9b403e81ee8afb 0x176632d82dc80fb 0x20722f1c67713c9) (w 0x73c12a45eb89de 0x21242a0884e84ab 0x17ee04084408bdf 0x652002c0050ea5))) (q (q (w 0x17f62d5819581fe 0x18f43c384ad0aad 0x192c3c2864d0ef6 0x2344106815102be) (w 0x8d415784a710fe 0x8c610d82310562 0x14b213bc2771279 0xa6c256c2cb0586)) (q (w 0x8c2296c5b711d6 0x14b42fe85b50b56 0x57c1064231800a 0x2a5c15882af15d2) (w 0x14118812b1276 0x1c0c24e8a90841b 0x226c503889f0d0e 0x105c23888af07aa)))))) (q (q (q (q (q (w 0xcae07d832a8463 0x171437480d10e65 0x131c31e45fd801a 0x1f342fe8231098f) (w 0x86c10685b50b56 0x16dc475852d046e 0x5fe2d5817e841b 0x8363c2820d0a5a)) (q (w 0x2ba40b0817f08d9 0x11d4158812b0336 0x14b411a8005041a 0x2b32002cac90b6a) (w 0x39c35f417f96ca 0x8c6541875c841b 0x1d7411ac0e90dc5 0x1ee407486e8846f))) (q (q (w 0x17f606b860c8a5b 0x22543f245ff8eba 0x141c1b68a4c8c07 0x222c44688bb0826) (w 0x1954457866d093a 0x15d43ed46118d4e 0x19a6046866a8cb7 0x1daa106c20d0dd5)) (q (w 0x28c234ac7590af2 0x2d0439a46e1862e 0x74e0e986e28ddb 0x236c37cc0fb04c1) (w 0x42403282468e4f 0x74e0e9829b020a 0x15bc3f344ad895a 0x15e43ed473d8fc6)))) (q (q (q (w 0x35c384476f8f72 0x1f82376c6ed01c6 0x12b44754781912e 0x1e5e002844d095b) (w 0x27da347c68f0429 0x1e761d082d30756 0x1f3631e84ed0ef5 0x2ae23cec79d14dd)) (q (w 0x3ec08488db12fe 0xb7c50147e781fe 0x17ae2f588649047 0x207a1b9c37306ad) (w 0x17ae2f584ed09e6 0x20ae3a384ed0e91 0x20be3bd85770eb1 0x21de07580e90d5d))) (q (q (w 0x21f63ae80e30cd1 0x1282444c6770865 0x14bc22886750646 0x257c31f86310a62) (w 0x150445789c3116a 0x35c3ef4323881a 0xeac1cf44a18e8a 0x14c606786f0873f)) (q (w 0x1dea33ac6a312d5 0x164c32688ed13f2 0x106c2d789e48d47 0x83c0948403083e) (w 0x4a61cd85270886 0x149c094892b11b5 0x11243b341298736 0x3fc094420f8c1a))))) (q (q (q (q (w 0x111c3b5412991d6 0x24341ab44478c1a 0x1bc622d84428893 0xab2224c3c10891) (w 0x184c33686870afe 0x111a2bfc6591126 0x1e3c09488eb00be 0x19b434982f28253)) (q (w 0xf44330894b1146 0x16642ce894d126e 0x117c268849d0b26 0xf4606786e285e7) (w 0x244420183970891 0xe444e844498886 0x103c289855505be 0x1a6444986791146))) (q (q (w 0x127422f85990d26 0x1b8c18482f28cb3 0x3bc232805d0892 0x1e3c29582b50a76) (w 0x14ac32c86a30816 0x11263bd864d11da 0x1e121a8c3510805 0x18f410784490b5e)) (q (w 0x23ac09484430c96 0x138a224c4471196 0x5ec1668911083e 0xc5c26684c501f6) (w 0x4a42358443041e 0x2832094c4470892 0xa4443084498cb2 0x216c42e885710c6)))) (q (q (q (w 0x19642c044e390a6 0x21742c9829110c2 0x112232cc86309a2 0x1a1445b44498a56) (w 0x215c148845f129a 0xb041ab466190ba 0x13443384685857e 0x167442b88630522)) (q (w 0xafc1e14671893a 0x257428946998586 0x91a289c59d09a2 0x236c14d821900b2) (w 0x166084810501f2 0x110c2d981370251 0x91e4348a3c8253 0xa6e07c80ff1525))) (q (q (w 0x23ac09489070582 0x167647585c5041e 0x27a2351c3971219 0x2444486899d072e) (w 0x29b4221859d06e2 0x83c223812908fe 0x2414466474591d6 0x11fc53689e90d32)) (q (w 0x167422184530252 0x1fc4416890490d3 0x167422188691052 0x220a2cec745041e) (w 0x2364221836f07ba 0xbac23f8a6d0b3a 0x23ac223820f0252 0x26ca094c8eb0b8a)))))))) (q (q (q (q (q (q (q (w 0x19d446e42eb8efe 0x8942c9859903ae 0xb04189899c86df 0x214c338885a8b3b) (w 0x218c33088608ce3 0xf342ce885310b6 0x19d6236857d0886 0x19d43a2ca370805)) (q (w 0x83c46c84430b5e 0x22c233ac4430b52 0x83c33a891b0776 0x19d6475844308b6) (w 0x2184459857d0ce1 0xf341ee899d08ee 0x54432e477f8886 0x214c24e85128cbb))) (q (q (w 0x2174430829110ae 0xe5c486885b10c6 0x11dc48647f18722 0xdf445888b3072e) (w 0x1fc41a8482986e2 0x20a423685af0afa 0xdf41b089110efe 0x110c107867506e2)) (q (w 0x111c47584430b52 0x83c2ce845a8ceb 0xe6c201893f0886 0x16741a8477f8cea) (w 0x24fc201877f05d6 0x19d448884430736 0x22c4107440391d6 0x23ac20186750736)))) (q (q (q (w 0x1a6414d4403888e 0x218440782dc8ceb 0x138a3bfc3dd07b6 0xb9c23582dd1166) (w 0x115434c83fb0cea 0x107c20585af0b66 0x83c221841b083a 0x290c16e43fb8806)) (q (w 0x1fc61cd893f133a 0x2c1c414c3dd0d31 0x107c1fd820f0fe2 0x110c201841b083a) (w 0x110c22b8402841f 0x83e22388eb041e 0x1aba1fdc093147d 0x111e06d840381be))) (q (q (w 0x111c35880e50db9 0x1a241a1894c888f 0x3e43bd8afd0c7a 0x1d9c32581050c9a) (w 0x11b448883cd11da 0xe6c07f89e48687 0x110c1eb87850686 0x16dc3aa896f0f36)) (q (w 0xf7c09485a90b66 0x36c33543438886 0xc5404784578dc6 0x1ffc3ae844307be) (w 0x44c1954315841e 0x244418a899d08ee 0xd0c22185b30b52 0x44e22184550f36))))) (q (q (q (q (w 0x1bc218acac704c1 0x26844f843438226 0x1c7c06d86fb00b6 0x107420d842105ba) (w 0x1d7410784430686 0x44e08986990ffe 0x79a1a1c9970de1 0x44c3cd441d81b6)) (q (w 0x27c41fe80bc8227 0x44c475468980b6 0x36c07286b08227 0x236c0848ab88de3) (w 0xd661ac820e8e3f 0xd64107802f0341 0x1ca406f86d88fe3 0x1c7e07f871e905b))) (q (q (w 0x110c2d4886986b2 0x83a445c1131107 0x1bc43ae46898d12 0xd6a378c4430b6e) (w 0x223610780bf03b2 0x1b8c446802b0de1 0xd6422d8a570d12 0x222c2218113041e)) (q (w 0x1bc420186dc8d13 0x100e22185b70eba 0x15642ad81eb0b35 0x110c2d985a90b32) (w 0x1b54072870083d7 0x1c1c46286fc8ab7 0x280435c459b8dfe 0x156c2cd80e50da2)))) (q (q (q (w 0x100c15682630c36 0xd6410785a1035a 0x16dc3ae85b30b52 0xefc44741ad8886) (w 0x110c1eb820f0182 0x184c4a581ac877f 0x15f40f5868d0d0e 0x1d544b7846d0b66)) (q (w 0x6b622185b70252 0x6b438280e50db1 0xf7c3f883bf0056 0xd644458689079a) (w 0x16dc3ae820f0226 0x2c3c33041ad8886 0x216c1bc888309c6 0xb64430886314da))) (q (q (w 0x110c2d485b3035a 0x41c19541ad8226 0xa6c38f846b03d7 0x110c1ac85a90b66) (w 0xd0a0d6c113035a 0x44c22181ad06b2 0xe9422f8a0a8657 0x198442e82910d0e)) (q (w 0x1dec51785570cb2 0x216c45989410c82 0x11e44308a6d10c6 0x166423b847d05b2) (w 0x112c31581290b26 0x110c226834107d6 0x1d12148c20f015e 0xa444cb832b0b3a)))))) (q (q (q (q (q (w 0x16a42d985b70eba 0x44c2218359035a 0x6b60828afc8227 0x23aa148c0ff01f2) (w 0xb2c38f41138226 0xcae0db864285b3 0x18f20f5c0ff03d5 0x192c3268a0f0892)) (q (w 0x1e143bd88ed01f2 0x16cc16c846d0596 0x16cc0f584430816 0x110c1ed88cb08b6) (w 0x44e47581130596 0xa16cc2731109 0xb643e8434381ca 0xde638787c90f96))) (q (q (w 0x245c089cae70225 0xefe434879a874b 0x3e02d800f00ed 0x110c3cd837d0c99) (w 0xfbc17944038226 0x1b5c56786d10892 0x1b4c36486cd0db6 0x39436c86b50d82)) (q (w 0xefc236857d06fe 0x44c221879b06fa 0x19c43bf42f38806 0xd841e683d7133a) (w 0xdf4236857d06e2 0x144a1f7c1130886 0x1274295844907da 0x1bf437a86ff0e06)))) (q (q (q (w 0x15f41b087050e0e 0x44c221837d08da 0xefc3ff875d05e6 0xd5445c43ed8f36) (w 0xdc420183ed1406 0x110c3cd83590226 0x9140074355841e 0xd5408a810f0df6)) (q (w 0xfbc3ff875d05e6 0xdfc1078129077e 0xd64089844306ee 0x23ac22185a90f36) (w 0x44c1b08652801f 0x110c2d7800e821f 0xbce18e835e801f 0xe6c583899705d5))) (q (q (w 0x3c08984430602 0xc7646c864c8603 0x6ec17c8a03088d 0xcd420d8421132e) (w 0x3c089820f0886 0x3941b786e886ab 0x4a43aa8003036e 0x3e40d682ec86df)) (q (w 0xdbc02d8a4f11c2 0x13e4089820f0886 0x101c196831a835b 0x20b218dc00f0226) (w 0xc6c049808f035a 0xe441cb81bb0c96 0x83c221835505d6 0xc04236800f0226))))) (q (q (q (q (w 0x114c48841ad863a 0x44c22181ad0d32 0x6b622182fd001e 0x6ec39580df0db5) (w 0x110c20d84210603 0xc76408800f0226 0xc6c1cb808f0601 0x44c107844305d6)) (q (w 0x6b418e8811001e 0x6b43ff875c835b 0x6b622185a908ca 0x110c1bb8359132d) (w 0xe5c1a842eb8226 0xdc41ac82dd133a 0xbac089844306ee 0x29a2175c1ad001e))) (q (q (w 0x1e5401780bf0126 0x28bc429845f021e 0x216c36786410c96 0x11e443087ad10ae) (w 0xdfc175847708fa 0x4a422181ad06fa 0x16bc0078113041e 0x202416e400f8886)) (q (w 0x3c475410f90b6 0x4a62e382ac801f 0x6b616282c314d5 0x110c107c5b303d5) (w 0xe943cd800f1222 0x3c1ac81ea85d7 0xbac089844306fa 0x1d4a007c4430b52)))) (q (q (q (w 0x150c3d84113919e 0xc06347844085d7 0x210a18dc96f0f41 0xc7643a88270882) (w 0x21ba1a8c75f0881 0x20ea1aacb1b09d2 0xc741fa812f825e 0xd66007891d0c62)) (q (w 0x1fac1b7c4d115e1 0x1c443ed87e30fae 0x1d2a1bbc00f0fca 0x1cec3a4870906de) (w 0x1ac21b7c00f0e7e 0x1d221bec0d30192 0xe9639f873b135e 0xefe007808707e9))) (q (q (w 0x20721f6cb3f0749 0x1f8a1f7c8250a82 0x106e42584039182 0x110e3d085490fc1) (w 0x257a224c05f13ed 0x1fa437587dd07aa 0x112e00789310636 0x1f8a229c549135d)) (q (w 0x1f6a23cc84b01ae 0x21c18044e381ae 0x144e53d87da8603 0x35c3f545579066) (w 0x99c254832a8ab7 0x1f74426884b0d96 0x235447f88848657 0x212c4cc874104ce))))))) (q (q (q (q (q (q (w 0x12a63ee884d1066 0x1d22271c4e30e7d 0x23d4220459388f2 0x270c4428b688b33) (w 0x3c47a86310d26 0xc3457f82788b37 0x32438c459d801e 0x1bac06287348b43)) (q (w 0x32439140c58e22 0x33c36e45c78e92 0x18c45ac89c28c57 0x110412588848c87) (w 0x253c31486930982 0x3457286ab115e 0x1f6a329c00f09a2 0x17a413386310882))) (q (q (w 0x1d4c3bd81f90472 0x2f400d807b0462 0x110a11cc05b0182 0x4ba2f4c6e701d2) (w 0x1a7232cc7db04ce 0x19641b4866193de 0x2212338c00f107a 0x35c3a583690cc2)) (q (w 0x1142330c00f04ce 0x1cd41b488d511ee 0x3c18686610fca 0x198622686710b26) (w 0x1d2a175c2eb10e5 0x1102344c83d0ee2 0x252c47a830d0d5a 0x1a3e06787d48d1b)))) (q (q (q (w 0x3c0068b250ee9 0xce433b843a8d3b 0x29aa356c9c708ce 0x270c1c8865f14fe) (w 0x171c0ac859c8d63 0xb4c219459d84ce 0x1d8c1f945c785a2 0xc340ac824f0986)) (q (w 0x3c4a588f50c02 0x18061c88452849f 0x92400686b112a5 0x267c49e46b1801e) (w 0x1bda35ac9f10212 0x68235cc87714fa 0x1ad435c86c18052 0x79c07489008d6b))) (q (q (w 0xc3413c46cd817a 0x1a742a1887312e2 0x1ec3b5800f0492 0xa8c2e287550d9a) (w 0x102c13386b50ea6 0x1d9c2d9824911f2 0x1f9a151c75d0b5a 0xa8e2da82a30b5a)) (q (w 0x209c4e7860110d9 0xa8e15188ec8c03 0x1d1c39885490749 0x15242f681908d6b) (w 0xb222f6c00f0242 0x20ca269c36509a6 0xce444446cd89c6 0x148a367c9c708ce))))) (q (q (q (q (w 0xeb41db85cb088a 0xce42c384330d3e 0x92447c840b099e 0x1f5c27987e0888b) (w 0x14bc26985868da3 0x10fc48e88ef0112 0x270c35583a50d3a 0x1d243a1800d0a1a)) (q (w 0x12b449944d3801e 0x183404380d70d3a 0x92447c840b04ce 0x270c25689308daf) (w 0x1f8c04384410c62 0x102c36b87d70e6a 0x16b412488f9001a 0x181c0fa46d7801e))) (q (q (w 0x2372303c087077e 0xb8c0b988910aa6 0x161c1b2861704a6 0x23bc32a80890a5e) (w 0x10fc4a98613123a 0x270c35586a70d3a 0x1d3c3a38b3f0bba 0x1d0c39b872d0e76)) (q (w 0x3413386070e82 0x15043af4173801e 0x1fa43f083bf04a7 0x11740a881730e6a) (w 0xce419784c50996 0xe441d684330642 0x1b5c25a86cf139e 0x92447c800d0816)))) (q (q (q (w 0x16cc15185c709f2 0x11e20b9c00f0b5a 0xb8e3068aa109de 0x11140a8832f0995) (w 0xeb413386070866 0x1b3c4e786d10722 0x5cc306808705c6 0x171c12488f90816)) (q (w 0x16cc36685b30546 0x11742f141738546 0x5ce2da817285c7 0x1d442d9855b10a1) (w 0x5ce2da81730546 0xa8e3eb82671061 0x1a7422082670fc5 0x3c00689c30c62))) (q (q (w 0x154e1868652887f 0x1c8a2adc7e50fc6 0x1dea2f1c7250aa6 0x2474151864d0aa6) (w 0x23e40b9800d1386 0x185e007840b0492 0x20942a185c50f49 0x1762368c73b0ca7)) (q (w 0x3c2e645d9927e 0x109c2158a848b9b 0xe44596893f0786 0xc3426885cd0e5e) (w 0x24c45b4826705d6 0x171436bc00f0816 0x1b9e0b986170da2 0x99c2e683910bb1)))))) (q (q (q (q (q (w 0x1cd43a484270856 0x1b44373836f0e96 0xdbe0b9840b0c2e 0x10fe34e843f0c11) (w 0x3d41db81e903f9 0x73c02483910a46 0x7d40f783bf02aa 0x184c2e588f51432)) (q (w 0x99c2a1869f0d26 0x207c3eb88250546 0x143420588191042 0x3fc45640f5810e) (w 0x556205859d0ea6 0x2e400d80270225 0x295c17483c900a6 0x73c294852108ee))) (q (q (w 0x172c34981ef0b0a 0x18dc47a81510b9e 0xe441df860706b2 0x554213842b0bb2) (w 0x23e4006840b04ce 0x21c05781730492 0x4cc23a4113801e 0x9ac22e80f70ea6)) (q (w 0x173425e89130b02 0x23d41c8894f0d26 0x134422085d90c66 0x1f8c213842b061a) (w 0x44c1bb87e50fd2 0x21c21f80f50dae 0x23e4205847f06de 0x8aa07ac1730492)))) (q (q (q (w 0x21cc1338a5705de 0x215c3bc885510de 0x178c15c830d0ab6 0x247404083f30546) (w 0x270c21f86130c62 0x3c006840b0bba 0x7bc51d85848227 0x1fa42a087e082ab)) (q (w 0x1a4c0aa826703d3 0xefc31b88f50b96 0x16459f8155810e 0x27941c8811311a6) (w 0x102c07a84690cee 0x3d60b9824911f2 0xf2402e80cf0de9 0x1cfc2d08a5705d2))) (q (q (w 0x2d342a088390b8a 0x19644208693115e 0x102c07a88370fb6 0x5cc12488f9001a) (w 0xd5440f40f5801e 0x27c45b141139636 0x13441c8884d0573 0xd941154359935e)) (q (w 0x212c3bc886f10e6 0x1d2a1b7c58708e6 0x13441c8884d0572 0x99c2c3836f135e) (w 0x21c15182bb0ab6 0x10fc309891d11de 0x342ee89c30d56 0x3c089824911f2))))) (q (q (q (q (w 0xdbe3298aa08573 0xf0c31082df0429 0x173444283910d26 0x2da4175837786d2) (w 0x102c2e284739266 0x166c3b8447584ce 0x166e006892505d6 0x1d3c26883690a99)) (q (w 0x198406b87490e96 0x23e41b784750952 0x102c15c81130492 0x17142a6866086df) (w 0x1f8c498836909a2 0x1f5c3ee87e50fd2 0x23e420582b906de 0x258a15cc1130492))) (q (q (w 0x1a6c45789450a9e 0x210441d86710d26 0x20cc40a883d0cb2 0x3420580f50572) (w 0x5cc089824911f2 0xefc1d240f5801e 0xdbe2db80f48573 0x93438080531395)) (q (w 0xe4435889f1078e 0x110442688790f66 0x18c41868553135e 0x936007800d1386) (w 0x1bfc45c805b13d9 0x21bc43983691602 0x189c002824d1096 0x3c00686ab11de)))) (q (q (q (w 0xe962a98688849b 0xe2405c802702b9 0x187402480450bca 0xc3c185826b0592) (w 0x23541df8025079e 0x1d243508365010e 0x212c42a886f10e6 0x1d9c15d824d074a)) (q (w 0x17542e5863111de 0x14342ee89c30d56 0x44c12488f9001a 0x1448a4045801e) (w 0x1e0c1094049801e 0x264c17b81390246 0x19b434984510a02 0x11fc268868d0c7e))) (q (q (w 0xbac134826b06d2 0x11cc49988d316d2 0x114024800f000a 0x92447c840b06de) (w 0x11607a81730226 0x1a8408085511205 0x2d32024c00f06d2 0x16dc4198049000a)) (q (w 0x205441e88411076 0x102c08980f5008a 0x5cc12488f9001a 0x27d43fe4045801e) (w 0x11207ac00f140a 0x1e5a022c17303d6 0xd64437415d801e 0x3c4e1891d0b0e)))))))))) (q (q (q (q (w 0x934268877a849b 0x24742ad82670b0e 0x936007800d1386 0x16bc12683a50e91) (w 0x21c318891d0546 0x102c089843f1386 0x5cc12488f9001a 0x1a72126c00f008a)) (q (w 0x1cec13382a3810e 0x7ac12642c98fae 0x93c349424d82e6 0x16bc022430b910a) (w 0xbde17b821286b3 0x221442682310341 0x23d40ac86930ea6 0x3c186844104f2))) (q (q (w 0x239c5b141a18ef6 0x1174535436f909a 0x252c1e3893700be 0x22142e686930722) (w 0xdbe124830d06de 0x6dc3a98abb017d 0x8e437f4473835e 0x21bc425847301d2)) (q (w 0x6860d0807b06de 0x1f943f183770fb9 0xbda0d0c7670342 0x264c22889630272) (w 0x1a341b4863f0cda 0x1f943f187dd09a2 0x9a4135875b0fae 0x68409cc00f04ce)))) (q (q (q (w 0x23e42a5859708fe 0xddc30142398492 0xdbe45f87e285ef 0x12f44b182df1455) (w 0x18844a58945042a 0x13441b486930d36 0xdba1bbc30d110a 0x8e42548aa105ee)) (q (w 0x11fc1ac86cf0272 0x5cc12488f90816 0x9342cb80450a96 0x20742a487a48473) (w 0x21942a487b085ef 0x110e133844288e7 0x11d62688b430881 0x5cc20581eb0341))) (q (q (w 0x934224844306b2 0x6861ac85c70472 0x85425e84850f01 0xda434986211296) (w 0xc3444a888509a2 0x92447c84a906de 0x8f40a744438b2e 0x544303860c829f)) (q (w 0x10cc19c832f0996 0x110c4e78391075a 0x171c11c824d0816 0x5cc1ac81a11542) (w 0x11ec24911f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,1179664),(2,136352395354206),(6,516155),(7,95),(14,126459206115447),(17,122406174417886809864421391),(18,8458542304514273450104985848602655),(28,114910240563337),(29,6494010602255776071820),(34,343045836853348072642288804235093673484347),(36,170161456641868701746085727564029883965502),(40,896305464738879200475201789994),(44,1116999373102178463),(49,12550848575),(62,94905289075238411090255901),(63,126034464712438064106168349),(79,954867036932235413),(91,11419297435355251057101802397398068619661736689695),(97,87421510336535),(98,864778000343957568),(112,981890284097585215),(119,35),(120,1819518574713471015),(122,31607783138776278618973647102042821099648044466267),(123,37783396502000237560561704),(124,1589415),(125,1589419),(126,102266796671155),(127,227),(128,20771662180299868307491891451347566654),(129,14905419600110310195234),(130,1589417),(131,1589421),(132,1589429),(135,1080980472493310064),(137,131957100494959),(139,107214464712872),(142,108203325463027739284398121),(145,517287686287244295162772619581169108484176),(146,824254950418817166),(147,1121523315976298665),(148,13613989894462315626544),(150,100067236446375),(151,940906974040123966614305194044),(152,126456052383911),(154,106115288473719),(155,1499295),(156,179610698154631201853827668412828427766326490072326203),(157,10469777439),(158,1035927981598785678),(159,65289373785582406273777808),(164,1117021358435156071),(165,109963579097225),(167,1121514516997619865),(170,22655985232267948855545287544156989150798335664159),(173,10994520702001000833034),(174,16644497505),(177,76171182131347189529133243),(179,102266259734699),(180,128654538801323),(181,128655344107691),(182,128655344124075),(185,41875611089512437483223254212376281147),(186,128654740144299),(191,105563720712289),(192,5111711971772919562686222809907348),(201,1135028616763613340),(202,1135043461848195255),(208,23021360629349180634947324236702802770942375977019),(214,133603750527158),(216,41210936217145906084343812139829100600),(221,8412728724089973784721),(222,98967590625448),(230,20273181387089707052892361249954070575),(233,1117010918108561591),(236,128657693171867),(237,113811198697502),(238,85222285762590),(241,9298276039463032791218),(242,133053122248883),(243,118208171532312),(244,1117019164310954048),(245,138554573152450),(247,11585104750433446281242),(249,264948790484262715057731133471),(250,11585104750433446215706),(251,11585104750433446281258),(252,11142315338119512449038),(253,102816753819818),(254,1135043461982617780),(256,136355885326525),(260,93697912764113224678694934),(262,864774701003317312),(263,138554237526210),(264,11437499272096421175334),(265,297137347494716228791800496162),(266,12322906976431257542726),(267,12765583798204147130397),(277,284378989985809742634159955213967892797199856072884258),(279,11437499272096421175318),(280,864787346394046561),(281,1094492919233421465),(282,10201342017),(283,12886147169),(284,23021360642960973812850579926597862620330879311931),(285,14429806742),(286,188590986275628487761488480147069360146418863230648379),(291,9150666051479267909830),(294,23021360629349180634947324236702802752250208542779),(295,562186847928488659257441165470673372930095),(296,309519165923712734181814820878),(297,104878816402119101000695870),(298,94907281256061970101428255),(299,68917073748281861346967709),(315,76171477315263022952308914),(316,232760536037143348928926007322),(326,11806208974139200831536),(328,136355549864130),(331,12886196287),(332,869295894763380881),(333,127008023109826),(334,35667259705234688779370543),(336,981884784928833599),(337,40377835975260313054265628912091881503),(346,67),(348,3858347459866877254630719766061193854391402555),(349,70730203759347282951561278),(350,788217355628560400),(356,2709820966196490394067727917192015665131274299),(364,114852565058373786924490781),(369,9298276039462697451619),(370,6775131977774495588113305951617096),(373,1117021362663121002),(374,126457663258823),(377,8634058125027982229646),(379,1035941176207663182),(381,8412710711340798935190),(382,1843264),(384,264946977058590268120166260767),(385,277331515939561726010775109666),(386,1094503917571219657),(389,2709710703077950301312651961040587887368167471),(394,986391134678016154),(396,119860593524939),(397,9150449851754151936057),(398,856730678146176996341057290266),(399,128657491869899),(401,766339072725051480212382659380069874713332322398328078362),(402,109412288176132714901774413),(405,39881586512054135041752243399245398075),(414,111225344855148633803726895),(417,9664208921),(424,20273120532432348835753702309352685594),(426,1080992567254704207),(428,343045005720767334204138171724630475120699),(434,12987052816778924777545),(439,1053947876525031521),(441,72846193301955953345216706),(443,314441678697115058894462626449786212573244),(444,7707939643711617683618049972248634),(445,8412670175645416308881),(446,85771571175455),(450,8892357580805304238225),(451,36876037950893978760372238),(452,302093036956018485656063131674),(457,1522266157712302098),(458,856691383371008017142481829967),(462,121510666354899),(463,133055471337683),(464,133055538430163),(465,133055538446547),(466,31607649293457078024510054515649726017384999411771),(471,133605831123122),(474,1094503917571219669),(476,121508115734677),(479,104576584816600607743238175),(482,118761685803158),(488,10201079839),(489,138554170359931),(496,7933005262641651941512),(498,8412728726838417309849),(499,138555110080629),(502,41210814522697958680111323961608355870),(503,1117019165250478158),(507,302093036956018486206422925338),(509,986394983640031391),(510,133055739748507),(511,2393596696664114799487050347364366),(513,1053947876122378337),(519,13208413754460270772294),(521,13577348635934797389872),(523,136355684073591),(525,1053965470993154154),(526,968361341193035805),(530,9335079445721964413122),(532,8412692696941886718105),(539,1135030266232520860),(540,309519165923820841466545766479),(543,2709859080148424133725762749524124585205129242),(544,12765628834750780792858),(546,41875611079609823973994345138754117658),(547,85772108693569),(548,69521204589668203077492895),(549,41210611604507596852931172284053848126),(553,264950301641537237743588327479),(555,10470228033),(560,194620672491619),(561,194621209362531),(562,229),(564,15705358563),(565,16242229475),(566,16242262243),(567,136355885244595),(568,23021416409799551443575869436910800848680852635704),(569,1053968768856678506),(570,2535603292889062650701129993281562),(572,1053965470992777247),(579,108207236208804011422048326),(580,1035951073422860384),(581,886401642488316187993707167782),(582,34760565381074805980643366),(587,1044962121573064870),(592,125906967576673),(593,297140974714950986839901093940),(594,131956832059503),(595,9298240006265349996719),(596,326709956706777189055988631770224998973499),(598,136354475802807),(599,96217938968721),(600,13087727775),(601,1117024664621220008),(611,16108011631),(617,99976153928202184496774559214703180309638094920265650192725270558),(618,98967590600871),(619,10670530583),(620,2474753588802491960462753829208120),(621,2515288693821595292415957181939761),(622,76473450479738993033724076),(623,1135039063399415980),(624,1080994218401956012),(625,981890282487029850),(627,118209782210623),(638,1393962652810188412132481320961990973362733118),(644,8855301948225745174700),(649,981890282084376666),(651,126035018231867612016033842),(653,1080981022584717456),(662,864793393237860410),(664,927825091357057055),(665,13724918087124272185396),(667,1121529913046163637),(668,1139544311555875029),(669,101),(670,123702105399360),(681,20771662180298961502433196991788474427),(683,1008926176184565850),(687,75264598406563314047271062),(689,131957033476281),(690,123158188507280),(702,9150666051479267893455),(703,488666250540365522891256685519419453407280),(711,76473524203656097062863002),(713,1053965470993203306),(714,1581176),(716,15237492540627860709402),(717,185597557035723632531594011398438007680777708204687419),(719,7626800101776549144906582987325496),(721,15643388478538807754814),(733,117570471175457090184601610),(734,120407194837134),(735,14315123789751604543522),(736,14942159955973048975366),(737,37361631687044376361803788271953516418055830519830),(738,14429905055),(739,1135030266232520905),(740,3514655),(741,3547451),(742,309519165923766794971811274812),(744,2547999),(745,67707852753721205614714937),(746,3547423),(748,601708682528739388760551686338),(749,14794739135668052885538),(750,15938536383718160580670),(751,3187043),(752,105565331374143),(754,3350827),(755,3383599),(756,8486367065100608528481),(757,128658297176175),(758,302090618845980721978479558670),(759,1117019166458437728),(760,3547439),(761,11437733493362508881970),(762,3088695),(763,128657491705979),(764,3547447),(765,104576031414278396255363101),(766,10603995201),(767,12886196321),(768,23021215667699244184118477774758547975579021852727),(771,302085178237160673120295927839),(774,1294366),(776,11419342051821063411334628414509722172494537162792),(777,3547457),(778,2474746158743703448008567464280086),(780,747749032988717620942231429162),(781,873801694353547421),(782,15052993570294320398402),(784,3383631),(786,3481935),(787,3514703),(788,3514715),(789,702645109115838492),(791,34155733486843123370377230),(792,3416411),(794,302093036956018486206422990874),(797,3219811),(798,1884262),(800,1099011914909573335),(801,7038620129207045458231515849408574),(802,1094478076094898346),(803,111225640025578960065142825),(804,569520428081687583222958457026),(805,1982578),(806,1966192),(810,3449191),(811,3481959),(812,7707909931336695836263705259753531),(813,981890280138301504),(814,124827900211183305882427466),(815,3416427),(816,326709956585018344042453795633099811971131),(817,62871522110316104501043340),(819,104579868620789547803574363),(820,102815008776220),(821,1277980),(823,711654507393826841),(824,326709956585018334067782743625183737274427),(825,7084261359569871495198),(826,127008090284239),(827,133605831188693),(828,3383667),(829,3416435),(830,3449203),(832,4237311749177439973278897065300328415385681986),(834,13960339651),(836,7018307999974621793804271076630587),(837,1040449725315760270),(838,68623870008747381030381629489797374011),(839,107215268864025),(840,1053945129088696474),(842,14631256187),(843,14056968488199786315838),(844,14497276099),(846,40377835975260313054265628912091881498),(848,302093037066712479041694851134),(849,564568668072129022462250311874),(850,2535603293493636254492482014511166),(851,15495814525949131341886),(852,309520677302469797786337919024),(853,15790962431128484167742),(854,5111768930012228935185204367605916),(858,38884584370721752690096279793951031326),(859,10671472667),(860,123155504037953),(861,9150404794861318774800),(864,106664373248145),(867,9298240006267967250602),(870,1008926176184615002),(871,5111768930012228948697653322563778),(880,8670987648569691291822),(881,1245208),(882,129758144315435),(886,105563720745057),(889,309521584070634995852744572988),(892,106665178710170),(901,846779546229530781),(911,138555110088898),(915,13020651674),(926,1089999765570019392),(934,1089999763288317982),(937,1425454),(938,1490998),(940,1523770),(942,1572928),(943,12802589891187536805950),(944,896342341883292443312474710090),(947,1687630),(948,9150566928848098377817),(949,1785946),(951,981890284366291008),(953,145657470096019569166547312004427082432546),(955,20771662180298961502433198091367071804),(957,1917034),(960,1035933478015516769),(962,2031736),(963,1135006073687965820),(964,1728679),(966,119861331779735),(967,1499286),(968,113809185431598),(969,12282224791),(971,136351723561054),(972,131957100232815),(974,8929260079450915717270),(979,74960116147105199498666038),(983,126456051982451),(986,1094503917571096749),(998,15705358447),(1011,1117026314425819330),(1021,9298240006267967611082),(1041,68916704736826545348485191),(1044,136904298913987),(1045,1053968767246000158),(1047,15704998011),(1048,7707939643711617773671350822092860),(1055,133056612221051),(1080,133056611958907),(1086,864793943463911521),(1087,138554707361915),(1090,14020088508102268911676),(1091,12322934001327489499206),(1100,9150621011627119288416),(1102,1116979577060335681),(1104,102816283074587),(1105,3449209),(1106,1008893184392568857),(1107,1094503917638443206),(1108,3481903),(1109,1026942225236975816),(1111,15237560108917197619262),(1114,2474753588802602672452393478111288),(1116,118208171548814),(1117,302093943871829718097587798078),(1118,15839617219),(1121,74962256293719262832951494),(1128,131957100691567),(1129,136354878374007),(1130,12765561280205473407007),(1131,13577312604388730871887),(1133,1589427),(1134,11806479192865622130736),(1136,118211527385238),(1137,96217939001489),(1138,1139543212648317130),(1139,118208171557017),(1141,214),(1142,2064508),(1143,3514721),(1144,3449143),(1145,11585118260682304167978),(1146,3383643),(1148,138553096355963),(1149,3416379),(1150,86322065391674),(1151,3121499),(1152,1835104),(1153,309520677302469803284835729470),(1156,8523413693780991590574),(1157,10469777473),(1159,116561924391106),(1160,14765744323),(1162,1117005969500332110),(1166,3416445),(1167,932341891634380959),(1168,14020088512500852293692),(1169,14315123807345938333762),(1170,1116992773750186014),(1171,8633787858466026315806),(1172,102815008776282),(1173,14430003350),(1174,8670987648019868377263),(1175,12886392895),(1176,1116998272918937664),(1177,1117015865104982112),(1178,1139547611231699122),(1179,13356005721448725102666),(1180,1053944579131490446),(1183,16309330130),(1184,136351656190009),(1186,3481969),(1188,1135039063399211180),(1189,3383659),(1191,3481963),(1192,1013430326775750810),(1193,309520677191744295698673778750),(1194,986406528444784793),(1195,1116998273120780461),(1196,981890281547505754),(1197,3121515),(1200,164713282278461703394822068178980731805706),(1201,111225787599529900205940815),(1202,747749033136291575730863915022),(1205,916113412504594915006008148018),(1206,8855202846491604951089),(1209,927847086824366158),(1210,990912328639144095),(1211,128658296397871),(1212,3121467),(1213,1058470171944542378),(1214,8117490716677812420753),(1216,11585073225236054728730),(1218,10469777433),(1220,2474746158743703448004168880832550),(1221,14698438810),(1222,10671538203),(1224,1013428127551529110),(1225,13577366650333239574576),(1226,102815008735322),(1227,8412728729038447247554),(1228,8265123242997524987979),(1229,118211594494102),(1230,8412728726839155589314),(1233,113812541137055),(1234,118761684885527),(1235,8966144560948835467414),(1236,1094498968359362743),(1237,309521584070634995852476137528),(1238,2474746158743703583135799550918682),(1239,35667259696244533498601534),(1240,66498742345067553988214924),(1241,70730278001252019864174786),(1242,986391685037965471),(1243,7674741834561635860620),(1244,113810125013137),(1245,1099011914909311159),(1246,102815008792718),(1247,133604756594739),(1248,12322934001327489499150),(1249,15348240573359454928958),(1250,15200680133768086650940),(1251,601710194387062244390360170690),(1254,130870573684138420438614038),(1255,69521204589670402503540930),(1261,2535603292889062664220725840937040),(1262,15200554017583746711632),(1263,13577312602188029632529),(1265,856718282523955312747640217679),(1266,9298276039463033012434),(1267,104577802436819111333552210),(1269,11622011783468433506364),(1272,972895731106177177),(1273,9335079443521531822237),(1277,562182363670296690680491524056165521154122),(1278,8929206035155875692742),(1279,104575551798932480008347677),(1281,68916704736828746720600217),(1284,972895730301067417),(1287,127008761258150),(1288,986391685037965469),(1289,1089973926376063130),(1290,869297544769175709),(1293,8929264583050610270409),(1295,120407194837142),(1296,10671570959),(1297,8560329705972183711912),(1299,8929070911221921120426),(1300,2474746160557867156877481502982206),(1302,932347937874485393),(1304,1058470170803519662),(1305,8265136760399987286172),(1306,123616834470152191827386402),(1308,103916332564659),(1311,106665245892762),(1314,972895731106570441),(1315,96768768688167),(1317,1117024664621359281),(1318,2535600817311215543840439949131810),(1319,1013428126947156118),(1320,1116992773347090489),(1321,14020088509750865256508),(1322,1058448728716075162),(1323,8412728729037172129949),(1324,986403780672577695),(1325,1085463728873529489),(1326,864791190523265053),(1327,8634067138824709456076),(1328,8634058125027915120782),(1329,1058470170803527855),(1330,981886984019738766),(1331,1008893188419354689),(1333,1094498968359354550),(1335,1035946125889749142),(1336,1094498968963571890),(1337,8338914727845095194738),(1338,1040432681274695830),(1339,13892968607),(1340,1040455772025569454),(1344,8929093429220057890970),(1347,927825092632232001),(1348,102262299353139),(1349,986406528377864306),(1350,13060772240176380764199),(1351,9664471065),(1353,1040455773166624934),(1354,1040450275608436886),(1356,67707520608741791831752735),(1357,129207784546474),(1359,864776896872185881),(1360,1008919579114848334),(1361,309520677191730770604596805674),(1362,58491143521554798647692929610321428559),(1363,102815008792726),(1364,8707921672962785788108),(1365,98968060395688),(1366,1135030262004154492),(1367,986391134678106271),(1368,106664440488106),(1369,810744701695393960),(1370,13020659899),(1371,711654512695713822),(1372,9298276039463032750258),(1373,96217938911248),(1374,100615985512601),(1375,127243944051481690294075442),(1376,1094503917571063974),(1377,15101091964),(1378,1053962723422486682),(1379,120409074000031),(1381,986391685037899935),(1385,10603716663),(1386,7674638261116592070798),(1387,7195099482442733838508),(1388,12215107647),(1390,990912328639144093),(1391,599232500292505206097327014088),(1392,886400735683257500131486654502),(1393,76171477315281164491440278),(1394,15643401989337689866299),(1397,1769667),(1398,10603995161),(1401,119860794867915),(1402,1139516821147631786),(1403,96768768655403),(1405,123159933321309),(1406,9150666051479267508390),(1409,1008893188150919233),(1410,109412398870107956040917039),(1411,138555110088899),(1412,113261912113215),(1413,1099011913835569335),(1414,222109000056931),(1416,133605830967413),(1418,873804443132616861),(1419,15200409884801337065520),(1422,1053965466362183771),(1423,12885418031),(1425,842272097908883610),(1430,1116992773615968284),(1431,15571148995),(1433,2434178864865653283477311055216692),(1435,66498963705999737104867468),(1436,34760676020988159155691546),(1437,981870487184031809),(1438,3630925213822104616024803016900663),(1439,1117019162029252638),(1442,98967926169768),(1443,7261394826717245441077138673819695),(1444,7626800101776696917017556268433464),(1445,16643973175),(1446,1117012566570098778),(1447,1117021362931589240),(1448,9297996781647895527547),(1449,1117019163908300858),(1452,1135043457754038391),(1453,1135035759562022942),(1455,15200680128819680215100),(1457,1080969473886650465),(1458,105563317608479),(1459,981886983549706264),(1460,1117024661198004336),(1461,106114751537264),(1462,846779545692659869),(1470,12282175639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110e44288ff0881 0xe4445586e50c0d 0x1114221836f139e 0x1f9439a87dd010e) (w 0x8e4205823d0fbe 0xd640d08aa10b8e 0x8f612488f902e6 0x10cc17083210945)) (q (w 0x19dc1808475074e 0x102c23487e30cc2 0x1f4c12488f90a1a 0x1f743f283690fc2) (w 0x2d92170c735010e 0x22ac3fd851d029e 0x15243d082e1139e 0x1f7c39a87e10fba))) (q (q (w 0x2a8411e826704d2 0x8e41ac85c70342 0x1142a58173049a 0x172c12a8520829f) (w 0x11040f9863708ba 0x1eca0b9c087061a 0x53a0d0c8670a92 0x23b43b580450b62)) (q (w 0x18c407a8874808b 0x13a443189c3135e 0x3d65ac800f10f6 0x18aa0a7c00f13f5) (w 0x115402241f38192 0x1d0413384d28473 0x10fa11ec7350e9e 0x1984254424d931a)))) (q (q (q (w 0x12b45a5875484ab 0x16c05e807b087e 0x10fc043823c85c3 0x4ac0e18af6847b) (w 0x5cc186875304f2 0x3c3a0884b010e 0x1d5411981fd0bfa 0x150c2dc82670aca)) (q (w 0x70c0388a988603 0x1afc0b9875314ea 0x17411980d503fa 0x1f743f187350f42) (w 0x1c62dc85430602 0x1c43f4889d109d 0x92447c82e1047a 0x1c4277877a80e3))) (q (q (w 0xcec19a840b0ece 0xecc1f486cf0866 0x1dac02282390b8e 0x5ce54387d680e3) (w 0xc2c42541fd902e 0x2d7c5b142e1909a 0x4e41708403049e 0x19c4419424f8226)) (q (w 0x110c01486b685c3 0xc06426832b1096 0xc04201837716c5 0xb8409c824f0ea6) (w 0x16b408981fd04aa 0x1b3c038854b07c6 0x92447c840b08fe 0x1c611c8045079a))))) (q (q (q (q (w 0x20541f7824d0591 0x4e62f5824911f2 0x1ec21f805911a5 0x8f202cc5eb017a) (w 0x11a400683ed02aa 0x92447c80590bd6 0x2474588858480b3 0x20e413385411386)) (q (w 0x4e402c88410fb6 0x17ac4f283910f1a 0x92447c800d08d2 0x3ec2654059801e) (w 0x55619783390273 0x21243a085410545 0x102c0aa8058847b 0x8e402283b30866))) (q (q (w 0x2c0c3ee405980e2 0x93e1ca8748849b 0x174a12ac17f0499 0x17143d542a38b8a) (w 0xa3430788af0a92 0x1b043a981af0546 0x99c2d6884d0d72 0x343ee88490912)) (q (w 0x17a2146c00f07c6 0x16b45b186a10b8a 0xf8c0fe800d051a 0x16420588f9079a) (w 0x924022823900e2 0x5fc1f1824c80e3 0x8e402c83e300e2 0x18c42204059808a)))) (q (q (q (w 0x24cc05e89c300f6 0x13bc1f4800500b6 0x205c00685b1001e 0x1449940719096) (w 0x18c44e185b1001e 0x102c038874111aa 0xc3427783b3001a 0x20cc00788171096)) (q (w 0x1c62e3824911f2 0x2da20fec4410ef5 0x270c22883690b6a 0x7f447a86310c7e) (w 0x7f600780050ece 0x1daa126c5b50225 0x2f403d824d03fa 0x16ec2e141fd80b6))) (q (q (w 0xdb4491861d0a46 0x14a429783110722 0x13f446a83bf08a2 0x208431888ef04d6) (w 0x16d44e186ab0d3a 0x1cec48a87a5010e 0x1fb43b28825103e 0x1421983211032)) (q (w 0x171c1d983e903fa 0xf3411c805900e2 0x3412488f9008a 0x162146c00f0816) (w 0xe9443742a38b6a 0x344e186a10c62 0x1a344ee42c9801e 0xbac2cd84d106d2)))))) (q (q (q (q (q (w 0xa3415182c916d2 0xecc1f481fd000a 0x8e402c80710b8e 0x92447c8045079a) (w 0x7f6007840b001a 0x2d3435085b51079 0x102c00281fd102a 0x1c41e688f9001a)) (q (w 0x16412680450472 0xa038c00f0492 0x3443a540218042 0x16c403841fd8e02) (w 0x199c05e407180b2 0x936007805b14de 0x16ec05c801f01d9 0x4742ed85bf0bae))) (q (q (w 0xc3c1c889e508ba 0x23541df826904d6 0x9343a0823d010e 0x1a9c31885c90caa) (w 0x213c3d589c30d56 0x1db440b88490912 0x3441988450fee 0x194152824911f2)) (q (w 0x3b6007800511a6 0x114440a83691079 0x1aac31888ef049a 0x3c2da84a51386) (w 0x7243088820823b 0x86c11382b30346 0x98c13586c50646 0x1fb4006869d01aa)))) (q (q (q (w 0x8f600780870eca 0x1e92126c5b50949 0x209439d881d047a 0x258405c423d91a6) (w 0x9ac18783450646 0x21c01288d504d2 0x1df440388670f66 0x1a843a5887910b2)) (q (w 0x270c31888fb047a 0x1aac47784510b92 0x96007800d11a6 0x9440a86a11079) (w 0x3b408e824d0b6a 0x341f4800511a6 0x26c1e6824911f2 0x1a840fe4025801e))) (q (q (w 0x1b3c2d8802481db 0xecc11c84370b8e 0x164038840b008a 0x166344886e804b) (w 0x26ba038c30d126d 0x15044f2811d8722 0x21d4440886d08d2 0xc74256864283fb)) (q (w 0x13bc02d80bd00f6 0x34007882710ea 0x35c3a8824911f2 0x21ea11ec8510fd6) (w 0x21b42a086a10fce 0xfa4440823d0d9e 0x92447c800d0816 0x171c4288827079a))))) (q (q (q (q (w 0x8e401280450766 0xf8c0748706847b 0x9442887eb047a 0x21ea11ec0450472) (w 0x145ac86a10b6a 0x92447c800d0816 0x944288827079a 0x3c11e80450472)) (q (w 0x1c8a012c23d0b62 0x3c00689af13fe 0xf1c02f8a6a808b 0x270c31880448473) (w 0x2192022c00f001a 0x34c36241498292 0x9211ec7d70e76 0x38c596424d8b52))) (q (q (w 0x20ca146c9331262 0x1f6c151c71901c6 0xc6c30a87a08593 0x234a170c00f1262) (w 0x155c20d89af0b8a 0x26bc3bd43018816 0x169c012430b8816 0xc464b98816861f)) (q (w 0x9e218ec5fb0e35 0x26640ac808104ca 0xc8e007884b0e36 0xb7c39288870e35) (w 0xe4422083c30102 0x1aac02286310c4e 0x3c186800d1386 0xe444f8841a8657)))) (q (q (q (w 0xa3416480450656 0x9242fb83110b8a 0x85c38b40458226 0x11210bc817102a) (w 0x116187824d0816 0x27cc1748a03150d 0x10c440b881b0fae 0xba4501841a8657)) (q (w 0x102c4d7885713e6 0x150c38243358862 0xb7c1e4805b0f4e 0x18fc3128451110e) (w 0x3a41f9814f0c66 0xbac4998369061a 0xcd42e28b691262 0x10bc2ec83910816))) (q (q (w 0x3c006832b0862 0xba450185128657 0xcac41b883313e6 0xc3c12682490bee) (w 0x11601280450862 0xbfc55e83b907c1 0xc2c46984490466 0x1d9c180805b0792)) (q (w 0x8e41c8824d001a 0x1dac124804508d2 0x1bb453387dc808b 0x8e6022824d0467) (w 0x212c4cc88d50e81 0x249406b89308603 0xf1c02e8a6a8617 0x3415c432b8722))))))) (q (q (q (q (q (q (w 0x93a15cc2490bee 0x1bda127c00f077e 0x27cc06782e91412 0x211c49987dd0e82) (w 0xf2402e830a866b 0x12840bf89f305d2 0x93c31889c3066a 0x3420585d90722)) (q (w 0x93e007842f0862 0xc0415c832b02fd 0x17dc00689c30c62 0x17ba0bfc00f0492) (w 0x5fc59f81e901ae 0x102c550824f08d2 0x93412485f7004a 0xc3c0898239008a))) (q (q (w 0x11612680450d9a 0x1d7c40b84ef1095 0x9242fb800d0602 0x162c4e3417f801e) (w 0xce429c843483d3 0x28ca11cc9c708ce 0x3f4290424d85a2 0x27cc08a847708fa)) (q (w 0x142402140fd8892 0x45603b80a512ae 0x2182127c5a70949 0x15e41df401d803a) (w 0x212412989fe8573 0x15e4006884f0e36 0xe442d48253801e 0x932180c40b139e)))) (q (q (q (w 0x7a425283010b52 0xc0602280250b4e 0x122a185c1e90049 0xe1c09081cd068e) (w 0x17143a987ab035e 0x150435386550d82 0x29aa0e6c00f001a 0xf0c02e82df090e)) (q (w 0x33c1c886f7078e 0x1b2c0e687410572 0x169c426889913be 0x1a9c33686290caa) (w 0x21242a088af0d56 0x213c3ee830b0912 0x102c180842d102e 0x1140128249001a))) (q (q (w 0x20ca0e6c00f0af2 0x73601281cd0b52 0xf3c46b84db0a0d 0xd941b486a1093a) (w 0x1c7438987250e42 0x18a44ff82170e52 0x22bc355863f0cda 0x3c226800d0af2)) (q (w 0xc0659d87da842f 0xeb421a8321042e 0x11244e788d30722 0x169c0f4824d049e) (w 0x12d42bd840b0dda 0x7342268025008a 0x12844e380fc842f 0xab207ec9f308f6))))) (q (q (q (q (w 0x1cc371424f835e 0xf2405e82ff0142 0x112a050c0e903ce 0x1f9424e840f1046) (w 0x117405087e10fd2 0x1a9c32a858b1552 0x1134006815d11a6 0x7a425282d50862)) (q (w 0x85c2d3824901fa 0x15e40128045039a 0x2860e685ff001e 0x574470811500e5) (w 0x138c02d800b0d82 0x3f4050851312b2 0x9240e682170b4e 0x1f72022c045004a))) (q (q (w 0x112050c6b9041a 0x2402022c0250b4a 0x16ac02240fd8196 0xf6c2124045804a) (w 0x73619187dc822b 0x206c49f811d10ad 0x20cc2148512823b 0xc7440b41e9906e)) (q (w 0x270c08a86311096 0x15e4006840b023a 0x68c1564115801e 0x54410d819b0c26) (w 0x9e453a812b0c6e 0x1d4c02e88490882 0x15044cc808104ca 0x1c6c0e6893307d2)))) (q (q (q (w 0x213c42588170fba 0xecc006840b049a 0x11422a8115001e 0x38c3924115804a) (w 0x7364b986a10fca 0x15e40e684ad0519 0x1c8a106c3cd001a 0x9e63f1821781c6)) (q (w 0x102c089820d0229 0x4560228455061e 0x150445d89bf0c69 0x212404082650722) (w 0x1f7438d884d04a6 0x3c2bc800d109e 0x94e3cb88d2841b 0x8e4252820d039a))) (q (q (w 0x342058579022a 0x9422a830f079a 0x1154164800f008a 0x18543d54115808a) (w 0x148c029805f039e 0x22d41c8852905f6 0x34205817f135e 0x212c40b88470af2)) (q (w 0x1714452417f801e 0x205c274817f1266 0x5fe42786f7045a 0xc14424854109b1) (w 0x10a437b822d02fe 0x213c3ee884d13e6 0x1141e6800d108e 0x454218842d061e)))))) (q (q (q (q (q (w 0x5fe0078579004a 0x7365b186a102e5 0x8361e6811d0852 0x423180f30985) (w 0x187c04580890c76 0xb9422082b7000e 0x188447a894b110e 0xda431784510c7e)) (q (w 0x24545b4847f061a 0x44c2bc88d305d6 0xfa4177815d001e 0xecc1e6850d0816) (w 0x741dd82468003 0x42148477127e 0x114006840b041a 0x454218842d061e))) (q (q (w 0x60bf8579004a 0x216a003c3cd0399 0x1c214881b0d42 0xc141294007879a) (w 0x22600783b307d2 0x10a423d89c70039 0x5fc00080070112 0x114006840b0af2)) (q (w 0x454218842d061e 0x10b421881e9004a 0x16ac0228025022a 0x278c28f4001804a) (w 0x3c234847305ee 0x1c6c06d87dc800f 0x942d28000803b 0x2c1c41484328003)))) (q (q (q (w 0x147c2c482cd059e 0x4012c2c50586 0x1cd403f89c28003 0x1f5c49887e30e22) (w 0x16cc21b4045801e 0x279422e807080ff 0x173434983911296 0x1ee43e5827306f2)) (q (w 0x1ef43e487d10e1e 0x1f943bb87e28113 0x22e00787eb1262 0x1f8a079c66f0dbd) (w 0x1ec22b893106a2 0x3ca08ac00f147e 0x22a062c0c503e6 0x1714031811504c6))) (q (q (w 0xf4c06284570fae 0x403f80890226 0x9cc221408b8816 0x23b43bd87670eba) (w 0x2f403d864d0cd2 0x1a5c41840f380b6 0x4560078113122a 0x1d2c492869705b1)) (q (w 0x3c06487510e92 0x197c294876082ff 0xc344e18101135e 0x1c8c59687250203) (w 0x1140bf872b0e2e 0x116007811300c6 0xf24571848f05d9 0x1140f0805d0432))))) (q (q (q (q (w 0x22404583df01e6 0x10dc0c980010816 0xb62044c07f07a6 0x1ee43e5807112b6) (w 0x1ef43e487d10e1e 0x27c422b82e08117 0x22c5858063008a 0x148c22e8053039e)) (q (w 0xedc33b83d705f6 0x22416d82d7075a 0x102c1e9807f0226 0x1922022c4370002) (w 0xcbc09c407f875a 0x1fc0aa843a8113 0x1140c984370d5a 0x1cac06487ea808b))) (q (q (w 0x1bd402d899480ff 0x1efc06480db0e7e 0x1143ed87190002 0x22e0078100808b) (w 0x11621b85b70089 0x3ce43a86010f6d 0x11621b85af0089 0x4060ef815f1555)) (q (w 0x97209cc5ad0e3d 0x1a42080c25f0202 0x3ec322417f91b6 0x212422987aa839b) (w 0x17c2af41e99096 0x239a0f9c44903c2 0x191c07b420d811a 0x253c34980710b02)))) (q (q (q (w 0x9c431988f5128a 0x134418685cd07e6 0x95c2ec40f7801e 0x258a10cc4270856) (w 0x23bc33686930246 0xda426886651296 0xb8c0384123801e 0xe4410c87c10246)) (q (w 0x1ee43e587cf01ee 0x1f143de87c90fa2 0x48e23f81130816 0x270c12e863113cd) (w 0x44c08a891504c6 0x253c0384219801e 0x26bc1f98b690c66 0x8aa038c00f061a))) (q (q (w 0x247430783f51142 0x21bc4e188af0c62 0x215443987e305d6 0x3d403888030ef2) (w 0x147452b82ef0432 0x44c205845d08ee 0x3c1c8842b084e 0x283c47885f280e3)) (q (w 0x86452b86a7039e 0x1f5c41287a5122a 0x3c089840b1036 0x295c07c8a0e8433) (w 0x216c07b88608457 0x3d411588570fbe 0x17641c880710432 0x102c0ca845500c6)))))))) (q (q (q (q (q (q (q (w 0x10ac213847f0226 0xf4c09c81230b72 0x264a038c001008a 0xda44a5866d0552) (w 0x4c2cc866c81eb 0x179451a815b1326 0x24dc26084630ca2 0xda4138826f01ea)) (q (w 0x1f04186837709a2 0x1f0c3e887b90f96 0x44c3ab87bd0f92 0x2c8a009c18508fe) (w 0x2ad40518281024e 0x102c00980ff0a6e 0x4e41e980010a1a 0x4e02280710b5e))) (q (q (w 0x53a07ac1e70179 0x264c336852d07c6 0x1d4c18681af06d2 0x1f443dc87cb0f82) (w 0x2ad407bc7bd0f92 0x5fa091c40b0b5e 0x16bc07b81230146 0x403880130816)) (q (w 0x1dac09c83d3008a 0x1c613d8ab48027 0x11400980010eb2 0x1f042db87b88027) (w 0x25142098963054e 0x12744d783f30c66 0x2d4c18684d10b9a 0x1f443e587cf0f8e)))) (q (q (q (w 0x3c20587bd0f92 0x27941c88ab501ef 0x4e400984690cee 0x21ba091c00107a6) (w 0x16143bc8873149a 0x26bc17781330b0e 0xaec52b8aab123a 0x4744e1811503fa)) (q (w 0x2ae44dd88d300c6 0x98c13f82810402 0xe4408983d30816 0x3c234867713ca) (w 0x27941c880f70246 0x4e400984690cee 0x456022800107a6 0x45608a81390b71))) (q (q (w 0x45208ec2411429 0x11400080f700e2 0x27941c8813907a6 0x1c600984690cee) (w 0x26ec34980e1115d 0x102c1318201025e 0xf4c2db8ab5001e 0x20e42a0884308d2)) (q (w 0x26ec15040f79082 0x276c3b48529041a 0x20cc02483690872 0x134424e854101ee) (w 0x20ec41e88411072 0x1c440a88430f7e 0xf4c02280010816 0x4c23481390226))))) (q (q (q (q (w 0x2a8207bc5af00e3 0x45640b8173041a 0x22e0458b631099 0x97a091c08d0e4d) (w 0x160403d86930cba 0x4be268830d08ea 0x23d40f4863f1549 0x147c00383910f1a)) (q (w 0x1e1e6846907a6 0x17341c8806114dd 0x1c294812f04c6 0x44c1e9808b0342) (w 0x11cc07640078bc2 0x1524350408b9096 0x21b443d88510f6e 0xf341f1808b000e))) (q (q (w 0x1e02003c5e107a6 0x189410a85010906 0x18cc2688369128a 0xc344d783f30342) (w 0x1ad423c800f0bc2 0x273c079839103d2 0x44c09185e1000e 0x1d6407b81150b8e)) (q (w 0x4e400980710002 0x1e205804507a6 0x7840e680a30df1 0x40228759000e) (w 0x1a02003c0710b62 0x1a84481891d093e 0x3843d485491386 0xda426888350fe6)))) (q (q (q (w 0x7cc2714045801e 0x10cc4198321008a 0x143420585af0b8e 0x1efc40a854b0cee) (w 0x16c442188390002 0x1c4003883b107a 0x4e4089801308d2 0x43ac400787a6)) (q (w 0x1160f580068027 0x273a038c52d0f81 0x112045c3ad0766 0x55421940458b66) (w 0x171c00386cf0116 0x34c3644007808a 0x3862d48006808b 0x3843e080e30e1d))) (q (q (w 0x1a076c0010f72 0x2cf405e40f38b4e 0x18c4220807b0b1e 0x26bc2ba83911386) (w 0x212a07bc00f0816 0x89407b872301c6 0x38c42740f78226 0x3dc15141158e52)) (q (w 0x1baa07bc007022a 0x1a841e683d513e2 0x1f944d785750722 0x1f6c3f187e90fba) (w 0xc44146840b01ee 0x8cc07980e10026 0x29743d540f381c2 0x18c07080f30e1a)))))) (q (q (q (q (q (w 0x16a411c40f38026 0x22421a40f7800e 0x3dc070824d0116 0x22607980070b16) (w 0x22400982831569 0x3c4d64013800e 0x1c2d580128113 0x1f02009c0070b4a)) (q (w 0x4076842d02ba 0x26ea000c013000e 0x1c000858901fe 0x3c00240018026) (w 0x16940098001000b 0x2ada000c025000e 0x22c56f400786fa 0x95c50d40138002))) (q (q (w 0x25e4490402594ae 0x3c05c40e183de 0x3b600783f88173 0xd3a079c00f0699) (w 0x3c1a540f7801e 0x48e00789aa822b 0x22ba097c00f0c29 0x3c45a4133801e)) (q (w 0x53e00785dc8273 0x270a0aac00f0d4d 0x3c355415b801e 0x5ce00785a282bb) (w 0x2a8a0bfc00f0711 0x3c4814195801e 0x736007848c8343 0x22ea0f0c00f1451)))) (q (q (q (w 0x3c35241e9801e 0x7ce00786f283df 0x2b920fec00f0c69 0x3c14e4201801e) (w 0x8ae00786a88433 0x262205bc00f016d 0x3c1c34239801e 0x94e00783f6849b)) (q (w 0x11c2137c00f1671 0x3c0d84271801e 0x6c6314815c801f 0xffa009c9970025) (w 0x33435f42738242 0xa360cf8752819b 0x9214ec0951315 0x1ec05c40258842))) (q (q (w 0x2e42ea814e8543 0xa8e48e815a8173 0x5fa153c133162d 0x29841af42a982b2) (w 0x31e06386be856f 0xc62095c12b0931 0x174411742bb865e 0x7ee0fd8a26845f)) (q (w 0x2cba164c0930465 0x294418d42d58956 0xb6e205844085b3 0x1412170c0d30005) (w 0x145c0ad42e3836e 0xbae18b840885cb 0x97a177c42b12f9 0x4440e542f784f6))))) (q (q (q (q (w 0x253c0b94111821a 0x134409989c485f7 0x189c0ae430b8ad2 0xc46015835c861f) (w 0x3b218bc4f50c31 0xa8c2c3431b861a 0x34031879e8547 0xd9c1b1861c863b)) (q (w 0x99c2b682a28643 0x159c29581ee8547 0x1b5406987e48647 0x16c4002432b8e96) (w 0xcbe14b815a800b 0x130a19ac4e502b9 0x3243f142fb85f6 0x4140e543398e46))) (q (q (w 0x27340a7433b820e 0x151c0eb817e868b 0x62e0d7818a868f 0xd2e35780cf0d65) (w 0xa8c2c183a90a65 0xd36099869304ce 0x2db21a7c5730eb1 0x24a447143518506)) (q (w 0xd8e2b8876a86b3 0xa0c38543658c96 0x68c0d7828c86cf 0x183406b8900851b) (w 0x29641b2436f8eba 0xdf62bc883286f3 0x3da1c3c6850fdd 0x2b4c05c40f786d6)))) (q (q (q (w 0x29dc30640b9815e 0xe561018b090713 0xa7c1ca80630f15 0x2c7a1cac00d0406) (w 0xe543a9831d000a 0xc761ca831c874b 0x204a1c4c3890749 0x183418e838909ce)) (q (w 0x2bc0028296863b 0xc740578ad9063a 0xafc160835e863b 0xd7c196835c8713) (w 0x3fc16189a8865b 0x324335439581f6 0xc560498314874b 0x1cf407185a91095))) (q (q (w 0x21fc141872304fa 0x9f6325856f10e2 0x21fc2d585a908f1 0x16421d3c64b0ade) (w 0x974237816902f6 0x1d340498acb12ea 0x9f4438883f074e 0x13820bdc87f0b4a)) (q (w 0x57c23785910662 0x97c12e8405080e 0xb2212fc5a50b4e 0x20fc0bd825f0122) (w 0x16a42d5827d10e2 0x108c10b417b90fe 0x16ac39e883f02f6 0x15bc43f85a91096))))))) (q (q (q (q (q (q (w 0xe5c4d9417b8c96 0xaca10bc1bb06fe 0x284212fc1c70482 0xc54119427d8506) (w 0x1cd213ec5ab04fa 0x1e0038711018e 0x31e41785a904f9 0x9e6180857504f1)) (q (w 0x164a13ecb1d1065 0x9e41b384e30aea 0x20bc2d585a904fa 0x32c42540c7818e) (w 0x2d6c55685690e46 0xf4c12e83fb0122 0x31c58385b7105e 0x16c413b817b0b62))) (q (q (w 0x32e063882f02f6 0x1b6c04983590d21 0xfac06480df0ea2 0xa04082878684ef) (w 0x1fac13b872b04fe 0x31c1e9882f1022 0x15a43bd42778196 0x15a4476427784ee)) (q (w 0xd041aa427f8ef6 0xb2629a851e8503 0xc5a03ec56d00f9 0x13a407b4301853e) (w 0xc5e29f896a81ef 0x62a028c57500a1 0x22e4475418b852a 0xcc634c89ce852b)))) (q (q (q (w 0x17b2070c57301c1 0xb4c045435589ea 0xb4e2768b468117 0xc8a139c54904e5) (w 0x3415143238a7e 0x5260a48b488547 0x11d21accb530b3d 0x13bc2a943678aea)) (q (w 0x4e34c8012874f 0xdda007c4c7001d 0xac1ad43778aea 0x159c18b435b86fe) (w 0x1462778050862f 0xd520c5c4eb0315 0xb3c0454355853e 0xb4e2a482d28117))) (q (q (w 0xc2a139c4f504e5 0x15ac1d3430b89ca 0x1262748048874f 0xdda138c54b04e1) (w 0x9dc12e4377881a 0x15a419c425d905e 0x2d6c12e809100fe 0x32c13b83d3136a)) (q (w 0x1f8a063c82f018e 0x15d43bd40cb8cb6 0x15d4402425d9252 0x19cc39842778fea) (w 0x1d242ba873e8673 0xede08381688767 0xee6076851100a1 0x17fa0dcc1b915ad))))) (q (q (q (q (w 0x28c48843bb8962 0x2b62051c29d1316 0x2a214bc297000a 0x8a409c41818302) (w 0x21c18d43bf8a86 0x1fe406b87d48637 0x18c418d43c38e72 0xce619c874e8637)) (q (w 0x1cd43a581b70d65 0x1cec29887d6836f 0xf8604c80a8879f 0xeca1f4c5a907a5) (w 0x17dc13c80d70c36 0x9e414180cb04ee 0x9f42d583d30bee 0xaa2065c3d307d2))) (q (q (w 0x15cc405427989e2 0x15b43dd427d8f76 0x3fc29342839022 0x1c2154c39b11b6) (w 0x1dbc5b380e906fa 0x6c60d8844086fb 0x1f52079c30d01e5 0x1f6a064c7150192)) (q (w 0x14040874045808a 0x43e2678361066e 0x1412022c0450e7d 0xdac17141298252) (w 0xcde0d7850485c7 0xece1cc83d9078d 0xf4e38280cf0e9d 0xebe16788db075d)))) (q (q (q (w 0x1baa1ecc0e9153d 0x38e36e86f701c6 0x7607183d90039 0x2952071c9eb03e9) (w 0x158412341f591b6 0xc1416e42478922 0x7fc0554305876a 0xed600287d883ff)) (q (w 0x10121ecc3ab00e5 0xe7e210845b073e 0x1dea1ecc3b107b1 0x3fc3ac857712f6) (w 0xe943ae43e98d2a 0xcd62b48334874b 0x536249814d15f9 0x7e418080231619))) (q (q (w 0xd5423141f982b2 0x16fc08185df0046 0x2c140fc81a70356 0x2a3c0f3402382b2) (w 0x69e2a4863c8207 0x18c14b84e711d5 0xd320fcc00d0eb2 0x28d428782978d06)) (q (w 0x134447984bf032a 0x53c2e58201129e 0x34133830b09ca 0x3451a82968603) (w 0x7f40588206852f 0x53c2fc821d03a2 0x10621a6c267001a 0x26041b6807d010e)))))) (q (q (q (q (q (w 0xa5c31c861d03ae 0x340a785cb146a 0xd34151832904ce 0x143c599850280fb) (w 0x23cc25f81950602 0x172c100894f128a 0x99c18583a9029e 0x13441518329001a)) (q (w 0xbd43b9436d89ca 0x140c110832906da 0x8044a288dd0456 0xc2c1d4814f0c26) (w 0x1344151800d04ce 0x15f4475422189ca 0x189c25d8115104a 0xfc40238392822b))) (q (q (w 0x21ac08a8519126e 0x203430e82f1093e 0x8044a7833510be 0xea427c815b0cf6) (w 0xa8c00682670616 0x18b43e784e509a2 0xc9422f8212808f 0x253c27f8047058e)) (q (w 0xa5c51a82a30402 0x6cc27287cf09a2 0x11e42f81b50f06 0xc843a7891f1049) (w 0x11b402381a100fa 0x54428681d71302 0xc0451a82970ea6 0x1e0c11081a3035e)))) (q (q (q (w 0x53c2e5885f101a 0x99c18583a9169e 0x139426882a3001a 0x1d3a023c7cf10e6) (w 0xd3410381fd09ae 0x17e4023821d03a2 0x13945a7800d029e 0x363e7826710e6)) (q (w 0x11e0b286c7094d 0x1f60bd82eb06c9 0x1d7203cc0a500f1 0x1f5407d40a5800a) (w 0x3360668734822b 0xc2a0d0c1f903d1 0x8520d9c53f0a56 0x192a0dac4ef061e))) (q (q (w 0x6a418141e99582 0x5c4db41a5834a 0x2da0d4c375065a 0x8a05bc4f102b2) (w 0x253c0eb81d103aa 0x53c0b980b70be2 0x29c4325402389e2 0xb141608a6283ab)) (q (w 0x80624d8ae083fb 0x2442103c5270c95 0xf741984213883e 0x8861d2860c843b) (w 0x1cd43a888dd0e65 0x39406986de852f 0x843b342c78696 0x75c0c383448043))))) (q (q (q (q (w 0x61e14f83470a8e 0x9e39c80270fdd 0x192a14fc39b0c95 0x148432541df83be) (w 0xbc628f864a85d7 0x192a17ac5230c95 0x119c32543018a4a 0xc3e286846c8617)) (q (w 0x192a190c50d0741 0xe6432543258a6a 0xcb628683a28653 0x27f2198c50d08d5) (w 0x229c32543358a1a 0xd2e29b864a868b 0xff21a6c50d1501 0x78c32543658a1a))) (q (q (w 0xdb649a864a83c7 0x192a1bacab90c95 0x14341f343938c82 0xe6e583864a8733) (w 0x192a1d0ca6b0c95 0x1ed432543a3934e 0x9c628682708753 0x1e721f3c50d082d)) (q (w 0x432543eb8a1a 0x406080864a8003 0x7ea0d6c1ad0c95 0xb2432541fb8a1a) (w 0xde628683788593 0x284a1cac3950c95 0x14340bd43ed8a1a 0xaa6154864a82f7)))) (q (q (q (w 0x192a13ec50d04f9 0x14341cf4305860a 0xebe1d7864a873f 0x7921d9c3b30c95) (w 0x143403e41e58a1a 0x96286802480fb 0x1d721f7c6bb0d7d 0x117c02842938526)) (q (w 0xee618683b880a3 0x3fc0e08af5008d 0x7f40b28ab111b6 0x3cc18a876a8383) (w 0x4bc1b58627039e 0x1dec3b3864d02ba 0x44c2a182290006 0x14c0f3875504fe))) (q (q (w 0x6c017878500c6 0x1405f88e3017a 0x16c42d585b50382 0x7e420881b0805f) (w 0x16ac476406389de 0x19a403d854700c6 0x97449480050eaa 0x29dc3b381c10ef6)) (q (w 0xe6c0844063805e 0x3ce07f85ab0696 0x81c05d82590339 0x3fc16181b91256) (w 0x3ce017806301e6 0x23b4294841106cd 0x3ec46d8af505d6 0x18c2da864d01e6))))))))) (q (q (q (q (q (q (q (q (w 0x3fc3bd8a770ece 0xbc03d86691252 0x2d2c0ad402f8382 0xa3c07683250c62) (w 0x1d54497825b0722 0xbc2e2820705d6 0x13bc12e808d00f6 0x1dec4948767061a)) (q (w 0x3fc0498a77125a 0x41c08488db01f6 0x1d7420e83ea80c7 0x18c0498a770cd2) (w 0x169457e4063805e 0xbc14785a700c6 0x41408480ff011a 0x2aea031c10701f2))) (q (q (w 0x18c12d40f381be 0x91a031c0fb11b6 0x4f459786990a16 0xbc3ae80f3033a) (w 0x18c15f80ff0cd2 0x88c09740f38b8a 0x18a44a783b88227 0x88c0ae8173025e)) (q (w 0x81c02981e70a8e 0x3cc0a882591256 0x13bc12e875d00f6 0x24b43bd89290ece) (w 0xb0c07f809314ee 0x17143aa829300c6 0x82424c4063805e 0x14c0f3863d0446)))) (q (q (q (w 0xbec15f892b08be 0xc341f6815101f6 0x3fc3ae820300c6 0x1d9c277815511e2) (w 0x24e017829314ee 0x24c3b58ac707d9 0x2b12049c20300c6 0x44c0f340f3853e)) (q (w 0x73c46d892b00a6 0x81c16180fa8227 0x13bc049811304c2 0xbc3ae829300c6) (w 0xbe53b876701fe 0x1dec049c1fd03e9 0x1daa017c063005e 0x98c3bd80f306ee))) (q (q (w 0x404480864d008e 0x49c2d785ad11da 0x29dc31e87670b4a 0x15242a38b4b01fe) (w 0xbe031802f0b2e 0xbc023c5c50ea9 0x32c0bd80f2805f 0x18c0178a770126)) (q (w 0x1d7411a8900805f 0x3ce0eb812e8127 0x116a080c1d704f1 0x5c0a283e500f2) (w 0x1e6004803d0082 0x2089c1cf05e9 0x37c00141278842 0x4ee09d8900827b))))) (q (q (q (q (w 0x240406ac0d50005 0x13ac0c380b8828b 0x6c609d8738830f 0x63a0c3c547030d) (w 0x16ec2df811b0356 0x63205ac4eb016a 0x92c0f6827502e2 0x118407885148237)) (q (w 0x46c0fb821902a6 0x47c2e0864f0c16 0x21405980830242 0x75c0c3812f0416) (w 0x53c2e585f90be2 0x151c27581550cfa 0x2a3428a40838ae6 0x193c0f681f10422))) (q (q (w 0x54c0ab85c1016a 0x2c413c826f068e 0x19f4041805700aa 0x53c0aa85f10bf2) (w 0x75c2b9854709d6 0x16a42d5823280ab 0x20e294811280af 0x1d72042c2311201)) (q (w 0x3ac3ae40f19216 0x44e001890101d7 0x46e00281fb0565 0x2b7208fc3df13e1) (w 0x16c41cc41538842 0x254210891082e3 0x14c15081dc812b 0xf443ae418d8036)))) (q (q (q (w 0x6ae170875c831f 0x1743068005031d 0xcb4200839e831f 0x16bc1bf837506ae) (w 0xe9448080030b52 0x34c07f88db0212 0x1416183b501ae 0x23aa06bc18f0c1a)) (q (w 0x35e06b818f8782 0x17fa0dcc1450c19 0x7aa0e0c9010b56 0xb0c48085ff0b6a) (w 0xd3454441c18382 0x18f422f85ff0a32 0x1dec07d87551202 0x5ec1c882c3031a))) (q (q (w 0x172433e835f0f5e 0x1ebc468815d02aa 0xd0418e87891526 0xa7c187817b01ae) (w 0xf041cb83730382 0x77623288eb0586 0x48418386550401 0x18f43c8800b02aa)) (q (w 0x1843bd87550f9a 0x5ec1a0831d06ba 0xef40a2837b0f5e 0xe5c18982dd0782) (w 0x7743c48a930586 0xa7c06b81c1061e 0x1cca005c46511d6 0x130c0eb815107da)))))) (q (q (q (q (q (w 0x249c33e865f0a32 0x20ac3a3815502b6 0x1ebc00587310e92 0xc2420087891526) (w 0xa7c0bd830f03ba 0x35c1c88341063a 0xa6a005c1c111d6 0x75c55f415b8586)) (q (w 0x18f43ac845f02aa 0x5c20eec77b0f9a 0x117c2ff81e10b56 0x1dec48087cd0c7a) (w 0x32c1c88341063a 0x1e2454987af0016 0x35c0e0830f11d6 0xdec1e0835c82e3))) (q (q (w 0x5c419482c30372 0x1d620b8c46511d6 0x2e40ac807b05ee 0x18f409d854906aa) (w 0x6c1db836f0ef6 0x14c3a9897702e2 0x70400580cb0586 0x1d54475815b0c1a)) (q (w 0xb415b40cb81ae 0x70400581b90196 0xbf2005c8eb0782 0xb40ed800301a6) (w 0x1a8c1ae40cb8016 0xb0c06582b70277 0x119400588eb0782 0x1194161813a8197)))) (q (q (q (w 0xd741b882f28277 0x1a443ac413b8276 0xd5405c815900f6 0x1f3431e80c70a92) (w 0x1dec30688db0eaa 0x1d4c09d801b0536 0x35c16180530196 0x32e00588eb0782)) (q (w 0x32c06bc5a9041d 0xb4a005c2c30016 0xdd431e849d0afe 0x1d4c3cc81af1282) (w 0x1dec07f87850522 0x193446d81090eba 0xd0418e8a7711da 0x35c0058b4b0586))) (q (q (w 0x1d542d485af0b66 0x2c3c982c30b6e 0x4ee3c9800a8197 0x2bec476856b0111) (w 0x1ec43e808d15ea 0x240455782610ed6 0x1004076876a82b7 0x1ec05d835f0612)) (q (w 0x1dea05dc00b0722 0x6c1a989651462 0x17c40c780bb017e 0x1d640ae814f0c52) (w 0x32c1c8815b07d2 0xb0c07d80ff11b6 0x4ec3aa812109ea 0xc740058a770ea6))))) (q (q (q (q (w 0x40c47540bb8682 0x240405d818f0622 0x23aa05dc00b0196 0x3b631e80cb9212) (w 0x2c53b813b0176 0x152407640bb81fe 0x2c53b80ff0176 0x732005c13b0eaa)) (q (w 0x1d5431e877b0242 0x3b60058a448177 0x3ca081c3210001 0x119421440f3869e) (w 0x56e232899c8277 0x280a0b8c4651185 0x11940dd418f88ca 0x70623283a28377))) (q (q (w 0x295a0e6c46504ad 0x11941c241db88ca 0x4e232801283c3 0xc120f6c465042d) (w 0x119401241f188ca 0x1e62328078804b 0x3e20fac02f11d5 0xd140a184b30596)) (q (w 0x7a62d785b303d2 0x7a60f482bf01ad 0x72a0fdc43d14bd 0x4140bec66302fa) (w 0x16cc00b82d1030a 0x44433141cb859a 0x16cc0e589b1021a 0x5c16b82d1030a)))) (q (q (q (w 0x16dc06888508223 0x116a0c2c0cf0fd6 0x159c47641cb8376 0xb1c06686ea8403) (w 0x1ce434786ee819b 0x6160c287508413 0x24ac48781f11529 0x85e11d8a9a841f)) (q (w 0x7c41078329078d 0x7c618582171256 0x642107c1bf0fc9 0x7e4156419183f2) (w 0x8160fc8204842f 0x254a105c1f90415 0x7e4091421983f2 0x4be0fc812e8247))) (q (q (w 0x4e2099c1f90265 0x7e4350413983f2 0x53e0fc814e8447 0x5720aac1f902a9) (w 0x7e40b9415d83f2 0x8c60fc89ae82e7 0x8aa0f9c1f903e5 0x7e411c422b83f2)) (q (w 0x8e60fc82708467 0x122044c1f90111 0x7e4191404983f2 0x91e0fc82fa8477) (w 0xefa125c1f905c9 0x7e4094425783f2 0x7be0fc81ee8253 0x8e15a81f90045))))))) (q (q (q (q (q (q (w 0x6ca0dac1f90369 0x7e412741b383f2 0x2de15a80b6849f 0x77205dc1f90175) (w 0x7e40c641dd83f2 0x3ce0fc80f2831b 0x2d615a81f90169 0x15212ec1f9054d)) (q (w 0x4ba02ac2b503f2 0xb8a041c1390106 0x21f42ff41f989d2 0x40e081839c84c3) (w 0x402138c54515c1 0x14fc11c41018a8e 0x7760d381dc8473 0x1d213ac10b0261))) (q (q (w 0xeac1d883d90296 0x9e613682528297 0x1b6a13fc29f0809 0x1fc06981db0396) (w 0x1c1c1ef85b70fd6 0xb443a88811030a 0x195c0b9407f85ae 0xa5a0e5c2710a8a)) (q (w 0x1b1c0cd4271836e 0x13a42da86d4851f 0x19422680a1057a 0x7ac140406581ce) (w 0x13a42da85ab1012 0x3a4014819d022a 0x70c10740a180ca 0x19407484e90142)))) (q (q (q (w 0x29dc3f780fa8143 0x1d7401481bf033a 0x183407480650142 0x16d4326406581a2) (w 0x1943a984eb0143 0x32a032c0e90eba 0x13d4002863d01fe 0x1932065ca770ea6)) (q (w 0x16d408ac76709d2 0x35430640cb8196 0x3ac00140cb8196 0x59453c40cb8196) (w 0x3ae0d680fa81ab 0x82c029892b11d5 0x151c13e815511e2 0x126408c875903ae))) (q (q (w 0x59607f80fb057e 0x13bc3f7868b11d5 0x3fc24c819702ca 0x1dec07d82c1057e) (w 0x28c40b6419d82da 0x82c2fa85548387 0x24ac34c8053079a 0x239440788ed0a56)) (q (w 0x65c345811505aa 0x5940ce849b0232 0x70c4758b2f0932 0xafc07f854703ae) (w 0x59607d87590582 0x12c43c78b7d0411 0x4ac0e1419d800a 0xafc07f81650f46))))) (q (q (q (q (w 0x59a0b2c0fb0582 0x3ac095816d0752 0xb0415f80ff02ca 0x67407d40eb81f6) (w 0x169c07f81708257 0x3ec16582bf0b4a 0x57c0a184d482cb 0xafc53c8b2f0932)) (q (w 0x16bc2d984b28287 0xb2c0a18b2f021a 0x262c4888091087a 0x4ac16682cf01fe) (w 0x59e07d80eb02ca 0x82a0b6c1df040d 0x23c4288892b00a6 0x8c40aa824711d6))) (q (q (w 0x13bc186816d0a8e 0x4640cb83890ece 0x50c53c84990ef6 0xb0c07f815101aa) (w 0x1d5407580fb057e 0x2404206856b0256 0x59447681670ed6 0x1a641ef806081ab)) (q (w 0x46647580619256 0x35405780fb0256 0x1ce40fa8a78815f 0x3ec15f80ff015e) (w 0x1fba057c12b01d6 0x91c00d834906be 0x5ec05d845f06aa 0xb0415f81510ef6)))) (q (q (q (w 0x1d542a284f501f6 0x2ee3a980af0c7a 0x103411d85ad101d 0x29643b585b31202) (w 0xd5400d8389004e 0xb0c47288ed0ace 0x1314267875309ea 0x1f5206ac2c101fe)) (q (w 0x8cc0d780eb8b56 0xb04161802706f2 0x4ae2a2875309ea 0x19b4480833d01d5) (w 0x6441b185e70426 0x13d43b3812b06aa 0x131426787530242 0x3fc06a81630c9a))) (q (q (w 0x15a095c2c1059a 0x15c403e8a5911fa 0x15e124835506c6 0x4ac02b801b06bd) (w 0x1d5405d80d502c6 0xb3415f82c302a2 0x70c3a980af0c7a 0x15e07f80fb0582)) (q (w 0x15a03ec04711d5 0x262a02bc0fb033a 0xd54063827704b2 0x70c1ca875502a2) (w 0x15c07f80fb0582 0x2ee3a980af0c7a 0x9c01082950075 0x42c0bc80bb0036)))))) (q (q (q (q (q (w 0x3ec3a9816902ea 0x127432640218682 0x964103403b821e 0xb0c00d8027017e) (w 0x3fc16081c30682 0x31e07d875300ae 0x29643b5856b1585 0xd5408c82c10586)) (q (w 0x70c1ca8755018e 0x1d4c02b80ff0582 0x54407d80af0c7a 0x14c0e78272818f) (w 0x9c475892b040e 0x1d4c3aa82c301fe 0x127446b40278682 0x2394407864d01ab))) (q (q (w 0x2044336810f8592 0xd540c8856b0bce 0x13d416082c301fe 0x43c408412b8242) (w 0x22a433681730ad6 0xb0416180ff0bce 0x19340c580ea821f 0x3ae16080ff11ca)) (q (w 0x73c12c80c30415 0x55429488f10602 0x23b4206856b03de 0x4ac00d810f01d6) (w 0x24040138a590ed6 0x8426284cf018e 0x152427a82c302a2 0x70c1ca87550242)))) (q (q (q (w 0x15c07f80fb0582 0x863a980af0c7a 0xb24472803b101d 0xb3c16182cb01fe) (w 0x296401840278582 0x58c2b583810fea 0x1314336802711da 0xd540c880bb0bce)) (q (w 0x5441c383890036 0x48427a82cd0586 0xb040e183950eaa 0x2bc31e805701fe) (w 0x3ec01087ef0ea6 0x34c2db87d48043 0x9e07d86c3028a 0xbc4575855d101d))) (q (q (w 0x1832018c2c30a82 0xe2401689a3004e 0x3ec3f7802101f6 0x23ac10e880e804f) (w 0x18f416182cb0a82 0x1a540fe82768077 0x5ac13a893880af 0x1d641a381ac8177)) (q (w 0x1d54510807b011a 0x18f401384f302a2 0x8407d8057015e 0x18c47540c3826e) (w 0x30c01080bf14ca 0xe3456a40638036 0x1bbc0cf85b50262 0xf0c0688005037e))))) (q (q (q (q (w 0x183416682cb1202 0x31e1a081190187 0x5dc3bd82db166d 0x840b0815f02f2) (w 0xf82068c76b004e 0x99c1318811085a 0x1dea075c75904a6 0x3ac1ca81fd00a2)) (q (w 0xe9406881170096 0x14092875d0412 0x5cc314894f018e 0x544061803b02ba) (w 0x18f401384f30682 0x8402b876b015e 0x2cc361860d01f6 0x3ec031860d003e))) (q (q (w 0x1d72025c01b004e 0x16dc141825304ce 0x30c109803b11da 0x16dc06440638eb2) (w 0x18c06180c782a6 0x183400d82c30166 0x3fc2a2803080c7 0x262a059c63d0063)) (q (w 0x18c3614095812a 0x3ec0a8860d003e 0x9c27983410042 0x18e02580af0c7a) (w 0x22f42c6839311d5 0x30e07f827d105e 0xd1c45e858d0601 0x1f5400287550176)))) (q (q (q (w 0x94c0bf8265039e 0x23c335843d0186 0x5444c5891100f6 0x13cc16682cf01fe) (w 0x1d6400d863d004e 0xb0c0318a590166 0x2bc010804b0582 0x9e205dc44d01f6)) (q (w 0x19ac10988ed0506 0x2ec03d808f0ff2 0x29643ac80b31316 0xb0c0a8804b00c6) (w 0x9c27980fb0582 0x19aa025c0af0c7a 0x1ec047825304da 0x84c47682831316))) (q (q (w 0x18f401384f302a2 0xb0c52c80b30eb2 0x18e07d80af0582 0x1d541a381d511d5) (w 0x9940e787d5000a 0x10f4061825302fe 0x244403d808f0cd6 0x1d6405980631316)) (q (w 0xb0c07f815114b2 0x3ec16682c1059e 0x2bc31e802709e6 0x2444211829c80c7) (w 0x1dea05dc0fb00c6 0x19343fd880f0092 0x102c2ff85b50b62 0x3fc05d88ed1222)))))))) (q (q (q (q (q (q (w 0x2bc05980270582 0x3ec03180951202 0x12405d82828093 0x2440fd404981f6) (w 0xb3416782c31316 0x24622681fd0682 0x24448884230361 0x840248063089a)) (q (w 0x1fe2048c02701f6 0x18341618091018e 0x12607d804900c6 0x270440485b50bfd) (w 0xbc279815d0c4e 0x18f402b830d11d6 0x1dec0258027015e 0x1dac01080fb03fa))) (q (q (w 0x18f407d80310092 0x141dd4031815e 0xb0c07f83a101f6 0x1e8a025c0fb0062) (w 0x21c2ff8347000a 0x238c00c40638c1a 0x35200cc4330156 0x239445e864d099e)) (q (w 0x98c2d8880f0032 0x1ec04081f70cd6 0x143aa834703ae 0xb3416082cf01fe) (w 0x172c099866d089a 0x1444028161029e 0x12c0318173129e 0x15c01887590166)))) (q (q (q (w 0x13cc024876b0042 0x3ec057863d004e 0x504098401982a2 0x23ac0cf85c50082) (w 0x14143618abb0346 0xe34267836903f2 0x3fc47288bd0c9a 0xd0416682c10596)) (q (w 0x206226863d09e6 0x23b40ca81d700f9 0x18c00c875d0102 0x253c0258051100a) (w 0x2cc09981730cda 0x13cc0a880310eb2 0x1dac057863d004e 0x3ec010804900ae))) (q (q (w 0x23ac07281e68033 0x1ce447180bd0d86 0x99c129807b010e 0x18f427983410076) (w 0x23ac01780608063 0x7f43bd8051072a 0x5cc4a7876b02a2 0xd0400c87f90076)) (q (w 0x3ec010804900ae 0x2bc31e802709e6 0x1d740188ac28077 0x1fe401d85b70eb2) (w 0x1243b580570032 0x3ec0578021004e 0x21c3dc401982a2 0x88c32640218fb6))))) (q (q (q (q (w 0x10343b540278ece 0xf543c2403191da 0x2d2c2da8031004e 0x2a2a013c0050eaa) (w 0xe6c3358005162a 0x15ac58a87188063 0x9c47688f90736 0x16ac57680dd0062)) (q (w 0xf542958256804f 0x16ac100878511da 0x9c03280050eaa 0x8a40798082804f) (w 0x1a54029800b07aa 0x26e43c285bd0eb2 0x194001802b145a 0x143aa8b4b01ce))) (q (q (w 0x16c4013898515da 0x9a40ab80b48017 0x53c13783470be2 0xa942758055030e) (w 0x9e00287550a8e 0x154013826b04dd 0x143aa82a509d6 0x2e00586e2804f)) (q (w 0x2402018c3910111 0x2122005c5b70016 0x13dc27a8817092e 0x8040e588048077) (w 0x4842d584cd0736 0x13ac24a8801093a 0x292c4048753025a 0xa1415981c9037e)))) (q (q (q (w 0xafc1628005022e 0xf8c40780190582 0x24ac575806b0532 0x103404380e08093) (w 0x6b440881d70fea 0x98c14487bb0146 0x1240e3825f023a 0x1fe457583e3101e)) (q (w 0x414024c0050e72 0x143aa800b0b6e 0x8fc00a87868097 0x1e1a028c2b30156) (w 0x14202bc285050e 0x12c2d580570132 0x103448040518016 0x102c2db80510ed6))) (q (q (w 0x7840a6800e80a3 0x2b4026806d0086 0x8bc0c6400f8436 0x27409d807300a6) (w 0xd3c0078017006e 0x1d6409a84d514e6 0x86c002810701fe 0x3e159823f0486)) (q (w 0xd3c3a980270141 0x29cc29d80ef0332 0x3fc3ac81bd09aa 0x8fc04d80050c1a) (w 0x3c083807b0016 0x16dc0248901089e 0x102c02580050eaa 0x3e00582b300a2)))))) (q (q (q (q (w 0xb9c020819b0069 0x135448783c905f2 0x1bc0368069037a 0x2a400b8015009a) (w 0xacc11f800f0156 0x1d5400585b70092 0x3e205804b000a 0x12dc27d816f0605)) (q (w 0x15542c1821f044e 0x1a1c34981f70ab2 0x92c33f86790b96 0x75c3c28399062e) (w 0x561c885b10a8e 0x126c24084930c79 0x1e141cc85550a2a 0x1814451867d0b62))) (q (q (w 0x101403d826f1302 0x3bc2278547002a 0x240420a8a7303ae 0x2d4407f875909aa) (w 0xa24142828700ae 0x102c028800f04c6 0x12c2db80050eaa 0x1dec2da828e801f)) (q (w 0x14540c484b90ea6 0x172c33c820b03ee 0x1a7c34980b10bf2 0xe640f9892101c2) (w 0x75c2a385b10f0a 0x1d640de84d514e6 0x183402b8b5101fe 0x98c1448285050e)))) (q (q (q (w 0x3c02580050eaa 0x92c1e689a4802b 0x1d9c27b8139025e 0x14ac05b877b0dc2) (w 0x14ec3ac81d701fe 0x1e1a01ac75301de 0xd3c55980350b56 0x3fc09a878514e6)) (q (w 0x12c00287550c1a 0xacc11f82430436 0x124083800b002a 0x143aa800b0b6e) (w 0x13ac01883a0802b 0x2acc0438753004e 0x14ec077864d026a 0x1d6434a860d01fe))) (w 0x8fc2da876b020e 0x16dc024809b0566 0x12c00287550016 0x18c015001e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,1179664),(2,1581239),(3,105563720745104),(5,14429986968),(6,5030616993863662661703089175142455),(7,532372554426491439890629271645),(9,69521536658088626178605256),(10,542282724091081825474162434193),(12,171),(14,123158188490904),(16,8043645209524696244251),(17,170161456581009091720979981990146307538975),(18,69823768112991732306780275),(19,262718260322657122854929992545358793900058),(23,118210050777247),(24,532372554500323462077413040273),(28,114910240563337),(29,70125962647358700811714607),(34,981890282487414874),(35,14429708342),(36,4543792124377121749563078121496631),(37,7932969239342526734481),(42,168799163937384778608992708832252615974940),(43,9298028311792820920444),(44,7018308004812538888719964559761467),(48,1013428126746067102),(56,1008911882130751546),(60,557135888979138979679953887374),(63,9298172441277030973564),(66,1008911881392611471),(68,36876591425294127935930394),(69,1035949424760234190),(73,15033958552),(74,1013430325769355422),(79,954867036932235413),(82,1499200),(92,302093036955842829875822116878),(98,105563720745112),(101,9664585825),(102,105563720712336),(107,15772426434),(112,309521584070553912365539541018),(113,309521886338902304170252255258),(118,972895730905194647),(119,35),(120,12886179937),(122,118208171556888),(123,12322933991431280402446),(124,1589415),(126,15032639517),(127,227),(128,36876480731300742438445082),(129,995415378645115086),(130,1589417),(131,1589421),(132,1589429),(136,4564086917310618062517475474546735),(137,15033958544),(138,16107815023),(141,7121289991997982326899),(143,1013428127752511641),(145,4612231017211601027128),(147,8302030246898272804978),(148,279807698323392388059114176560),(150,100067236446375),(152,126456052383911),(153,227057339383918),(156,36876702141800562626854968),(157,977399330331181209),(158,9664208925),(159,65289373785582406273777808),(164,931005871798913197877985361976),(165,7859263344883075825808),(167,237502699847790),(173,1013429227600052418),(174,235303676592238),(190,39881059109979086861708983563264860300),(192,623988277804297955955510034580),(194,138549069316121),(199,7933018794883762348185),(201,1135028616763613340),(208,4501550553319300980824),(210,2271899778576889718031463504797730),(211,15436013623),(212,7637875370761229836430),(213,12886081567),(217,4612231017211802509372),(218,36876591411782778559782982),(219,8855301933380122583070),(220,15033680016),(221,1013426478418247825),(222,98967590625448),(224,986406526230118514),(230,8302030247998388715677),(233,1117010918108561591),(236,128657693171867),(237,1013431425616593053),(238,70730646787466321732452407),(241,9298276030114432434290),(242,100067639189619),(243,118208171532312),(244,129208120254578),(245,138554573152450),(246,4746640986771170021425083340832913),(248,1058472920454709362),(249,4612231017211601059900),(251,11585104750433446281258),(255,8117382630286755537036),(256,16912441459),(258,11437512781245968695334),(259,124258908258418),(260,107215269904536),(262,968376734893449369),(264,11437499272096421175334),(266,12322906976431257542726),(267,1441187618913452080),(268,37783285790007848596029514),(272,12886196380),(277,4612217505313005895728),(280,4353913537139225280591),(282,10201342017),(283,12886147169),(284,5111761500856814107760605793026104),(286,927847086958968910),(294,4501469454986541129742),(295,11806425149670160793647),(296,309519165923712734181814820878),(297,36876591425276533602074650),(298,123158188507288),(302,36876591425279282448367664),(304,105565666893921),(311,4243246565901516333082),(312,6490995067490967931680126293966878),(319,990912328974418034),(326,747675611052908593),(335,120410953375858),(337,37783285790013895976951867),(340,120410953236594),(348,12765561280206010277919),(349,121510666289355),(364,1116998272919207993),(373,134155586650226),(374,126457663258823),(375,8301958157414907936913),(396,119860593524939),(397,1032478868949518499880911724575),(399,128657491869899),(400,119860996235379),(405,1080969474289565808),(407,15348555847324408922222),(408,15436898419),(410,8043753311868605218931),(411,111225344864161880439529519),(412,9150449851754554531870),(413,1080970576083165358),(417,9664208921),(423,12483256435),(424,1139513521471742109),(428,931005871798895159290219675704),(429,1013423729169129617),(434,121510196109427),(438,1139547610090455154),(439,15033958558),(442,9298276030114096889970),(446,8265123235306245652603),(464,1017928976990388338),(466,12886179871),(467,309520677302469796687564628027),(471,15168348274),(473,968391028141899890),(482,118761685803158),(487,927847086959034446),(489,1116979579208007745),(492,959382729375531144),(499,136354877857907),(501,8486484176836486152307),(503,9150449851753615007760),(547,85772108693569),(555,10470228033),(587,1044962121573064870),(594,131956832059503),(599,96217938968721),(601,1117024664621220008),(622,76473450479738993033724076),(623,1135039063399415980),(653,1080981022584717456),(669,101),(670,123702105399360),(689,131957033476281),(690,123158188507280),(714,1581176),(738,14429905055),(741,3547451),(764,3547447),(774,1294366),(777,3547457),(787,3514703),(788,3514715),(798,1884262),(806,1966192),(812,7707909931336695836263705259753531),(821,1277980),(826,127008090284239),(834,13960339651),(842,14631256187),(844,14497276099),(867,9298240006267967250602),(881,1245208),(937,1425454),(938,1490998),(940,1523770),(942,1572928),(947,1687630),(949,1785946),(957,1917034),(962,2031736),(1021,9298240006267967611082),(1116,118208171548814),(1133,1589427),(1134,11806479192865622130736),(1136,118211527385238),(1139,118208171557017),(1141,214),(1142,2064508),(1146,3383643),(1148,138553096355963),(1152,1835104),(1159,116561924391106),(1166,3416445),(1170,1116992773750186014),(1173,14430003350),(1176,1116998272918937664),(1180,1053944579131490446),(1184,136351656190009),(1188,1135039063399211180),(1192,1013430326775750810),(1194,986406528444784793),(1206,8855202846491604951089),(1216,11585073225236054728730),(1222,10671538203),(1224,1013428127551529110),(1229,118211594494102),(1244,113810125013137),(1246,102815008792718),(1272,972895731106177177),(1290,869297544769175709),(1295,120407194837142),(1297,8560329705972183711912),(1302,932347937874485393),(1308,103916332564659),(1315,96768768688167),(1319,1013428126947156118),(1321,14020088509750865256508),(1325,1085463728873529489),(1337,8338914727845095194738),(1340,1040455772025569454),(1363,102815008792726),(1365,98968060395688),(1369,810744701695393960),(1397,1769667),(1401,119860794867915),(1406,9150666051479267508390),(1435,66498963705999737104867468),(1442,98967926169768),(1445,16643973175),(1448,9297996781647895527547),(1461,106114751537264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x21c0eb80e10b29 0xde2d88374806b 0xd63ac80ff006a 0x294c021c52905d5) (w 0x23d42e586931302 0x21c07f82b90c6e 0xd402b404d8eb2 0xa14306876b1472)) (q (w 0x5401882630512 0x12c0028755001e 0x2aac08d81e2801f 0x8fc08380ff037a) (w 0x28542d885ab04f6 0x2c2db8049001e 0x3e02580050eaa 0x7145a28aab04b5))) (q (q (w 0x1d542db80490212 0x2c007804b000a 0x15ec363877a802b 0x151c1a780550046) (w 0x143aa82a514e6 0x3fc5a287590136 0xda011c0ef0a76 0x9c2d58aab01fe)) (q (w 0x8c3b58695010e 0x2dac306853b01de 0x26c00a81090eb2 0x1d5400585b70092) (w 0x7140e4804b000a 0x5600781bf0ea6 0x134018c391040d 0x1dac043840d004e)))) (q (q (q (w 0x2404011853b01de 0x2d443ac8b6b01fe 0xa143068a3900ae 0x54131827b0512) (w 0x7240df81c50ea6 0x143aa804b001e 0x1832007c09b0b6e 0x16dc007866b01fa)) (q (w 0x562278138801f 0x3e2db800f0371 0x222011c0cb0075 0xdd2013c0ff0062) (w 0x24ac2d880ff11b6 0x2c00785ab00b6 0xc449581088063 0xc6005800f00b6))) (q (q (w 0x8c24b82390f09 0x22e43a98033025a 0x142db85b10402 0x86c00785ab0062) (w 0x158c1e6800b0482 0x41c55940238b6a 0x3c02d892b0046 0x8e158800b0482)) (q (w 0x7ac12d8afd03b9 0x79407f801901f2 0x3fc51140358722 0x8c257802b05da) (w 0x266c1e383cb0966 0x22e412082af006a 0x24ac2d885b50402 0xc4002875500b6))))) (q (q (q (q (w 0x8e005800f0b56 0x2bf429581a10c79 0x23b407c87850c9a 0x16c42da820101fe) (w 0x27a01bc05b1256 0x27c403a80350762 0x8c0828037079a 0x16c42da820111ce)) (q (w 0x143aa805b1256 0x2c00785ab0062 0x3c02d892b0212 0xd9405e40058016) (w 0x1afc06c87108017 0x7fc177400f888e 0x98c0d94023802e 0xd6002836e8063))) (q (q (w 0xe2c04a81eb03d9 0xf7c2d4845b0706 0x34c06780030dc6 0x1084002875d0c1a) (w 0xde0028221006a 0x254433580db0eb9 0x1405e805b0dc6 0x36c08f86e28077)) (q (w 0xec047875d0cd6 0xd6c08a403b800a 0x99406f800304de 0x1d6433585b30eaa) (w 0x23c20085c50eba 0xec14f800500f6 0x19ac06d80f48093 0x602025c0050eba)))) (q (q (q (w 0x136210804f0b52 0x424026805b143d 0xb0c1cb80490096 0x287a01dc0050076) (w 0x24043ae80e903ce 0x12601b803b000a 0x124025c0f11201 0xde01b803b000a)) (q (w 0xeca024c08f0095 0x1dec37187530202 0x1ec3ac80e9010a 0x1405e875d0182) (w 0x12e48085c50eaa 0x136002805b046d 0xc6407f80190999 0xdc026804b05ae))) (q (q (w 0x134480404b9202 0x12e025802b0182 0x42028c04d1371 0x4601e803f028e) (w 0x9a01ec005046d 0x2d2c3c28941002a 0x5643bd40158eaa 0x103413380e303e2)) (q (w 0xdb41e488ed05da 0x143ae801507c6 0x1d4c3b384f701fe 0xb442e28043095e) (w 0xb3446d80ff0ed6 0x23b426e8afc802b 0x27c4133877b07c6 0xc841f5826f0202)))))) (q (q (q (q (q (w 0x17143aa8037002a 0x3e407f80050eba 0xb3408281070eb2 0x1d4c028876709ee) (w 0x13401e898d095e 0x266c48740158096 0xc9c0d240279256 0x86446e8231049e)) (q (w 0x23b420682670546 0x17e410285a503a2 0x484099814f0c1e 0x18f40d3821b048a) (w 0xba417f839100ee 0x243c08481050276 0x13dc495818f004e 0x1d9c11a84af0ea6))) (q (q (w 0x143b5875d01de 0x1442e28755006e 0x54025804d0eb2 0x1408940159202) (w 0x52c4874015802a 0x16c0c783c705ce 0x39437140278276 0xb0c3ea86c3023e)) (q (w 0x3c371403d800a 0x10ec1d6811f001f 0x143ae403f800a 0x47c01381028087) (w 0x109c02183430dc6 0x16a40ad845b007e 0x1b8c1a1875c804f 0x14215845b07be)))) (q (q (q (w 0x3e002800e807f 0x3c02d80970179 0x3c01f8026801f 0x16bc122400f807a) (w 0xf7c45c803900ee 0x41407286e303ce 0x17143ae80030212 0xdc007803d000a)) (q (w 0x424122400f802a 0xf6403a80090b8a 0x140dd89f10762 0x16c1ef83c50b5e) (w 0x4005811e8013 0xf7c004845b1372 0x99c0f9400980b6 0x23b43c28759022a))) (q (q (w 0x16a420580010eba 0x1422d85b30b5e 0x45452d87528017 0x9e3b3801909ee) (w 0x23b401381230741 0xef407f82d90b52 0xf34002805f0f0a 0x44404b403987ba)) (q (w 0x4495815b017a 0xe42578753000a 0x23b201cc0090016 0xb64091803d8b52) (w 0xe42e28785004e 0x1400583cd07ba 0xccc008400b8012 0x4616083db02b6))))) (q (q (q (q (w 0x116c06b81d9017d 0xac1ad82c10022 0x8aa005c0090016 0x16bc3bd828d1696) (w 0x19343aa89490992 0x6407c810711da 0x142e2875d01fe 0x462d4838b06c2)) (q (w 0x252412884c90ef5 0x41c476864d035e 0x1d7407f80190eb2 0x4400d80290ea6) (w 0xe2c1b080050b52 0xdfc57984590d32 0x3c00a80370016 0x1d64133803c8017))) (q (q (w 0xaac5238210801f 0xcdc28287530346 0x84452387528023 0x560d182ab035e) (w 0x16bc265800d1101 0x5410b82250b52 0x7dc0a88011099e 0x19b42fc85cb001e)) (q (w 0x75c099814f0c1e 0x363ac83610a8e 0x3e00285af03a5 0x3c10483df0d31) (w 0x3fc1d7400f800a 0x2c00780610376 0x14006875c8023 0x2c00787550c9a)))) (q (q (q (w 0x2bcc00881150716 0x1832006c0370716 0x7a4369400f8356 0xbb41908543036a) (w 0x293c1e386d905be 0x146c1ef83610b5e 0x5444b6401191c2 0x2e4129825d0036)) (q (w 0xfbc36d854304ce 0x14c2d785a90db2 0x34c35e80870022 0xcac2748037008a) (w 0x3411e80cd0b66 0x4610180050016 0x24941388613029d 0x442d785a90672))) (q (q (w 0x8f42d9832b09d2 0x80c002800b001a 0x3dc16f8a4e8023 0x57405c862700a6) (w 0x1afc00f85af1262 0x80c00887350042 0x16cc19584e9006e 0x2c006823d019a)) (q (w 0xc6c0db4011800a 0x134410a81290c46 0x1b4a00ac26709d2 0x1cca00fc60d01a6) (w 0x7c00a86bd01a6 0x4fc03f821b014a 0xe4419081e90b52 0xf1c1c782df05da))))))) (q (q (q (q (q (w 0x1d5402e88e10792 0x16cc28d832b0022 0x334022823d07be 0x2c01b8005001a) (w 0x2c1b7400d86c2 0x341b74011800a 0x3a006c0050016 0x14006801106fe)) (q (w 0x3b44c8400d8016 0x2bac00fc1db002b 0x159400383df08b6 0xe92003c005019a) (w 0x116c00a860d03b6 0xdbc005800d000a 0x3434280050016 0x861ef836e802b))) (q (q (w 0x560058005002a 0x5f4086810b0515 0x5c0d48b37005a 0x116a013c2d10856) (w 0x16cc013815b003e 0x95410480c50b52 0xdc0028007002a 0x1fa2003c00d0016)) (q (w 0x14f43f0401587a6 0x14ac0918555045a 0x19641d38058803f 0x116c1ac81490816) (w 0x1a1c00f83cd00ce 0xcbc0998629123a 0x16cc1f3852b02ba 0x29c011804e803f)))) (q (q (q (w 0xf5c0ad80170132 0xdc00f800108b6 0x16a43718185079e 0x3142d984a5001a) (w 0x1c12a8209019a 0x7e002800b002a 0x2c12a820901ad 0x1fea00fc01f000a)) (q (w 0xcea011c45b0576 0x1e402081311272 0x1dac04387588053 0xa400d860d0172) (w 0x1d5400784a50046 0xbfc1f5805300ba 0x22c5758193066a 0x116c2d985a90026))) (q (q (w 0x2c01b800507be 0xcc400f8007001a 0x3e005803507ce 0x400883df08b5) (w 0xdc003801f001e 0x16bc1b74007801a 0x1e00380050016 0x116c00080250441)) (q (w 0x340058037000a 0x60038aeb0cea 0x84005800506de 0xb62007c00b000a) (w 0x137a008c22d014a 0x7a418f833f0306 0x2cdc00881150246 0x73400b85b3004e))))) (q (q (q (q (w 0x56c0c28015079a 0x1b8c2d785a90002 0x95410480c5019a 0x2c0068007001e) (w 0x23e2000c005006e 0xd3c003c5a90552 0x400282550412 0xec2d488f88017)) (q (w 0x3e0058001001b 0x15b413f842311d9 0x74038808f069e 0x14005800f06fa) (w 0x1240e0400b8002 0x16c0008695000a 0x34000834f0016 0x2bac003400d8002))) (q (q (w 0xdbc00583df0002 0x14000800d069e 0xf7c34c81088003 0xc43bd4007806a) (w 0x1e14326837504b6 0x23b42d785b301ae 0x16a407f801911b6 0xd41ef800115d6)) (q (w 0x33c3ae4007800e 0x1400386e30c1a 0x39445c86e2800f 0x1d7401780030066) (w 0xe0028001000e 0x1c00089550011 0x3e42d78afc8013 0x29e2005c0ff020a)))) (q (q (q (w 0x93431e800b057e 0x1d4c0d785c501fe 0x6c023864d005e 0x1d740048457137a) (w 0x2e0038001000a 0x8043b5812704fd 0xd44476800b0ad6 0xc0048457011a)) (q (w 0x1c002875d0032 0x79a001c5b30002 0x1d745538a2d0686 0x1400080070006) (w 0x19ac004813c8007 0x143ae800308ae 0x240413080bc8007 0x1c002801d00b6))) (w 0x24a004c0030002 0x1c0018009041a 0x47580050002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h67 h69 h73 h95 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4092,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1332 82),Z2320,Z3589⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,Z1534,Z2595,Z3848⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),(R Z2880 u64 64),Z3936⟩,⟨(R u82 Z1119 82),Z2047,(R Z3198 u64 64),Z4012⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,Z1399,Z2359,Z3680⟩,⟨Z704,(R u63 Z1572 63),Z2655,Z3880⟩,⟨Z935,Z1905,(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2115 u73 73),(R u63 Z3246 63),Z4035⟩⟩,⟨⟨⟨(R Z404 u80 80),Z4131,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1437,(R u63 Z2390 63),Z3759⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2724,Z3904⟩,⟨(R u82 Z999 82),Z1958,(R u63 Z3023 63),Z3972⟩,⟨Z1217,Z2211,Z3325,Z4056⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4150,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1499 u95 95) u125 125),Z2511,Z3805⟩,⟨(R u16 Z792 16),Z1752,Z2802,Z3920⟩,⟨Z1053,Z2011,(R u128 Z3114 128),Z3991⟩,⟨Z1274,Z2258,Z3496,Z4073⟩⟩⟩,⟨⟨⟨⟨Z184,Z4096,Z184,Z184⟩,Z1366,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z637,Z1542,Z2616,Z3860⟩,⟨(R u82 Z903 82),Z1852,(R u128 Z2900 128),Z3940⟩,⟨Z1142,Z2056,(R u128 Z3215 128),Z4017⟩⟩,⟨⟨⟨Z334,(R Z4114 u43 43),Z334,Z334⟩,Z1404,Z2369,Z3697⟩,⟨(R Z720 u80 80),(R u16 Z1620 16),Z2671,Z3884⟩,⟨Z952,(R u34 Z1916 34),Z2965,Z3959⟩,⟨Z1187,(R u34 Z2134 34),(R u128 (R u127 Z3293 127) 128),Z4040⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4135,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1447,(R u63 Z2402 63),Z3763⟩,⟨(R u16 Z780 16),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3908⟩,⟨(R u82 Z1009 82),Z1971,(R u63 Z3036 63),Z3976⟩,⟨Z1228,(R (R Z2221 u111 111) u123 123),Z3337,Z4060⟩⟩,⟨⟨⟨Z594,Z4155,Z594,Z594⟩,Z1507,Z2537,Z3816⟩,⟨(R u16 Z796 16),Z1780,(R u63 Z2814 63),Z3924⟩,⟨(R Z1072 u69 69),Z2019,(R u63 Z3126 63),(R Z3996 u43 43)⟩,⟨Z1288,Z2275,Z3538,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4102,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1375,Z2339,Z3617⟩,⟨Z654,(R u63 Z1557 63),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u82 Z910 82),Z1872,Z2932,Z3946⟩,⟨Z1155,Z2064,(R Z3228 u125 125),(R Z4023 u43 43)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4122 u43 43),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1421,Z2375,Z3735⟩,⟨(R u16 Z725 16),(R u128 Z1650 128),Z2696,Z3896⟩,⟨(R Z967 u67 67),(R u98 Z1937 98),Z2978,Z3964⟩,⟨Z1192,(R u98 Z2152 98),(R u128 (R u127 Z3297 127) 128),Z4045⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4140,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1470,(R Z2456 u64 64),Z3774⟩,⟨(R u16 Z784 16),(R u98 Z1735 98),Z2755,Z3912⟩,⟨Z1023,Z1985,Z3085,Z3980⟩,⟨Z1236,Z2239,Z3463,Z4064⟩⟩,⟨⟨⟨Z611,Z4159,Z611,Z611⟩,Z1515,(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u63 Z2821 63),Z3928⟩,⟨(R u18 Z1087 18),Z2039,(R u63 Z3136 63),Z4003⟩,⟨(R u18 Z1306 18),Z2281,Z3543,(R Z4082 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4106,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1393 u95 95) u123 123),Z2351,Z3635⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨Z917,(R Z1900 u69 69),Z2938,Z3951⟩,⟨(R Z1176 u95 95),Z2093,(R u63 Z3242 63),Z4029⟩⟩,⟨⟨⟨Z386,Z4127,Z386,Z386⟩,Z1427,Z2379,Z3749⟩,⟨Z750,(R u34 (R u1 Z1666 1) 34),Z2713,Z3900⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2997,Z3968⟩,⟨Z1210,(R u98 Z2161 98),(R u128 Z3316 128),Z4050⟩⟩,⟨⟨⟨Z544,Z4145,Z544,Z544⟩,Z1490,(R u128 Z2478 128),Z3792⟩,⟨(R u16 Z788 16),(R u98 Z1740 98),Z2776,Z3916⟩,⟨Z1038,(R Z2006 u111 111),(R Z3094 u64 64),Z3986⟩,⟨Z1259,Z2253,Z3488,(R Z4068 u43 43)⟩⟩,⟨⟨⟨(R Z617 u80 80),Z4163,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1528,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2859,Z3932⟩,⟨(R u82 Z1108 82),Z2043,(R u63 Z3140 63),Z4007⟩,⟨(R u82 Z1323 82),Z2302,Z3579,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4093,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z630,Z1536,Z2602,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R Z2881 u64 64),Z3937⟩,⟨(R u82 Z1120 82),Z2052,(R Z3199 u64 64),Z4013⟩⟩,⟨⟨⟨Z314,Z4111,Z314,Z314⟩,Z1400,Z2365,Z3682⟩,⟨Z707,(R u63 Z1573 63),Z2656,Z3881⟩,⟨Z941,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1182,(R Z2116 u73 73),(R (R u63 Z3247 63) u64 64),Z4037⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4132,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1439,(R u63 Z2392 63),Z3760⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2726,Z3905⟩,⟨(R u82 Z1000 82),Z1960,(R u63 Z3025 63),Z3973⟩,⟨Z1218,(R (R Z2217 u111 111) u123 123),Z3328,Z4057⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z4152,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1500,Z2512,Z3806⟩,⟨(R u16 Z793 16),Z1765,Z2805,Z3921⟩,⟨Z1058,Z2014,Z3117,Z3992⟩,⟨(R Z1282 u73 73),Z2259,Z3498,Z4074⟩⟩⟩,⟨⟨⟨⟨Z185,Z4098,Z185,Z185⟩,Z1367,Z2329,Z3603⟩,⟨Z638,Z1548,Z2619,Z3861⟩,⟨(R u82 Z906 82),Z1854,(R u128 Z2903 128),Z3942⟩,⟨Z1151,Z2057,(R u128 Z3217 128),Z4018⟩⟩,⟨⟨⟨Z335,(R Z4115 u43 43),Z335,Z335⟩,Z1412,Z2370,Z3699⟩,⟨(R Z721 u80 80),(R u16 Z1623 16),Z2678,Z3885⟩,⟨Z961,(R u34 Z1922 34),Z2966,Z3960⟩,⟨Z1189,(R u98 Z2145 98),(R u128 (R u127 Z3294 127) 128),Z4041⟩⟩,⟨⟨⟨Z497,Z4136,Z497,Z497⟩,Z1455,(R Z2404 u43 43),Z3765⟩,⟨(R u16 Z781 16),(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R u82 Z1010 82),Z1979,Z3071,Z3977⟩,⟨Z1230,(R (R Z2222 u111 111) u123 123),Z3339,Z4061⟩⟩,⟨⟨⟨Z601,Z4156,Z601,Z601⟩,Z1509,Z2538,Z3823⟩,⟨(R u16 Z797 16),Z1789,(R u63 Z2815 63),Z3925⟩,⟨(R Z1074 u69 69),Z2021,(R u63 Z3127 63),Z3998⟩,⟨(R u18 Z1290 18),Z2276,Z3539,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R Z4103 u43 43),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1389 u95 95) u123 123),Z2341,Z3619⟩,⟨Z660,(R u63 Z1560 63),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u82 Z912 82),Z1880,Z2933,Z3947⟩,⟨Z1158,(R Z2086 u43 43),(R u63 Z3239 63),Z4025⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4124,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1423,Z2376,Z3738⟩,⟨(R u16 Z726 16),(R (R Z1653 u80 80) u95 95),Z2699,Z3897⟩,⟨Z970,(R u98 Z1938 98),Z2989,Z3965⟩,⟨Z1197,(R u98 Z2154 98),(R u128 (R u127 Z3298 127) 128),Z4046⟩⟩,⟨⟨⟨Z512,Z4142,Z512,Z512⟩,Z1471,Z2472,Z3784⟩,⟨(R u16 Z785 16),(R u98 Z1736 98),Z2761,Z3913⟩,⟨Z1025,Z1988,Z3086,Z3982⟩,⟨Z1242,Z2240,Z3465,Z4065⟩⟩,⟨⟨⟨(R Z613 u80 80),Z4160,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1516,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R u63 Z2823 63),(R Z3929 u43 43)⟩,⟨(R u18 Z1089 18),Z2040,(R u63 Z3137 63),Z4004⟩,⟨(R u82 Z1316 82),Z2297,Z3553,Z4083⟩⟩⟩,⟨⟨⟨⟨Z300,Z4107,Z300,Z300⟩,Z1394,Z2356,Z3639⟩,⟨Z671,(R u63 Z1568 63),Z2647,Z3877⟩,⟨Z922,(R Z1901 u69 69),Z2948,Z3952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2102,(R u63 Z3243 63),Z4030⟩⟩,⟨⟨⟨(R Z400 u80 80),Z4128,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1428,Z2380,Z3752⟩,⟨Z761,(R u34 (R u1 Z1668 1) 34),Z2719,Z3901⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z3015,Z3969⟩,⟨Z1213,Z2198,Z3317,Z4052⟩⟩,⟨⟨⟨Z545,Z4146,Z545,Z545⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2483 u80 80) u111 111),Z3800⟩,⟨(R u16 Z789 16),(R u98 Z1742 98),Z2778,Z3917⟩,⟨Z1044,(R (R Z2008 u111 111) u119 119),(R Z3096 u64 64),Z3987⟩,⟨Z1262,Z2254,Z3491,Z4069⟩⟩,⟨⟨⟨Z618,Z4164,Z618,Z618⟩,Z1529,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2860,Z3933⟩,⟨(R u82 Z1109 82),Z2044,Z3177,Z4008⟩,⟨(R u82 Z1325 82),Z2307,Z3581,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1363,(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z632,Z1538,Z2608,Z3854⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R Z2883 u64 64),Z3938⟩,⟨Z1129,Z2053,(R Z3200 u64 64),Z4014⟩⟩,⟨⟨⟨Z317,Z4112,Z317,Z317⟩,Z1401,Z2367,Z3684⟩,⟨Z715,Z1606,Z2664,Z3882⟩,⟨Z948,(R u34 Z1910 34),(R Z2963 u125 125),Z3957⟩,⟨Z1184,(R u34 Z2128 34),(R u128 (R u127 Z3291 127) 128),Z4038⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1442,(R u63 Z2396 63),Z3761⟩,⟨(R u16 Z778 16),(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨(R u82 Z1007 82),Z1962,(R u63 Z3029 63),Z3974⟩,⟨Z1222,(R Z2218 u111 111),Z3333,Z4058⟩⟩,⟨⟨⟨Z565,Z4153,Z565,Z565⟩,Z1503,Z2513,Z3808⟩,⟨(R u16 Z794 16),(R Z1770 u43 43),(R u63 Z2808 63),Z3922⟩,⟨Z1064,Z2016,(R Z3121 u123 123),Z3993⟩,⟨(R Z1285 u73 73),Z2262,Z3525,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4099,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1369,Z2332,Z3613⟩,⟨Z647,Z1551,Z2620,Z3864⟩,⟨(R u82 Z907 82),Z1866,Z2912,Z3944⟩,⟨Z1153,Z2058,Z3220,Z4019⟩⟩,⟨⟨⟨Z336,(R Z4117 u43 43),Z336,Z336⟩,Z1413,Z2371,Z3706⟩,⟨(R Z723 u80 80),(R Z1628 u64 64),Z2682,Z3886⟩,⟨(R Z964 u67 67),(R u98 Z1932 98),Z2969,Z3961⟩,⟨Z1190,(R u98 Z2148 98),(R u128 (R u127 Z3295 127) 128),Z4043⟩⟩,⟨⟨⟨Z498,Z4137,Z498,Z498⟩,Z1464,Z2435,Z3767⟩,⟨(R u16 Z782 16),(R u98 Z1731 98),(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R u82 Z1011 82),Z1982,Z3074,Z3978⟩,⟨Z1231,Z2223,Z3341,Z4062⟩⟩,⟨⟨⟨Z605,Z4157,Z605,Z605⟩,Z1510,Z2539,Z3826⟩,⟨(R u16 Z803 16),(R Z1795 u67 67),(R u63 Z2817 63),Z3926⟩,⟨(R Z1075 u69 69),Z2028,(R u63 Z3128 63),Z3999⟩,⟨(R u18 Z1299 18),Z2277,Z3540,Z4079⟩⟩⟩,⟨⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3620⟩,⟨(R (R Z665 u69 69) u73 73),(R u63 Z1562 63),(R Z2644 u123 123),Z3874⟩,⟨(R u82 Z914 82),Z1886,Z2934,Z3948⟩,⟨Z1161,(R Z2088 u43 43),(R u63 Z3240 63),Z4027⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4125,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1425,Z2377,Z3739⟩,⟨(R u16 Z729 16),Z1659,Z2700,Z3898⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2992,Z3966⟩,⟨Z1200,(R u98 Z2157 98),(R u128 (R u127 Z3299 127) 128),Z4048⟩⟩,⟨⟨⟨Z524,Z4143,Z524,Z524⟩,Z1473,(R u128 Z2473 128),Z3787⟩,⟨(R u16 Z786 16),(R u98 Z1737 98),Z2767,Z3914⟩,⟨Z1032,Z1991,(R Z3092 u64 64),Z3984⟩,⟨Z1247,Z2242,Z3467,Z4066⟩⟩,⟨⟨⟨(R Z614 u80 80),Z4161,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1526,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R u63 Z2824 63),Z3930⟩,⟨(R u82 Z1103 82),Z2041,(R u63 Z3138 63),Z4005⟩,⟨(R u82 Z1319 82),Z2299,Z3572,Z4084⟩⟩⟩,⟨⟨⟨⟨Z308,Z4108,Z308,Z308⟩,Z1395,Z2357,Z3641⟩,⟨Z702,(R u63 Z1569 63),Z2652,Z3878⟩,⟨Z926,(R Z1903 u69 69),Z2958,Z3953⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2112 u73 73),(R u63 Z3244 63),Z4032⟩⟩,⟨⟨⟨(R Z401 u80 80),Z4129,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1430,Z2381,Z3756⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2721,Z3902⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3017,(R Z3970 u43 43)⟩,⟨Z1214,Z2200,Z3318,Z4053⟩⟩,⟨⟨⟨Z548,Z4148,Z548,Z548⟩,(R (R Z1496 u95 95) u125 125),Z2488,Z3801⟩,⟨(R u16 Z790 16),(R u98 (R Z1745 u66 66) 98),Z2781,Z3918⟩,⟨Z1046,(R (R Z2009 u111 111) u119 119),(R u128 Z3109 128),Z3988⟩,⟨Z1265,Z2255,Z3493,Z4070⟩⟩,⟨⟨⟨Z621,Z4165,Z621,Z621⟩,Z1530,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2871,Z3934⟩,⟨(R u82 Z1113 82),Z2045,Z3194,Z4009⟩,⟨(R u82 Z1329 82),Z2309,Z3585,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1364,(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z634,Z1540,Z2615,Z3858⟩,⟨(R u82 Z902 82),Z1850,(R Z2884 u64 64),Z3939⟩,⟨Z1141,Z2055,(R Z3201 u64 64),Z4016⟩⟩,⟨⟨⟨Z320,Z4113,Z320,Z320⟩,Z1403,Z2368,Z3686⟩,⟨(R Z719 u80 80),Z1608,Z2665,Z3883⟩,⟨Z950,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨Z1186,(R u34 Z2131 34),(R u128 (R u127 Z3292 127) 128),(R Z4039 u43 43)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4134,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1446,(R u63 Z2398 63),Z3762⟩,⟨(R u16 Z779 16),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),(R Z3907 u43 43)⟩,⟨(R u82 Z1008 82),Z1965,(R u63 Z3031 63),Z3975⟩,⟨Z1225,(R (R Z2219 u111 111) u123 123),Z3335,Z4059⟩⟩,⟨⟨⟨(R u16 Z584 16),Z4154,(R u16 Z584 16),(R u16 Z584 16)⟩,Z1504,Z2525,Z3813⟩,⟨(R u16 Z795 16),Z1777,(R u63 Z2811 63),Z3923⟩,⟨(R Z1070 u69 69),Z2017,(R u63 Z3125 63),Z3994⟩,⟨(R Z1286 u73 73),Z2267,Z3536,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4100,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1370,Z2333,Z3614⟩,⟨Z648,Z1552,Z2636,Z3866⟩,⟨(R u82 Z909 82),Z1867,Z2921,Z3945⟩,⟨Z1154,Z2060,Z3222,Z4021⟩⟩,⟨⟨⟨Z346,(R Z4121 u43 43),Z346,Z346⟩,Z1415,Z2374,Z3733⟩,⟨Z724,(R u128 Z1645 128),Z2694,Z3895⟩,⟨(R Z966 u67 67),(R u98 Z1936 98),Z2977,Z3962⟩,⟨Z1191,(R u98 Z2151 98),(R u128 (R u127 Z3296 127) 128),Z4044⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4139,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1469,(R u16 Z2448 16),Z3773⟩,⟨(R u16 Z783 16),(R u98 Z1732 98),Z2753,Z3911⟩,⟨Z1021,Z1983,Z3079,Z3979⟩,⟨Z1235,Z2235,Z3462,Z4063⟩⟩,⟨⟨⟨Z607,Z4158,Z607,Z607⟩,Z1513,(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z830,Z1799,(R u63 Z2820 63),Z3927⟩,⟨(R u18 Z1083 18),Z2031,(R u63 Z3135 63),Z4000⟩,⟨(R u18 Z1303 18),Z2278,Z3542,Z4080⟩⟩⟩,⟨⟨⟨⟨Z288,Z4105,Z288,Z288⟩,(R (R Z1392 u95 95) u123 123),Z2345,Z3632⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1563 63),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,Z2935,Z3949⟩,⟨Z1167,Z2091,(R u63 Z3241 63),Z4028⟩⟩,⟨⟨⟨Z380,Z4126,Z380,Z380⟩,Z1426,Z2378,Z3741⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2704,Z3899⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z2995,Z3967⟩,⟨Z1202,(R u98 Z2160 98),(R u128 (R u127 Z3300 127) 128),Z4049⟩⟩,⟨⟨⟨Z529,Z4144,Z529,Z529⟩,Z1481,(R u128 Z2475 128),Z3789⟩,⟨(R u16 Z787 16),(R u98 Z1739 98),Z2768,Z3915⟩,⟨Z1037,(R (R Z2005 u111 111) u119 119),(R Z3093 u64 64),Z3985⟩,⟨Z1248,Z2250,Z3472,Z4067⟩⟩,⟨⟨⟨(R Z616 u80 80),Z4162,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1527,(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R u63 Z2826 63),Z3931⟩,⟨(R u82 Z1107 82),Z2042,(R u63 Z3139 63),Z4006⟩,⟨(R u82 Z1322 82),Z2300,Z3575,Z4085⟩⟩⟩,⟨⟨⟨⟨Z309,Z4109,Z309,Z309⟩,Z1398,Z2358,Z3644⟩,⟨Z703,(R u63 Z1571 63),Z2653,Z3879⟩,⟨Z934,(R Z1904 u69 69),(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2114 u73 73),(R u63 Z3245 63),Z4034⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4130,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1432,(R u63 Z2385 63),Z3758⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),Z2722,Z3903⟩,⟨(R u82 Z998 82),Z1955,(R u63 Z3019 63),Z3971⟩,⟨Z1216,Z2205,Z3319,Z4055⟩⟩,⟨⟨⟨Z557,Z4149,Z557,Z557⟩,(R (R Z1497 u95 95) u125 125),Z2499,Z3803⟩,⟨(R u16 Z791 16),Z1746,Z2801,Z3919⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),Z3113,Z3990⟩,⟨Z1268,Z2256,Z3495,Z4072⟩⟩,⟨⟨⟨Z622,Z4166,Z622,Z622⟩,Z1532,Z2594,Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2878,Z3935⟩,⟨(R u82 Z1115 82),Z2046,Z3195,Z4010⟩,⟨(R u82 Z1331 82),Z2311,Z3586,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
