import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131403384971407) (lf 133605092925651) (lf 141303956185273)) (node (lf 936845490254889100) (lf 828762948696850582) (lf 136903761928345) (lf 3350935)) (node (lf 981886983818403978) (lf 106115557073053) (lf 127008828350631) (lf 3391859)) (node (lf 6715398561535624495238) (lf 14027399367) (lf 16175194287) (lf 15704342558))) (node (node (node (lf 10134560903) (lf 14630469710) (lf 10134560903) (lf 10134560903)) (lf 132503030849705) (lf 14564368595) (lf 208914994659388)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 120410684874907) (lf 3408207)) (node (lf 1318945) (lf 4362543137) (lf 132506789404873) (lf 3416479)) (node (lf 15637881001) (lf 99740291233316286277107722) (lf 9445818464107210014928) (lf 14631067738))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 119311441748119) (lf 3195139)) (node (lf 118209782161559) (lf 1531963) (lf 121510666338460) (lf 3473755)) (node (lf 1335331) (lf 1153027619828400288) (lf 1630361895557480490) (lf 10201333784)) (node (lf 8633859947400709554314) (lf 13758980237) (lf 133605898215603) (lf 11677728814))) (node (node (node (lf 1207006484530167821) (lf 16242221170) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 7852171285) (lf 53332287348809) (lf 3195173)) (node (lf 1269787) (lf 1126003273486450842) (lf 1089997568963535010) (lf 3359083)) (node (lf 1482925) (lf 56630151028807) (lf 7584194667) (lf 131951865233436)) (node (lf 12684992653) (lf 62128917192777) (lf 136905641074869) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 12885540928) (lf 1204363) (lf 1204363)) (lf 1071953480082866318) (lf 133605092909203) (lf 1153058410180837560)) (node (lf 5570224147) (lf 100617260679318) (lf 1794139) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 532535) (lf 1044962122311188646) (lf 3309941)) (node (lf 1384489) (lf 14564335817) (lf 1974385) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 15435874382) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 14832836821) (lf 2105583)) (node (lf 954862087250813074) (lf 101717107875993) (lf 9224362949183415074970) (lf 3277139)) (node (lf 35736342749209) (lf 141300197728441) (lf 136905372803273) (lf 3539325)) (node (lf 90067113590792198824411146) (lf 129207314768011) (lf 9445818464106941382832) (lf 15436374118))) (node (node (node (lf 80396297311661228071944203) (lf 131956025983066) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133602945163411) (lf 122609976631495) (lf 3449251)) (node (lf 963853893275631750) (lf 11584825526706189451290) (lf 14967062742) (lf 3408225)) (node (lf 811043) (lf 811075) (lf 130307900334251) (lf 136349643374616)) (node (lf 3020251149) (lf 15906480269) (lf 1099011914909499570) (lf 128654538260526))) (node (node (node (lf 918828892453707914) (lf 136354877866086) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154611) (lf 66526963769429) (lf 3326245)) (node (lf 50031738724379) (lf 4362575931) (lf 893029) (lf 3506539)) (node (lf 1368103) (lf 56630151012359) (lf 7584194605) (lf 11677319198)) (node (lf 1433647) (lf 1728595) (lf 2039929) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 15369502784) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 1089990970819895442) (lf 16846315739)) (node (lf 12013707411) (lf 66524816023605) (lf 1558296054712582170) (lf 3342661)) (node (lf 8117414157133615939732) (lf 483375) (lf 66528037642343) (lf 3424633)) (node (lf 7046897705) (lf 14564270217) (lf 1657386792527724592) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 16643981390) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 16443416725) (lf 1958111)) (node (lf 47830433718279) (lf 136902151184565) (lf 53332555816989) (lf 3408215)) (node (lf 53328528777241) (lf 106115288670369) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 102815948431499) (lf 6241755211) (lf 1666395641519816754) (lf 16644333688))) (node (node (node (lf 10403045515) (lf 15435874400) (lf 10403045515) (lf 10403045515)) (lf 8929061900174174208146) (lf 999917878962176198) (lf 3383707)) (node (lf 31338296188951) (lf 103916399583387) (lf 1585320401054597152) (lf 3514795)) (node (lf 1859747) (lf 1679561) (lf 131407411962027) (lf 100066027552796)) (node (lf 7315365933) (lf 1504246261309030414) (lf 8121131123) (lf 102266795671606))) (node (node (node (lf 11745222795) (lf 136355548954736) (lf 11745222795) (lf 11745222795)) (lf 16443220149) (lf 66526963769369) (lf 3309867)) (node (lf 120407060603027) (lf 4094009373) (lf 2007269) (lf 3285391)) (node (lf 127005338443943) (lf 127007083520135) (lf 130307900154029) (lf 548894)) (node (lf 3154468903) (lf 63228026200147) (lf 1693419988130136120) (lf 12482887738)))) (node (node (node (node (lf 2617434119) (lf 133053792796736) (lf 2617434119) (lf 2617434119)) (lf 11879702701) (lf 6241820755) (lf 16846119099)) (node (lf 14161207443) (lf 66524279021593) (lf 121510733373595) (lf 3162443)) (node (lf 2080595991) (lf 385055) (lf 66527500754985) (lf 3187075)) (node (lf 15637749927) (lf 58829979623499) (lf 132507057856689) (lf 1335363))) (node (node (node (lf 92919001325703) (lf 126458199326806) (lf 92919001325703) (lf 92919001325703)) (lf 92484965266054652776169490) (lf 1540279456911376406) (lf 17248952513)) (node (lf 84022336846697872777953286) (lf 136902151184537) (lf 6510321693) (lf 3211609)) (node (lf 106113677893785) (lf 869298094524989600) (lf 59930565173323) (lf 105563317338136)) (node (lf 129205167055019) (lf 7315628109) (lf 134706483716307) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 16643981408) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 999917878962077846) (lf 3522841)) (node (lf 6789122479188201341064) (lf 138001260109995) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 1482915) (lf 1876181) (lf 9224444023324234301610) (lf 117658213859356)) (node (lf 15906218155) (lf 62127843434573) (lf 112434528969722038816768052) (lf 117659958689846))) (node (node (lf 14027071631) (lf 101717107957927) (lf 136903762043081) (lf 3309875)) (node (lf 120409073868947) (lf 106115557187741) (lf 1612345848116068390) (lf 3457393)) (node (lf 100617059360903) (lf 1646665) (lf 1067481769849749676) (lf 786462)) (node (lf 131403519221931) (lf 63227757748243) (lf 141303956283577) (lf 12483076154))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 131403384938639) (lf 133605361361107) (lf 136904835801273)) (node (lf 936845490254872712) (lf 101167352135846) (lf 1117012018962530504) (lf 3522881)) (node (lf 1286173) (lf 851282596235411612) (lf 1071984270166999238) (lf 3424627)) (node (lf 8486322024707362447522) (lf 14564270279) (lf 16040943847) (lf 16107044894))) (node (node (node (lf 11208302727) (lf 786510) (lf 11208302727) (lf 11208302727)) (lf 12953460911) (lf 14832804051) (lf 208914457788476)) (node (lf 29139004497941) (lf 106115288719529) (lf 9224371956933029675210) (lf 3440975)) (node (lf 18144022470681) (lf 11806208974138999439392) (lf 132506789404841) (lf 3441021)) (node (lf 15637749897) (lf 129207314784459) (lf 9445818464107210014896) (lf 1335392))) (node (node (node (lf 5033287691) (lf 14630518874) (lf 5033287691) (lf 5033287691)) (lf 133602810945683) (lf 122610110881991) (lf 3293443)) (node (lf 118209782145171) (lf 4094124083) (lf 121510666272924) (lf 3490139)) (node (lf 319523) (lf 581699) (lf 131407546245347) (lf 15369175064)) (node (lf 8633913990596238000266) (lf 14832771277) (lf 1126034063570518226) (lf 11677769774))) (node (node (node (lf 10537246859) (lf 16644874360) (lf 10537246859) (lf 10537246859)) (lf 12416622771) (lf 66526963769431) (lf 3227941)) (node (lf 50029859676187) (lf 1126003273486385306) (lf 1089999767986790562) (lf 3391851)) (node (lf 1876141) (lf 56630687899719) (lf 62129722712109) (lf 136349911810076)) (node (lf 15906349229) (lf 16174948557) (lf 1117027414004498612) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 1071953480082833550) (lf 133605361344659) (lf 1121530463204868280)) (node (lf 5570453523) (lf 1515577) (lf 51133398278219) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 532527) (lf 1071984270166769830) (lf 3252619)) (node (lf 3288670247) (lf 15638077641) (lf 62129722695729) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 15704342606) (lf 13355835527) (lf 13355835527)) (lf 132504104607917) (lf 16443449557) (lf 2105567)) (node (lf 954862087519248530) (lf 136901614297257) (lf 9224371956382669815962) (lf 3342675)) (node (lf 53328528793625) (lf 106115557105825) (lf 136905372803241) (lf 3383707)) (node (lf 102816082665643) (lf 119860459298954) (lf 9445818463007429755056) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 133055537627226) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 122609976631447) (lf 3482023)) (node (lf 963870386017198226) (lf 103916399648939) (lf 1585320401323098192) (lf 3440993)) (node (lf 1368227) (lf 630857) (lf 138004616011947) (lf 10469228572)) (node (lf 7315234859) (lf 8707854109071898132620) (lf 9224471048769685307570) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 53332287332377) (lf 3211559)) (node (lf 50029859659787) (lf 4094124061) (lf 1876195) (lf 3539307)) (node (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 12214255646)) (node (lf 3288719403) (lf 50033618231379) (lf 66528306077785) (lf 136351656640566)))) (node (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 1089990970954113170) (lf 16846315707)) (node (lf 14161191059) (lf 66524279119897) (lf 1558295504352788506) (lf 3211591)) (node (lf 8117414157133615939724) (lf 483359) (lf 62129454243913) (lf 3449251)) (node (lf 11879653543) (lf 15638012041) (lf 1657386792259289136) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 119861129461846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686377) (lf 1761367) (lf 140754267521246)) (node (lf 47832447000599) (lf 136901614280857) (lf 6241869853) (lf 3424599)) (node (lf 53330676293661) (lf 141300197695665) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 129205167038635) (lf 7315497035) (lf 1666395641519685682) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 15704342624) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 8191327264458147414166) (lf 3490059)) (node (lf 84628054252200188107210772) (lf 138001394393259) (lf 12986944727638820388896) (lf 3162467)) (node (lf 10773348927599370633250) (lf 1745097) (lf 138004481728683) (lf 102265050841116)) (node (lf 11879686315) (lf 1504245711217672206) (lf 7852679221) (lf 105565330604086))) (node (node (node (lf 11745222791) (lf 136355683172466) (lf 11745222791) (lf 11745222791)) (lf 16443154581) (lf 103971162662587912732344344) (lf 3326251)) (node (lf 102814874558603) (lf 95507501207548606221221916) (lf 1892455) (lf 3375473)) (node (lf 100616656707719) (lf 127008023044231) (lf 132507057627309) (lf 639006)) (node (lf 3154436111) (lf 63227623530515) (lf 1693419987324829752) (lf 117660227125306)))) (node (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 132503030849709) (lf 7852433491) (lf 7852630109)) (node (lf 12013756563) (lf 94298575369917379513745432) (lf 122610245066955) (lf 3293515)) (node (lf 2080595983) (lf 1581121) (lf 66528037642313) (lf 3219847)) (node (lf 12416589993) (lf 58829979639883) (lf 141303419347121) (lf 1335374))) (node (node (node (lf 11342651529) (lf 128657222615126) (lf 11342651529) (lf 11342651529)) (lf 102816619602099) (lf 1540278906820018198) (lf 141303889133760)) (node (lf 100615582834835) (lf 136901614182553) (lf 6241820701) (lf 3359067)) (node (lf 12953329821) (lf 1153027620096901296) (lf 1630362445917470794) (lf 10201186328)) (node (lf 129204361715851) (lf 14027432139) (lf 134706483716275) (lf 11677581358))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 999917328870719638) (lf 3522845)) (node (lf 7969822190145161576596) (lf 138001260109979) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 1417385) (lf 125358554317000) (lf 9224435015574619766954) (lf 119857237147676)) (node (lf 12685025453) (lf 53331750412361) (lf 136905641320661) (lf 119858981978166))) (node (node (lf 14027202721) (lf 101717107957911) (lf 119311441666201) (lf 3211577)) (node (lf 120409073868939) (lf 103916399665309) (lf 1612345298024710182) (lf 3482023)) (node (lf 127005875364007) (lf 5436416071) (lf 1080994217999302828) (lf 827422)) (node (lf 97318524477583) (lf 63228026183699) (lf 136905641238745) (lf 15369453626))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 133605361377491) (lf 1153058410180968664)) (node (lf 1204243) (lf 101167352135830) (lf 977398781112287384) (lf 3547567)) (node (lf 33537319477275) (lf 864795044384964764) (lf 1071984270166999206) (lf 3473779)) (node (lf 8486285992611741450374) (lf 15638012103) (lf 16040943791) (lf 16241279006))) (node (node (node (lf 13355786375) (lf 827470) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 16443416787) (lf 1711431637323710524)) (node (lf 46731190542357) (lf 106115288719513) (lf 9224371956933029675162) (lf 3457359)) (node (lf 35736342749213) (lf 106115557171377) (lf 136904835915977) (lf 3473789)) (node (lf 8560118009301034123400) (lf 120410282221707) (lf 8892402629997261095088) (lf 1335397))) (node (node (node (lf 5033385995) (lf 14630559834) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 122610110881943) (lf 3326211)) (node (lf 118209782145159) (lf 4094124059) (lf 121510263619740) (lf 3318163)) (node (lf 352291) (lf 614467) (lf 131407546245323) (lf 126454038577176)) (node (lf 1417261) (lf 15906513101) (lf 1126034063570518194) (lf 15369355310))) (node (node (node (lf 11610988683) (lf 128658296356966) (lf 11610988683) (lf 11610988683)) (lf 12685058227) (lf 53332287348761) (lf 3260709)) (node (lf 50029725442067) (lf 1126002723126591642) (lf 827491) (lf 3441003)) (node (lf 1876149) (lf 56630687948871) (lf 7315742765) (lf 286750)) (node (lf 15906218125) (lf 16174948553) (lf 1103514964915290292) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (lf 1071952929991475342) (lf 981902380739747986) (lf 1153058409375531192)) (node (lf 10134659219) (lf 66524816023607) (lf 1558296054712647754) (lf 3260741)) (node (lf 6936696433977169445004) (lf 532511) (lf 1071983720075411622) (lf 3375481)) (node (lf 3825606697) (lf 14027399305) (lf 1657386792527921232) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 16107044942) (lf 11208417415) (lf 11208417415)) (lf 16174686381) (lf 14564368533) (lf 2056431)) (node (lf 1237015) (lf 136901614297241) (lf 1810525) (lf 3391829)) (node (lf 53330676293663) (lf 141300197728433) (lf 136904835670185) (lf 85772107743256)) (node (lf 96218878664843) (lf 128656552321162) (lf 1990771) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 136354072559706) (lf 11476770955) (lf 11476770955)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3514795)) (node (lf 963870386017198214) (lf 103916399648923) (lf 1585320401323098144) (lf 3473761)) (node (lf 1400995) (lf 696397) (lf 130307900137643) (lf 10940022812)) (node (lf 4094042157) (lf 1504246261309063238) (lf 1126033512673722546) (lf 133052584837166))) (node (node (node (lf 43432789794827) (lf 136355146301546) (lf 43432789794827) (lf 43432789794827)) (lf 12416622741) (lf 66526963769417) (lf 3162411)) (node (lf 50031738740763) (lf 4362575901) (lf 1908965) (lf 3244397)) (node (lf 100617059377319) (lf 98531217785703672605851654) (lf 132507057873101) (lf 12482723870)) (node (lf 3288719399) (lf 63227757764691) (lf 1693419988130267224) (lf 105565599039546)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 11215908654132681343016) (lf 1744981) (lf 16846250203)) (node (lf 10403111059) (lf 66524816023593) (lf 122610379350227) (lf 3293511)) (node (lf 8117414155484147122316) (lf 450607) (lf 62129454243881) (lf 3473785)) (node (lf 12416524455) (lf 1663051) (lf 141303419347177) (lf 12885426211))) (node (node (node (lf 11342520455) (lf 14362083414) (lf 11342520455) (lf 11342520455)) (lf 16174817457) (lf 1540279456911474758) (lf 17249018097)) (node (lf 47830836371475) (lf 106115288604825) (lf 6510321749) (lf 3473751)) (node (lf 53330676293657) (lf 141300197695649) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 129204227498123) (lf 5167996941) (lf 1666395090623021106) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 16107044960) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 999917878962176150) (lf 3326221)) (node (lf 84628054252200188107210760) (lf 138001394393243) (lf 1859683) (lf 3309923)) (node (lf 1384611) (lf 1745101) (lf 9224444023324234498250) (lf 105563585773596)) (node (lf 12684992683) (lf 1712209) (lf 8121131093) (lf 12214362166))) (node (node (lf 10805698701) (lf 1499191) (lf 136903762043093) (lf 3211569)) (node (lf 120407060603019) (lf 106115557187765) (lf 1612345848116297798) (lf 3408241)) (node (lf 127005875314855) (lf 117661167575174) (lf 1080994218402152652) (lf 14362001438)) (node (lf 97318524510375) (lf 63228026216531) (lf 141303956283625) (lf 119859250413626)))) (node (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 5704933397) (lf 208914994790492)) (node (lf 14161240211) (lf 106115288719541) (lf 122610245066907) (lf 3342667)) (node (lf 2080563215) (lf 4362575929) (lf 66528037642281) (lf 3375485)) (node (lf 15637815465) (lf 50033081278475) (lf 141303419314353) (lf 14362632278))) (node (node (node (lf 13490135177) (lf 131955757547606) (lf 13490135177) (lf 13490135177)) (lf 100617462112403) (lf 122610110882003) (lf 3162371)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 6241755165) (lf 3391835)) (node (lf 12953329817) (lf 1153027620096901280) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 129205167022219) (lf 14832738507) (lf 134706483585203) (lf 117659421818926))) (node (node (node (lf 7453250302387237781643) (lf 15705350250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 1777753) (lf 3522847)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 133606435250403) (lf 3457383)) (node (lf 1482921) (lf 1630279) (lf 9224444022773874507946) (lf 10469769244)) (node (lf 11879686285) (lf 62128917192783) (lf 136905641320629) (lf 12214599734))) (node (node (lf 792721504878035080) (lf 101717107859607) (lf 136903762043033) (lf 3440955)) (node (lf 981870491076804746) (lf 103916399599773) (lf 128108608413863) (lf 3506545)) (node (lf 127005338427527) (lf 7047028807) (lf 16175194347) (lf 1875998)) (node (lf 96218744414351) (lf 102157552558725185994768402) (lf 136905641238713) (lf 126456320278586))))) (node (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 1071953480082866342) (lf 120410953375891) (lf 1153058410180968632)) (node (lf 1812127763) (lf 101167352037526) (lf 1117012018828214424) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 532539) (lf 8781695141208057757862) (lf 3506547)) (node (lf 8486322021408760414342) (lf 13490512009) (lf 16040911023) (lf 16643981342))) (node (node (node (lf 10134610055) (lf 1876046) (lf 10134610055) (lf 10134610055)) (lf 16174686383) (lf 14295916693) (lf 2105595)) (node (lf 117108257235091) (lf 136902151184567) (lf 9224371956933029609626) (lf 3490127)) (node (lf 53328528793629) (lf 106115557171361) (lf 136904835915945) (lf 3506557)) (node (lf 1400875) (lf 129206375243915) (lf 9445818464107209818288) (lf 1876131))) (node (node (node (lf 5033517067) (lf 126458467762266) (lf 5033517067) (lf 5033517067)) (lf 133603213631667) (lf 119311441649815) (lf 3350935)) (node (lf 819738705199775878) (lf 3959840811) (lf 14967070935) (lf 3375457)) (node (lf 417827) (lf 680003) (lf 130307900334283) (lf 131951596797976)) (node (lf 3288703019) (lf 15906611405) (lf 1126034063570387122) (lf 126455514972206))) (node (node (node (lf 11611119757) (lf 131956831289446) (lf 11611119757) (lf 11611119757)) (lf 12148170901) (lf 66526426882073) (lf 3309861)) (node (lf 50029725442059) (lf 1548349) (lf 860261) (lf 3457387)) (node (lf 1026919682631073954) (lf 47834057990151) (lf 7584194637) (lf 1335326)) (node (lf 8707709976289488486540) (lf 131955422757064) (lf 1117027413064843444) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 12885688384) (lf 89070240874630) (lf 89070240874630)) (lf 1450033) (lf 1089988771796639890) (lf 16846315755)) (node (lf 10403094675) (lf 66524279136281) (lf 1558296054712647706) (lf 3293509)) (node (lf 8117288054694580748428) (lf 483383) (lf 1908841) (lf 3408249)) (node (lf 7046832169) (lf 15638143177) (lf 1657386792527921200) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 16241279054) (lf 13355901063) (lf 13355901063)) (lf 12953460905) (lf 16443482325) (lf 2056415)) (node (lf 47830836387863) (lf 106115288703129) (lf 6510321755) (lf 3359063)) (node (lf 35736342732825) (lf 141300197728417) (lf 9150666052579048063176) (lf 10200793112)) (node (lf 129204361732267) (lf 1679437) (lf 1666395641519816786) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 1876064) (lf 13624254603) (lf 13624254603)) (lf 8929043885775664726162) (lf 122609976533143) (lf 3547567)) (node (lf 1253401) (lf 138001394393267) (lf 1585320401323032608) (lf 3490145)) (node (lf 1466531) (lf 11953940565911115726914) (lf 131407411962059) (lf 95667980976156)) (node (lf 7315267629) (lf 1504246261309063182) (lf 2007157) (lf 136351119769646))) (node (node (node (lf 43432789794823) (lf 133057014022256) (lf 43432789794823) (lf 43432789794823)) (lf 16443187381) (lf 53332287234073) (lf 3244331)) (node (lf 102814874558611) (lf 4094074909) (lf 1941733) (lf 3309933)) (node (lf 96218610196615) (lf 127008023060679) (lf 132507057873069) (lf 12885426206)) (node (lf 3288719375) (lf 47834460741651) (lf 1693419988130267192) (lf 12482797626)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 5973385299) (lf 16846250171)) (node (lf 12013723795) (lf 66524816023577) (lf 121510733439131) (lf 3342663)) (node (lf 2214846491) (lf 450591) (lf 66527500755017) (lf 3506553)) (node (lf 11342766217) (lf 50033081294923) (lf 132507057856721) (lf 12886237248))) (node (node (node (lf 13490004103) (lf 15369683030) (lf 13490004103) (lf 13490004103)) (lf 1466419) (lf 1540279456911474710) (lf 17249018049)) (node (lf 47832447049751) (lf 136902151184553) (lf 6510321741) (lf 3490135)) (node (lf 10805813401) (lf 141300197630113) (lf 1925227) (lf 102264782405656)) (node (lf 102816082649227) (lf 6241787981) (lf 138005152948403) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 16241279072) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 972895731106496662) (lf 3211543)) (node (lf 119307817394327) (lf 102816351084699) (lf 63229100089443) (lf 3342691)) (node (lf 1417379) (lf 1876173) (lf 9224444023324234498218) (lf 10469621788)) (node (lf 11611234445) (lf 53331750412365) (lf 8121131061) (lf 12214452278))) (node (node (lf 14026924173) (lf 3825655859) (lf 119311441764505) (lf 3162419)) (node (lf 120409073885339) (lf 106115557187757) (lf 1612345848116297766) (lf 3441009)) (node (lf 127004935774343) (lf 126457260597382) (lf 1080994218402152620) (lf 14630469662)) (node (lf 97318524510351) (lf 50033618214931) (lf 141303956283609) (lf 12483035194)))) (node (node (node (node (lf 9597689991) (lf 14362001486) (lf 9597689991) (lf 9597689991)) (lf 11879702697) (lf 102762974726248130400632852) (lf 208914994790460)) (node (lf 14161436819) (lf 101717107974297) (lf 122610245001371) (lf 3359055)) (node (lf 10551681742394114621454) (lf 4362543153) (lf 136905372803303) (lf 3391869)) (node (lf 12416524425) (lf 99740291179273090748661770) (lf 132506789224625) (lf 14630469667))) (node (node (node (lf 900812294652502150) (lf 133055269191766) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945179827) (lf 119311441748167) (lf 3187075)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 121510733455517) (lf 3440987)) (node (lf 105563922071704) (lf 1153027620096835744) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 6862972516324592599178) (lf 15906480331) (lf 138005018599603) (lf 119858445107246))) (node (node (node (lf 1207006484530044938) (lf 16108003440) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 7852236853) (lf 53332287348821) (lf 3178789)) (node (lf 7969822190145161576584) (lf 1126003273486450858) (lf 1053968771944571042) (lf 3506535)) (node (lf 1876137) (lf 47834058006599) (lf 1941613) (lf 15369207836)) (node (lf 15906250925) (lf 62128917192781) (lf 134706483601589) (lf 12214640694))) (node (node (lf 936845489046913160) (lf 100617327796375) (lf 136903762026649) (lf 3277117)) (node (lf 981886983818403986) (lf 106115557138589) (lf 131407143526567) (lf 3359091)) (node (lf 127005875298439) (lf 5973352521) (lf 16175194343) (lf 15435874334)) (node (lf 131403384971431) (lf 102158438020455122562727954) (lf 141303956185305) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a43ac3dd0799 0x1cac36c48778712 0x2144288885890f3 0x2154238874690f7) (w 0x192c38a487d90e2 0x1a0a43fc6dd0bde 0x1c4c38846838c9e 0x1c4438986f69103)) (q (w 0x140a441c5930def 0x11ec1ad488589ba 0xc2c18487b2910f 0x222e38986ca9113) (w 0x223e268888d8e22 0x14442f648918be2 0x2256395870c9127 0x1c3244bc72b0d8d))) (q (q (w 0x224c27a889990f2 0x192c36e489b8a22 0x13da44fc4fb113b 0x66429a487f90fe) (w 0xeee1dd88769143 0xa12451c72b0de5 0x1972452c0bb0492 0x6e4106464f8c9e)) (q (w 0x229e12382848cbb 0x22a605f8179050d 0x22ae3b481b90ed9 0x1dba456c3110f6d) (w 0x304457c7d3062e 0x11c4405873908aa 0x22c6315845d08c6 0x5d428581a10505)))) (q (q (q (w 0xc1c3da48b38c52 0x92c00748b58616 0x1c6433b48b7829e 0x22e613785e68cef) (w 0x189c2d483c50b45 0x14742c748bb8c5a 0x228c36c42118422 0x17cc37b858e917b)) (q (w 0x156245fc5610a22 0x932460c20900aa 0x5ec28248c384c6 0x231e1578166918b) (w 0x232638f87210d91 0x1e7400748cb899e 0x233e328871c919b 0x1a92468c6d10d9d))) (q (q (w 0x8c41a048d38df6 0x1a9e36886a691ab 0x3a46bc30f0ed9 0x3a078c0f101ea) (w 0x1aea07ac0ef01e6 0x236e36388d98e56 0x3c63c980f10fe9 0x3cc3d0c7a1001d)) (q (w 0x3c607880f701de 0x3a46ec8d90e39 0x1e8c00747978f2e 0x1e4e3c9800e8f47) (w 0xcf41a081db0605 0xd3c323869091bf 0xad446348e18cd2 0x221e23b8886918f))))) (q (q (q (q (w 0x3fa471c17b040d 0x3a07fc1010012 0x1c4c35941018f4e 0x239639586ae8f4f) (w 0x23a621c88e78e1a 0xc4c3b748eb8be2 0x1e3c00748ed860e 0x23c63d386a291df)) (q (w 0xcfa479c1ad0411 0x118c3c348f5842e 0x118c3f548f78ef2 0x1b1a47cc7dd0fb2) (w 0x1c8438f48fb91ca 0x23fe0cc816691fb 0x193632686cf099d 0x240617a821d02cd))) (q (q (w 0x1f443f0878f0f66 0x24043de478f83b6 0x76c3f988370f3a 0x240e10b81669203) (w 0x1e7641b879d02cd 0x1da2482c687069d 0x24263d98907862e 0x242e18c83150ed5)) (q (w 0x191c334490d9212 0x144106464782a6 0x26c13c800f0cd3 0x243e0d582e305be) (w 0x240a488c3090ed5 0x74c16f4903843a 0x23fa489c2f70676 0x182430684f10bba)))) (q (q (q (w 0x15c16f48ff8296 0x53c144491585c2 0x6e410349178296 0x246e18a87b69233) (w 0x247630b81b90ab1 0xcea48fc09b001d 0x135c3a24921844a 0x248e38685f08e8b)) (q (w 0x155a492c057001d 0x1cac34f492789ba 0xf44495c6c71253 0x24be39086bc925b) (w 0xfd43bb49318d62 0x227435a49338f0a 0x24de21c84f9126b 0x24e60a5814f0505))) (q (q (w 0x17249dc2650505 0xc4c3da40ff81fe 0xc443b6493d8ed2 0x240a49fc93d0632) (w 0x240e49c817b1276 0x24e60bd85870a15 0x1db249dc17b0419 0x184c4994941848e)) (q (w 0xfd440c49338c32 0x250e30c8613101a 0x1da24a2c2ed0e9d 0x1eda4a3c76f0616) (w 0x251e4a3830d0632 0xb8a4a4c51109f1 0x18c431781b70cd2 0x25363c5800e9297)))))) (q (q (q (q (q (w 0x3a48bc917001d 0x135c3c0479b8f36 0x99c055494f8f0a 0x22ee10d88ba92a3) (w 0x14ca0c2c14b0309 0x254e2d385a30716 0x255613485b704a1 0x255e0b6821d0415)) (q (w 0x256617a823b05bd 0x256e27684f10c0d 0x2ec4aec2450509 0xe241c785a892bf) (w 0x192e32586f892c3 0x258e02c855909c5 0x25963de84630f9d 0x259e3ae84b31085))) (q (q (w 0x25a60ea81e30ab1 0x25ae27783c50af5 0x1c344b6c72b0dc1 0x56c0b082bc92df) (w 0x1c0e389870292e3 0x25ce026805300f9 0x1bfa4bac8a30dc1 0x25d429e49778e56)) (q (w 0x6540c149758b1a 0x25e64b6871c8307 0x1bfa4bdc9770de5 0x1c342f948cf919e) (w 0x1884324872292fb 0x13bc2bc46498e22 0x98c13582e08af3 0x260647e870e92ff)))) (q (q (q (w 0x197c4c1c7190c79 0x1e1a4c2c1530002 0x1c8438049878ba2 0x262e4bb870c9313) (w 0x5a427d498d8b62 0x1c0439086da931f 0x26462da84fb0e03 0x24c9c42d0155)) (q (w 0x14f231ec63f0c7a 0x1bd231fc6510dc2 0x173c30f46e191fa 0x265e0e981c2932b) (w 0xa363d9828d0f6d 0x13860a884eb09c1 0x15724ccc4b90c39 0x15724cdc05700b2))) (q (q (w 0x1a7a4cec05300aa 0x3e425248a39146 0x1b9e37d86e6933f 0x26860ea81db0411) (w 0x103a371c7210dc5 0xa8c19d49a3884a 0x1a6638c8698934b 0x205a4d3c50f0be5)) (q (w 0x158431149a98b52 0x26b60d382e49357 0x12aa4d7c8e50de5 0x16424d8c611080a) (w 0xc422d49b38ac2 0x181440d49b5805a 0x1a7a4dbc5cf0ba2 0x6742994895912a))))) (q (q (q (q (w 0x202a4dcc5a10b4e 0x174449149bb88b6 0x16bc4c585f09247 0x26f60ad82be9317) (w 0x1bfe32886ff0b5d 0x17924dfc89909ed 0x2706302860d04de 0x17c24e1c7210d61)) (q (w 0x75410249c588ce 0x272626b8814938f 0x272e28785cf0c09 0x181430481a10a61) (w 0x273e30b8554939b 0x274614281950309 0x1cc400749d38512 0xd04135833e8e63))) (q (q (w 0x194438e862293ab 0x44c186868ca3 0x161426f4983869e 0x9c42f349d78b0e) (w 0x5560aa800e93b3 0xb924edc2470511 0x277e31689dd848e 0x18b44f0c2f705c5)) (q (w 0x2386470815293c7 0xdd226fc4eb09bd 0xd5426149e58706 0x1b4437e44c18982) (w 0x6cc0ca81668987 0xb94142828904d6 0x170a4f3c24705c2 0x100c25289e9885e)))) (q (q (q (w 0x18140d0860893d7 0x249e2c1892693db 0x3a48ac6271229 0x12924f7c0c3018a) (w 0x17324f8c4ab077a 0x13824f9c613048e 0x8f414249f58a02 0xe5c1ce8982847b)) (q (w 0x27e626e85c293ef 0x129425180590759 0x194632886ba93f7 0x158429d49fd891a) (w 0x941c3803e93ff 0x1342501c19f1403 0xcf2502c43911f6 0xfac4c14a078272))) (q (q (w 0x38c2484a0987ee 0x1bec3604a0b8736 0x9a413882de941b 0x11c444785f2941f) (w 0x184c319488f8a22 0x20400f803e9423 0x12bc248401f8106 0x123c46d84cc9427)) (q (w 0x1914340869c942b 0x1b3a1cfc001073e 0x91c2e244c38986 0x144c1f0858c942f) (w 0x286e1ee87ba9433 0x286c2674a1d8b22 0x64c2d4857a943f 0x18c4315818102b6))))))) (q (q (q (q (q (q (w 0x9e430685e69443 0x170c2e682691442 0xe141c0840d0a0a 0x18ac1ba89e506a6) (w 0x137430786310aae 0x288e2b785349443 0x28962ef85db02ce 0x9e40b386091445)) (q (w 0x170c2e28421047e 0x18ac307835b144a 0x28342494a238332 0x1ed42c680ed0df2) (w 0x1da43e089e707ba 0x1e2c1f4840d0896 0x28363df860f0f8a 0x170c2e682690bcd))) (q (q (w 0x14943e58a0d144f 0x60451183530a42 0x140c286850f0332 0x18c430787c50f16) (w 0x251a506c55f09ba 0x1d3c1718a2385f2 0x284c07680e30f6a 0x187438e872b0d76)) (q (w 0x170c3e085cf095e 0x283451084490ed2 0x1642af87bb0f7e 0x155c1ca83a9074e) (w 0x183c3e2878b0aba 0x3b600484dd0c62 0x2836268892b0799 0x1eca509c4b10e9d)))) (q (q (q (w 0x8d43db4a21862e 0x28ae2b781669453 0x18244f689cd04c6 0x59a517c62b145b) (w 0x1332518c7b7056e 0x171a445c6b31116 0x183c2ed8475145e 0x28ce1ee858c945f)) (q (w 0x28ba51ac12b0ed1 0x27e630785db13f2 0x28be30781bd13b9 0x11dc22b4a37927e) (w 0x242251cc7330182 0x148c2824a37946e 0x15ec51ec1751477 0x170c0da85df02ce))) (q (q (w 0x1f143c584dd01da 0x3b631883550c1e 0x171c51fc247127d 0x290e23884cc9483) (w 0x1c9c36887330d9e 0xb9c22b86210182 0xb7c25885cf0856 0x3d4123874f0b8e)) (q (w 0x1efc307878b127e 0x28e207ac7c1098e 0x28dc02b80f5146a 0x1f044fc87cf06ee) (w 0x242407687c50f16 0x3d60c9818481db 0x27e636a84db09e9 0x132451ac0fb127d))))) (q (q (q (q (w 0x1d3a076c0ed146e 0x12cc1738a37822a 0x133251cc61d0c3e 0x3e449f4a45895e) (w 0x22dc0ec81be948f 0x18c430785cd0aba 0x27bc1bb84569493 0xa0c07a85a89497)) (q (w 0xa2c3e5850f07aa 0x17c444985ed0996 0x1c7c390870f0d92 0x18c431584af0c3a) (w 0x291c25440f58f8e 0x1f3c4b280f50f7e 0x176c2178a4b0f82 0x9242e385cf0856))) (q (q (w 0x292426e89070f66 0x3b4007855f0c1e 0xc3c3d940f58f16 0x1ed43c5800f0492) (w 0x183c2a385cd116e 0x2902076c0ed01ea 0x176c07ac9090c1e 0xb9451180fc948f)) (q (w 0x27cc123854905be 0x292600280030c1e 0x292e0b982a9050d 0x131c0768a49127d) (w 0x59a524c7691442 0x5cc16f85df12d2 0x91c4ed85490b8e 0xd3a526c60f13e6)))) (q (q (q (w 0x36c39946918d22 0xa2c0688121149f 0x1ac42f884cd0872 0x1c7c390870f0d92) (w 0x10ac21884af0c3a 0xa8c1824a518b9e 0xa0c4b480f702ce 0xb416f82e50bbe)) (q (w 0x91c52685490b8e 0x132449f860f13e6 0x18c43e2878b0f66 0x1c7c4e18438949b) (w 0x12bc528861d015a 0x241c52649c38b9e 0xeaa524c0ed1492 0x27cc49f4a4d86aa))) (q (q (w 0x12e417c874e94a3 0x1c742f88625051a 0xb9c357872b0e1a 0x93405b82e30872) (w 0xd944b28a510f66 0x1ef43e087bb0ed2 0x1f3c52684c7093e 0x17342e785df0bb6)) (q (w 0x29242a3854d0b86 0x157c307878b0f8e 0xa3607680050006 0x59c2bd81771475) (w 0x140c01885048c4b 0x177c312815b144a 0xd5430784dd0b86 0x18c4076828d1493)))))) (q (q (q (q (q (w 0x14c2076c7c50f16 0x2732146c57b02b6 0x24f2515c9ed1456 0x171c04b80c7048e) (w 0x116c228842b08ee 0x18dc31944778c1e 0x2cc09a8a0494a3 0x295631a863294a7)) (q (w 0x171c52bca3f1211 0x163445e84f494b3 0x296e28883dd117b 0x1eda35bc6d10d6d) (w 0x270c07a4a5d916a 0x22da52fc55f06ca 0x259452f4a61837a 0x6fa531c7cf0f7a))) (q (q (w 0xd02532c24d0012 0x298c3e04a67918e 0x1eec1bb8477148e 0x11de3e380ed0f7e) (w 0x3a523c37708a1 0x171c3c5809b146a 0x11dc25584a3085e 0x1eea23bc0ed0c1e)) (q (w 0x28d62ed87cf14be 0x1f0430785470b86 0x1f0252fc7bf0f8e 0x176c52f8a6392ca) (w 0x1ef430785470b86 0xea448f84a494bf 0x10ac2178a4714be 0x183c3c585c30b9a)))) (q (q (q (w 0x11de23b854701da 0x144444986f70b19 0xd0237bc7c70f96 0x18e43db4a5f827a) (w 0x1f2c45a8a698c66 0x13542a1824714b6 0x1f042e185c70f9e 0xd7421584750f76)) (q (w 0x183c062845b08aa 0xbc22a4a6b8abe 0x29ac4844a6d88a2 0x28d43e04a6b8f8e) (w 0xab43054a358f8e 0x2902538c73314df 0x11dc53587bd146a 0x242430787bf01da))) (q (q (w 0x18242ca828c946b 0x1ccc48482ad0c16 0x1f144b284650bb6 0x11dc53587bd06aa) (w 0x28d43e0845d01da 0x165617487b6851b 0x13343e5832114d1 0x1c3c36488930be2)) (q (w 0x12bc30e871f0e42 0xc862ed87cf0b9e 0x1b3c36887270c45 0x4cc520c4cd146b) (w 0x18dc4a2c7b7128a 0x1d3c2af87c5139a 0x28b631a8a2c94d3 0x29a63e2878b14d2))))) (q (q (q (q (w 0x1f2c3dd836514b5 0x18e44a24a6b8f82 0x1d3c2af8a6b0c66 0x1f1c53487cf0f82) (w 0xab444449458f82 0x1edc0ad85310c16 0x18cc31a86370af6 0x259423287330f8a)) (q (w 0x1ef426a8543128a 0x1f0453685c30b8e 0x12b425f8429085e 0x3b41aa860f0946) (w 0x1bda146c28d08ee 0x1eda25fc7cb07ba 0x91c45a46f79112 0x29a63db86f7128b))) (q (q (w 0x259425f8a6b8c72 0x157c2e785db0f9e 0x10ac53686330f82 0x151c2e185cd0f76) (w 0x3b4307828d0a8a 0x1bec35a428d88ee 0x130c26544778872 0x6841a044bf8b1a)) (q (w 0x1c4438986be94e7 0x29de16b81be94eb 0x93253cc2df0f69 0x29842bd8167147a) (w 0x28f62c184dd03b2 0x148c28281751211 0x21d43e5856f02ce 0x187438f87210d42)))) (q (q (q (w 0x157c3e2878b095e 0x15741ca87c10b06 0xd7404b87bb147a 0x3b41aa845108aa) (w 0x1e2c3e285831492 0x173421585df0b9e 0x183c14684dd0b86 0x29ee1ba8502947b)) (q (w 0x160c26e815b144a 0x59c2918a7a944b 0x1efc51e8a250af6 0x1f142c18a4906aa) (w 0x13742e185df0f16 0x247a512c60f051a 0x28944f584a300b2 0x29242e185cd085e))) (q (q (w 0x1e2c14684dd0b06 0x3b6076860f0f8a 0x132c287845d0c19 0xadc3dd83dd0b1a) (w 0xa3644487b70c6e 0x117448fca6d148d 0x28963dd83dd0996 0x1ac090820f0101)) (q (w 0xf442678591147b 0x1ef43dd836507ba 0x1b2435086f5144a 0x173c30e871f0e42) (w 0x28963e3860f0b86 0x291e4448a510f6d 0x29261ae845d08a1 0x1f3c2888a5b097e)))))))) (q (q (q (q (q (q (q (w 0x1f2c3dd83dd148e 0x291c3e74a7b8f8e 0x1ef43dd836514b6 0x29ee3e387cb14f6) (w 0x297253ec02f050d 0x28fc53d4a7f8c6e 0x179a53dc4d5095e 0xc3c52387b5141e)) (q (w 0x20a540c7c50f66 0x59c1558283032e 0x144410787cf0bba 0x133c2c685910242) (w 0x1bd454087bb07ba 0x187438f87210d92 0x150c53d85c70b9e 0x183c3c58a250a92))) (q (q (w 0xf242b883c50abe 0x12bc2b687c70f96 0x28963e280ed06b6 0x181c13188891461) (w 0x273422e84bf0a1e 0x28c63e587c50f16 0x181c22e850f097d 0x20a53dc9cd0556)) (q (w 0x17743068167033e 0x143c288820f0f9e 0x16342c8812108ba 0x1eec1ee84cf0996) (w 0x1c7c39086c90dea 0x295c2e385cf0c3a 0x1e2c2578a250c56 0x15c41e2855f0c1e)))) (q (q (q (w 0x15b43e387cb0792 0x67e3e280ed06b6 0xa0c142802d0309 0x117423b86dc944b) (w 0x5a447f80ad09f6 0x59c1558283050a 0x67c3e044778bba 0x1b7602b8a76833f)) (q (w 0x29de30785cd0aba 0x2882540c50f1179 0x1f3c52b85c708ee 0xd9453b84d514b6) (w 0x1ef43e087bb0ed2 0x12a43158631098e 0x1e2c0cf87bf0946 0xf1c1df855f0c1e))) (q (q (w 0x15b43e387cb0ae2 0x67e3e280ed06b6 0x299253bc3dd097d 0x1414018817514c2) (w 0x59c2f385270a06 0x170c2e6855d04d2 0x15c40cf84dd0b06 0x1e2c076835b077e)) (q (w 0x28c2076c60f0f8a 0x1bd4146419f8b7a 0x59c38f87210d92 0x1e2c2e785dd0c3a) (w 0x67c2e2428d8f8a 0xa3452386290a86 0x157c30787bb07ba 0x59a0cfc7cb01da))))) (q (q (q (q (w 0xa362de823f14f6 0x23fc364845d0995 0x1c7c15587210506 0x173c2ee861d02ce) (w 0x1eec1ee828d0b8a 0x1f143c586290a86 0x1f2c076855f0c1e 0x91c53f828c8a87)) (q (w 0x3b42af87c50f16 0x236c267428d8f96 0x133c09687689463 0x187438f87210d92) (w 0x18dc3db84af0b9e 0xb9c1748a7894cb 0x4d42878a7085d3 0x132c267858d08ba))) (q (q (w 0x1c7c39086c90dea 0x17142a482e90c46 0x18cc31b87b714ca 0x150c3dd83dd051a) (w 0x183c2b884af033e 0x22d2146c7cb0abe 0x15742e082e985be 0x15ec3db81d903c6)) (q (w 0x10944e686290c6e 0x1f14146835b0842 0x1da2146c0ed0c1e 0x1b3424784cf022e) (w 0x163437c86fb0d82 0x157c25787bb07ba 0x1f3c28880ed07d2 0x1f1c3e587c1051a)))) (q (q (q (w 0x16344d78434851b 0x293a2a1c3dd06ca 0x150c3dd40d181a2 0xac415086f68a87) (w 0x1e2c31a86091456 0x4443a749af8f8a 0x48417380e1020a 0x1afc5228623091e)) (q (w 0x1cac38986c70e3a 0xd9421a86af0d66 0x1ef44d789650f76 0x109c21084250846) (w 0x15b41ad84af0802 0xfa42af87c5051a 0x4163e087c701da 0x2734146c63714d1))) (q (q (w 0x3b421284210f8a 0x25942888542935f 0x1f2c4d785438f9e 0x10942e283e90abe) (w 0x10043de85470c1e 0x3b43e283bf06b6 0xd943dd49af8f8e 0x1ac45168965086a)) (q (w 0x12bc24686bd0e42 0x10943de85c5135e 0xefc1ad84010842 0x1e2c08283950a8e) (w 0x3b41f4860f0f8a 0xf42082c7c10f8e 0x1a8c2688591147a 0x1cac38986c70de6)))))) (q (q (q (q (q (w 0xf7421a86af0d66 0x183426d8a808a8f 0x59c36282bb0daa 0x1ccc1a785dd0d1e) (w 0x1184232845f139a 0xd942a3845d0d67 0x1ee431487bb07ba 0x1f143e1878b0f12)) (q (w 0xfa42af85370b5a 0x26be3e587c701da 0x12e406e80bf033d 0xe407b874f0156) (w 0x15c15d800f037e 0x16e42ee855d02ce 0x183c253840b0f16 0x1194399845d078e))) (q (q (w 0x26bc3dd83650a8e 0x1f2c1df83af0ae2 0xd6c1e283c90ada 0xfa43e387c50806) (w 0x1efc20287bd0abe 0x67e3e080ed020a 0x15c44d7860f148d 0x1ef41e283c9075e)) (q (w 0xd6c2b687c1080a 0x3b408287bf0806 0x11740cf8a6f0f8a 0x22f428784650e66) (w 0x1a3c36286d509b6 0x151c230845f069e 0x16b429b87b907d2 0xf741b287c30f12)))) (q (q (q (w 0xf141d783c90f76 0xd6c2b687cb0f82 0x10143de87c50806 0x1f1c07681050f7e) (w 0x15b43e585430abe 0x101420187bd06b6 0x1f143e081050f7e 0x1f1c07683e90abe)) (q (w 0x1b4c38c8686820b 0x45c247419f869e 0x1b2435d8117899e 0x1c7c38e87210e56) (w 0x1b04366811688c3 0x14442c686f90df6 0x18742e789cd0f9e 0x1efc1ee84af08c2))) (q (q (w 0x131c21e87690f76 0x3b41f4855f0f8a 0x1f2c082862b0f8e 0xc5c4f387b2822f) (w 0x183c3e2878b127e 0x43c3a744618ed2 0x2592087c121024e 0xd942a3845d0d66)) (q (w 0x15c41e487bb07ba 0x1e243dc83af078a 0x16b43e287c30f16 0x3b41f4855f0a6e) (w 0x1f2c082862b0f8e 0x1eda2dcc1170f7a 0x18ac090812d067e 0x1ace36287088d0f))))) (q (q (q (q (w 0x108421289cd0a85 0x45c3de85b906b6 0x3b41f4855f0f8a 0x1f2c082862b0f8e) (w 0x150e28884f4822f 0xba208bc1170f81 0xac42e287b70a92 0x18245158a2d04d6)) (q (w 0x414315860f0f16 0x15b41ad84250842 0xba607687c5022e 0x1edc399823514cd) (w 0x1e2c090812d0256 0x1e9c21b45b98f8a 0x133408c87098d96 0x25943b485b9142a))) (q (q (w 0x18ac1f484af05d2 0x100c3df856f020a 0x15b41ad84010f7a 0x41607687c5022e) (w 0x1f0208bc2a30505 0x9e44614105820a 0x26414242e98c16 0x14140ca860c935f)) (q (w 0x15c40b349e78a4e 0x28ae21285dd06b6 0x160c26e89e70c12 0x28f60df855c945b) (w 0x140c3dd850f14ed 0x5d42824a458892 0x20a532c527149f 0x1c8436484cd0242)))) (q (q (q (w 0x299e257861d0e3e 0x1efc2058925094d 0x5dc0cb819314ce 0xf141e485050aba) (w 0xd6c29383bf078e 0x1e2c2e784251456 0x3b42af860f0f8a 0x5de082858309ba)) (q (w 0xdcc21f8a6105d1 0x12fc28785030a0a 0xefc2ae87bb07ba 0x1f143c5835b081a) (w 0x171404f85830abe 0x41426e860f02ee 0x1acc34a42e981da 0x97c00d836d0bb2))) (q (q (w 0x10d421b83dd07c2 0x1c7435884cb0c3a 0x1af439587210d8e 0xe5424689fd0d76) (w 0x15ec3de81d90aba 0xba41aa84150802 0x1f0c3dc8489095e 0x157c30785ad0f8a)) (q (w 0x137427980ed07d2 0x17a43e581050b06 0x157436e84a684bf 0xd6c1df83c70ae2) (w 0x160c26e860f0806 0x5dc12f85c50f7e 0x3b408284dd0c1e 0x5de3e0878b0f8a))))))) (q (q (q (q (q (q (w 0x1bda12fc68b069d 0x28ac53289e70c6e 0x1174082858309ba 0xba63c587c501da) (w 0x160c307828d0c65 0x183c17485c5020a 0x5de0bb810509ba 0x14140cb819314cd)) (q (w 0xd6c29383c50792 0x157c2e784251456 0x3b4082858309ba 0x132a146c78b0f8a) (w 0x1cac36385d99436 0x15741ca848d0d76 0x10341aa857b03b2 0xa342e2809f148a))) (q (q (w 0x13741f4855f0c1e 0x5dc3e581050b06 0x1f1407684af0912 0xab415c86f6851b) (w 0x10043de84650e66 0x98c0b3857106b6 0xba44f38a2d0b8a 0x1374307828d08ba)) (q (w 0x5dc31581050b06 0x1f043c587c501da 0x99c1328a36851b 0x28ac0b384b90b8a) (w 0x140c2878527097e 0x157c307854706ba 0x4142c184dd07d2 0xf743c587c501da)))) (q (q (q (w 0x1ccc159816685d3 0x117423289e7145a 0xf142b883c905d2 0x1ef41ad87c10f76) (w 0x12742028403092a 0x5dc315828d0f7e 0x137407687c50f16 0x5de3e581050b06)) (q (w 0x1c7c39086c90bb1 0xa3625785cf0c3a 0x188c24782c50f69 0xdcc39386bb14c2) (w 0x1b1c28186d10e56 0x12fc265850f0d9e 0x27c20687bb07ba 0x12241f4828d0b8a))) (q (q (w 0x137430785830aba 0x48406d428d895e 0x140c364844d099e 0x57438f85350e42) (w 0x22e42f382730c3a 0x1b8430e42738b9e 0x602162c58d0567 0x140c282823f06e6)) (q (w 0x932174c53502ce 0xdcc0ba868b94c2 0x160c26e85030a0a 0xa1c345469582ba) (w 0x664286844d06e6 0x18cc31d88c70d2a 0x9cc2e282e902ba 0x102439987bb07ba))))) (q (q (q (q (w 0xa3422e896508e2 0xefc2b8855d095e 0x183c3e2878b06b6 0x160c26e80ed0abe) (w 0x5dc3e787cb020a 0x1414018837484e7 0x56c29a828d8a06 0x1ad421a42e98b06)) (q (w 0x143437c835d0df6 0x143c29a81990b1a 0x25943dd83dd051a 0x1f1413984010f7a) (w 0x137407683e90abe 0x5dc3e581050b06 0x140c450850c84e7 0x17142e78a388d17))) (q (q (w 0xf2404e809f0126 0x1f141ad840d078e 0x1374076855f0c1e 0x15ea34ac489020a) (w 0x1c7434a835505d2 0x259421a86af0e56 0xfa413984490f7a 0x5dc345835d01da)) (q (w 0x1f1408284dd0b06 0xf242a387ba84e7 0x1ef44b2835b078a 0x9cc3df84050806) (w 0x1f2c07683e90abe 0x160c0bb868b06ba 0x1f043e2810509ba 0x9ce1d58a3c82ef)))) (q (q (q (w 0xc1ba81810a19 0x59c11f824104e6 0x1374307828d0a46 0x100421285c50b06) (w 0x15bc2b6835b0806 0x183c3e2878b02ee 0x3b608284dd01da 0x4163078a570b99)) (q (w 0x5de22d8a3f018d 0x188417382df127d 0x1c9c0bb85c70b9e 0x12bc26586cf0da2) (w 0x4142a8860f06ee 0xf7448f847d08ba 0x2972082c7cb0f76 0x31414382a713b6))) (q (q (w 0x4144da890902ef 0x116c0618908820b 0x416082800506ee 0x4143198637128d) (w 0x3ec4f741058c1e 0x9ce1bb845b127e 0x1ecc13989b502ed 0x1efc4f8878b120e)) (q (w 0x1f141ad860f020a 0x111447f41058f82 0xa9c14282831226 0x18ac49f8947048e) (w 0x5de3b483170f66 0x1da2082c60f020a 0x244c23b4273824e 0x18dc15384d50b8e)))))) (q (q (q (q (q (w 0x24fc4a389f3048e 0x144c36289f885d3 0x540008a090c86 0x10d421c839d07ee) (w 0x1a7c357887507a2 0x1b1c368872b0dbe 0xf741b284cb0d9e 0x11de0cc8530873b)) (q (w 0x1ef43e3878b05d1 0x183c3dd83650f8a 0x24243e381050f7a 0x177411f85c6820b) (w 0x10e447d84ca8a8f 0xc5c17487b28d2b 0xba63dd876906ca 0xd84359c68f069d))) (q (q (w 0x135433384f50d8a 0x175c0c685c302a6 0x17cc2c985cf0baa 0x1c5c36f86fd1126) (w 0x132c2b486cf0da2 0x1aee1ee8511097e 0x12bc3df83a30945 0x247c22e86bb095a)) (q (w 0x1e243dc87c10f76 0xebc3e3860f0f86 0x1f3c3e587c506b6 0x1aec3dd46bd820a) (w 0x1e243dc8965095e 0x1f3c1d7860f0f86 0xd6c3e086dd8f8e 0x1af43e281050f96)))) (q (q (q (w 0x1eec4b286ba8def 0xe8c25184ad0f82 0x1ee435e86f70f7e 0x1f1c30787c30f12) (w 0x1f2c3e2835b075e 0xa1235ec1050f9e 0x91c37bc0c1054a 0x24fc4a383170f66)) (q (w 0x12bc35d84710e66 0x1f3c3e187890f72 0x22342f646f98ed2 0x1eec37c87be8dfb) (w 0xebc30784c70f82 0x133237cc7c70f96 0x1b743e548a1824e 0x41435e87c10df2))) (q (q (w 0x132a36ec7c506b6 0x1b6439586c70c36 0xf7427a8a5b1136 0x1eec4b284d506ca) (w 0x1efc1d187c10aaa 0x18c437c87bd0dba 0x4143e785110d7a 0x1f1c076860f0f96)) (q (w 0x1cca082c7c506b6 0x11742388455017a 0x1b7631c89468d7b 0x4142be860f0c66) (w 0x231e11681668df3 0x1be40bbc60f02ed 0x249637c84890992 0x641fb83eb13ed))))) (q (q (q (q (w 0x13ec1e684350a2e 0x1b7c34f86af09ea 0x1b3c36386d10e56 0x661b284cb0d2a) (w 0x24941f5c3e31371 0xd6c07686f90c56 0xfde082857d0f8a 0x74c0b385471441)) (q (w 0x1e2c2d085a70a56 0x1da41f186350f8a 0x15f430783a30ab2 0x168649684d08a8f) (w 0x151c37c862b07d5 0x4142be83f70f7e 0x41607687c506b6 0x21d21f5c475123d))) (q (q (w 0x1b1c1cb872b0d3e 0x117425784cb073a 0x1f2c4e6836507ba 0x1ee4314857d0f76) (w 0x16b43e287c30f12 0xe5e2ed87c70a6e 0x18ca1fbc12d1451 0x151e30787bd072e)) (q (w 0x291a357c6d10d85 0x18dc3db86c3928a 0x183c3e083970a8e 0x176c2e383eb0f7a) (w 0x128a1cbc60f020a 0x15f42a789cd0852 0x3ec25543eb8c52 0x176c36185c68a8f)))) (q (q (q (w 0x18cc31b87b70c1e 0x1f141cb87bf07d6 0x183c08285db0b86 0xe5a0bbc177072f) (w 0x5de0bb84890992 0x1efc26382e90f79 0x1f143c5839702ee 0xe720bbc7c70c1e)) (q (w 0x18ca174c4af0ace 0xba43e583978afa 0x25943dd83651386 0x1e243dc891f0f7a) (w 0x183c29b85ad0f86 0x10ac3e381770f9e 0x225444943eb820a 0x2b406846c390ea))) (q (q (w 0x1ad42f884390516 0x48439586fb0e1a 0xf34506869f0d4a 0x1f2c2be89b907aa) (w 0x1ef44b283650d86 0x128c1ca87bb123e 0x183c3e283eb0f7e 0x1f1c0bb87cf01da)) (q (w 0x10bc218842b0b9e 0x12fa068c7c1020a 0x12bc35d83eb8ace 0x128c1ee85110f7e) (w 0x1ee42be854f0f96 0x18cc30787c30f12 0x5dc3e787c10f76 0x10a422e85c30f8e))))))))) (q (q (q (q (q (q (q (q (w 0x1a96068860f020a 0x1ee44b282e914b5 0xd943e787c30f12 0x16b43e086f98f7a) (w 0x135429b87c70f96 0x1eec2be860f0b86 0x25941ee84ca8df7 0x1efc25184ad0f82)) (q (w 0x1b6439586c70df6 0x1ef4288836509ea 0x153c3dd891f0f96 0x5dc3e787c70afa) (w 0x183c06885c309aa 0x34630786330d4a 0x1f0437c8a6b0f95 0x14dc3dd87c70b5a))) (q (q (w 0x13542e380d102ee 0xeaa2a7c60f0b86 0x1a962ab855500b6 0x1c84287870f0bd9) (w 0x1884119871f0b4a 0x15ac0e281d102ce 0xd3c34786c50dde 0x641ea83db07ae)) (q (w 0x1a9417484d50f96 0x1e2c3c487b90f76 0x122429b87c50f86 0x25941908019895e) (w 0x153c2e785df0f82 0xd54076860f0b5a 0x5dc3e78105082a 0x1ef406886290f8e)))) (q (q (q (w 0x1aec1ee83ea83a3 0x1f2c3dd82e98a22 0x183c3e187890f72 0x1f0425787c70f9e) (w 0x171c48f845d14d6 0x74406881770c1e 0xf5e215891e8643 0x7460e881050642)) (q (w 0xba452d861b1135 0x1ee43dd832186ca 0x13543e387c30f12 0x1f044b2860f0b86) (w 0x1f2c0bb87cf0f7a 0x34430785c714d6 0x1b0c36e87ca87b7 0x1eec1b287c112ca))) (q (q (w 0x173c21784a3072a 0x1f3c082860f07b6 0x1efc06887c702ee 0x3d2068c7bd03a2) (w 0x34608280d107ae 0x1e243dc83210f95 0x1f1c2e184d50f86 0x134444b86d881eb)) (q (w 0x56c28785b909ea 0x1f1c3e289530b46 0x8fc05b87b283a3 0x8b41fb8167140a) (w 0xf543b481d10466 0x1f044b280f51372 0x1f143c587bb06ca 0x18c431587cf0f8e))))) (q (q (q (q (w 0x170c26a85c70f7a 0x3b40bb80d10c1e 0x13541ca8554816f 0xd9430783210d86) (w 0x16b400c89c281eb 0x173c20a83550c1e 0x663dd83650bbe 0x283408781d70b71)) (q (w 0x155c2aa8395093e 0x43e3b486310c56 0x13540e88233118d 0x643df8769021e) (w 0x3d43e589b907aa 0x1e243dc87bb06ca 0x1f1c3e287c30f16 0x1f044b286310c56))) (q (q (w 0x173c2ef8431085e 0x1f3c06887bd016e 0x5dc30780ed020a 0xfdc0ad89528033) (w 0x1cca05bc7c50b72 0xc5c23887b30dee 0x1ee43e582e9128e 0x1f1c3b487c30f12)) (q (w 0xb9c19d40f5895e 0x254c31082a3021f 0x1b4411a87b30e4e 0x133c3678947062e) (w 0x3d44dc80b707aa 0x29642e785bb095e 0x1da43dd87bf0d4a 0x18c400c84c70f82)))) (q (q (q (w 0x5dc3e780d10c56 0x183c3e2810506aa 0x7540df401981da 0x143c2f640b78596) (w 0x3463e7828d12ca 0x29b407ac097001d 0x1c3406884c708aa 0xeac43a869f0e56)) (q (w 0x1f2c1ca878b0f76 0x16c3e2868b06ba 0xb2431c8594820b 0x1c44389867d0c66) (w 0x3c3da8a6d01a2 0x27ac070809b05ae 0x8dc2e781a70f16 0x170c2ed842b0b9a))) (q (q (w 0x169c1ea84d082ef 0x1c4c0e986cb0d0e 0x1da4291871102ce 0x131c146896501a2) (w 0x1f141d581770c56 0x1e2c02d80b704d2 0xd5421585db020a 0x17342e185cf0f82)) (q (w 0x3b426e8555124e 0x41600c85830c1e 0x24426581151425 0xdcc00786bd0136) (w 0x1cac363870d01a2 0x1a2c1ae88750d3e 0xf743e2878b0f9e 0x1152068c7bb0f96)))))) (q (q (q (q (q (w 0x141414689b501ea 0x34431985f70bea 0x173405b85c30b9e 0xcec53440d18f16) (w 0x149c2fe816703a6 0x3d613487c50f16 0x3c4f382490301 0x141414680310886)) (q (w 0x18ac51380f50a06 0x173402d80b70b86 0x1f14082878b124e 0x183c07684dd0aaa) (w 0x289a05bc0190b06 0x1efc05b80d114aa 0xd6c1d183bd0782 0xe543e287c1020a))) (q (q (w 0x13742c1855500b6 0x3b43078019124e 0x2de0b484f68033 0x346142802d0505) (w 0xb9407ac0590755 0xa9c30441058ab2 0x246048895082ef 0x9420e8c15109bd)) (q (w 0x52c0c04251829e 0xb2627885e48303 0x93a174c15109c5 0x5340df424f829e) (w 0x70e0a681c2837f 0x61a0e0c14d0381 0x13c42f141878296 0x9360a7824c8643)))) (q (q (q (w 0x179a1ebc4f11171 0x13b429743db89e2 0xfde276853087d7 0x15ea221c4ed0a69) (w 0x13bc2ba44df89de 0x14be277857689c7 0x230a298c4ed0a65 0x53c4aa4533829e)) (q (w 0x153e26389b08a6b 0x265a0c1c14b0305 0x5444eb4575829a 0x15ee30789268aef) (w 0x241a2cac42f13b1 0xd141d045b9862a 0x51e0a382388743 0x15aa0a1c14302d5))) (q (q (w 0xd1c1ff416b89d2 0xd1e1a383fc8473 0xdb20d4c1450351 0xd0c1b5436d8686) (w 0xff60a484d886d7 0x292a0a4c14909b5 0x18444f543ff817e 0x136e192890289b3)) (q (w 0x258a1cfc345073d 0x55c487456b82a2 0x178e2328a528b77 0x22f2c0070c49) (w 0x191400045e78c86 0x632080008bef 0x54a024c6530091 0x19840a945fd8cbe))))) (q (q (q (q (w 0x189633181528c37 0x54a320c66502a5 0x1a241a741538cce 0xd3e346834e8c87) (w 0x107e39086ad083d 0x1962024c6d10091 0x1a1432d46458d0a 0x196638c86d28ca7)) (q (w 0x232dc7190cd9 0x1c6c30d40018e36 0x190e38d86428c37 0x97a312c70b0c49) (w 0x1bc4320425f8e16 0xd3e378834e8c83 0x179a32fc6c50d35 0x1b1435945e78d8a))) (q (q (w 0x195634086548cc3 0x17da331c6810ce5 0x52c00745f78d02 0x5660ac800e8297) (w 0x3a0a8c151001d 0x53400741418282 0x53e0a7800e829b 0x3a0abc157001d)) (q (w 0x1e9400746658f32 0x19b63b3800e8ccf 0x3a339c7a9001d 0x1eb4007467d8f5e) (w 0x1a163a6800e8d03 0x3a343c7b1001d 0x1c0b3400f8f56 0x2e0058166800f)))) (q (q (q (w 0xff2006c00d02cd 0xd240a441678692 0x59e27281668293 0xba20a4c4e50291) (w 0x13ac2bb42e989d6 0xff627885948693 0x1792272c0570ad5 0x5fc126456b89de)) (q (w 0x53c1b9840c8aef 0x24bc3504595813e 0x56c29885a88bcb 0x1a264dc857903be) (w 0xc3c3db82a70f65 0x2c003814e8d1b 0xdfe1bf88e08d1f 0x146628b851911c1))) (q (q (w 0x70234dc0570381 0x27417282e103aa 0x179c33c469f8012 0x17c447384368cf3) (w 0x1ab647883d28d43 0x1732359c42313d1 0x18ca35dc5c5084a 0x25e44ff46bd8afe)) (q (w 0x1b1646e84908d87 0xbac25980e90c46 0x1b3e180833e81d3 0x1b4628e851b11c1) (w 0x1032369c4b31415 0x27c20646d98132 0x1b86370861e8dbb 0x2532377c5cf142d))))))) (q (q (q (q (q (q (w 0x1bc6005800d000e 0x124a37bc3e90b8d 0x3144a646f981c2 0xdcc4a646fb8186) (w 0x1c4647e86208e17 0x1b6a389c2a50e65 0x157c30e471991fa 0x1c7e46e848e8e37)) (q (w 0x1c862478931086d 0x1cae1fa8467015e 0x1bc2059c0b30d41 0x1a863e282b1056e) (w 0x15843e486170f69 0x1d36310861d05d6 0x12342d785390c39 0x234c1e9453991fa))) (q (q (w 0x1ed445a868c8ecf 0x163445183cc8d1b 0x15740ec84de8f17 0x1e96014814a8f33) (w 0x17c2059c28f0165 0x12cc17686498c92 0x26242d747a98ba2 0x224c4b789fe8f57)) (q (w 0x25323d6c5d109ae 0x67453947af812a 0x15a42b388e08f63 0x8ac17b833e8f6f) (w 0x225e2b0858c912b 0x13d245cc5cf0c11 0x12cc24748c386ca 0x1afa46ec0e3118f)))) (q (q (q (w 0xa9450348f18e06 0x241e1ae845a9207 0x1a2a378c7c50de1 0x13742c181bd0e16) (w 0x102407687c50af6 0xe54246457b8032 0x13742c183e90aaa 0x158430e470b8032)) (q (w 0x114404c8410921f 0x1bb40b5492588b2 0x1bb60b385b082d7 0x168a493c3510d49) (w 0x2212496c5a70716 0x249c38548858b06 0x1224307858309ba 0x18e411a85a88e17))) (q (q (w 0x24c626e8554924f 0x542fb49458b06 0x1aac1e883cd0086 0x10d421c80890472) (w 0xd6c20180188113 0x8bc37842398f8a 0x16bc04583468d57 0xe8c2aa408b8b62)) (q (w 0xbfc00543478ada 0xf3402183a092a3 0xec429d495587a2 0x232426649638772) (w 0x243a4b7c62112cb 0xea4253490f8ba2 0xea4254499781f6 0x239421b49b181f6))))) (q (q (q (q (w 0x14341c28504936b 0xa2c4d3850a9373 0x5fc4ed8283005e 0x1c2426649a7848e) (w 0x1da425c88a08e13 0xb8a4e1c0f70e9e 0x10324ebc1bd01e6 0x10d24ecc3ab0012)) (q (w 0x27c34f49e986ca 0x27ae17386208d3f 0x15744e781b309bd 0xbdc0d982e2939f) (w 0xf642b3858c93df 0x8dc1f485b287b3 0x27e61d684a693ef 0x1f1a504c2470505))) (q (q (w 0x12dc3484a0d8b06 0x28862e786069427 0x1a664aa86991209 0xcea451c8a30b21) (w 0x133a514c2a70c6e 0x12e41758a2b946a 0x140c0188180945b 0x98c1284a358a0a)) (q (w 0x18ca51bc289050e 0x2d421d4a398b06 0x18541a340b587f2 0x11e423a835a868f) (w 0x12d422f84ca947b 0x140c1c1828c88bf 0x120423f835a947f 0xe5e31a839688ff)))) (q (q (q (w 0x21da522c2b90681 0xcf21e1c4290786 0x12e451548778276 0x1a6034807e9457) (w 0x1a72523c2850f65 0x1b4037869d8bee 0xd9405a83d112aa 0x17f432d81a880db)) (q (w 0x2d6122828880df 0x192c30e89cb0b19 0x196e36488fd0d9a 0xb824e5c2a10c11) (w 0xb22525c2fb0476 0xaac3064a5384e2 0x5741644a598a4e 0x193252ec3f714b7))) (q (q (w 0x18ca326c72707aa 0x236c2484a678c2e 0xfd44f44a69899a 0x28fc21f801893d3) (w 0x221426e85830706 0x29ae1ea85a6887f 0x28d24e5c5dd1395 0xefc2514a6d93ce)) (q (w 0x91c1704a6f878e 0x1f2c1ee895494e3 0x155436a857d0cbe 0x227427a84d50292) (w 0xd9421a86b511a6 0xebc1d189450f8e 0x64076823907d2 0x1efc30885ad0a6e)))))) (q (q (q (q (q (w 0xebe1ee88968473 0xd341f7869d0741 0x22421a8043002a 0x24a4472887507a2) (w 0xf7426586950d8e 0x170c36e85c4802b 0x22624c855a8087 0x28921a6c2f70675)) (q (w 0x19642fe43a1848e 0x12660ce83f687df 0xe7c34b834b06d9 0x6c02280870bee) (w 0x10dc21a848d091e 0xdb60ec81be8697 0xe7e295851f0309 0xd2a2fbc27105c1))) (q (q (w 0x1744310434b87ea 0x1a5644684cc8cbf 0xcf2349c6430d25 0x30c22a4697854e) (w 0x3e4255469d8812 0x173c4f546dd8816 0x225e2108018911b 0x120a4aac2310de1)) (q (w 0x173c2e34483912e 0x27ae12582e4912f 0x91c2e383d70509 0xb8444685c694e7) (w 0x163426184d0911b 0x29e6210841094ef 0x146c37ec6fd09a1 0x130c2c94a7b87c2)))) (q (q (q (w 0x29fe1fa84368987 0xa0a53aca750bdd 0x1a9c3744a81846e 0x1eae3d586b08d4f) (w 0x294a4aac22b12a9 0xbd449f4a83885e 0x6740ed8a858de2 0x180c543c341067a)) (q (w 0x1f2430b893e9513 0x1344366864b075e 0x1d3a545c12107ba 0x2a2c3dd4a8d8276) (w 0x2a2e287845d0f96 0x2a3e30d86750429 0x73c3c487c30ba6 0x73e325858d0b26))) (q (q (w 0x110450a80e108c1 0xe7400c87bd07d2 0x12bc31081cf0f9a 0xc6c3c487b90f86) (w 0xf6436488fd071e 0x1b3432583af0f92 0x143c22e812109a2 0xbe449f446187ba)) (q (w 0x8e420287bc9523 0x18840e787cd0032 0x1efc548874f0972 0xfdc173818908c2) (w 0x83c2c1833b0f8e 0x23f41d785930f92 0x134436686c90c96 0x117418d87cb07ba))))) (q (q (q (q (w 0x484301838f0a1e 0x2902230ca8b0c66 0x11843dd4a418972 0x1bc2230c7c11512) (w 0x73a544c34d05ea 0xc6c49f8a890312 0x2a443a784b90c42 0xcec17386c911fa)) (q (w 0x1b343258593041e 0xf74543812109a2 0xe743de41cf8a1e 0x64385843d0f8e) (w 0x1ee43e181cf0f9a 0x1b1c46c838f0f12 0x157c1d787c907b2 0x2a443a784b90b1a))) (q (q (w 0x192c2c9820f0676 0xf7409084d10d9a 0x180c543850f0f76 0x1b43e341cf88ba) (w 0x8e454487cd0a4e 0x131c3de8769127e 0x83c19d81cf0f7e 0xebc1ec85930f92)) (q (w 0x1b3449488e50c96 0x1eec1ee84d10d8e 0xe3c28787890f72 0x11743018a870242) (w 0x73e52b87cc80db 0x1f043e5806d08c1 0x1f342bd848280db 0x18842b085d10f92)))) (q (q (q (w 0x133436488fd0c46 0x2a443a783030972 0xd0419d812105ce 0x5740ad819d0342) (w 0x1f2c3e783eb0886 0x1b41c7845d0f82 0x28e42e7874c80db 0x29420f42398c0e)) (q (w 0x173c12987b707e2 0x11d439986070592 0x1f0c4f487bd08fa 0x1f3422e87890f72) (w 0x16e42208a46814b 0x181c16484a304d2 0x1f1451e84750746 0xfb434c439d8c2a))) (q (q (w 0xe743de8365086a 0x145428980a50f7e 0x1ee43e182390f8e 0x1f242b388fd08ba) (w 0xf7425c87cd0ac2 0xe7621582c8814b 0x24a436480a51519 0x16442c986c711ca)) (q (w 0x48426886cd0c96 0xcec107845d067a 0x244a052c7cb07ba 0xf66307893f14ae) (w 0x295c18b82830f65 0x1bc40c983eb8ed2 0x107e2ee83d987b2 0x15843e480a50c0e)))))))) (q (q (q (q (q (q (w 0x1344366864b0b22 0x11743e587bb07ba 0xcf4090833b041e 0x1186510874c814b) (w 0x6f43d986fb0509 0x12143b4893f062e 0x181c3788269027a 0xef4270855b03a6)) (q (w 0x1314230823906a2 0xcec3e588770e9e 0x296c21484ad067a 0x1f24303841f0852) (w 0x23f42c8855f0ac2 0x134436686c90c96 0x4843dd80a507ba 0x1f2c19d833d041e))) (q (q (w 0x296036845d0f82 0x1aaa11cc2710c0d 0x25ba1dec34103b6 0x2a443a7841f8972) (w 0xef4230c2e70242 0x8e430385cf077b 0x1b422e87c1014a 0x120e1538908814b)) (q (w 0x25406440a5814a 0xa1422284c5805a 0x1da418b87b30506 0x18bc13482e1027a) (w 0xb241ec833a8a2b 0x188417587b50a2a 0x12e426686c911fa 0xcf409088770e9e)))) (q (q (q (w 0x181c21585cf08ba 0x8e611c83bc87b3 0x181c2e7845d07b2 0x12e44b2861c877b) (w 0xcf443b81210e9e 0x8e430385cf08ba 0x173c1de87c90ac2 0x120c22e87cb0c0e)) (q (w 0x29603687c1014a 0x1d344498a0d0c65 0x1b2436588fd1102 0x4ec3a784b9099a) (w 0x130c26842398242 0x1eec3e383dd0a22 0x8e42e887cd087e 0x238211cc12108ba))) (q (q (w 0xf8428e85d505e2 0x163c30e862307be 0x1b2432588fd0b22 0x12e412984cd0d9a) (w 0x4ec114874f0de2 0x1e243dc87c3045e 0x1f221dec121041e 0x83c1de85610472)) (q (w 0x11743e0833b067a 0x8bc54243d98f9e 0x2a443a744c383b6 0x130c1a045158972) (w 0x1b5c0a484f48af7 0x6343db864706c2 0x162c3dd87c70be6 0x1ee43e18239087e))))) (q (q (q (q (w 0x15a43e6845d0f12 0x220431185610f92 0x1b24365887911fa 0x175425c84cd0d8e) (w 0x11843a785d10bae 0xb9c2bd81211522 0x1f3c22e87c107b2 0xfcc13b81468473)) (q (w 0x19dc0b385af0b62 0x1edc32385fd0dae 0xbbc175851d04ef 0x18842f688930be2) (w 0x1b2c4bb88fd1102 0x12e426686c70d92 0x174453d813b0e9e 0x4843c487b90f86))) (q (q (w 0x1cca1ecc5690ac2 0x1edc14c83f3827a 0x164c2eb85d507c2 0x1f1c28888930be6) (w 0x1b2c3258881087e 0x1d3c25c84cd0d9a 0x1f241ec87cd0276 0x83c09083bd0ac2)) (q (w 0x1ee43e1833b067a 0x16e622e87cb0f12 0x17140b484d509ed 0x144433bca5707d6) (w 0x15843e4843f0f8e 0x1b2443c88fd0c46 0x12e43e684cd0d8e 0x11843a785cf0ba2)))) (q (q (q (w 0x130c1a081211522 0x8e431785b905ce 0x1f3c22e87c10f96 0xa7411486f08473) (w 0x1da40cd83170f66 0x9cc26644c3867e 0x16e63078a3884e7 0x192c355ca1b0b25)) (q (w 0xc3c15187b28daf 0xbe418087b50de2 0x1744324430f84d6 0x17543db8a1c8e17) (w 0x17c428e851b0bae 0x1b2c32588810be6 0x1e243dc87c30d9a 0x188c2c585f28e9b))) (q (q (w 0x1b2c47e88810e9a 0x12e42ec858b8d92 0xa2c173830f0e9e 0x188c0e68a8e861f) (w 0x175c2ea87b70e9a 0x17cc2f8851d0a36 0x1b2436588fd1102 0x4ec3a784b90bb2)) (q (w 0x8e4145830f0986 0x1f0c03680a50f9e 0xc6c3e587890f72 0x110a052c45d0f82) (w 0x16c211cc38f033a 0x19fc0b382f30586 0x96c2fe86410cb2 0x243c30e86210ad2)))))) (q (q (q (q (q (w 0x1b2447e86c712ee 0x27dc17041678ba2 0x189c31580f7094a 0x12bc3df893f05e7) (w 0x224c0c88167095a 0x1f0c2e885f10bda 0x1b1c4bb81030f12 0x25320b3c6cb1102)) (q (w 0x3bc1d0830f934e 0x245417081930f66 0x24fc52b83eb062e 0x17f631486270ed2) (w 0x1f1c2b0843f0f91 0x11743e588930c3a 0x17543db443f8f9e 0x17f43e646418bae))) (q (q (w 0x1f04365888102ce 0x25322fec7cf08ba 0x257c48a8283005a 0x1ecc399823b050a) (w 0x8a418b812b0de2 0x13343b4893f045e 0x11ec207467f8672 0x8ec122835b0152)) (q (w 0xb8408884210782 0x1ecc25384a50226 0x1da449f83171386 0xb82054c45d0f8a) (w 0x24fc05489c314ae 0x12b425787bf0153 0x1f0418d85fd0cfe 0x18dc313862b08ba)))) (q (q (q (w 0x146c13b41118672 0xbc417782eb0a3a 0x18742f885ed1126 0x25dc2e88621121e) (w 0x220436488fd0d8e 0x13741d041138d96 0x64c3d981d30382 0xc5c48a82df0b8a)) (q (w 0x1da449f8a5707d6 0x1f3421f85cf0c4e 0x1b2c47e88810226 0x1e243dc87c30d92) (w 0x8e43e7845d0f96 0x1d3c25c82730972 0x1f043e583390222 0x446052863708ba))) (q (q (w 0x1edc32c82550dd9 0x12dc28d8561120a 0x17b4449861f096a 0x25dc2e886210be2) (w 0x220436488fd0d8e 0x33c24342398d96 0x19ec2f984210536 0x186c1bc851b0032)) (q (w 0x15842b486410f92 0x23f431086230bae 0x1f3436588810d92 0x1f0422e87cf0472) (w 0x663e187b90f12 0xbdc00c81890de1 0x1da449f831705ea 0x1d3c25c82e70636))))) (q (q (q (q (w 0x18dc3e087cb1522 0x145422e85d88033 0x1f043e581110032 0xf6430e4019814a) (w 0x1bec06441118ba2 0xb84142802d01de 0x1ecc52b83eb122a 0x4e43b4893f062e)) (q (w 0x131211cc32f0c4e 0x1ecc14280d70df6 0xfac18b891505c2 0x189c3b4893f14ae) (w 0x147414c85f284ab 0x44412a87cc84e7 0x1f3c22e87c10f96 0x29400c832f0c6e))) (q (q (w 0xbca12ac6c911fa 0x8e449f87cd0ba2 0x12bc25c87bf0e9e 0x1b1c4bb8255095a) (w 0xcbc31b87cf0f82 0x2a3211cc0a50032 0x8e426682558972 0x11743e080190242)) (q (w 0x1ecc04e830e8033 0xc5c48a82e10b8e 0x189c3b4893f14ae 0x1f1c3e682398c52) (w 0x17c428885cf0ba2 0x1f2c36588810be6 0x1eca13bc7cf08ba 0xa6e18b812b0e26)))) (q (q (w 0x11743e582770bb1 0x9de194828b0c6e 0x14442e782390f8d 0x22043e685f30be2) (w 0x12e43a786cb02ce 0x59c22e80a882cf 0x12bc25c87bf0e9e 0xcd41948277095a)) (w 0x18dc3e780190516 0x1174052862b0c4e 0x663e0831b0f96 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(10,1271296301560332348942882221340195510901293090),(12,1080983220533968942),(15,62871522110316105037971596),(33,75566866831521262576779476),(36,129660024460957366941220875),(52,515044718053547159299053142152),(54,77380107941949670908346414),(55,2028384577127457100133599765872650),(68,619041354937035050240877871259),(69,916177787583101432530488442964),(72,116560246309013),(89,36574286084332234618626073),(90,842273746773524627),(91,1612380482799722594),(104,101167352135815),(116,486438792501616669),(118,8966185102140568354862),(120,707150362641645626),(122,119860459298971),(127,539802914745270831757384581259),(128,125903880405126),(130,5071191731706911755872311105175722),(135,1153027619828400189),(136,517261268874762699862053057296532299776046),(137,58654639770331819623806554943829327901),(139,869295345343209638),(160,80273610948643),(161,10846928735012546469894),(163,11289668611578937106450),(164,194621209395299),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(181,14610325769466728251436),(187,9445854496201421365431),(192,819750800968704134),(193,1035929631336022183),(194,1035923583082487942),(195,1035927981128999046),(207,13097638698481107927106),(212,10994520702001000833034),(223,837765199746654346),(224,1053937981860438154),(225,1053944578930204810),(231,98417968562222),(232,15705358563),(264,13577348635934796931113),(286,828762948898046099),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(298,7121226927304245747758),(303,14647165200672710262850),(313,13872496541112807530521),(326,8781695141208057888968),(333,58337496875392794777362463),(345,202867680837724),(354,4280153591239116816464),(356,134706416484532),(372,16242262243),(377,7505127921030311341810215338016883),(400,136355885498548),(419,8892402629447102718157),(420,16040878255),(421,3858494444733548274697426573460796666391576610),(422,9445602263284059603117),(423,14794739153262386675778),(437,12027664488512367419398),(438,1067455377946534026),(447,16617155289764583561958767352223170594),(459,1126036812215443678),(462,134706416525492),(463,9187564044322335940742),(464,73450729886136926427529384),(471,13577312603838975057999),(477,1026940026280878283),(478,32071215815662739179642240457660629038),(481,125359158403281),(491,136355885252793),(493,136355885252788),(501,1094475876199088174),(503,13097638680886774136866),(505,869290396399026200),(507,1080992019110232232),(510,136355885326525),(511,100616656593031),(527,4280081522647009329181),(545,1117024664621220008),(559,1585320400987529296),(560,477901983329325658308682121262),(571,8855486620552901755047),(575,1121521666105114777),(577,1121502422503899182),(588,1080992019110232241),(607,34156139369260889183813712),(608,14832844956),(609,77378373745327165517594670),(620,8966135555399117086874),(621,69823878667341090608521391),(623,131957301805228),(624,16242229475),(625,131957302051020),(626,619043168436489976471998390411),(650,7121294488445481885742),(652,20106703344301110340738612848971055138),(663,131957302050988),(664,1117020816129196200),(665,837771247731761298),(666,1130538209128112274),(668,8458680984928181307452740560707666),(673,13208413754460270772294),(675,75566055066686831132631179),(679,1094495120404332698),(693,589331096078066865362450088071),(698,1053944579265749130),(699,69822329082286605218234503),(700,130307833036972),(701,77378373749830215389151278),(709,58655714752896093523083123004277194798),(714,69823509818040105039192202),(720,29319698112943135964528654),(732,1153055111042097374),(733,5071191717198030884435351511081094),(753,29319661219450040407744537),(754,2842959),(755,14942159955973048975366),(763,9224475521579966939290),(781,14499591230488700059682),(786,14647165183078376472610),(798,14351864145614343323654),(799,1860046026913366058),(800,2454461274167221145002836253540386),(801,14499591248083033849922),(802,3547417),(803,15089887040847405711394),(804,4464634533977927417912),(805,3481969),(806,1715986363503575072),(807,3547423),(808,190772515930172),(809,3547421),(810,3350797),(813,874063048175385198702487109712),(814,8781708627814261244046),(815,1711434386572542012),(816,14942313105852063088706),(817,3350827),(818,80273610948675),(819,80273610948709),(820,8781438402490166108299),(822,80273610948638),(825,1035908187906162790),(827,7261721681880381644780763949621294),(828,11326598117525976858630),(830,1089951383434608754),(832,1080944184179867760),(833,3547457),(834,702641815480746012),(835,1116972981198831736),(836,42540326499458052203119507553214103752),(837,614090803816416130059610947782),(838,1121498574213201966),(839,8412526043962317013138),(840,15052993570294320398402),(841,12064621030353373036610),(842,1697910392007360544),(843,9445854468161995727008),(844,454634856505781752285016908601761049657410),(845,1053937981860438171),(846,8966117537701804040339),(847,9224425995178608017555),(848,9187347845151943131182),(850,75566645439072129009795276),(851,2974031),(853,111227595380447474004394030),(854,1544778107864006670),(855,3514715),(857,1126033512673812693),(859,3514711),(861,1126033512673747122),(862,1153058959735447774),(865,1715933587616579658),(866,1715922041670549530),(871,9445602257236007321757),(872,20106865608529699711243525526577840162),(873,12765628834200219279389),(875,128454788309955939743957038),(876,981902380739747991),(878,75566829843453673618235539),(880,202867680837692),(881,3416427),(883,3481963),(887,9224466535821591634037),(888,810743601982406702),(891,1126034063570124883),(892,1558330689328922698),(893,7932924206094562181166),(894,36574286156395326617550880),(895,1860050425496748114),(896,3039591),(897,3449203),(900,29319845722928921511723030),(901,4464630030378300047416),(904,229255959773244),(908,3121511),(909,208923115028572),(911,1715922041670615066),(912,27808651554922487624187926),(917,299616249518986732073845473305),(920,684627416971264024),(930,8486186884278854115352),(934,7160121429796886416389781617770542),(947,1914073277308387342),(965,34156139369251542462447686),(967,58337644485418162743328814),(969,837749804301860922),(971,864771402066083904),(972,619042563973584676605262397642),(973,80273610948686),(974,963869287847886934),(976,981864992377716826),(977,80273610948704),(978,91819019985034),(979,3449175),(980,36574249204355434696605725),(981,1544798451580813394),(982,36574249303445074409619530),(983,6420165078615556407342),(984,1153049610664878240),(987,2292182186367447838471540521107490),(1082,12322934001327489499206),(1084,3383655),(1085,1117019159009239136),(1086,1117024659184681049),(1087,36574286156398625823326246),(1088,3449209),(1089,1697919188905623600),(1090,1094503917638443206),(1091,1026940026482163865),(1092,12215238721),(1093,1544788004676763680),(1094,940909996686678401807627272284),(1095,299615645461932312132019552281),(1096,36574286124865180886564896),(1097,13872496542763753201752),(1098,9445818439364909572256),(1099,1126033511599718517),(1100,3088743),(1101,36574286196931022469922886),(1102,3481959),(1103,1914086473058533414),(1104,12986944727638819987485),(1105,1508768004824498224),(1106,1094475876802961555),(1107,1094477526137757846),(1108,828762948495417479),(1109,1058439924568932382),(1110,105564793733179),(1111,12886392896),(1112,77681232407508537905455168),(1113,9482666894264565645481),(1114,12483674177),(1115,1094477525801844870),(1116,1153058408301527157),(1117,9261351020069498773677),(1118,34156139369264188121284678),(1119,36574175489444981777039408),(1120,619041959436878853357566247051),(1121,13208337187768711700559),(1122,8781695141208057634991),(1123,1558295504352419866),(1124,3121505),(1125,1715924790516776992),(1126,963850593868234838),(1127,3121523),(1128,3514721),(1129,3481935),(1130,9445818439364708212896),(1131,12482699294),(1132,3383643),(1133,2892123),(1134,1558295504352436253),(1135,77378373736319416909693084),(1137,8781690611216795689130),(1138,3383639),(1139,3088727),(1140,1697905443869343766),(1141,36574286084332233813327894),(1142,1572923),(1143,819735405792378934),(1144,3039579),(1145,8781442908839042203787),(1146,9445602263833211412640),(1147,136345415245854),(1148,1117010367546597430),(1149,2892119),(1150,3416445),(1151,77380440028378443594170535),(1152,64684652643872754857623598),(1153,9445602263833748152473),(1154,14315123807345938333762),(1155,999917328870326343),(1156,12215238702),(1157,1490991),(1158,1491118),(1159,14020070494803673833564),(1160,12214345758),(1161,77380476696670666726195373),(1162,1157528470878044299),(1163,824241204979908742),(1164,8781708627814328426662),(1165,105564793733175),(1166,8781713157803979792559),(1167,8486502191785355919560),(1168,9445818439364976771247),(1169,1855549574648365112),(1170,73148203422957272563351750),(1171,1085498367650955457),(1172,3383631),(1173,2892111),(1174,9445818464107209760944),(1175,3416411),(1176,75566829915520615719952586),(1177,1130506316646342686),(1178,2941271),(1179,31435871735624143372337174),(1180,1044962120432017583),(1181,8781690611216728539278),(1182,12483674158),(1183,1523886),(1184,1094475326777933854),(1185,9261130318940826394688),(1186,9224466541322371391690),(1187,1573038),(1188,13208413754460270542886),(1189,8228094636420488282251),(1190,783706608773414958),(1191,1089999759597133854),(1192,68915893012521213693763723),(1193,5192910949640875522083311016345768),(1194,8892199937224012578862),(1195,8781519474430888452238),(1196,9224241334399477915818),(1197,140754200338616),(1198,842274297670189203),(1199,842274297670213779),(1200,9445818464105934692528),(1201,1630361895557636173),(1202,1715924790516842528),(1203,119857237196893),(1204,9224444022772263788717),(1205,131957301846188),(1206,3383659),(1207,4280081524847911862304),(1208,1116994424628682904),(1209,792727553399939208),(1210,34156139382775536759210026),(1211,3383667),(1212,3121515),(1213,3039601),(1214,1855549573910167608),(1215,1126002723596443802),(1216,3121529),(1217,2028448957264014187361744988487686),(1218,2028404384168011861222355525255174),(1219,136347294523422),(1220,3416435),(1221,36574286205935472274456632),(1222,1697920838911410226),(1223,1612380482732572742),(1224,34760417784597621097512998),(1225,977380085656101010),(1226,208923651833916),(1227,75566534695549045162074251),(1228,1711431637323751453),(1229,9224444022773874122891),(1230,9224444022773874024587),(1231,75566055071195379099197587),(1232,1071960626908471438),(1233,1103514963975757970),(1234,9445602263833748308137),(1236,633897239760607875672899977280),(1237,1711429987989159996),(1238,1126002723126460459),(1239,950360688727310483),(1240,75566534686541295547539595),(1241,1657386792460615728),(1242,1860035030454779926),(1243,77379812717469548894117952),(1244,1071983720075436198),(1245,67103131512941166610530368),(1246,9150449853405299318936),(1247,1697914241036337190),(1248,77380440023883643012972756),(1250,13872496542762007986201),(1251,6973661989615506342030),(1252,8633940980853356912704),(1253,9445854495651665469621),(1254,633900564749477809754446954696),(1255,619042563973575664456728920251),(1256,69519986937908557633470598),(1257,8486326530506415587462),(1258,1153027619627073696),(1259,9224430486133851529355),(1260,8043744303020015976651),(1261,1094477526070509718),(1262,9224466514380846350490),(1263,8966194082950403145882),(1264,9224241334398806737050),(1265,8818412964777196601498),(1266,119311374540934),(1267,77380440005868694613459113),(1268,103367400792108542938767439),(1269,9224466514379973804179),(1270,1153058410180837545),(1271,9224430488882630729882),(1272,9224371956382669840538),(1273,1094498968359362743),(1274,133056142303399),(1276,619040749994482874311559561354),(1277,75566497802060897743159500),(1278,3984911101120263831612),(1279,1630365194696540234),(1280,109412682498185),(1281,109413823348873),(1282,29319698144468883111936022),(1283,9445602263833815261337),(1284,1094477526137757862),(1285,104576031414278396255133725),(1287,1126034609567867050),(1288,1153055111243350203),(1289,123314123386407214513717314),(1290,29319845736440270149648410),(1291,9224471048769685119159),(1292,13577312604388663763017),(1293,783688464079659054),(1295,106391892101985108679311392),(1297,103916399607965),(1298,8486331036855090659496),(1299,75567014405474952301674706),(1300,1121502422705299632),(1301,3984933613069609992221),(1302,3984933613069542883357),(1303,8966176068551893532811),(1304,1562802403186180128),(1305,13577312604388730871887),(1306,71939646596776408078729384),(1307,8929061901822569136274),(1308,1153058959332794590),(1309,8892402627248079052966),(1310,1121521666105204940),(1311,8781695141208057913558),(1312,3984933617467656503325),(1313,12987052816778924392473),(1314,9445854468161190232217),(1316,999917328869826631),(1317,9224214310602556022938),(1318,119861063278730),(1319,8781695141208057634985),(1320,1126036812014010561),(1321,134706416484541),(1322,1126036812215468254),(1323,133602676686894),(1324,9445854489054595702953),(1326,74055635756519731484065992),(1327,1153027619828400281),(1328,8966176068551625236614),(1329,1117010367009726510),(1330,9187550532427431993513),(1331,1153052362262954171),(1332,29319845736440269612777498),(1333,9445818464107209556049),(1334,5192913424614038344683806453579950),(1335,9224439512026951860429),(1336,9224466514930870706330),(1337,619044982009578742863510298774),(1338,1562815598936522808),(1339,34156139369260888915312672),(1340,1089990971155439762),(1342,896317493198766215),(1343,12618090910408166268950),(1344,101167352037427),(1345,134706416558269),(1348,5192774760518636673150503406075950),(1351,247607352588871974385875222562),(1352,106115557081245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1319549,get4 s1319549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1319549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2961f0851b0b25 0x1aaa054c57b0679 0x1b34325860d0a1e 0x59e1078121099a) (w 0xa1401681bd0f5d 0xfac3e482df05c2 0x1f342b08a570c26 0x59c3e78111077a)) (q (w 0x1da449f83170f66 0x48426686c911fa 0x6405487cb0676 0x19dc3e341678f82) (w 0x19041f5851b02ea 0xc5c54487b30312 0x1ee43e18769127e 0x1f2430785cf0f12))) (q (q (w 0x1f3c08887cd0ac2 0x118431185cf0c12 0x23f40b382e70656 0x133436386c910f2) (w 0x6405481210f96 0x1b5c36641118f82 0x484306850f143e 0x11c41f94167841e)) (q (w 0xcec0b382398f9e 0x9de45c862082cf 0x9dc39388d1143d 0x8e40b382e70242) (w 0x6405487cb0222 0x1f0405482550f82 0x2a611486a08033 0x44634682f70d41)))) (q (q (q (w 0x162c266829b0ed1 0x130c17381110f9e 0x145426141678516 0x24220b3c7cb02ce) (w 0x11c43998239854a 0x2a419f42778f9e 0x2a60b382770222 0x17cc088c18f151d)) (q (w 0x1d3c44081cd05de 0x162c09d86cb0e9a 0x1f2c3c487c3099a 0x1f3c090828b0636) (w 0x1f0400c80a90906 0x1f0400c80a904aa 0x11c424187ce8153 0x6411c87330152))) (q (q (w 0x137434540198f82 0xf6c0b084de8153 0xb404c814a82cf 0x82c0be81d0831f) (w 0x166c10442398372 0x6dc17142778ab2 0x15842ac87e48537 0xc3e31486270abe)) (q (w 0xb921dec5c70fd1 0xf6631383c18372 0x1faa1f0c4b10fb9 0x14743db43f388e2) (w 0x17441de443f8a36 0x2c47743bd8b9e 0x2852230c7e1001a 0x1c230447b8962))))) (q (q (q (q (w 0x10ac21085c288c3 0x130e039820a8907 0x822262c4dd0905 0x108420645158436) (w 0x82c2ba820c8a3b 0x15ee30c899e8aeb 0x29aa2c5c121067d 0x234430e84d30abe)) (q (w 0x134e387871711fa 0x25f22ecc4210db1 0x1ab44f445fd91ca 0xefc1d5465986ca) (w 0xf3a33bc55d0aae 0x1f84230467b9256 0x19fe11486ce88c3 0xcf2345c24b05c1))) (q (q (w 0x226427c468d85fe 0xe4c00f46a18be6 0x61a355c0830346 0x220444941878332) (w 0x1b3e1ee87d68d5b 0x1b5e49884dd0f31 0x28fc36cc38f06b5 0x131626e8583098a)) (q (w 0x1bb612085dd0b89 0x81a2f5c5eb0c39 0xbd4230471382e2 0x26c16f474d85ee) (w 0xad4230479985c6 0xf1c2ac47af855e 0x1ed6175874a8f67 0x21de4d589790a79)))) (q (q (q (w 0x22664e08a5d1399 0x13ec45cc7010b5d 0x11440c7845891c3 0x25c013814e9213) (w 0x25e610d89529257 0x1c042d8497d82b6 0x151e30c85468e03 0xeb421486150949)) (q (w 0x994182499f86b6 0x29e422c49a783b6 0x270e04b814e9383 0x11544e6c38306ed) (w 0x22042f749f788b6 0x287620285cc941b 0x10142e182690b99 0x12ac4f8899e943f))) (q (q (w 0x288628f8186933f 0xa1a523c5810411 0x52c1064a5b82f6 0x6640c04a5d829a) (w 0x137a0c0c5030a1a 0xdb42aa43c7878e 0xd7427d436d8aba 0x29e6373854094d7)) (q (w 0x218a4e0c9c108b5 0x1a4c1b54a7b92b6 0xe1422c43438686 0x1b8c36d436b871e) (w 0x2a162be836c8d27 0x2732543c3f70c15 0x273622d84550056 0x1432544c1e309bd)))))) (q (q (q (q (q (w 0xb8a545c0290056 0xdbc4cf4a8d8c32 0x129a4cfc45b08aa 0x2a3e2a3840f0846) (w 0x171a4c0c9810c3d 0x134c2f84a938132 0x187a269c5d108e2 0x1b643034a958ac2)) (q (w 0x1b66126853302ca 0x15162a2849b0c65 0xefe2ab83bf0ab9 0x1f4e444891b0fa5) (w 0x6e4165833b128d 0x574126819d0c06 0x170c04f838f07ee 0xf7453b48898b8a))) (q (q (w 0xc14485806c9237 0x9340ad82e31446 0x171404f83f702ba 0xe3c1ad83bf0b0a) (w 0x1b627685c30906 0xcec1df8585128d 0x27c0ae824d059a 0x222403686030b8a)) (q (w 0x120c1ad83f7033a 0x1b61c784ed0b86 0x1a3c2b881b30ab5 0xd5c1d184850576) (w 0x204215dc26306a2 0xd6c15c87e10612 0x27c29982bb090a 0x1ac06580328573)))) (q (q (q (w 0x10d435a88d307a6 0x1ef2019c45d06ca 0xcc184c7d9062a 0x1f1c18a87e28067) (w 0x1eec18a87d69113 0x16140c188890066 0x126c1d48633029e 0xce04f83e9072a)) (q (w 0x18cc2c283150f75 0xc5400c41838fae 0x12dc34c43158fa6 0x1f741ee801508be) (w 0x1e343ea87df0fce 0x239446986c7062a 0x11741b284350d6a 0x5418a87d8802b))) (q (q (w 0x18c42c288890306 0x12041c88033139e 0xaec15c83790706 0x16b429b8489080a) (w 0x181c299848307d2 0x17142e1809f00da 0x1cfc0958776802b 0xf7426584d1095e)) (q (w 0x27bc15b868e8067 0x123c07087d304c6 0x12bc01986c711b2 0x1f5c3ed87e70fba) (w 0x161418a85330fc2 0x10c23e843d0c66 0xfa40368607002a 0x11742e285c3013e))))) (q (q (q (q (w 0x27940c040158906 0x163a036c1bf0006 0x1de20c1c6cd0c96 0x12e426642b9862e) (w 0x60e48d87570306 0x60c15dc3170f05 0x1f720c1c50f0572 0x60c3eb87e71236)) (q (w 0xbc01280d90242 0x5f4105850d041e 0x1b40dd814f1516 0x9941208267022a) (w 0x180c29384850d1e 0xf242b883510a1e 0x157451f84ef0abe 0x127424a89450dae))) (q (q (w 0x160c21e80430936 0x17142e1809f0b72 0x5600a848308ba 0x14b44b0819b0c0d) (w 0x6cc277868f06b6 0x1b642aa855d0dda 0x10f402183470936 0x120c00a83970afa)) (q (w 0x562e285c3013e 0x1b62be856f0aad 0x15740c1c0f505c5 0xd6c201855703c6) (w 0x98c34781b3077e 0x27c304853313da 0x5430284ed0b8a 0xdd40c042b98b86)))) (q (q (q (w 0x10a18ac3ab0006 0x60a1bcc5c30a8a 0xae41a98379080a 0xefc2ae855703c6) (w 0x98c34785330366 0x181427689ed0c12 0x17142e1809f002a 0x60e4858a56802b)) (q (w 0x60a15cc3dd079d 0x60e2e280150b0a 0xefc2ae84a101e9 0x2a2417140f585ae) (w 0x3d41bcc3bf0aae 0x170c0c1862901eb 0x21d20c1c6130b8a 0x155c1ca855f1146))) (q (q (w 0x13e21cbc3dd0aba 0x24a443c83d103e6 0x28c424841f386ca 0xc640e7443d8962) (w 0x6a42f38670839f 0x2c003867c88bf 0x1be4170448190c2 0x120e4f9824707d2)) (q (w 0x125610e8217000d 0x128610e82170d1d 0x81c296c1d50385 0x2c00387928a67) (w 0x235c3b545458ff6 0x12442f283ce8bcf 0x5340a582068bcb 0x2a34cc00b000e))))))) (q (q (q (q (q (q (w 0x1df400346d98efa 0x1be436c866c8df3 0x1be623083170db3 0xc5c37c877d0019) (w 0x118c50a46f988c2 0x81c02887a48fa7 0x4f419f47e18412 0xabc15286f905ee)) (q (w 0xc4c3e84875856a 0x342a247d1862e 0x22263e885e68a8b 0x10f243ac2a510ea) (w 0x3433648a38736 0xc5c3be84950016 0xabc152821708c2 0x93a43ac875056a))) (q (q (w 0x93e17182dd0c26 0x21d615288751219 0x1a6246bc7990fc1 0x235c1714699801a) (w 0x1a644f6c1ab139f 0x27b43d74a238efa 0x24344448a23062e 0x189c31483330652)) (q (w 0xa9415782b510ea 0x22bc1868910855f 0x118c22a8774856b 0x1e123d7c62b08ba) (w 0x189c3d48649112e 0x1ebc3bc48758966 0x3e404e877710ea 0x9f413c82e50fc2)))) (q (q (q (w 0xbf40ea874b040e 0xa2c511869905ce 0x1db4154829f128e 0xad4156878711da) (w 0x189c157876f0efa 0x76c2dd48758c52 0x10422ddc005001a 0x21d2457c4970846)) (q (w 0x1b6415789470432 0x189c31488750b76 0xad4154829f128e 0x1df415788ed0eda) (w 0x1df400686d88b77 0x27f243ac2190db3 0xe6c17687751266 0x1d2c4e685610966))) (q (q (w 0x3bc04e87810eee 0xb7431786170c32 0x1b640d582091446 0x261c43f49118ee6) (w 0x185c3098785129e 0x1b144d5487f8f0e 0xd5453949cd8736 0x1e042ab810509c2)) (q (w 0x2743bb84b3139a 0x21fc17280e101f2 0xb9c17e81e30e96 0x1c43b9866d1222) (w 0x5a410487870a22 0x81c0bd877f02f2 0x123a082c6d90356 0x115446c87751266))))) (q (q (q (q (w 0xbb430f845d0e3a 0x1d2c4c387a90966 0x3bc04e87850eee 0x184c30c80e10fc2) (w 0x78c51182dd0c5e 0x4143c189530abe 0x81c0bd827d04f2 0x1df43c3828b10ea)) (q (w 0x4163b686d90356 0x261c3d4c98d0bdd 0x8dc1238785129e 0x26042f7498d8f0e) (w 0x261c2e287849303 0xb7c17389810b9e 0x14443c08561131a 0x1dfc3c189ed8f0e))) (q (q (w 0x16142c385810692 0x1b640d581050c5a 0xa2c3b6876f0b76 0xab414f894711da) (w 0x41615782b50552 0x8dc14480c11015 0x13d42d8816906ca 0x1e5a2ddc4d709ee)) (q (w 0x6ac0db809d000e 0x27cc12382df05c2 0x202440a85bb1032 0x16ee40885850692) (w 0x1c4fec00d0f2d 0x28c640881ab036e 0x77c2d885571391 0x25dc2dd87e109c2)))) (q (q (q (w 0x14442f7870d10f2 0x1a3c11b82e309e6 0x91c40c88110f32 0x22f22ddca3105be) (w 0x2c4fe48bd86ca 0x1f824e4c811000e 0x1f824fec5810436 0x16ec40985870432)) (q (w 0x20642e889fd102e 0xa2c16f82e3048e 0x1fb451882ad1036 0xaa44e4894711da) (w 0xc3415782b5053e 0x2fc14445bb820a 0x14445064a3f82f2 0x5ec30e88130e46))) (q (q (w 0x1443aa820d0966 0xb6c51f879701e6 0x174430c880d0c5a 0x20542b086131032) (w 0x8641034a0d8c2e 0x283416e8279147f 0x28c4156881b0516 0xa7c15489c9128e)) (q (w 0x1fb42dd862d056a 0x41418682af11da 0x81c13c82dc941b 0x205c10d89fd14af) (w 0x28c42dd862d141a 0x27244a388ed0fda 0xa7c1548105061a 0x26ea2ddc2af056a)))))) (q (q (q (q (q (w 0x237427d83f506ba 0x26ee18688d910f2 0x187440b855f12f1 0x135c4dd871d121e) (w 0x5ec2e884b31026 0x2064406875502d2 0x2740778289102a 0x18b430b86130c32)) (q (w 0x1e6416e862f0c4e 0x20442dd80bb048a 0x1fb451882ad1036 0xaa44e4894711da) (w 0xc3415782b5053e 0x14444c045bb820a 0x254c40b89798ac2 0x20640bd85d11026))) (q (q (w 0x185c3098207102a 0x206c40886270c5a 0x1b1c45888a0941b 0x20344dd880f0966) (w 0x25f407c809d0c56 0x25e440b858113fa 0x206c40885d109ae 0xf5a450c30d1026)) (q (w 0x2064458c5c50d76 0xa2c29b81d11142 0x1882450c2e5061a 0x1b1625985cf0d8a) (w 0x3e404e880d0b8e 0x155c3f0839509c2 0x228440a8585123a 0x9f413c82e501c2)))) (q (q (q (w 0x2286186816902f6 0x173c2e88a171031 0x2054409881712f2 0x16142c385810692) (w 0x1d5450688a1040e 0xb9c0ed82fd03c6 0x206c51889c90b76 0xaa4082830d0fda)) (q (w 0x251c15a829f055a 0x416157828b11da 0x15e2156c581040d 0xabe2d185a9078a) (w 0x23822ddc4af1399 0x17c2450c36507ea 0x27c25546958d2a 0x22b645687ec9377))) (q (q (w 0x202a506c9b906e9 0xb7a539c81306ca 0x6541034a7784d6 0xfd43e94a898336) (w 0x227e44f86c08fa7 0x2a5e10681af0ae9 0xb8a4bec58112f9 0x141a54cc1ab1342)) (q (w 0xba423087e30342 0x6ac10081fd06ca 0x101c17287d90372 0xe5425586dd013e) (w 0x1ac1e883cf06ba 0x29da100c61912fe 0x654102446184c6 0x4c43a945078336))))) (q (q (q (q (w 0xd242e246dd8e6e 0x11c439f47d98c5a 0x22d4456473f909a 0x22d61b58530915b) (w 0x29de3fb84b10ea5 0x228a54dc58713ed 0xf7421e4a9d87ba 0x12ac4f883ac953f)) (q (w 0x1d9e3b386c093e3 0x1a550c1790511 0x19da551c2b1056e 0x142a33bc5850c2e) (w 0x134c3e64aa58b06 0xa2c39987cf0032 0x184c34544d3820a 0x12bc25c875a8d17))) (q (q (w 0x11c42e88694954f 0x270630989c09553 0x2aae2be857f03a1 0x29fa556c6170381) (w 0x1d9c248488b9116 0x37c4c980d8955f 0x2ac617a833c9327 0x1e3e19e878f0681)) (q (w 0x5bc10580271325 0xbd43a680398072 0x1e3c31480050672 0x88c160890d03d2) (w 0xad44868735020a 0xbd401c86d89327 0xd0419c862905ee 0xc5c39781050446)))) (q (q (q (w 0x243400282b51326 0x17b428785048073 0x1e144a789870efe 0x29c0498a270f5e) (w 0x1e1c31486270efa 0xec06c40a789aa 0x29fa053c105014e 0x1dd43bb878508c6)) (q (w 0x26405e84ab0b9a 0xe5426a80a7015a 0x25b4440853f0a7a 0x26ac38e872311ca) (w 0xb4416587810ac2 0x69c45581b7029a 0x18ac0f482c1040e 0x1e1c17386290c4e))) (q (q (w 0x253c31f40a78972 0x15844d585cd0e3a 0xf640d3878103a2 0x25404c809705ca) (w 0x8223d7c77f0c4e 0x264e0db88ab80e2 0x12e431487af02aa 0xad431c87830ef2)) (q (w 0x253c2b088769567 0xf642e381a70f02 0xf6c047809305ca 0x36421680ab0122) (w 0x65c3bf8ab301be 0x1b6425c80a702e2 0xbdc17a87830ef2 0x189c31c863705ce)))))))) (q (q (q (q (q (q (q (w 0xad448683410672 0x1cbc11181050e96 0x29e15a8039121a 0x27ac04a808f01b1) (w 0x155c02a84e102aa 0x18a4313855f061e 0x192c51987d6811f 0x144404786230e4a)) (q (w 0x81c38981970fc6 0x1f9c31481b90412 0x1f7431b87eb0c72 0xb0448681e90f1e) (w 0x23e19c874d05ce 0x1c9c46886cf099d 0xb9c04787e51356 0x49c25c82230672))) (q (q (w 0x1e3c31c87e70fba 0xc5c3a88735020a 0x7a416082b5014e 0xb8201cc039121a) (w 0x2a22047c33f0c4e 0x1cba053c62d05a6 0x19b2055c735062e 0xce206cc8ef062e)) (q (w 0xe417c830f8446 0xad448680ab020a 0x2ae0dc86768073 0x1bda216c5850cb9) (w 0x157c48e465d8b9e 0x1b3e55389668cef 0x1bde3bc83170fb9 0x1a9e15c86a70a7d)))) (q (q (q (w 0x3e4255809f011d 0x1a9c1ca839b0eee 0x69c31587810ac2 0x21de19f86270f32) (w 0x1f6c49480f90401 0x1a9c268839b0d8e 0x1f943f5856108e2 0xf7443b83170256)) (q (w 0x18dc31583390072 0x189c3cc81b9034e 0xad419f86f7121a 0xaec3f3420180d6) (w 0x1a9e18b87d68577 0xaec10088778ee6 0x80615a833f0c72 0x11c409889870d29))) (q (q (w 0x23be3c3874b0f0a 0x4ac3f58aa90fd1 0x171c55388ef062e 0x9bc077809d01f2) (w 0x65437c897f04c6 0x25c437b82010416 0x189c31486370516 0x33c486833f0672)) (q (w 0x1f6a100c2b50072 0xc5c1f4840b11ba 0x173c30988b70b8e 0x23f432f86210fd2) (w 0x133436386c911b2 0xb9c004800508e2 0x1d4425c80390246 0xad410082f9062e))))) (q (q (q (q (w 0x18dc15b834092cf 0x1445b88b09567 0x259c3ee4ab58012 0x1be455983170fd6) (w 0xad410082f705ea 0x1dfc4bc878092cf 0x16042c385850576 0x25e4282877e956f)) (q (w 0x1e0417482af0576 0x261c55b8a890372 0x1dac3c3828f0f0a 0x14f255bc1a1032a) (w 0x1c744b6850509aa 0x15844bc861f0efe 0x102420584c89573 0x2ae42e786330b8e))) (q (q (w 0x6e43c082af0576 0x1e1c1478a89034e 0x6840ca80a70ed6 0x259c1948ab7116e) (w 0xbdc17a86f91566 0xe410082e7056a 0x2ae60048005121a 0x2adc55c83491569)) (q (w 0xe44868329014e 0xbd437c8ab305ce 0x259c15a820105ee 0x188c21f85f2956b) (w 0x17542eb88fd1102 0x133434a86c90d96 0x1bdc25c84710262 0x2ad41a086390576)))) (q (q (q (w 0x1dec3c3874b051e 0x259c3b587650ee2 0xbe417a86f91566 0xe410082e705ee) (w 0x2742e34201856a 0x1e024b3c68b0c26 0x15843c046778cee 0x24341118200956b)) (q (w 0xc3c4864201856a 0x88c4864ab9856a 0x28543ed4abb856a 0x1a541de83e9092e) (w 0x8e224bc0e1095a 0xbcc3ed4abd80e6 0x12e425789770ea2 0x17442f886950e1a))) (q (q (w 0x125c55e85c50fd2 0x1bdc06c812b08e2 0x189c314891511ae 0x1fac55d833f011e) (w 0xa2c158826304de 0xe448682f51572 0x23e18b8201056a 0xf74285888f0fc5)) (q (w 0x6dc0a686a70056 0x684544812b0416 0xaf43f586f7032a 0x18a431c86370576) (w 0xa2c18b82b5019e 0x1f9c2c085a2857b 0x188c2f9855f087e 0x1b2436588fd1102)))))) (q (q (q (q (q (w 0x1a5426685d50bae 0x1e343ea84710972 0x6e415744978fbe 0x1f72353c2ad0b02) (w 0x68409187eb092e 0xbe43a687511566 0xa2c15e833f05ce 0x80415a8039121a)) (q (w 0x1e9215ec08f062e 0x2474104820700aa 0x26ac2af87e50372 0x133436488fd0c46) (w 0x1d4409584710972 0xbe415d87eb0dee 0x18a431c863705ce 0xb0415e878f0672))) (q (q (w 0xad401c890d03d2 0x1be215ec3170402 0x23c15e8217043a 0x14f2047c2b5121a) (w 0x253c28884f70d26 0x5a40be85c50efe 0x1584039820b0472 0x69c0dc814d0f02)) (q (w 0x98c1378461122a 0x18a431382f50672 0x130a11cc6370f0e 0x53436c82bd82de) (w 0x52a24bc1ab036e 0x824103807300e2 0xaec11c8497892e 0xad448686290c72)))) (q (q (q (w 0x8e655d808f0402 0x1cc349c0710cd9 0x22c416585070f1f 0x29c55b84970692) (w 0xbdc17a86d91566 0x8e419f834105ce 0xad4100808f1576 0xb8a01cc90d0072)) (q (w 0x1f4031804b060a 0x5740388205032e 0x812053c21f02b6 0x80610f816f00e6) (w 0x18b43148341014d 0x87c0ae84970cda 0xba428240a78402 0x164211cc6170c26))) (q (q (w 0x82a33bc9b30cee 0x18c43d2c027005a 0x1f9e0ec86d88fc7 0xa1c14187e31385) (w 0x88410d86d88fc7 0x58430b8a2291af 0x78c0ef858502b6 0x171c36287769367)) (q (w 0x1f8404e874b01f2 0xb9c0ed82fd01c2 0x1b1612382df05ca 0x188c559c4af0ef1) (w 0x18241c78476956f 0x11dc3064ab98c0e 0x2ae4164842b06a6 0x96c1db837e957b))))) (q (q (q (q (w 0x18742c681cd031a 0x1dfa0e6c58f0c3e 0xe544a2825b89ee 0x1c7446c8879091a) (w 0x5243bb84af0c42 0x1e042d6860f080a 0x131c4cb437f87d2 0x188425684af0eee)) (q (w 0x16cc30b89770e3a 0x1e041bf878504a2 0x2421bfc09f07d2 0x37406f84270272) (w 0x5a41bf866d0046 0x3041428287013e 0x1cbc22e877508e6 0x190c35c86610daa))) (q (q (w 0x22421bfc77b0ee2 0xb82239c77508c6 0x9a41388a0f00ae 0x5ec4a546438c5e) (w 0x7640ef82068d73 0xb9c4d546d58c62 0x2b061ee84ce957f 0x1644560820f0b15)) (q (w 0x1c94393864b11a2 0x14c0e1458b87ba 0x14442c74ac38416 0x8b411986d8958b) (w 0x8ce2f1872e845b 0x8ec13189211219 0x178e1cd877684c7 0x12422e5c5cb0f09)))) (q (q (q (w 0xe6c3b94ac78736 0x3dc30c84a49593 0x22e645c84f49597 0x2a1228eca3d0a39) (w 0x5d40b8824d0012 0x298436c85230a0a 0x25142ae86d703b2 0x2a1626e85830c1e)) (q (w 0x7940f181150e95 0x2b362af84df01d2 0x179a4cfc4c7133d 0x6841434acf8492) (w 0xd542ca8a2695a3 0x183c3be85958756 0x1ed2569c4dd00b6 0x6bc49f47b5822a))) (q (q (w 0x93456886d915ab 0xd6c20185c30bbe 0xbc1468ad30746 0x19b41b983710062) (w 0x160c307877d159e 0x8ca568c05b09ba 0x1de406e876f07ba 0x170c31584310676)) (q (w 0xd6c262840309b2 0x1374307877d0746 0x16543ba877306ba 0x148c0d0819d0f06) (w 0x9401786d9051a 0x6cc3b5837306e2 0x91c16588b705ae 0x183c3be8ad10482))))))) (q (q (q (q (q (q (w 0x8ce02d84dd0b06 0x13161ba80050819 0x13661b984090cd9 0xe8e1ad83a30989) (w 0xdc4352840b0cd9 0x1aec26c83a306a2 0x153402d82330b9a 0x13742c1860f0efa)) (q (w 0x102c1d4866c8467 0xe5a352c9d90b2b 0x84e3bc876f0426 0xdbc1b886a5144d) (w 0x8cc1df877d06a6 0xe5e26e860f0b06 0x26c04b899f06e9 0x1b4221499f800a))) (q (q (w 0xdcc2b5828d02b6 0x170c2ef899f0cda 0x1aec2ab83a90806 0x8cc1df839706b6) (w 0x1374307877d0b06 0x26cc1238a34933f 0x1b42218acd0eda 0x1aec35985570db2)) (q (w 0x1df42c183bf06b6 0x24324ecc4dd0c1e 0x148c282817502e2 0x10c44ec815b09be) (w 0xdd420085c30bbe 0x1ddc1d5800300b2 0xefc1cb835b133e 0x1df41ca82330aae)))) (q (q (q (w 0x8ce26e85830c1e 0x10042e185df1509 0x137430783550d76 0x8fc4588284872f) (w 0x267e0ae8443146a 0x14140ce81a300fd 0x1b642e2824d02ea 0x289c226899f07b6)) (q (w 0xe5c1ad856d078a 0x6ec0de804d06ea 0x1df40018009133a 0x8cc2ae894503b2) (w 0x267e26e85830c1e 0xdcc26c8397144d 0x183c11984dd0efa 0x183c2628a2686e7))) (q (q (w 0x82c0df439789ba 0x1b5c2b585990482 0x2a2c2ae894503b2 0x183c35d83550b06) (w 0xdd427e839709ba 0x1df44cf8373051a 0xe5e11984dd0b06 0x100c2e185df0ad5)) (q (w 0x67403f44c586aa 0xd1c1e483c50886 0x2a2c01284c506b6 0x7643be828d06ea) (w 0x183c119855d128a 0x961cb84dd0b06 0x942a7805706e5 0x183c119855d072e))))) (q (q (q (q (w 0x24fa012c4dd0b06 0x8cc2ae81bb037a 0x8ce26e85830c1e 0x1daa1a3c40b144d) (w 0x1cbc23380b3050a 0x27c0c7809301ba 0x173c51383d707d2 0x8cc33683470086)) (q (w 0xdc41c389b90eea 0x941a9838306de 0x160c307877d0f0e 0x279c36c402589ba) (w 0x157436b81d90c6a 0xe0c1b886a5128a 0x13742c1860f06a2 0x10e01285dd0bb6))) (q (q (w 0xefc4a285270fcd 0x10c1ad83a3051a 0x160c307877d09b2 0x942ee85db09ba) (w 0x5c453081be8087 0x1b6429385050062 0x24e01284dd0b06 0x24c059c1b315a9)) (q (w 0x160c3be835b077e 0x173401285dd0bb6 0x2b3a049c4dd0c1e 0x24c1b8866d116e) (w 0x137430780430b9a 0x1bb411f85e68087 0x24e30784dd0b8a 0x293206ec601050d)))) (q (q (q (w 0x28e41b683a30936 0x93406e8583152e 0x183c2e185c5013e 0x8ce2c184dd051a) (w 0x8cc12381b30305 0x149c28f80930db2 0x2a2c018802f051a 0x136404f866d06e2)) (q (w 0x1df402185c30b8a 0x9426e85830c1e 0x112429283748087 0x84a049ca390c0a) (w 0x8243b480930c6e 0xd743be85c30a3a 0x267400480030ee6 0x77c2ae83a9077e))) (q (q (w 0x1b43c185830aae 0x183c0128043036a 0xe1c03f409389ba 0x24c2ed835b0702) (w 0x155c1df804f03be 0x299436c81b50aba 0x10c4ce877d047e 0x13742c1860f004a)) (q (w 0x60e31a83788127 0x279c53689b30db1 0xd6c1c185250306 0x15742ab83bf00b2) (w 0x176c2ee824d14c2 0x13742c1860f0efa 0x9402180090006 0x18dc15a41838126)))))) (q (q (q (q (q (w 0x183c0498183002a 0x5601284dd0b06 0x25ac0c9819700fd 0x24e0ec804d0db2) (w 0xefc1ad836f0d49 0xc2c1877d0aba 0x5435d85cd0086 0x24a0c1c4dd0c1e)) (q (w 0x141402d8945133a 0x60c0da86d90a4e 0x542e285dd0086 0x160c26e80250c1e) (w 0xd6c4b089e68127 0x64c049856d0c6a 0x251436c85270a0a 0x17740c1805b036a))) (q (q (w 0x10c00a85c50d76 0x160c307877d004a 0x14841ad401589ba 0xd4436b40258ada) (w 0x1774021c0250886 0x1b6411f85c50d76 0x6ec0da89450302 0x183c3be800300b6)) (q (w 0x13742c1850d0332 0x19b2049c015110a 0x17140df809f02fa 0x60e2ee86ed0b86) (w 0x904336817d037d 0x6d62e185c5013e 0x60c0da85df0085 0x1df40ec854d0db2)))) (q (q (q (w 0x160c28681990c1e 0x24c00a888509ba 0x63c142890c8087 0x9bc3be85df144e) (w 0x5840c181b504d2 0x160c00a850d0126 0x12320dfc60f09ba 0x118c3bc42139566)) (q (w 0x1afc44085ed0467 0x10243bb87750426 0x6fc0be866d0b2a 0x173c2ef8a2707d2) (w 0x5840c181b50f0e 0x143c26e850d0efa 0xe540498015110a 0x160c30780431262))) (q (q (w 0x24e2bb866c8087 0x66402180b30db1 0x221426e85830a1a 0x9240c04043802a) (w 0x24e2868093000a 0x5840bd89b30499 0x24c4ce807e8167 0x160c30784dd002a)) (q (w 0x604545807e8307 0x17140598183048e 0xd4c1c5839307b6 0x221428681990886) (w 0x7940ef8161002a 0x10c2ab83bf09be 0x6062c1860f09ba 0x1db404980591599))))) (q (q (q (q (w 0x109c3bb890d048e 0x1aec2e180b30806 0x14941ad85db0d66 0x1df426f81610302) (w 0x155c00a850d110a 0x10c2ae8395077e 0x24e26e85830c1e 0x19b402780590229)) (q (w 0x3a43a5831502fa 0x1db420084030eee 0x90413282670b86 0x1acc35d85df047e) (w 0x148403680250db2 0x14340cc877d0126 0xe541df8015110a 0x10c2ab855f0aba))) (q (q (w 0x13e2c1860f09ba 0x9436c82430d75 0x14340cc877d00da 0x10c2ab8015110a) (w 0x13c2c1860f09ba 0xd4c2ed80a8804b 0x14941ad406d8b06 0x27c2e1806d144e)) (q (w 0xefc00a88850efa 0x137430785830086 0x59a027c025009e 0x171435d835b0a4a) (w 0x155c1df8025009e 0x137400a88850086 0x56307877d0b06 0xa1c14180731385)))) (q (q (q (w 0x18343c340258416 0x25a2021c45d08c6 0xa9c1a6404f8c2a 0x24e08280da80db) (w 0x2a640284670e6d 0x1832059c2c11111 0x76c36c4167854e 0x182419e834104e2)) (q (w 0x119c3a04181854e 0x119442c418388c6 0x1cf20dac1830e92 0x1cba0dfc83508e2) (w 0x1e1c0f2c77908e2 0xc4c22e81810427 0xa8c1a041818166 0x2cc0c08241843a))) (q (q (w 0x27c128418191da 0x93613485bd0487 0xe2c1fb859f148d 0x6d40df8840851b) (w 0xd1e1348282862b 0xdb622a824d0509 0x19b21b7c5610589 0x233c30f43718186)) (q (w 0xe1e238877886e7 0xc4c10943978f0e 0x11441c2891e8427 0xf1644e84f68747) (w 0x16bc0b483c98e0a 0x9343c2894f0506 0x1dfc1d183e9080a 0x143c2e785850b0e))))))))) (q (q (q (q (q (q (q (q (w 0xee41a7424d898e 0xb0c354853d0c42 0x23f42d8808b058e 0x13dc36d86e31312) (w 0x5a40bd877f129e 0x14d43c287810506 0x93431986110c2a 0x1dd4263836d0186)) (q (w 0x1de4237846508d6 0x5dc0b385cf0a1e 0x1dec3978213054e 0xc4c160845d0ee2) (w 0x22e24488ed0166 0xc0a109c71909ed 0xcea126c32b138e 0x9fc134824d0942))) (q (q (w 0xb0e0e885cc849b 0x1dca163c2230675 0x78c34c434f9582 0xd3c3c1852b0b4e) (w 0x1c9c46884cf07aa 0xb9c19582710c42 0x1df409084af058e 0x14c103436d8b9e)) (q (w 0xa9c1b687788773 0xf74257836e86db 0x16043b987810f06 0x173c287836d0b0a) (w 0x11c43c3817702ce 0x1ddc397845d0ef2 0x1e044e6878286db 0xdbe2c285810ee6)))) (q (q (q (w 0xa1c141809704a1 0x10040b686d88803 0x23b4045836c8807 0x22e05983130302) (w 0x1dbc3978637072d 0xc4c183808b0303 0xd02045c2c1127e 0x4f4082836d8446)) (q (w 0xc1c189876f0116 0xce21cbc2c1127e 0x24436c84a10602 0x4f4049842704ce) (w 0xa14143809f02da 0x118c3ba80c108aa 0x18ac31b87790f0e 0x1dbc49f877d072e))) (q (q (w 0xc4c04581050bce 0x22e160845d060e 0x1b62049c0c10ee9 0x2302133c30105fe) (w 0xee410543978376 0x8c411586d88773 0xadc15886d88893 0x29fc49a84f68937)) (q (w 0xa1414180ad02d2 0x131622e850f0c06 0x1db42628617129d 0x16b43b78307056a) (w 0x10041678282898b 0x222416982ac89b3 0x82a28ec4d9121a 0xaba290c19d0332))))) (q (q (q (q (w 0xe1430645258a56 0x6ac52b438588a2 0xcec151829d0d32 0x15ae1b28a048a9b) (w 0x13ac0e881710d31 0x135c44f84928adb 0x24d421d45778736 0x165626b83f509f6)) (q (w 0x29fc2d784670e89 0x197c38e88e512ee 0x270a2dec3f50ba2 0x177e17082e3036e) (w 0x1b3a2f3c5870c65 0xa0a300c4ad094a 0x283a302c7851282 0x1762352c6270372))) (q (q (w 0x23c3e845d98882 0x1aa604e88ae811f 0x27ba23bc4ed08ed 0x161448e46b38c2e) (w 0x59e31b81668daf 0x28720c1c183037d 0x185c4cb41bf8c22 0x1c6631c88948ddb)) (q (w 0x275a39ec6171361 0x18dc52247458c2e 0x1f9e30989ea8fa3 0x1c4a347c00d0d1d) (w 0x18e449047138b0e 0x8e63168238910b 0x139244ac0c51541 0x18c454d44e589d6)))) (q (q (q (w 0x22be31789c0913f 0xe121cbc585072d 0x51422f438588f2 0x11e64ad8ab888bf) (w 0x1492131c63904c5 0x13a43db452582b6 0x10fe273843e8f6f 0x1462320c4e90c81)) (q (w 0x184c44644e789ce 0x32c00280cc8a33 0x3363088a1e8197 0x22ba0bbc63702ed) (w 0x92c4b3488d8c32 0x22be0b1897c8497 0x1492131c26504c5 0x11433c45258c6a))) (q (q (w 0x21c0588259028e 0x16d42d7848f091a 0x21e26b83f514fe 0xd32058c2f507b5) (w 0x1fec2a2414792e2 0x1aec1ed85c484b3 0x19e62c3893a8a8b 0x11ea296c52d0409)) (q (w 0x1a6437848b787ea 0x16a42d384ed03c6 0x78c35585aa9183 0x23042c086f103c2) (w 0xcfc4ea81050546 0xf5405983110682 0x234426646ab8c72 0x247638b84b9119f)))))) (q (q (q (q (q (w 0x70a175c2eb1481 0x22c175491f83b2 0x81c1dc891e85d7 0x17143088776923f) (w 0x13dc266894f095e 0x1c3438b887911a2 0x1e1c1a985f307b6 0xa9c14e82790a62)) (q (w 0x744133833b0516 0x5a40bd816d0efe 0x24fc059808b123e 0xbac3a5850f0582) (w 0xcea490c3130abe 0x24d634c8931853a 0x1d2a49dc77d04ce 0x48417589418276))) (q (q (w 0x16042d3855f0d56 0x18e41ea82c1127e 0xa7434c46ab8626 0xd442bc49458546) (w 0x3a61cd80e892cf 0x23b418986ab0ef1 0x25ae25787d28d57 0x1a6419d82650509)) (q (w 0xa9c19d497d928a 0x58c0ec89a112a6 0x5ec4ab82090c72 0x260a4cbc5810416) (w 0xa7437843f987f2 0x140c249838546 0x13bc2d1499f84a2 0x1e42d349b189da)))) (q (q (q (w 0x7540ec833f1383 0x1de24e3c17b040e 0xc4c03c89271242 0x24fc2c088ed0c72) (w 0x1162490c1210582 0x248419f492786ee 0x265c4a9856f03c6 0xa8c3be8581128a)) (q (w 0x2cc4768639127e 0x18e44e382c10626 0x1df42c08945132e 0x23b4160893f0626) (w 0x238c45749218166 0x238e2c081e303aa 0x16040bd816d12a5 0x275e0138286938f))) (q (q (w 0x169c4e380790415 0x18ca4ecc5810efa 0xee448f854b0fc6 0xd044ec8581040e) (w 0x23b431c893f1242 0x152e16083130166 0x1de24b3c9670a61 0x5b449d874b145a)) (q (w 0x238c4ec855f0a96 0x24841a0833b0242 0x23b431c86ab0166 0xb0449f85810626) (w 0x248603c89968a97 0xc4c160893f0806 0x2cc2a582a70682 0x1dd2201c8ed0c72))))) (q (q (q (q (w 0x6ec1b2866d0186 0x13dc1048773129e 0x5a43bf807909f2 0xa0c016850f0a3e) (w 0x9c4132897d0c0e 0x21e4201815d02c2 0x22c3bc84d10d8e 0x1604189877d0d56)) (q (w 0x48419d82c1127e 0x2cc2a582a70682 0x1de2201c8ed0c72 0x78c49d874b05d6) (w 0x16a42d3852b0abe 0xb0449f85810626 0xa9c1a081210676 0x23b431c80b30a96))) (q (q (w 0x14ac49086d885d7 0xc4c160893f05d6 0x2cc2a582a70682 0x2652490c8ed0c72) (w 0x24ee2d186070abe 0x17142e486110bb1 0xa0c0b484f709aa 0x9c413289cb12fa)) (q (w 0x147c490877f02c2 0x23f449d850f0a56 0x134436386c910f2 0xb9c17584030ef2) (w 0xa9c1a0833b0242 0x24fc3be85810a96 0xb0435588ed0c72 0xbae059808b0626)))) (q (q (q (w 0xa0c4eb80970cd9 0x82c1dc8403850e 0x17664e687808a97 0x1d2c355c41f0ef1) (w 0x11e42e7816d04ce 0x24fc2a5892182f6 0xcec17382eb0582 0x2cc15383410242)) (q (w 0xc4c04588ed0c6e 0x1b2447e89aa8a97 0x26560bd84789277 0x24fa4e5c5610a79) (w 0x110406449d98582 0x275c04b869293cf 0xc4c10182870506 0xb0449f80b3054e))) (q (q (w 0xc4f385c28d27 0x9940ea81c304a2 0x35c1418205012e 0xd045148177132a) (w 0x4ec12649eb854e 0xa9c53d83410506 0x1dda126c0c30bd2 0x2af42b081bf01d2)) (q (w 0x5b413f82670e96 0x1e0c2f48a7b049a 0xc4c3b987810b0e 0x16141a489eb04e2) (w 0x18a41538693127e 0xb04175854b0c5a 0x2a52074c0b31452 0xd9421c86b111fa))))))) (q (q (q (q (q (q (w 0x27ac2e780e90eea 0xb9c316808b015a 0x1dfc1a487830d26 0x1dcc2c287810b0e) (w 0x18a418982c1127e 0xbac2a580b31452 0x3a4490828681d3 0xd041738121127e)) (q (w 0xc4c16082a71452 0x18a405982eb0116 0x1f82074c8ed0a96 0x26e4221424d80ae) (w 0x1cc0a6454b8a0a 0x6bc17482490d27 0xa8c2a584eb128a 0x3a417582870512))) (q (q (w 0xee410380b311da 0x272a490c5870416 0x24e24e5c70d12da 0x17cc21c850f06ba) (w 0x14f437288810f4e 0x6bc26a87810ac2 0x1e1c36c87750a96 0xa2c151829d0f06)) (q (w 0x270c0a682830186 0x69c49080ad004e 0x161c10582070772 0xbac059808b0626) (w 0xa0a490c8ed01d2 0x2514143892b9256 0x82c27581d1035e 0x924f5c3b9040e)))) (q (q (q (w 0xa8c36c49ef8772 0x10bc3da4a1d853a 0x173c3c083db12f2 0x17240d781d503ae) (w 0x1e0c3c386d90efe 0xa2404a8099011a 0xa8c14e86930492 0xbac18989ef0516)) (q (w 0xee4103820b01d2 0x2cc476892113d6 0x14444e585f287b7 0x1e1c3bf894f0f02) (w 0xbac04583130f06 0x24840d7828b01d2 0x1b641ed8207034e 0x2cc18982a3053a))) (q (q (w 0x2cc189840311da 0x10e21edc3b90416 0xd9428884038bfa 0x1ed61ee856a8bfb) (w 0x164a4e5c3dd0ef1 0x186c3258675042a 0xa6414985630d9a 0x1cbc447891b09a2)) (q (w 0x22c188813d0ef2 0x14443bd8765060e 0x85618989cb0242 0x23b2149c0270191) (w 0x1dcc2c28781042a 0x1e0c074878707b6 0xc4c490877f05d6 0x192c1d78778842b))))) (q (q (q (q (w 0xd0414585f30e2a 0x1e043b98511042a 0x16143c187870efe 0xc4c49083db0c52) (w 0x23b407482eb0116 0x1e040d781e6842b 0x1d2c2b0826700ce 0x157c3bc84d10262)) (q (w 0x192c04589cb0b1a 0x144438b88d10e2a 0xbac3c180e90f0e 0x414397817b0efe) (w 0x5b4476829d0db2 0x1dcc18980b3042a 0x1e1c288808b0be6 0x1dfc175878301d2))) (q (q (w 0xc4c059821502f6 0x5241bd819e8533 0x1c2c26589ab0baa 0x12e431185670c92) (w 0xb9c13387790e96 0x13dc27c82990672 0x1c5c43c88fd11a2 0x22c2f9870d0e1e)) (q (w 0x1dc40b6816911da 0x3a43c385110ef6 0x5ec3bf82eb0f06 0x67e18980b3042a) (w 0x1de414cc3dd0ee5 0x63412e83ee860f 0x13dc2c986210292 0x15a443c864b11fa)))) (q (q (q (w 0x1b3436481130ac2 0xc1c26584bf0d8e 0x99c3bc874b0972 0x67c145833905ce) (w 0x1e0c3c3877f0a22 0xc4c3b887650ef6 0x23b407482eb0116 0x8540bd816d02d2)) (q (w 0x63432041498166 0x25242c985f306c2 0x1b2c43c864b1102 0x1bf448d86c70d9a) (w 0x4840b4808b09a2 0x1e1c28887650ee2 0x8540bd877f01d2 0x1e0c0a489cb0166))) (q (q (w 0x1382045c31305d6 0x22c3bc40b38b82 0x50a045c3130ee6 0x22c49f40e98cd6) (w 0x260c19e408b8582 0x5262588a688287 0x2764045822311d9 0x63601789c28117)) (q (w 0xd741b289390efd 0x1e1c31b8606833f 0x137a10ac50f0a22 0x297212ec557077e) (w 0x125400582eb801a 0x19ca183c217043a 0x85c24a800b001a 0x204c14e8311843a)))))) (q (q (q (q (q (w 0x34343436190b6 0xebe43180070016 0x66c10b829d054e 0xfbe506850c87b7) (w 0x20fa25fc39b0925 0xe6c2a045938ba2 0x192603c85a88b83 0x5ec3bf887f0a1e)) (q (w 0x265c51182ad02d2 0xc9c15382a30356 0x26c41458945053a 0x1db431c8581044a) (w 0xb2c140466b8116 0xbd434c816d055a 0x26c43358885069a 0x1db431c8581044a))) (q (q (w 0x157c52046758116 0x1cbc2d3847111db 0x48437b813d00f2 0xbe43a582e70cea) (w 0x1a9c29587870416 0x221417a834d0d32 0x8944d8808b0eda 0x1bda353c6390b02)) (q (w 0x16a42af83d51456 0x1d2c35381990b46 0xb9c17a82f90d32 0x8944d88885069a) (w 0x22c3b686390b02 0x273a353c6750242 0x23ba490c6170372 0x92c07780f90d9e)))) (q (q (q (w 0x684511826f12fe 0x1e640d5849b055e 0x414397828b0c72 0x1604045876d1242) (w 0x6dc4e749d9844a 0x160411289d90cda 0xab24ecc08b0eda 0x25c60d589711442)) (q (w 0x261c4f5c4710d29 0x12bc30987850f0e 0x22c3b686190eee 0x16a403c820893df) (w 0x27bc24d81ab12e2 0xa2c090863913b2 0x1db419381050e5e 0x1bdc11285810116))) (q (q (w 0x6ac4fe824e93b3 0x1dda506c00502c2 0x12e4257874b01ee 0x25fc38b88d1099a) (w 0x6842388a230be6 0xabc3c389ef0a1e 0x18e44ec8a0d0936 0x414397828b0242)) (q (w 0x22c3b683271242 0x126e37b82250b02 0x251233ac6750d4e 0x26c401c83410e32) (w 0x1a9e31c8581044a 0x126a4ecc09501f9 0x22c3b686a70cd6 0x66430b82ae8937))))) (q (q (q (q (w 0x19ae2c082ad05ca 0x1bdc25c854511dd 0x148c3c381d1051e 0x6e416982af0a4a) (w 0x160404a80970cd6 0x8941a682f50db2 0x221417c874b0c72 0x19d4397876b0936)) (q (w 0xa3e045876d0d4e 0x126c44282f5092d 0x8942c0808b0eda 0x173c4c385ca8ed7) (w 0x1e1c0e88463083e 0x1dd415785250a46 0x2f40dc82d30dee 0x25c04c828f0cd6))) (q (q (w 0x4842c0876b012a 0x1b6417386a70cea 0x18e4112834d05ea 0x126c44282f90e96) (w 0xa0a147c08b0eda 0xa3c0b682ad0596 0x22141a682f50db2 0x18e4045876d0936)) (q (w 0x5b4141428f844a 0xc9c17b82f5001a 0x160411289b10a9a 0x6bc156449b8c72) (w 0x8944d8894504fa 0x1ff2291c6390b02 0x82c3f8817b0ad6 0x160404583d500f2)))) (q (q (q (w 0xb9c52045cb8242 0x169c2af827d110a 0x19d62c08639044a 0x148c47682e71109) (w 0x172c2d38675123e 0x1fdc232813b0ea6 0x4842c082250c72 0x30c24d87370fe6)) (q (w 0x2ec0568095012e 0x38c451449b8116 0x186426384aa8a47 0x1f941d685230fb6) (w 0x1e410487d70372 0x242c080cb07c6 0x22240908099012a 0xf5418b87dd0ea2))) (q (q (w 0x23e41de86fc8197 0xabc292850f0fd6 0x1d3433581b905a6 0x41405e8885069a) (w 0x89431c83d50196 0x26404b80950b02 0x126c3ee88890242 0x2902065c28f062e)) (q (w 0xb9c3a6852b11f2 0x1f7408280bd110a 0x14ac1f98a40817b 0xeb644282e70e9a) (w 0x2a9c1decaa90fd5 0x1be43f486190562 0x6844b8868b05c2 0x1cd41d6828b064e)))))))) (q (q (q (q (q (w 0x16a42d3855f017a 0x18e43a887dd0196 0x16043d2828f062e 0x48404b8095044a) (w 0xef205ec49b1112 0x68425786f90562 0x18640d582af0fb6 0x1f7414587e90c2e)) (q (w 0x1a2c17082dd0e6a 0x2f417c8139110a 0x18e4090849b1112 0xa3c18b8581044a) (w 0x238a05ec097012a 0xcfc0478945054e 0x160411289b10682 0x6ac3c9408f8c72))) (q (q (w 0x251413e82ad0772 0x1e9431c89b10116 0x2302065c2250b02 0x56c1dec99700f2) (w 0x160431c81e902c2 0x2f40658885044a 0xfa1f9c28f011e 0x11d40bb43938726)) (q (w 0xe2c1f1853106b6 0x134157839300fe 0x32403882090376 0x5b43d286391362) (w 0x8942c083b902f6 0x271c23188ec8717 0x35c3f98609100a 0x1d4c3fb838b0182)))) (q (q (q (w 0x5b412c827105fe 0x26c404587930772 0x16043d281210c72 0x32c44282e7044a) (w 0xfcc147808f017a 0x5b41dc81548717 0xfcc1c582f50d32 0x18e44d880cb110a)) (q (w 0x2f411285810f4a 0x31a065c28f011e 0x1e9405e80cb027a 0xa3c0478581044a) (w 0xa3c09e808e817b 0x160411282bc818f 0x160411284c28197 0x165c1a88068857b))) (q (q (w 0x26c44a982af0a62 0x8c10481b90276 0x23c15e817d0052 0x26c45068aa30006) (w 0x221431c8581044a 0xc5c44480cb0e9a 0x29d43694069851e 0xc5c30c87db0ba2)) (q (w 0x1f6c1f08a0a8197 0x25fc38680f911b2 0x1fa423880cb0be6 0x9bc158824b0fd6) (w 0xa2c19381a1001a 0x1482065c50f062e 0xeb43a6855f1382 0x26c43ee80cb110a))))) (q (q (q (q (w 0x48431c8581044a 0x31c39a8889011e 0x1d443eb806901b2 0xabc065c28f062e) (w 0x1f942c082250c72 0xc5c44481b70356 0xa3c047813b051e 0x93c13182dc82fb)) (q (w 0x93e444800900a2 0xaf6147813b011d 0x1d3417b8199055d 0xa3c18b8639049e) (w 0x5f410482ad1112 0x51a127c2250b02 0x16a406581870a3e 0x82415e824f00f2))) (q (q (w 0x18e43f2817d055a 0x23c18b8581044a 0x1a40638889051e 0x1e640cc874c818f) (w 0x1c403c80d90b52 0xa3c04783170c72 0x824156861700d2 0x160444480c70372)) (q (w 0x1b44be4069844a 0x32e4b5867c818f 0x51e17b82f50d31 0x20c442689e91081) (w 0x22042f9886910e6 0x5f636386cb11ca 0x215c42c872b1085 0x5f42668741106a)))) (q (q (w 0x143c1b586cf062a 0x1a2431786130c32 0x15bc2b982df0b52 0x9e4070813b00f2) (w 0x15341458105128a 0x31c4e38147110a 0xab4104816d02f6 0x18e42c082251362)) (w 0x2f4147808f0242 0x7980d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(10,133606435250206),(12,1153053458955616302),(15,62871522110316105037971596),(18,71937875493145061587468426),(25,106393515591112777016213583),(28,12550848672),(33,77379812573302132136665118),(36,129660024460957366941220875),(39,8781708645408259416237),(52,132504104648879),(54,77380439803182519239966893),(55,2028384577127457100133599765872650),(60,1085473625619161258),(67,2268352339660451890939053325606752926706107784534572679193),(68,619041354937035050240877871259),(69,59),(71,1085473624813731871),(72,116560246309013),(73,824242854582468638),(82,13577348635934058946608),(83,463045191737560626408776155166),(84,9150422813659485626426),(85,8670987648018593210506),(88,9150688559029829476539),(89,126459072635059),(90,842273746773524627),(91,1612380482799722594),(94,132504104591511),(101,40212108446007792621493070856863350810),(102,1094498968963571893),(104,101167352135815),(108,100065357152390),(110,9482747978299311702166),(116,14462490573459618586630),(118,8966185102140568354862),(120,707150362641645626),(122,5071196684071531843233370598695082),(127,539802914745270831757384581259),(128,125903880405126),(130,1515673),(135,1153027619828400189),(136,259997633756837679014751862818),(137,58654639770331819623806554943829327901),(139,869295345343209638),(160,80273610948643),(161,633883637721711132721687035950),(163,589328374592853540312551121064),(164,29319808829433623911571482),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,1121523865061171383),(181,14610325769466728251436),(187,1121530462130938039),(192,1157508673091141662),(193,117657945710681),(194,1035923583082487942),(198,109413420687498),(199,116009685147786),(207,70124449834157238676676638),(212,10994520702001000833034),(218,136349643120727),(223,1094498968963571890),(224,1053937981860438154),(225,1053944578930204810),(230,4237642502641024136902981601790237691821367330),(231,98417968562207),(232,15705358563),(242,83571004612638),(249,124825428261896389619474479),(256,96218677321863),(264,13577348635934796931113),(265,1715928639545819174),(266,73751596268429292434415646),(278,132503232192542),(281,66526426882078),(284,1130531065322496166),(286,828762948898046099),(288,9445602261084432310432),(289,1089987120784113843),(293,1099011912359174291),(294,8781442908837834277003),(296,1089973376486105234),(298,7121226927304245747758),(300,837768498281513018),(301,13208904641871515795486),(302,75566719235055623102365866),(303,14647165200672710262850),(305,1085473625619210419),(307,869298643206905886),(313,13872496541112807530521),(315,5213198311004684329509361517150350),(326,70428415436174596618125454),(327,132504104591390),(329,963853893275631759),(332,62128917192734),(333,9224218816400803971211),(342,1085464278964977830),(343,77380144857965164930400428),(345,202867680837724),(346,1573046),(348,12322934001327489499150),(349,16107618416),(353,9224466540222524047538),(354,4280153591239116816464),(355,1153027620096901295),(356,134706416484532),(372,16242262243),(373,4827778040735130712100415426609286),(377,7505127921030311341810215338016883),(387,71939498851661743459262606),(388,117659959410774),(391,869298094524981408),(392,69521647212432485109850214),(394,136353804386393),(400,136355885498548),(417,247614002861602096447494873094),(419,1103483076057931942),(420,16040878255),(421,3858494444733548274697426573460796666391576610),(422,9445602263284059603117),(423,12987016787981905428510),(432,69520060747404500412448832),(438,1153027619828392096),(439,72239774496781089055686682),(440,7932924193449306013726),(441,203967192465468),(444,619042563973575664455587807386),(447,795405236739315700669813611617440619918211441644431842515116471074840),(450,77380439933802303408644280),(451,66526426415129),(457,1049431082355728518),(459,9224435015571264102539),(462,134706416525492),(463,9187564044322335940742),(464,73450729886136926427529384),(465,8597218688323234226386),(471,1116991675178483832),(476,1071953480082833547),(477,1026940026280878283),(478,23386713761071754399307796242778897166385009664046),(479,9224444022773874532522),(480,9224430485583491883162),(481,125359158403281),(482,1914087023150120998),(483,131957301944492),(484,1670892643272114214),(491,136355885252793),(492,9482684902615425605786),(493,7121276479000144109688),(501,1094475876199088174),(503,8781690634858845749382),(507,1080992019110232232),(508,156546505898356639173873874174679359504390),(510,136355885326525),(511,100616656593031),(512,8929061902373466046630),(513,36573843362474464784089110),(527,4280081522647009329181),(534,1058448728514674830),(542,29319808793404826892607514),(543,299615645683329272013247643682),(545,1117024664621220008),(548,1085473625149415454),(559,163425616307353245215308726278),(560,1126002723596443818),(569,529874911100267618438054412318),(571,1080992019110232231),(572,77380440032895240448180391),(573,29319808829438021958082586),(575,1121521666105114777),(576,8929034874177625145458),(577,7018332766333702973512784152322122),(586,8412584591307564245127),(587,71937986160098704962502686),(588,1080992019110232241),(592,68915892971992665942253714),(607,12765628834200420999194),(608,14832844956),(609,1071953480082833543),(610,341684873336329784486668201038291369910302),(617,2854832985733879896952476336762181929922838560),(620,75869024256231153060970662),(621,69823878667341090608521391),(623,131957301805228),(624,16242229475),(625,131957302051020),(626,75566793022032467763355787),(627,2454431560583041301546289728946210),(643,833262149740863630),(650,8892402596458196713614),(652,114856918926868332470812764),(654,621519048625529508089157779622),(656,1071984816164249742),(662,579413066993516285054074077322),(663,131957302050988),(664,1117020816129196200),(665,589330187833995492820373520522),(666,1130538209128112274),(668,8458680984928181307452740560707666),(673,13208413754460270772294),(674,9224489063168194543794),(675,8191340772507713495179),(677,74962256325246109491724454),(679,1094495120404332698),(693,255044967790932805512935505942),(694,589330189235921020824535269543),(698,71939720181062681064751242),(699,2332742054721546701969483549163546),(700,130307833036972),(701,8191345281055680061587),(709,7728231942629007827368361593634895),(713,1089988765688963158),(714,284758551601751309140934049814),(720,29319698112943135964528654),(732,1153055111042097374),(733,34156102444244244965589018),(734,38218388104692336472282453052796403734),(736,13355924648408021327914),(748,579390093934572862490359873562),(751,75564800543955386132258950),(753,981843547941068830),(754,27808651518889292021841934),(755,1153058959064285359),(757,14020070490954846142553),(763,9224475521579966939290),(766,299615645461891783585207615510),(768,9224371951431243219037),(770,6789226069124039786526),(781,14499591230488700059682),(786,14647165183078376472610),(798,14351864145614343323654),(799,1860046026913366058),(800,299616854756740847033538379810),(801,1103504516803109003),(802,3547417),(803,15089887040847405711394),(804,77380144857964061660553359),(805,3481969),(806,1715986363503575072),(807,3547423),(808,190772515930172),(809,3547421),(810,3350797),(812,284757342233196325944452268046),(813,874063048175385198702487109712),(814,1126033509451735123),(815,1711434386572542012),(816,14942313105852063088706),(817,3350827),(818,80273610948675),(819,80273610948709),(820,8781438402490166108299),(822,80273610948638),(825,1035908187906162790),(827,7464516054660168318037843717259294),(828,1040432130981970062),(829,1589814654229102606),(830,1089951383434608754),(831,1153027619090071709),(832,1080944184179867760),(833,3547457),(834,702641815480746012),(835,1116972981198831736),(837,1094478076094660755),(838,9445602261634590703773),(839,1026919683100868776),(840,15052993570294320398402),(841,788223952833077386),(842,36574286124867380446691360),(843,9445854468161995727008),(844,71939498793112749145948328),(845,1053937981860438171),(846,8966117537701804040339),(847,9224425995178608017555),(848,36573843430029008950460454),(850,9482729965000582406319),(852,133055739748507),(853,4280040974855321141277),(854,15532703509397612847192),(855,3514715),(857,1058452027854921882),(859,3514711),(860,69823694177381255864508555),(861,1126033512673747122),(862,1153058959735447774),(865,1715933587616579658),(866,41543304083128291118361540613374558238),(871,14631010397),(872,20106865608529699711243525526577840162),(873,12765628834200219279389),(874,1067475718978773158),(875,1062978718233223343),(876,98967590600734),(878,6862891440531216744481),(880,202867680837692),(881,3416427),(883,3481963),(886,8670969634721742938251),(887,9224466535821591634037),(888,810743601982406702),(891,1491040),(892,100067639132328),(893,7932924206094562181166),(894,36574286156395326617550880),(895,1860050425496748114),(896,1616856045618741298),(897,3449203),(900,29319845722928921511723030),(901,4464630030378300047416),(904,229255959773244),(905,1040428282691272873),(908,1085473625619144864),(909,208923115028572),(911,1715922041670615066),(912,27808651554922487624187926),(917,299616249518986732073845473305),(920,684627416971264024),(926,8670960626972128403595),(927,9150566928848098377817),(930,1058449279075721355),(947,1562792506373488654),(965,34156139369251542462447686),(967,96217066496030),(969,837749804301860922),(971,864771402066083904),(972,1126003273486385299),(973,80273610948686),(974,963869287847886934),(976,981864992377716826),(977,80273610948704),(978,1071953480082710663),(979,3449175),(980,36574286205938771480215602),(981,1544798451580813394),(982,36574249303445074409619530),(983,42706114781841733070151474052057235486),(984,1153049610664878240),(985,75566645434560831391613098),(986,279805582297415733729370046486),(987,279807395206457740615961870370),(1000,1121502421899804825),(1001,299616249703458678613349761050),(1004,1099011915781652655),(1008,8781442908838840983698),(1009,67404403669590202182320266),(1011,1094477525197996179),(1082,810745251451174942),(1083,1491022),(1084,3383655),(1085,1117019159009239136),(1086,1117024659184681049),(1087,621520860021627719565418217502),(1088,3449209),(1089,1697919188905623600),(1090,1085473625686343855),(1091,1026940026482163865),(1092,1523894),(1093,284755528881373903497283764246),(1094,9261233907786281304210),(1095,299615645461932312132019552281),(1096,36574286124865180886564896),(1097,13872496542763753201752),(1098,968374537145409671),(1099,1126033511599718517),(1100,5192913425823259307701114865615048),(1101,36574286196931022469922886),(1102,3481959),(1103,8818512056613516525702),(1104,287236849531992826346637746214),(1106,1094475876802961555),(1107,1094477526137757846),(1108,828762948495417479),(1109,1071953480082866315),(1110,12886425774),(1111,77380403125894095123636397),(1112,9224489063168194584754),(1113,9482666894264565645481),(1114,74961998034795331998515350),(1115,284755528844466903997535723546),(1116,35063091988392191936053318),(1117,9261351020069498773677),(1118,279807093713012229090033926223),(1119,36574175489444981777039408),(1120,5192893617572524145707394207645742),(1121,13208337187768711700559),(1122,8781695141208057634991),(1123,1558295504352419866),(1124,3121505),(1125,1715924790516776992),(1126,963850593868234838),(1127,1932097572630626336),(1128,3514721),(1129,3481935),(1130,9445818439364708212896),(1131,1085466478122491934),(1132,3383643),(1133,2892123),(1134,1558295504352436253),(1135,77378373736319416909693084),(1136,35063091983885842455773222),(1138,3383639),(1139,3088727),(1140,1697905443869343766),(1141,36574286084332233813327894),(1143,614091405253456352157563600921),(1144,3039579),(1145,8781442908839042203787),(1146,9445602263833211412640),(1147,136345415245854),(1149,2892119),(1150,3416445),(1151,77380440028378443594170535),(1152,64684652643872754857623598),(1153,9445602263833748152473),(1154,14315123807345938333762),(1155,999917328870326343),(1156,8191327264457341853834),(1157,1490991),(1158,1491118),(1159,14020070494803673833564),(1160,178113754701155747513653444097821471561653604296695838),(1161,77380476696670666726195373),(1162,1157528470878044299),(1163,824241204979908742),(1164,8781708627814328426662),(1165,34156139369260888915304480),(1166,1697910391738466333),(1168,8781708628364822446255),(1169,1855549574648365112),(1170,73148203422957272563351750),(1171,69521425955105635021537414),(1172,3383631),(1173,6789226069126523510922),(1174,9445818464107209760944),(1175,3416411),(1176,9445602263833748349104),(1177,1130506316646342686),(1178,42540123643161972552212563801826230440),(1179,31435871735624143372337174),(1180,1044962120432017583),(1181,1589832798050156604),(1182,12483674158),(1183,1523886),(1184,106113676853276),(1185,9261130318940826394688),(1186,589328374592835523715018383532),(1187,1573038),(1188,13208413754460270542886),(1189,8228094636420488282251),(1190,783706608773414958),(1191,1089999759597133854),(1192,68915893012521213693763723),(1193,5192910949640875522083311016345768),(1194,8892199937224012578862),(1195,8781519474430888452238),(1196,9224241334399477915818),(1197,140754200338616),(1198,842274297670189203),(1199,842274297670213779),(1200,9445818464105934692528),(1201,1630361895557636173),(1202,1715924790516842528),(1203,74962145626768368505028776),(1204,9224444022772263788717),(1206,3383659),(1207,4280081524847911862304),(1209,792727553399939208),(1210,34156139382775536759210026),(1211,3383667),(1212,36574286196933221828493368),(1213,3039601),(1214,42540123643161972367713597317381947542),(1215,1126002723596443802),(1216,4464634542775094181944),(1217,7121276478999942758446),(1218,2028404384168011861222355525255174),(1219,136347294523422),(1220,3416435),(1221,36574286205935472274456632),(1222,5030616994168034204623977539108894),(1223,1612380482732572742),(1224,34760417784597621097512998),(1225,1071959527463968907),(1226,633900564749477784462659281063),(1227,72844901899249360240484494),(1228,1711431637323751453),(1229,9224444022773874122891),(1230,9224444022773874024587),(1231,599232499111751435999570624679),(1232,1071960626908471438),(1233,1103514963975757970),(1234,9445602263833748308137),(1235,864795044317896860),(1236,633897239760607875672899977280),(1237,1711429987989159996),(1238,1126002723126460459),(1239,950360688727310483),(1240,1153054011731779760),(1241,8744815139666842198046),(1242,1860035030454779926),(1243,77379812717469548894117952),(1244,1071983720075436198),(1245,75566055066682431542345875),(1246,9150449853405299318936),(1247,1697914241036337190),(1248,77380144857966260683808911),(1249,98416425255046),(1250,13872496542762007986201),(1251,5192910949640801699052377146253479),(1252,864790096045736000),(1253,62127843434526),(1254,34156102421726246828736538),(1255,75566645222872955261149354),(1256,69519986937908557633470598),(1257,8486326530506415587462),(1258,1153027619627073696),(1259,828762947891355783),(1260,981870491076845706),(1261,1094477526070509718),(1262,9224466514380846350490),(1263,8966194082950403145882),(1264,9224241334398806737050),(1265,8818412964777196601498),(1266,119311374540934),(1267,8006837271084338921606),(1269,36574286124867378299011097),(1270,340323577735451248531716837527505693245470),(1271,75869245202758492978659353),(1272,75566497802060347382907018),(1273,1094498968359362743),(1274,133056142303399),(1275,8486502191235264069766),(1276,619040749994482874311559561354),(1277,75566497802060897743159500),(1278,8892118868581959295122),(1279,1630365194696540234),(1280,109412682498185),(1281,109413823348873),(1282,29319698144468883111936022),(1283,9445602263833815261337),(1284,1094477526137757862),(1285,104576031414278396255133725),(1287,1126034609567867050),(1288,1153055111243350203),(1289,123314123386407214513717314),(1290,29319845736440270149648410),(1291,9224471048769685119159),(1292,13577312604388663763017),(1293,783688464079659054),(1294,869296445190406174),(1297,5071191717198030861913505083490334),(1298,8486331036855090659496),(1300,1121502422705299632),(1302,3984933613069542883357),(1303,8966176068551893532811),(1304,58035339234529919429312576),(1305,13577312604388730871887),(1307,8929061901822569136274),(1308,1153058959332794590),(1309,8892402627248079052966),(1310,1121521666105204940),(1311,1071952930192834726),(1312,3984933617467656503325),(1313,12987052816778924392473),(1316,999917328869826631),(1317,9224214310602556022938),(1319,8781695141208057634985),(1320,1126036812014010561),(1321,134706416484541),(1322,1126036812215468254),(1324,9445854489054595702953),(1325,1040432681274695830),(1327,1153027619828400281),(1329,1117010367009726510),(1331,1153052362262954171),(1333,1612398074918617126),(1335,9224439512026951860429),(1336,9224466514930870706330),(1337,8486466149785069477952),(1339,837755298839748666),(1340,1914088672081821738),(1341,140752857792632),(1342,896317493198766215),(1343,12618090910408166268950),(1344,101167352037427),(1345,134706416558269),(1347,616567892894588971334980010152),(1348,1071958427885191337),(1349,1071983720074961031),(1350,986391685037899930),(1351,41543283761114278759935602358188392587),(1352,106115557081245),(1353,9224471048766463598739),(1356,75566645218362758362513550),(1358,279806791223248854756226211866),(1359,279803768687284843354467311642),(1362,1058473471284658342),(1363,119857237205085),(1365,16175194339),(1366,9261107793801568936074),(1367,27808651514382943346966542),(1368,9445602263284059644064),(1369,6241869854),(1370,128650444644382),(1371,1711427238136086558),(1373,1491121),(1374,5192913425823259307701112717869223),(1375,1711471769833791580),(1376,12987016787981905813536),(1377,589330187723269991831885406374),(1378,13577348635934797389872),(1379,12765628834750780792858),(1380,58829979607070),(1381,8191345281055680061597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1319549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c0a3816d0501 0x1e40d58945110a 0x18e42c082251362 0x1fc203cc069017a) (w 0x5f621c80c786ca 0x160411289b112f9 0x1a40b680bd0c72 0x61c0b083bc830f)) (q (w 0x8940f48639110a 0x5b4147808f0b02 0x2bc49b418780d2 0x22c39b83650152) (w 0x1fcc26388b4849f 0x22c3fe850f049e 0x93e04587f10c92 0x135c31788b11005))) (q (q (w 0x16a43f9853b116a 0x1b041ea83650dce 0xe6c36985e5155e 0x93c3fa80e30966) (w 0x5a42c087530fe2 0x1ffc03581050ffa 0x15bc09d81d10116 0x9e44cb88af0abe)) (q (w 0x5ec0c38945054e 0x160411289b102da 0x2f4147808f0c72 0xa1c03cc07900d2) (w 0x270205ec0bd00d2 0x26c405e894503b2 0x1a4147808f0c72 0x160403c820b055a)))) (q (q (q (w 0x8ac0364069844a 0x10ac52940798c72 0x14ac51481670c0e 0x91c347808f8462) (w 0xa9c31c895b04c6 0x1a449f890d00f2 0x27cc34f89e6817b 0x61e3098aab0afa)) (q (w 0x18cc4b084450909 0x35c1648613030e 0xd040b386070856 0x28a417a82a70c72) (w 0x112418c86f0830f 0x61c1188079049f 0xa14141802d073e 0x24fc48682a7017a))) (q (q (w 0x2ab4170426380d2 0xa3e004809505ba 0x140c174844514cd 0x35c14780c9088e) (w 0x98c17a85dd067a 0x61c11881850afe 0xb41cf81670c0e 0x1e405e82850506)) (q (w 0x243449f8639054e 0xc6433640bd80d2 0x256434d82e0830f 0x2532131c2f502c2) (w 0x8d419d4187830e 0xbd4486829d0c72 0x1f4a11ac069127e 0x1d3c3e087bd01c6))))) (q (q (q (q (w 0xc643e687cf0f7e 0xa2c4aa833a857b 0x12bc23885d10d2a 0x1ccc3e787bf0f82) (w 0x1a521b5c6390f9a 0x261c23884af0516 0x1e1c3bb87790676 0xc6422487850e5e)) (q (w 0x2f4034863906d6 0x8c44d2436b846a 0x151427580070717 0xb840d980ef030e) (w 0x1d141b5824705be 0x243431c82f90272 0x24fc30b8235017a 0xa121cfc12100d2))) (q (q (w 0x3f404a800d0546 0x29021d6c1b3037a 0x1e1c3a5877908e2 0xf9407683190e5e) (w 0x13221dec55f0242 0x168c2d483bd0182 0xa1414183a10332 0xb7c173832b064e)) (q (w 0x151427584dd075a 0x243431c82471422 0x24fc30b8235017a 0xeb61cf857d00d2) (w 0x93a1f0c0c10509 0x8d4034822b0462 0x2c00681868463 0x1bec143424f800e)))) (q (q (q (w 0xf8c1f582bc87c7 0x1cba1f1c90d0632 0x261c20f847107fe 0x1d2c3bc8a090f0a) (w 0x61c0b983e30f0e 0x61e367890d127e 0x11c423180930e5d 0x1de43c28987083e)) (q (w 0x107a049c7870e96 0x3042e8873308e2 0x73c3e7874f0f82 0xa0c0498319057a) (w 0xf8e367890d050e 0x1d3c3e080e30879 0x2ada1f2c3190f7e 0xf943bb87791196))) (q (q (w 0x157c1ea855d072a 0x5d42d185a909c2 0x185c48683e30332 0xf96367857d127e) (w 0x6f41f283ad145d 0xe7c09080bd121a 0xd34127833b05ce 0x15f411889b1127e)) (q (w 0xf9603482350c72 0x1f9c0cc85490b45 0x185c2a283ad1412 0x93c1f28187048a) (w 0x8d42be89b1069a 0x8c431c833b05ce 0x243405e8121073e 0x24a1f5c069127e)))))) (q (q (q (q (q (w 0x1b3c48680c3057a 0x61c12283eb050a 0xd34173824f07ca 0x1a4486893f0676) (w 0x8c44d88235017a 0xe7c09086390afa 0x93c1d686b2830f 0x41419382a306d6)) (q (w 0x24fc11a890d030e 0x15f411889b100d2 0x93a0c3c1210c72 0x61c1a087190546) (w 0x24fc31c857d1362 0x8c411a8069121a 0x93e18c86d8830f 0x1c6415182bd9306))) (q (q (w 0x243449f86390682 0xe7e118823500d2 0x8d403482bd1219 0x1c5c25788ce857b) (w 0xeb62d4850f0be6 0x73c1f2c61305bd 0x76425785d109a6 0x22042f9850f0b46)) (q (w 0xf5426888910d96 0x18e43e08471075a 0x1f3c193828b0242 0x41418c87330f7e) (w 0x2364241836a875b 0xf5426886c707d7 0x484034890d127e 0x18b41cf8327020a)))) (q (q (q (w 0xfac38643f39556 0x18e42d5850f0be6 0xc9c1458121121a 0x11c41f98aab0c5a) (w 0xe6c3e081050e66 0xeb40c387c90f76 0x24fc118839f057a 0x1a418c87cf0f7e)) (q (w 0x91c1b543eb817a 0x24341f581d905be 0x18b419381050242 0x8c41cf82bd075a) (w 0xeb6034893f017a 0x28521f5c2471161 0x171c17083e901c2 0x1a542e7836b048e))) (q (q (w 0x484034890d127e 0x11c43bb84af073e 0x1cbc05e87870ef2 0xeb4397877913de) (w 0x2f41458105064e 0x1bc21b5c39f0242 0xdac1a6824f849e 0x8d4034893f0c72)) (q (w 0x66428e436b8462 0x56c3168613055e 0x236436987ba875b 0xc642e886210e3a) (w 0x5d40e843f38966 0x1126504843d8a8a 0x1d3c1f987cd039e 0xc643e787c90f7e))))) (q (q (q (q (w 0x91c22441cf8546 0x150407089ac87e7 0x16c41cd82370922 0x5d43bf894f0ee6) (w 0x25dc1f187850f02 0x188438e88d912da 0x12cc1f98785130e 0xeb40e787770e96)) (q (w 0xa8c19d82e71522 0x24fc31c818706d6 0x8d405e8069121a 0x61e1cf81210462) (w 0x16c411b80930501 0x484486871d12ee 0x1de20e7c785130e 0xeb6310836b8972))) (q (q (w 0x1dfc4c3894f039e 0xb9c05e874b0f0a 0x8c431c833b1522 0x1f020e7c069073e) (w 0xf8e38e86210972 0xa0c11b85b112ee 0x1f02224c7cd05ce 0x112223aca63083e)) (q (w 0x1f343e385d109ae 0xc643e787c90e9e 0x2a4405e890d039e 0x1a411886390676) (w 0x73c2bf8a3a839f 0x1bfc38e41cf85d2 0x15e4537861f07d2 0xf0c25244498abe)))) (q (q (q (w 0xa1437d845101f6 0xd9411b83e90f7a 0x13ec2d885af06ba 0xf8c30c887912ee) (w 0x174426b84490b56 0x1d3c3e687c70f76 0x18c430c87cf0f92 0x1c741d643e3855e)) (q (w 0x24c14243ad8632 0xeb44bb85b1046e 0x1e143bf8987129e 0x5d41f183190e96) (w 0x24340e781690332 0xd340c38121017a 0xcec54882e7127e 0x1a41cf82310c72))) (q (q (w 0x131c53341cf82be 0x261c11986aa875b 0x1e1c3a587850eea 0xb9c09080bd0632) (w 0x8c41cf833b1522 0x61c0e7857d075a 0xf8e31c8069127e 0x1d3c3e685d108e9)) (q (w 0x15f41d683e30f9e 0x61c09080bd039e 0x18e419d8a9105ce 0x1a4118893f073e) (w 0x257c07d8154839f 0x16a42a483bd05ca 0x5cc0cc857d0b46 0x91c50483f30a8a))))))) (q (q (q (q (q (q (w 0x8d405e890d039e 0xb9c49f81870c32 0x8c431c833b1522 0xd341278069073e) (w 0x8d4034893f0c72 0x225c23941cf8462 0x169c263849d07aa 0x8d612386191422)) (q (w 0x76411a8aab07d5 0x186412382e105be 0x25020ecc7870516 0xa2c4c386950972) (w 0x414397878708e2 0xa8c15e81d90f0a 0x4840c381cf064e 0x243405e8231073e))) (q (q (w 0x1de431c8069127e 0x225c34a41d98632 0x1af425c849d0463 0x3dc0d981d10e9e) (w 0x91c17082df1162 0x1f3c238828b0c32 0x1a5211ac1050e66 0x8d43e685d104aa)) (q (w 0x61c090893f0c72 0xaf41cf83270516 0x1f04238890d0546 0x76439980bd0f9e) (w 0x1a60e7810500d2 0x2f623884b90d29 0x12ec25e82ef0da1 0x61e30e861f0b1e)))) (q (q (q (w 0x158426b82130c3d 0x119c1b28936839f 0x38c259872a83b3 0xe840c98a088427) (w 0x13ac1a48944846b 0x218c2e8886084ab 0x1a1c2e88480857b 0xaf4003800b001a)) (q (w 0x81413c82de873f 0x1f8402883bd8c5a 0xef410443e38012 0x2c0068150877b) (w 0x1a3a224c4eb000e 0x85c1a644518476 0x11d621282c888e7 0x2132241c5d110dd))) (q (q (w 0xcea24dc7630966 0xbd44ac849d83ea 0x16c44bd858e8977 0x1d4225ec4d70a22) (w 0x4ec268c74b062e 0x222401c82f109a7 0x134c15a4503856a 0x1f6a28ec8890072)) (q (w 0x1bda291c777062e 0x152628e85258972 0xadc2a6c21d0675 0xb8c02c80fc856f) (w 0x24cc3ba45738f32 0x1dfc4a788c28af3 0x14442f7457f8eea 0x3e44dd82e08b2f))))) (q (q (q (q (w 0x16ae23385fc8b53 0xf7451981110b21 0x6e42c289ce8223 0x15843f285cb8c2e) (w 0x1e343ef82230222 0xc6c485890d062e 0x1474177850305ce 0x48456086cd0c96)) (q (w 0xaec2a488890072 0x179637b82b500d2 0x88c2b085cb0f01 0xc6c485890d0222) (w 0x1474177850305ce 0x48456086cd0c96 0xaec2a488890072 0x1d9437b82b500d2))) (q (q (w 0x1f92088c5e50ef6 0x21da281c781062e 0x2a7c29141118222 0x1f9c07080f90dee) (w 0x1c4c0b784e101b2 0x1be42688207072e 0xbdc17a82f90656 0x1a415d80390242)) (q (w 0x185c0dc8557056a 0x222436b83950b0a 0x273a06cc877121a 0x6e42c280d90446) (w 0x157c2b085030c2e 0x1a415d8889121a 0xae437b40d9856a 0x5be15a80690576)))) (q (q (q (w 0x1a415d83dd0ded 0x232456042b9856a 0x134437b84b90c46 0xe409089cf05f2) (w 0x185c06c81110576 0xad4034890d0b0a 0xcae55d88771112 0x10740d486630d21)) (q (w 0x424083848f0392 0x41e02383450116 0x164400b81c708bd 0x192c0b783cd0a7e) (w 0x39c072892912da 0x26ac4e6871d0e4a 0xaec485808b0966 0x36408882b500d2))) (q (q (w 0x140c43b839b0572 0xbe42c540e78656 0x134437b84af1356 0x189c30c852301ce) (w 0xad403482bb1112 0xcac28180d90222 0x16ec29140d990ee 0xb8c37b80e101ee)) (q (w 0x1a415d888905f2 0xcac2818111056a 0x2b0437b40e790ee 0x4844d5872711a2) (w 0x1a415d88890072 0xcac2818111056a 0x10142e1416f90ee 0x1344292816e838f)))))) (q (q (q (q (q (w 0x5be3b880d901ce 0x1bdc25c893b1581 0x1f5406c80e709a2 0x140c43b816f062e) (w 0x222401c81210656 0x44415a80690576 0x2344560887681b3 0xe409089ab0e4e)) (q (w 0x44415a80690576 0x222406c81b90a06 0x12e426940d9921a 0x222415a803901b2) (w 0x114413140d98dee 0x88c11782290db2 0xcf419c862701cf 0xb9c176876f027a))) (q (q (w 0x36436488fd1356 0x4143be808b0eda 0x1df407341118a6e 0x1dd406080de81cf) (w 0x1e1c36c84630076 0xce43e882f705ea 0x189c558403b88ba 0x8bc11480e70db2)) (q (w 0x484099876f0076 0x22c3b684cf0996 0x8bc36c403b820a 0xd040b7c2f705ea) (w 0x21d424b41c9867a 0xa14143823b02da 0x44414c803a8573 0x116201dc0d90a6e)))) (q (q (q (w 0x118c2ae877513ea 0x18dc359878700b2 0x18a4315845d0c2e 0x5ec27085568223) (w 0x44414cc9471366 0x18a4045876d0c2e 0x9740ba84e08223 0xaee123861708a2)) (q (w 0x116431b88f70ee9 0x11740bc8031128e 0x44415d43178c56 0x18a418b866d037a) (w 0x91c082895f0efa 0x36413f808b0eda 0x16427285548223 0x185c1a686b303be))) (q (q (w 0x185c3be82bb0532 0x1db40de80d9048e 0x159c1bf42998116 0xb1417384550abe) (w 0x11b4288833b0eea 0x261c0c9846308d2 0x1dfc55e81850f0e 0x18c42c28583128e)) (q (w 0x4143be80030532 0x1e1411d823708ba 0x9fc045876d048e 0x16243c0811101b2) (w 0x4f406f41118e5e 0x19b40bc8023128e 0x257c22e827f0222 0x1db406c872f020a))))) (q (q (q (q (w 0x1adc21d40238116 0x16cc3bf870706ca 0x1ddc26483f51472 0xb244d1842f0e7a) (w 0x1db430b86090b9e 0x1dd43c287730116 0x1b34325867681bf 0x834267820f00aa)) (q (w 0x1dbc4a38133040e 0x1e1c06f86290c6e 0x19b43ba81bd08c6 0xa1c05680bf0182) (w 0x8dc123823b0046 0x41406c895f08ba 0x1dcc1ee808b0eda 0x1de4397803b0f02))) (q (q (w 0xd443528a868047 0x137c182816d02f6 0x18dc2ac8969128e 0x44630b80d90c52) (w 0x9c42c283a11579 0x18243198a390332 0x16426481110086 0x1e1c16f82e501f6)) (q (w 0x1dd43368463037a 0xa1414183e1017e 0x36422e895f0046 0x162408181050efa) (w 0x1cbc01d87810c2e 0x8e045876d0ef2 0x48409981c90edd 0x22c3b6841f030b)))) (q (q (q (w 0xfd42e387848577 0x195c05c42c587d2 0x114072801b0002 0x11ec3848435091a) (w 0x133436388d911ca 0x3f40de82de8003 0x107c4af851905ce 0xfd416287850b9e)) (q (w 0x9d4244800107d2 0x185c08187650ee2 0xf843ba808b0eda 0x23f406c872f020a) (w 0xcf200dc4cd0d92 0xb9c176876f027a 0xfe43c24045820a 0x1dc41f4841b0b8e))) (q (q (w 0x1c242e7877b0eca 0x19b41af83670082 0x2b405f87730872 0x29042b3895f050a) (w 0x1b1c47280450576 0x1e0430b8185099a 0x1dd4045876d0076 0x364397810507c2)) (q (w 0x1dbc31b80b0808b 0x137c09982c506aa 0x25a42ac801b0e42 0x38407d80590eee) (w 0x19b40de891505ca 0x257c14280ad017e 0xf843ba80450c52 0x185c2c4810501b2)))))))) (q (q (q (q (q (q (q (w 0x1db4397803b0f02 0xea42a3401b8116 0x27d41df8886808b 0x30422d828708aa) (w 0x1ddc1fa87750163 0x185c3be83e9008a 0xd2a05cc1bd0f0a 0x1adc357870d1126)) (q (w 0x132c383897707ba 0x1e1c4c381130b66 0x4099876f0c6e 0x1dec3b2877104ea) (w 0x1e1411b872f0076 0x1db406c801b048e 0x27d407a40018116 0xa1c208842108b2))) (q (q (w 0x43ba80c10162 0x91430b877d0912 0x18a42c480b9037a 0x1e0400d82470c56) (w 0x1db439781050076 0x1562000c0d90116 0x1bb4171804f078e 0x43bb80fb0752)) (q (w 0x1e0430b8589037a 0x22c3b6872f0076 0x1e1a000c6290c56 0xf7431b84cb0226) (w 0xa1c0bc8773128e 0x1dc4000866d017e 0x1cbc082877b0eca 0x6c1238785048a)))) (q (q (q (w 0x6045876d01b2 0x2fc143817f1579 0x2af42c18298809f 0x1db411d82470efa) (w 0x11fa058c0d90116 0x11406f86310f66 0x1ddc1f483a90e7a 0x3043ba8a7f0e12)) (q (w 0x6f40588287015a 0x23943c3804f0cda 0x61426686c70226 0x8ec12287850002) (w 0x8c00d8237048e 0x162401d87810c2e 0x1df4045876d01b2 0x1de43bd87650ee2))) (q (q (w 0x15fa000c72f020a 0x154287847d0dae 0x168c304817b0ee6 0x235c4c382ad0412) (w 0x414123823b0f0a 0x1a44a381b70b02 0x3642e7808b0eda 0xb1407d87768037)) (q (w 0x2b4384893305ca 0x6c1f082850eea 0x1b1c2af85cf10f2 0x3642668a41083e) (w 0x1dbc1768133020a 0x1db40348947036e 0xd943b9401b8116 0x1c7443c84f90047))))) (q (q (q (q (w 0x143c30485cf0c42 0x118c021877f0f0e 0xa0c3ba816902f6 0x1a44a3810507c2) (w 0x125a01dc0d908ba 0xec11d804391ae 0x1db406c80090036 0x1dbc17687790116)) (q (w 0x6e03489470b02 0xee4af88a90cd9 0xb940e880590dad 0x181412385c502f6) (w 0x157c2e789870f0a 0xec0db8a41083e 0x1db406c872f020a 0x30415c40458116))) (q (q (w 0x1e1c02284630eea 0xec00d86270c6a 0x4cc176858112be 0x1e0c034876f128e) (w 0x22c3b680d90002 0x639781050ef2 0x6e04589930ed9 0xce43a2862701cd)) (q (w 0x36417c8139140e 0x116082808b0eda 0x1142027c67909c1 0x2c617282e305fa) (w 0x9fc36c82fb05b9 0xae4104820d0432 0x1c405380b10c5a 0x6dc07980090efa)))) (q (q (q (w 0xbec11d82dc814f 0x251c09b80a68173 0x22c3b680d9008a 0x43a5872f020a) (w 0x82c10f8450808b 0x1db401d80d8814f 0x11439781050116 0xa14114845081bf)) (q (w 0x257c33680bf07fe 0x251c17c81390672 0x43a5804501be 0x1db406c872f020a) (w 0x1142022c77d0116 0xce406fc229045e 0x251c3be82f90276 0x396045876d01b2))) (q (q (w 0x60407ac1130999 0x364514833b0f0e 0xc6c3bd87650ee2 0x10e2081c0690f06) (w 0x1b1c3db88e506c6 0x133452083ed0ba6 0x1dfc23287090576 0x24c29387750c6e)) (q (w 0xa1c0d280ad018a 0x11440c48173006a 0x37c08182e705ee 0x33c3b287710efa) (w 0x91c3c280690f06 0x4c4045876d01b2 0x39402287790e96 0x1c6c0f34035928e)))))) (q (q (q (q (q (w 0x1c3c06f806711fa 0x99c22884710be2 0xa8c4778787130e 0x1e1401a828b054e) (w 0x22c3b680d9048e 0x251c02287790efa 0x39609d833e806b 0xbe416f81038c4e)) (q (w 0x4de4a3808b0eda 0xb7416f861901f9 0xa8c0b9828281fb 0x3f417a82f7000e) (w 0x1df4045876d01b2 0xa7436c40fd8cda 0x4ec114822f0392 0xbe409b82df0c4e))) (q (q (w 0x364336803501fa 0xd64a3808b0eda 0xbe407980df05b9 0x1df4045876d01b2) (w 0x37c06c40fd928e 0x4de3be808b0eda 0x1ddc3c08a9d0ee5 0xb7c07080fb0c2e)) (q (w 0x22c3b6813705ba 0x4c44a380690f06 0x1de401a80fd0e96 0x22c3b6816f008a) (w 0x16451740fd928e 0x261c3c087850ab2 0x290420f855f0ac2 0x189c31481810c6e)))) (q (q (q (w 0xc6c045876d01b2 0x96a09bc0690f06 0x171400a81ed09aa 0x1e1428d80a5048e) (w 0x173c32088790c96 0x107c36386cd0226 0x1dc406c8471099a 0xb9c3b4877b0eca)) (q (w 0xbd436c81890262 0x15843c0861705ee 0x1db44a380690f06 0xe9c51e40158116) (w 0xa1c27080c90ab6 0x181c0cc85271412 0x29630b80030c12 0x28c32a805f0215))) (q (q (w 0x1ca43db86910ca6 0xaec310846f08d6 0x543c380a50b9e 0x15842b385690f02) (w 0x1d943b8877d0abe 0x10403487830ef6 0xbd436c82a30312 0x364045876d05ee)) (q (w 0x251c09882e7026e 0x23441a7405f819e 0x17c31180a38e4e 0x251c034878305ce) (w 0x1de43a58131006a 0x91c1f2405f808a 0x13340898785014b 0x17c514878708e2))))) (q (q (q (q (w 0x1db406c874b0262 0x1dec3b287710116 0x1a43c180450ef2 0xb8a02fc0fd128e) (w 0x17c17c80f30206 0x22c3b6803501fa 0x3bc16e4035928e 0x27ba07ec2f900bf)) (q (w 0x254142828b054e 0x1d2c098879905ba 0x1db406c824501fa 0x24cc38441038116) (w 0x2543ba82e508ca 0xa8c14280ad0186 0x40c17a82f70db2 0x91407e874b0262))) (q (q (w 0x22c3b680d9006a 0xd64a380450ef2 0x1e1c2e386371579 0x290420f80150b9e) (w 0x2640ba877508ca 0xa8c14282830186 0xbdc3a586d90262 0xb9c17c82d305ea)) (q (w 0x9144a380690efa 0x56045876d01b2 0x1e1c47784710461 0x364142828b054e) (w 0x27404a874b0262 0x1143bc82e101de 0x22c3b680d9048a 0xa2c09089ee8207)))) (q (q (q (w 0x74c1a6806d067e 0x40c31386170382 0x1db406c8009002a 0x251c02287790116) (w 0x25944874015806a 0x196c560410388e2 0xf2c3b98a3d07ba 0x13409d807b0982)) (q (w 0x70429780c900b6 0xa1414181d3005a 0x1e1c1538a29067a 0x1de43be80d90206) (w 0x189c00a8045019e 0xd416c82d30c32 0x1e042b086130f0a 0x1e0c045876d0c2e))) (q (q (w 0x287203dc94700d2 0x48419f833d03a6 0x36431382d300f6 0xd44a3808b0eda) (w 0x13541f5878480f7 0x25b447e853d121e 0x1db406c86c70d92 0x42e2b087870116)) (q (w 0xf540418037003d 0x19b43c0810b0996 0x6c40e981b303ae 0xa8c3c386d908e2) (w 0x33c06c829d054e 0x4840d380690f06 0x19b200fc08b0eda 0x6f4512828302fe))))))) (q (q (q (q (q (q (w 0xce407380df045e 0x4c43a582f9003e 0x22c3b680d90242 0xa0a00fc9470efa) (w 0xde2288a2502fe 0x224c26a850d0efd 0x8dc01789870b62 0x282414182870f0a)) (q (w 0x6cc336803702e6 0x22c3b680d9037a 0x18a403487830efa 0xde4a386370f0e) (w 0x18743c284d50ddd 0x1e042b081030a7a 0x25dc47e8881006e 0x1b1c36486cb12da))) (q (q (w 0x60431b84cd0f0e 0x33c045876d01b2 0x251c03487830636 0x1fa01bc01f034e) (w 0xcec17389ab0c9a 0x64c0cb8053009a 0x98c48986d90382 0x22c3b680d90506)) (q (w 0x7c4a380690f06 0xd400a807b006e 0x14e3c08779008a 0x36416580e70675) (w 0x251c029808b0eda 0xd400a807b006e 0x2a92029c779008a 0x1dfc287817f14fa)))) (q (q (q (w 0xa12073c8930bda 0x40e1238a09005a 0xb40b984510509 0x1144117833a826f) (w 0x19b409b82830596 0xdc02981bd0366 0x1df4045876d01b2 0x11401a801500f6)) (q (w 0x1e0201bc779128e 0x11c40d984cd0216 0xa9c15187870db2 0x1ec00f8037053a) (w 0x1e0c01a81a7002a 0x1db406c894700d2 0x5602287790116 0xc5400fc10b0999))) (q (q (w 0x1144150889513de 0x22c3b680d90db2 0x11406787790efa 0x7a01ac28b002a) (w 0xaac3c389ef08e2 0x6ac0db866d006a 0x22c3b680d9034e 0xa2c00a80450ef2)) (q (w 0xd64f6877e803f 0x1c4c155862d0692 0x1db406c8a890336 0x19b201bc28b0116) (w 0xef4029c3e300e6 0x22c3b682e301b2 0x1ec0518abe80f7 0x1db423086d90432))))) (q (q (q (q (w 0x5e4336407b8116 0x864103801b0147 0x18b44f782a10db2 0x1e0400f803700f6) (w 0x54022877901b2 0x19ec560401b8516 0x19e4035877307ba 0x155c1ca86c509c2)) (q (w 0x2a2436c89b30dae 0x185c0dc858508c2 0x22c3b680d90036 0x19b200dc0150ef2) (w 0x296c33c802700aa 0x155c1ca86c509c2 0x6e430b89b30dae 0x7e2c2808b0eda))) (q (q (w 0x112c31981110c75 0x138402c85c70882 0x5ec06482fb0cda 0xa1416f82e502f2) (w 0x11444ac8a0f0506 0x114067877d0db2 0x6e406c801f04ba 0x1614045876d0c2e)) (q (w 0x87c1034037802a 0x161401b804582da 0x22c3b680d90372 0x6e00d8589002a) (w 0xada01bc66f0351 0xa84141407b8c6e 0x42e3be86d908a2 0x6ac0bd8587147d)))) (q (q (q (w 0x1b64088c08b0eda 0x1b620b7c2ab0542 0x22c3b682631226 0x44406f89468303) (w 0x674085822d07ee 0x22c3b6823b0efa 0xcec1418609071e 0x251c17b82a70c6e)) (q (w 0x1e3a088c08b0eda 0x65e045876d048a 0x2540e4c0510cd9 0x8c614482e5004e) (w 0x81c102862d032e 0x4440d58219032f 0x1db2088c08b0eda 0x65a118c08b0462))) (q (q (w 0x864045876d0356 0x99e30b8556832f 0x17bc2d784170399 0x1c0c379871d0bda) (w 0x14f4372896d1102 0x1d943b8894f0a22 0x1e143c085610ef6 0x5541228282839b)) (q (w 0xa662828a8b0342 0xa0c04b87a50cd9 0xd7447542b7850e 0x6843c3893908ce) (w 0x173c0e886d90556 0x1dd42e385cd12fe 0x19b40618099012a 0x184c4ed80ad0f4a)))))) (q (q (q (q (q (w 0x6ac0dc82b5048e 0x22c3b68947036e 0xb16082872f0516 0x2b43ba84670805) (w 0x42c05a80c30f0e 0xa64287866d06ba 0x1db42828a8b0a1a 0x414397828b0116)) (q (w 0x10dc4c387aa8533 0x1dd44bf893308ce 0x1e9433680c3012a 0x1b642288289015a) (w 0x1e14082872f0efa 0xba414c877f129e 0xad40d581b70416 0x251c045876d0372))) (q (q (w 0x17c214cc787058a 0x23943868317930e 0x67c3b9432b8f0e 0x119c1958439033f) (w 0x2d406180ad0eea 0x1e14082872f0516 0x251c045876d056a 0xa640d08787058a)) (q (w 0xd160bc84c28657 0x22c3b681b70cda 0x16a21a5c2b5128e 0xe6c3bb8619098e) (w 0xd3e045876d072a 0xc5e3c3828b062d 0x25b42a0834f0ee5 0x1b6413583170e1a)))) (q (q (q (w 0x69c1a5832b02da 0x1db40dc87810356 0xd3e15a89470116 0x5a40bd887904b5) (w 0x6842f982990e1a 0xa2c4a382b50a1e 0x9bc2e2425b8f0e 0x5b40bd86d903a2)) (q (w 0xad41238613058a 0x1db44a381ab0372 0xa841a742c58116 0x253c0d5816d0db2) (w 0x6e415a817b0efe 0x16b44a3808b0eda 0x1b641508787070e 0x22c3b681ab02da))) (q (q (w 0xad4082872f128e 0xd3c195834a869f 0xd7e155810a8697 0x6ac15a834f0696) (w 0xd2e045876d128e 0xd3e045835f0ed9 0xa64195815d092d 0x1db40d582b5069e)) (q (w 0x13ea14cc9470116 0xc5c3868879033e 0x253c3c3846704b6 0x5ec36c877f0542) (w 0xad414c816902da 0x22c3b681b90356 0x16b4082872f128e 0x251a0cfc34b0eea))))) (q (q (q (q (w 0xd212dc2a31512 0x1e0c14582e90a96 0x9e405282a700d2 0xa7436c82f705be) (w 0x18f201ac08b0eda 0x3dc024877707f6 0x191c177874b00c2 0xdec48286910caa)) (q (w 0x7ac0f783b709f2 0x163c2c6841903da 0x192c2d9861d0422 0x1c5c43c897711fa) (w 0x44386870f0e2a 0x261c33689810bde 0x15742af839500b2 0x13cc28884e10aae))) (q (q (w 0x1db43bd87650ee2 0x1e140e287870116 0x1dfc4d9876901c2 0x16c426a854b0aae) (w 0x7942f8870d12ee 0x8dc13c8035130e 0xa2c16f82e30f32 0x1e1c0348783020a)) (q (w 0xbdc0528785054e 0x22c3b6829d0db2 0x23f4559890e8023 0xd603487830e1e) (w 0xd4024c3870be1 0x18643c089870eee 0x2943c280110c2e 0x1e1c082872f0516)))) (q (q (q (w 0xa7436c82f7054e 0x1de2008c08b0eda 0x189c19f812113de 0x186082872f0516) (w 0x175c00a86471425 0x9cc28d87790baa 0x1d943b885f10be6 0x1e0c397828b0ef6)) (q (w 0x6ac0f281c500d2 0xa9c3c3808b0eda 0x12cc3a541ed820a 0x19b407c80ef0eee) (w 0x152c13c817f05c2 0x1e144a7890f0efe 0x158429e84d507d6 0x69c3c380690f06))) (q (q (w 0x6cc03087810362 0x22c3b682f703a6 0x23f4386896d054e 0x1b6400881ed0e1e) (w 0x7ac29f4011853a 0x1d2c2518187072a 0x1ddc2d980f707d2 0x25b44bb88fd0c96)) (q (w 0x1c343878715006a 0x1db43bd87650ee2 0x1a43c185610116 0x1dfc2c387690092) (w 0xa2c3c082e913da 0x1a43c181050e5e 0x278c31881c50f0e 0x261c31682df046e))))))))) (q (q (q (q (q (q (q (w 0x1db417b80a50f0a 0x1d2a01ac2a70116 0x1de425c803301ee 0x414045876d08ba) (w 0x7ca019c0690f06 0xcc22a87751396 0x25dc46885b307d2 0x14442f7870d0e2e)) (q (w 0x160c3b4877f0ee6 0xa2c25680350b0a 0x18c43c380690f06 0xb7c13d823713c6) (w 0x2943c289870c5a 0xa9c045876d05ee 0xd42c280148067 0x2243bb40358066))) (q (q (w 0xfd426a855f0f02 0x16cc2d8861d121e 0x1c34387897711fa 0x1cbc14584670be2) (w 0xe0c2434049820a 0x115422d842900c3 0xd435480490eea 0x8dc13d89870066)) (q (w 0x2944f182df0f0a 0x1e1c0348783020a 0x22c3b682f7054e 0x1d2a019c62d0c62) (w 0xd600a813b06d6 0xcc0d581d3067e 0x1b6417b80110c52 0x46045876d053a)))) (q (q (q (w 0x1e14019c9870399 0x11441a788b10f0e 0x1df40d381ab03fe 0x1614316808b0eda) (w 0x1dfc2c087830692 0x12600889470b0e 0x187c11b82e705bd 0x25b4381871d0b62)) (q (w 0x22626b853d0dca 0x1dda0c3c2310409 0x5e433680fb118e 0x1d2c38e88d9030e) (w 0x3841f4809d0c3e 0x27cc17382fd03b6 0x1db412380a513be 0x15841a4862d0116))) (q (q (w 0x16043c185850f02 0x864029820483d7 0xb7c171879904f2 0x251c316808b0eda) (w 0x251c13c819680a7 0x7b625989cc832f 0x1ddc07d80f90cd9 0x61c070817903da)) (q (w 0x76c3a5819705ca 0x1b6402982e705fa 0x1e043b9804908c2 0x18b42c085850f06) (w 0x444a3808b0eda 0x19b407c87768093 0x1db4070805103da 0x1b0c55f40538116))))) (q (q (q (q (w 0x253c3bb84b30736 0x14c17286130c32 0x1db417e874b05ce 0x6ac3b985370116) (w 0x14e045876d128e 0x155c1ca86c509c1 0x5ec0f1861712d2 0x1db40d581db040e)) (q (w 0x115c26441878116 0x19b41bb80f9013a 0x1db4172863300a2 0x133c3bc41978116) (w 0x13dc25986df11a2 0x184c30c894f0eee 0x143c30183d5032e 0x18d42d1892d1182))) (q (q (w 0x61c3c080530f06 0x5ec13c827d0efe 0x81c014812f02d2 0x76c0f189a10e96) (w 0x1b6415f81ab05fa 0x1cbc045876d04d6 0x1dbc1858947020a 0x79a029c0490022)) (q (w 0x235c2d3820900ee 0x22c3b681ab02c2 0x144488866c80ef 0x61e045876d03f6) (w 0x61c0cbc2190411 0x5e413c827d05ba 0x58402980490ede 0x1db400889470356)))) (q (q (q (w 0x1dc3c18a3f0116 0x251c0d586270092 0x22c3b680530022 0xed41be810680ef) (w 0x124427b84fb0a7a 0x236443c896d0212 0x188c394871d0ca6 0x1d2c09782ed0966)) (q (w 0x384028866d01de 0x5a40bc827905ba 0x157c0ef82070412 0x1dec3bf894f00ee) (w 0x1dbc18581050e5e 0x251c0d580a50092 0x185c3c080530022 0x22c3b686190eee))) (q (q (w 0x1dc10c8a2280ef 0x1db40b082bf02de 0x444a381050116 0x1e0a03bc0530092) (w 0x67c4c381cd044e 0x1dfc0e883eb0f0a 0x1db40dc81a70f0e 0x26d2083c9470116)) (q (w 0x171c084c70d07d2 0x119c28782e90be6 0xbc3ba89390a1a 0x2b404a866d112a) (w 0x6e4083817b0512 0x1db416f82e1036e 0x414397828b0116 0x29fa083c787128e)))))) (q (q (q (q (q (w 0x14433c416f88ce 0x30c33681b705ba 0x1c34472816f0eea 0x2b4287802f0bde) (w 0x5ec14485050a1a 0x1cbc145808b0eda 0x19a416e4187820a 0x9f4061866d036e)) (q (w 0x7be44a808b0eda 0xa2422d816914d5 0xfa4499877503de 0x18bc43c89770b5e) (w 0x184c30b894f0f0a 0x23820f9c08b0eda 0x11541ae816907d2 0x1dd40f784590512))) (q (q (w 0x1c342f8845d08ce 0x61c3bf894f03e6 0x1e141748777130e 0x18bc30b86130c32) (w 0xa841378787020e 0x14c03b84510db2 0x22c3b6877d0092 0x251c082872f0516)) (q (w 0x67c3c240118022 0x66c0ca8207058a 0x12600882a3128e 0x2254029c5ab0ee9) (w 0xa2404a80ad0cda 0xa2c045876d05c2 0x1e1c0ca81050e5e 0x16043c1862d0556)))) (q (q (q (w 0x1243b985870efe 0x263400882a3128e 0xa2c045876d036e 0x161c3bf85110b0a) (w 0x16043c182ab0f0e 0x4415189470092 0xa2c045876d13da 0x1dfc1a485850c5a)) (q (w 0x16043c182ab0b0e 0x4415189470092 0x22c4f6876c80ef 0xd242c2862d0516) (w 0x1e0c15585870efe 0xa8c4a380490b02 0x22541b841078022 0xa240568053030f))) (q (q (w 0x1dc08381b70596 0x161c3c1877f0ee6 0x251c3c380490b02 0x440ca82a30556) (w 0x1cbc145808b0eda 0x275a008c0d9020a 0x1c410640298052 0x18dc4a3866d0093)) (q (w 0x8ec1ce86070c52 0x22c3b68a090506 0x2a32029c0d90022 0x1d2c3bb82f901e6) (w 0x1de400a84b9095e 0x1de4a3808b0eda 0x8ec16441078cda 0x1444d04195848e))))) (q (q (q (q (w 0x2940f5819f85ca 0x173c1ce86d90c26 0x1db406c842b032a 0x2b240a441ef8116) (w 0x384079874b030a 0x186416e87810eee 0x7bc50782710c2e 0x1174303842b032a)) (q (w 0x14c083816d0cda 0x1db400880d90ef2 0x2ad452041ef8116 0x1b3c00081310036) (w 0xb9c07d80f30e96 0x22c3b6891505ca 0x18d43c186270ef2 0x7ce13f82b88003))) (q (q (w 0x41c0f786290002 0x22c3b6866d00a6 0x622e80d90022 0x251c029c1790419) (w 0xa0a0f7c6290c6e 0xe740ca8161026e 0xa40f786070856 0x1db43be80010206)) (q (w 0x606c80110116 0x5fc23c8069128d 0x12e400a41ef82f2 0xcec17c874b0ef2) (w 0x251c08886d9033a 0x17fc0f782830476 0x1db406c80110bf6 0x8b424c42118116)))) (q (q (q (w 0x8ec1088679040a 0x1db401481ef0506 0x17ec06c80110116 0x7be00085ff071e) (w 0x812108c8d70559 0xa660ce823180e2 0x1b6215cc38f07ee 0x84408882b90a4e)) (q (w 0x7bc33680010bf6 0x36400882830476 0x19b403b808b0eda 0x7bc08342b983de) (w 0x22c021876c858b 0x3cc05c40438b02 0x160411388aa8173 0x17ec008899505df))) (q (q (w 0x17fc0f7866d058a 0x615c80d90002 0x253c0f7c70109ed 0xae611b82470f0a) (w 0x130402c804b0795 0xb741ad859f0b32 0x178445580b90c32 0x10c11d8a0f04e2)) (q (w 0x22c3b6877d0cda 0x183430485290b02 0x36400880010c6a 0x10c01480528087) (w 0x10e06c80110b02 0x5e410282190215 0x44045876d0052 0x7ac164404b81b2))))))) (q (q (q (q (q (q (w 0x173c50783530db2 0x161c306860907ee 0x22c3b6862d0c52 0xb7a0f5c0d90022) (w 0x76c1dc419f833e 0xfdc0bd86b9058b 0x18cc0cf819506a6 0xcae0388678862f)) (q (w 0x184c164835307ee 0x22c3b685f5062e 0x10c0f5804b0cda 0xc5e06c81610002) (w 0x27fc30e83b10cc1 0x192c373871d1432 0x6a438289770ce2 0x1dfc4a780890b62))) (q (q (w 0x1e141748415118a 0x1de411b8247032a 0xc5c3068627033e 0x22c3b6877b0ee2) (w 0x12c336804103d2 0x15840e2800103d6 0x364008801f0f02 0x1dfa0d4c0430f06)) (q (w 0x5a40bd819f0572 0x182c08886270a1e 0x22c3b681a90c12 0x10c0f5804b0cda) (w 0x364008801f0002 0x189c0f9819e8353 0x173c304860b0222 0x44045876d0352)))) (q (q (q (w 0x7ac025866d01b2 0x1dca088c0010086 0x137c3bb85590bb2 0x38407d80590972) (w 0xb943bc82e706a2 0x182c313891507ee 0x11443c180110c12 0x1b6405c874b0efa)) (q (w 0x6a6045876d01b2 0xe143ba88a10ee5 0x22644a784110eee 0x189c30b86190f0a) (w 0x283c2f085dd0c86 0x5ec3bf81a90b9e 0x44436c810b02d2 0x10c025866d03d6))) (q (q (w 0x44045876d0efa 0x362021c00101b2 0x15fa022c043008a 0x16c41d18705113a) (w 0x173c164894f084a 0x18243bf87730a1e 0x18a42c385850c1a 0x1e1411b80450c62)) (q (w 0x5740b68a090506 0x44045876d0086 0x52021c00101b2 0x11625287770966) (w 0x15840e781f10111 0x114318825d0f02 0xbe454184250e96 0x138417384d9059a))))) (q (q (q (q (w 0xa0c51487850592 0x6640ce877f1412 0x1db40ae815b14b2 0x18dc3b480110116) (w 0x5dc2e780690f06 0x10c4a381670a1e 0x41a022c00101b2 0x226021804b805e)) (q (w 0x1ddc3ba83f50925 0xe5424f80c50d5e 0x16c42ac866d0e0e 0x143426a82e909ca) (w 0x18bc4f080e10112 0x28243c282870b9e 0x18dc1a681df046e 0x6541a983f70216))) (q (q (w 0x1db40bb80110506 0x406c81670116 0x114021894700d2 0x163c25982b28113) (w 0x1ddc08a85610e96 0x299c30c82db0f02 0x83c0ee80890c66 0xd3417b842f0862)) (q (w 0x1db4141810b032a 0x1e0c31b80110116 0x143c0bb85cf00d2 0x364021894702ce) (w 0x16ca044c0450002 0x1bcc3ba89771266 0x163c11b827f08a6 0x83c16e842509fa)))) (q (q (q (w 0xd3417b82c9157a 0x22c3b6877d02c2 0x1a43c186370022 0x59c28781770b9e) (w 0x406c8043128e 0xbd416e410b8f0a 0x1df408586d908a2 0x251c06c808b0eda)) (q (w 0x1872085c0450086 0x3cc47e874b0966 0xb42c7866d0dea 0xb6c19d8285041e) (w 0x1ddc2b0810b05aa 0x299c50886190f02 0x44045876d0c66 0x173c03487830c6e))) (q (q (w 0x251c0b3850f02ee 0x22400080d90086 0x1b64114834c8003 0x4317808992b2) (w 0x18dc008808b0eda 0x114021894701b2 0x431680888003 0x10c4a38637008a)) (q (w 0x364008808b0eda 0x2af40ba86d88003 0x1df403482f705ea 0x364008808b0eda) (w 0x182426286068087 0x1db430c87770c4e 0x251c0bd877f0116 0x11600880d90506)))))) (q (q (q (q (q (w 0x1834382850f0789 0x173c138839d0b5e 0x5ec3bf894f008a 0x185c3c28043128e) (w 0x1f9c16e89330c4e 0x30c04a877505ca 0x914141828502d2 0x44045876d0002)) (q (w 0x1eac0b7400181b2 0x1dfc3ba894f1266 0x5ec05680c3130e 0xa143c287770e5e) (w 0x184c30c895f0506 0x9143c380110c2e 0x226045876d01b2 0x42e259871f0cbd))) (q (q (w 0xb94088c0950509 0x40088089022b 0x22c3b680d9048a 0x91408882dc8333) (w 0x12cc2de87748223 0x1ddc0ba80ad0186 0x257c14287810f0a 0x185c309861909b2)) (q (w 0x1db406c82450022 0x42a0d4c2e70116 0x6a408a41dd87ea 0x44417b82f50db2) (w 0x6644a380fd0e96 0x44045876d048a 0x3f6000878701b2 0xbe407980a3128d)))) (q (q (q (w 0x28e06c808b0eda 0x41a0ccc0270391 0x3641418285005a 0x19420d4c0fd0022) (w 0xfa436b848f0abe 0x7262e285c703a2 0x1cbc14b812f0645 0x1dd439483e10d06)) (q (w 0x7243c281dd0cbe 0x83c17a8a0f0ede 0xdbc0cf87e10db2 0xb9c00087870966) (w 0x164051874b01c2 0xb433680fb0eee 0x1db417280fd050a 0x6a40bd816d0116))) (q (q (w 0x28e00880d90506 0x26720d4c5850ab9 0x19b20e4c42d0b0a 0x3f400880710052) (w 0x158425e41dd81b2 0x1dfc107878103d7 0x77433c8205085a 0x8dc3c382110f06)) (q (w 0x91c3c289870476 0x22c3b680d90146 0xdac32f41dd8002 0x7c62d889770e3a) (w 0x1dfc00f874b129e 0x5b40bd84510162 0x443be898703ba 0xb9c07e80010f0e))))) (q (w 0x91c3c282cd046e 0x22c3b680d90146 0x3640b9810683bb 0x61404941f381fa) (w 0x97431482870ef2 0x44045876d09c2 0x44a3806901b2 0x1858e96))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711499806),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,1515550),(10,11677696030),(12,1153053458955616302),(13,8670627302317666598942),(15,71031181128433539816243230),(17,56630687883294),(18,71937875493145061587468426),(20,101167351849095),(25,5030636815411253466689700393992222),(26,106114550341662),(27,14610082540448072949770),(28,12550848672),(29,56524071293057988377526302),(33,77380440023862199918583838),(34,621521164356407805628455247902),(36,1071952929991475339),(37,7342587861140187004958),(39,8929246549407895470222),(41,8781474434036232470663),(47,6936818042713054355603),(48,1117012018828206232),(52,1974465),(54,77380439803182519239966893),(55,2028384577127457100133599765872650),(59,95668921262110),(60,9187564022332975931565),(61,1121502422705234089),(67,2268352339660451890939053325606752926706107784534572679193),(68,1130539857657094174),(69,59),(71,633900564675695316715317944489),(72,116560246309013),(73,614091406249846276951755718686),(81,1126003822638219294),(82,1094478076094898346),(83,4827778042851046075860243530956942),(84,9150422813659485626426),(85,8670987648018593210506),(88,619038935314314707081465405594),(89,126459072635059),(90,842273746773524627),(91,1612380482799722594),(92,6899906541816393212043),(94,36574286124847585479073817),(99,837726161378795578),(101,40212108446007792621493070856863350810),(102,1094498968963571893),(104,101167352135815),(108,182),(110,9482747978299311702166),(111,8412584595156257628337),(114,1153027620096835741),(115,62478482623765151963461769120598130718),(116,14462490573459618586630),(118,8966185102140568354862),(120,707150362641645626),(122,164715775534333527022287859101859982868509),(126,11409711134),(127,539802914745270831757384581259),(128,125903880405126),(129,1094477526137757831),(130,1515673),(131,783719803449819166),(132,1697973063901700118),(133,36574249204352135825956890),(135,1153027619828400189),(136,6936818046012461760659),(137,58654639770331819623806554943829327901),(138,75564763636960839488323731),(139,869295345343209638),(155,68915671629080378624761991),(160,80273610948643),(161,633883637721711132721687035950),(163,589328374592853540312551121064),(164,29319808829433623911571482),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,1121523865061171383),(181,14610325769466728251436),(183,103367622207080622914215958),(187,1121530462130938039),(190,103370020229765360360308758),(192,42540367046932496696108262977399226398),(193,117657945710681),(194,340322580834746719039363371050331114274846),(195,64986515114354246910296094),(198,109413420687498),(199,116009685147786),(202,1103498469489172659),(203,1071952930192834702),(204,698140965169389598),(207,619041957628841228405380038795),(212,9224430507025579237546),(218,136349643120727),(223,1094498968963571890),(224,1053937981860438154),(225,1053944578930204810),(227,9224471048769685381335),(228,75566534713545298776735883),(230,599233705639206054381702430750),(231,287236849900968247365374279718),(232,15705358563),(236,299612925378793142669138927638),(238,1126003822436892702),(242,83571004612638),(245,299616552599090953313528987696),(246,34156102417216048856277018),(247,35063091988392191935791142),(248,299616552599023373477038243869),(249,783719804993593374),(256,96218677321863),(264,8892141387679607865374),(265,36574249204354882658869273),(266,73751596268429292434415646),(278,132503232192542),(280,792729753094504587),(281,66526426882078),(282,73450729886136926427553966),(284,1130531065322496166),(286,828762948898046099),(288,9445602261084432310432),(289,1089987120784113843),(293,1099011912359174291),(294,8781442908837834277003),(295,98967724851368),(296,1089973376486105234),(298,68613661539609205741576364),(300,837768498281513018),(301,1071958428422062249),(302,75566719235055623102365866),(303,14647165200672710262850),(305,619040748924423079455949734062),(307,8781713157805590405290),(313,13872496541112807530521),(315,5213198311004684329509361517150350),(326,70428415436174596618125454),(327,56826413405907541311021203),(329,963853893275631759),(332,8596970961753272008843),(333,9224218816400803971211),(342,1085464278964977830),(343,77380144857965164930400428),(346,1573046),(347,589315076039844344524541345822),(349,633880914981898496337397399581),(350,136355684065397),(353,9224466540222524047538),(354,8781501455634198216843),(355,1153027620096901295),(372,16242262243),(373,4827778040735130712100415426609286),(375,132502896590987),(377,7505127921030311341810215338016883),(387,71939498851661743459262606),(388,117659959410774),(391,869298094524981408),(392,69521647212432485109850214),(394,136353804386393),(400,136355885498548),(405,1040432130981970059),(417,247614002861602096447494873094),(418,1071957328440713351),(419,1103483076057931942),(420,16040878255),(432,69520060747404500412448832),(438,1153027619828392096),(441,203967192465468),(444,619042563973575664455587807386),(453,9445818439364976763049),(457,1049431082355728518),(459,9224435015571264102539),(462,134706416525492),(463,9150675030637351862389),(464,73450729886136926427529384),(470,9445804951657919471803),(471,1116991675178483832),(476,1071953480082833547),(477,1026940026280878283),(478,465521978879489530049099808910),(480,9224430485583491883162),(481,125359158403281),(484,1670892643272114214),(491,136355885252793),(492,9482684902615425605786),(493,7121276479000144109688),(496,968375087236792473),(501,75567014405473850172580023),(503,8781690634858845749382),(505,5071216492623280614692678891110569),(507,1080992019110232232),(510,136355885326525),(512,8929061902373466046630),(527,4280081522647009329181),(534,1058448728514674830),(542,5071216492623280596676081022738599),(543,299615645683329272013247643682),(545,1117024664621220008),(548,124806650757288),(552,8412557571359201657000),(559,163425616307353245215308726278),(560,1126002723596443818),(569,9445602263284059594925),(570,134706416476340),(571,1080992019110232231),(572,77380440032895240448180391),(576,8929034874177625145458),(577,1090003059340124272),(586,8412584591307564245127),(589,1117012564825276509),(590,77378373745326615828979879),(592,68915892971992665942253714),(605,5192915886892041026120319841460391),(606,2454458798891753094050231674617904),(607,12765628834200420999194),(620,75869024256231153060970662),(621,69823878667341090608521391),(623,131957301805228),(624,16242229475),(625,131957302051020),(627,2454431560583041301546289728946210),(643,833262149740863630),(650,8892402596458196713614),(656,1071984816164249742),(662,579413066993516285054074077322),(664,1117020816129196200),(665,589330187833995492820373520522),(666,1130538209128112274),(668,8458680984928181307452740560707666),(673,13208413754460270772294),(674,9224489063168194543794),(675,8191340772507713495179),(677,74962256325246109491724454),(678,9445602263833815408809),(679,1094495120404332698),(693,255044967790932805512935505942),(694,589330189235921020824535269543),(697,75565907420664551783612572),(698,71939720181062681064751242),(699,2332742054721546701969483549163546),(700,1130521166764204062),(701,8191345281055680061587),(713,1089988765688963158),(714,284758551601751309140934049814),(715,13872496542763753201720),(720,29319698112943135964528654),(732,1153055111042097374),(736,13355924648408021327914),(741,1058449279075877039),(751,75564800543955386132258950),(753,981843547941068830),(755,1153058959064285359),(757,14020070490954846142553),(763,9224475521579966939290),(766,299615645461891783585207615510),(768,9224371951431243219037),(781,14499591230488700059682),(786,14647165183078376472610),(799,1860046026913366058),(800,299616854756740847033538379810),(801,1103504516803109003),(802,3547417),(805,3481969),(807,3547423),(812,284757342233196325944452268046),(814,1126033509451735123),(815,1711434386572542012),(816,14942313105852063088706),(818,80273610948675),(819,80273610948709),(822,80273610948638),(825,1035908187906162790),(828,1040432130981970062),(830,1089951383434608754),(831,1153027619090071709),(832,1080944184179867760),(834,702641815480746012),(835,1116972981198831736),(837,1094478076094660755),(838,9445602261634590703773),(839,1026919683100868776),(841,788223952833077386),(842,36574286124867380446691360),(843,9445854468161995727008),(844,71939498793112749145948328),(846,8966117537701804040339),(848,36573843430029008950460454),(854,15532703509397612847192),(855,3514715),(857,1058452027854921882),(859,3514711),(861,1126033512673747122),(871,14631010397),(873,12765628834200219279389),(874,1067475718978773158),(875,1062978718233223343),(876,98967590600734),(878,6862891440531216744481),(880,202867680837692),(881,3416427),(883,3481963),(888,810743601982406702),(894,36574286156395326617550880),(896,1616856045618741298),(897,3449203),(901,4464630030378300047416),(904,229255959773244),(905,1040428282691272873),(908,1085473625619144864),(912,27808651554922487624187926),(920,684627416971264024),(927,9150566928848098377817),(947,1562792506373488654),(965,34156139369251542462447686),(969,837749804301860922),(971,864771402066083904),(972,1126003273486385299),(973,80273610948686),(974,963869287847886934),(976,981864992377716826),(977,80273610948704),(978,1071953480082710663),(979,3449175),(980,36574286205938771480215602),(982,36574249303445074409619530),(983,42706114781841733070151474052057235486),(984,1153049610664878240),(986,279805582297415733729370046486),(1004,1099011915781652655),(1008,8781442908838840983698),(1009,67404403669590202182320266),(1011,1094477525197996179),(1084,3383655),(1085,1117019159009239136),(1086,1117024659184681049),(1087,621520860021627719565418217502),(1088,3449209),(1089,1697919188905623600),(1090,1085473625686343855),(1093,284755528881373903497283764246),(1094,9261233907786281304210),(1095,299615645461932312132019552281),(1096,36574286124865180886564896),(1097,13872496542763753201752),(1098,968374537145409671),(1101,36574286196931022469922886),(1102,3481959),(1103,8818512056613516525702),(1106,1094475876802961555),(1107,1094477526137757846),(1110,12886425774),(1112,9224489063168194584754),(1113,9482666894264565645481),(1114,74961998034795331998515350),(1115,284755528844466903997535723546),(1116,35063091988392191936053318),(1117,9261351020069498773677),(1118,279807093713012229090033926223),(1119,36574175489444981777039408),(1122,8781695141208057634991),(1124,3121505),(1126,963850593868234838),(1128,3514721),(1129,3481935),(1130,9445818439364708212896),(1131,1085466478122491934),(1132,3383643),(1133,2892123),(1134,1558295504352436253),(1135,77378373736319416909693084),(1138,3383639),(1139,3088727),(1140,1697905443869343766),(1144,3039579),(1145,8781442908839042203787),(1146,9445602263833211412640),(1149,2892119),(1150,3416445),(1151,77380440028378443594170535),(1152,64684652643872754857623598),(1153,9445602263833748152473),(1155,999917328870326343),(1156,8191327264457341853834),(1161,77380476696670666726195373),(1162,1157528470878044299),(1163,824241204979908742),(1164,8781708627814328426662),(1165,34156139369260888915304480),(1166,1697910391738466333),(1168,8781708628364822446255),(1169,1855549574648365112),(1170,73148203422957272563351750),(1171,69521425955105635021537414),(1172,3383631),(1173,6789226069126523510922),(1175,3416411),(1176,9445602263833748349104),(1177,1130506316646342686),(1178,42540123643161972552212563801826230440),(1179,31435871735624143372337174),(1180,1044962120432017583),(1182,12483674158),(1183,1523886),(1185,9261130318940826394688),(1186,589328374592835523715018383532),(1187,1573038),(1188,13208413754460270542886),(1189,8228094636420488282251),(1191,1089999759597133854),(1192,68915893012521213693763723),(1193,5192910949640875522083311016345768),(1195,8781519474430888452238),(1196,9224241334399477915818),(1197,140754200338616),(1198,842274297670189203),(1199,842274297670213779),(1201,1630361895557636173),(1202,1715924790516842528),(1203,74962145626768368505028776),(1204,9224444022772263788717),(1206,3383659),(1207,4280081524847911862304),(1209,792727553399939208),(1210,34156139382775536759210026),(1211,3383667),(1212,36574286196933221828493368),(1215,1126002723596443802),(1217,7121276478999942758446),(1218,2028404384168011861222355525255174),(1219,136347294523422),(1220,3416435),(1221,36574286205935472274456632),(1222,5030616994168034204623977539108894),(1223,1612380482732572742),(1224,34760417784597621097512998),(1225,1071959527463968907),(1226,633900564749477784462659281063),(1228,1711431637323751453),(1229,9224444022773874122891),(1230,9224444022773874024587),(1231,599232499111751435999570624679),(1232,1071960626908471438),(1235,864795044317896860),(1236,633897239760607875672899977280),(1237,1711429987989159996),(1239,950360688727310483),(1240,1153054011731779760),(1243,77379812717469548894117952),(1244,1071983720075436198),(1246,9150449853405299318936),(1247,1697914241036337190),(1249,98416425255046),(1250,13872496542762007986201),(1251,5192910949640801699052377146253479),(1252,864790096045736000),(1253,62127843434526),(1255,75566645222872955261149354),(1256,69519986937908557633470598),(1257,8486326530506415587462),(1258,1153027619627073696),(1260,981870491076845706),(1261,1094477526070509718),(1262,9224466514380846350490),(1266,119311374540934),(1269,36574286124867378299011097),(1272,75566497802060347382907018),(1273,1094498968359362743),(1275,8486502191235264069766),(1276,619040749994482874311559561354),(1277,75566497802060897743159500),(1278,8892118868581959295122),(1279,1630365194696540234),(1280,109412682498185),(1281,109413823348873),(1282,29319698144468883111936022),(1284,1094477526137757862),(1285,104576031414278396255133725),(1287,1126034609567867050),(1288,1153055111243350203),(1290,29319845736440270149648410),(1291,9224471048769685119159),(1293,783688464079659054),(1298,8486331036855090659496),(1300,1121502422705299632),(1302,3984933613069542883357),(1303,8966176068551893532811),(1304,58035339234529919429312576),(1305,13577312604388730871887),(1307,8929061901822569136274),(1310,1121521666105204940),(1311,1071952930192834726),(1312,3984933617467656503325),(1313,12987052816778924392473),(1316,999917328869826631),(1317,9224214310602556022938),(1319,8781695141208057634985),(1320,1126036812014010561),(1322,1126036812215468254),(1324,9445854489054595702953),(1325,1040432681274695830),(1327,1153027619828400281),(1329,1117010367009726510),(1331,1153052362262954171),(1336,9224466514930870706330),(1337,8486466149785069477952),(1339,837755298839748666),(1340,1914088672081821738),(1341,140752857792632),(1343,12618090910408166268950),(1344,101167352037427),(1345,134706416558269),(1348,1071958427885191337),(1349,1071983720074961031),(1351,41543283761114278759935602358188392587),(1353,9224471048766463598739),(1356,75566645218362758362513550),(1363,119857237205085),(1374,5192913425823259307701112717869223),(1376,12987016787981905813536),(1377,589330187723269991831885406374),(1378,13577348635934797389872),(1379,12765628834750780792858),(1381,8191345281055680061597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1319549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c1bc84d503e1 0x1e1c045876d030a 0x1e144c3894700d2 0x14320c2c74b0002) (w 0x36414380fd0096 0x180400a404b8022 0xfa43bf804b0c62 0x25dc2d885b3129e)) (q (w 0xba42b0861f0e3a 0x11440f981850f02 0xbe417b89870f06 0x1e140ee894700d2) (w 0x28c11b8247059a 0x364045876d0efa 0x73a00ac2e70002 0x5d43bf804b8a22))) (q (q (w 0xbdc17a87830db2 0x364045876d00d2 0x28e2e8816905ce 0x16ba025c5d10095) (w 0x1cbc4c483e10af2 0x21fc27b82970db6 0x4406c828302d2 0x253c3c387850ba2)) (q (w 0x22c3b686170c26 0x97c01b8540830b 0x187c4b1848b0aca 0x22c37188fd0cbe) (w 0x13ea01bc3f10ba2 0x1c3c36d85f11492 0xf843978297006e 0x1dc41f489330eea)))) (q (q (q (w 0x1ddc3c0862f0ef6 0x36414181690c32 0xc2c3c285d10022 0x1db430b8613129e) (w 0xbec11640378116 0x12cc2af874b138e 0x25dc38e865f0c3e 0x61428b80370b5e)) (q (w 0x1dfc4a7804b0f06 0x28c3b7894702f6 0xb42e8866d0082 0x1e043c2877702d2) (w 0x18641678283050a 0x5431386170c26 0x22c3b6877d05ce 0x43c380d90022))) (q (q (w 0x9c140401581fa 0x5e4108820d0476 0x364008808b0eda 0x73e03489470b02) (w 0x384176810b0eed 0xb7c16e874b0c32 0x43c3823b0172 0x36400a80a50f0a)) (q (w 0x1a43b7808b0eda 0x42e07e81cf0cda 0x9fc1ae888d0ee9 0x1dcc16e84fb06ca) (w 0x8443f089cf02d2 0x364045876d11ae 0x1a44a38581002a 0xbb401b41dd81fa))))) (q (q (q (q (w 0x2e416f874b0216 0x364045876d0476 0x1a43b78517002a 0x1e0c0e7866d0082) (w 0x3f400087870a22 0x77411b8700806f 0x1f84490894f05ba 0x160401b810b91ae)) (q (w 0x14443c18069128e 0x1e1407e80010f0e 0x1db406c8015014a 0x3f408540378116) (w 0x36400a80a50f0a 0x251c2c0808b0eda 0x61416f410b80d2 0x1a43b7810b0476))) (q (q (w 0x406c808b0eda 0x163a085c037002a 0xcec43c820f0de6 0x1dbc0b4856109ee) (w 0x6141418781129e 0x4416f86270c2e 0x36400a80a50002 0x1dba0c2c08b0eda)) (q (w 0x12f4107831f0676 0x185c3c0898d0ac2 0x43c380110c4e 0x36400a80a50f0a) (w 0x61411b808b0eda 0x73e01b810b0f06 0x77612e81df0aad 0xce431487e10069)))) (q (q (q (w 0xb8c07e80110676 0x37c00a808b0eda 0x1db406c877d0ede 0x42c3c181850116) (w 0x1f820f8c1cf006e 0x7c2c28451043e 0x3f406c80110efa 0x54045876d05c6)) (q (w 0x186c074401f928e 0x13dc2a18563003a 0xa4414a889d097a 0x16c43d48705063e) (w 0xc2c00f8781129e 0x8dc0e781f10636 0xdc0858783030a 0x1e1c13a877b0eca))) (q (q (w 0x5405287850002 0x76045876d01b2 0x4433c819914b5 0x220a00fc0fd01b2) (w 0x1dcc2f6820f1396 0x143c31484670676 0x1dd4284850d0e5e 0xa1c062802f017e)) (q (w 0x43c3801102fe 0x36400e877f002a 0x3a64a38107006f 0x1dfc07e82e3003e) (w 0x5405282e9003a 0x41e045876d01b2 0x29417480fd01d1 0x22c3b680d9002a)))))) (q (q (q (q (q (w 0x42e0ce854a81d3 0x3a40bd88c5040e 0x42c481070c5a 0x294174801d0efe) (w 0x22c3b680d9002a 0x84411d828281d3 0x1db4034894702f6 0x41e06c80110116)) (q (w 0x157401b80590cd9 0x7c4a3858301fa 0x1e0c074861705c6 0x54045876d020e) (w 0x39a01bc01d0efe 0x36400880bf03ca 0xb8c00f807681cf 0x41c3c180e90c2e))) (q (q (w 0x1db400a801d0efe 0x39c143401f8116 0x1c3400f866d02fe 0xdc26a85b112ee) (w 0x3a430b82df046e 0x743bf81070f06 0x3f400087870022 0x36400a80a50f0a)) (q (w 0x1e144c3808b0eda 0x1db40008015014a 0x19b2000c0d90116 0xa0c142802d012a) (w 0x22c3b6805705ae 0x5600080d90022 0x1e1402180a30f0d 0x117415d8778803b)))) (q (q (q (w 0x171447f85cf003f 0x1e040e8801d07e6 0xb4314866d037a 0xbe43a582e7050a) (w 0x251c17a86d902ea 0x1db417081d503fe 0x431680150116 0x7600880d90506)) (q (w 0xc843c3821503b1 0x15444f987730086 0x2640e0872f0eea 0x74004895f0186) (w 0x1e0c36c81750efe 0x7544a3806905ea 0xb840b481ff015a 0x22c3b68283050a))) (q (q (w 0x18b400080d90022 0xcea00ec0150c52 0x7fc4a3803781be 0xda03bc2cb0c52) (w 0x400e82cb0c52 0x3643be808b0eda 0x12ac3bb40378022 0xfa41fa80e9872a)) (q (w 0x1adc371843b0a82 0x143c27a86df0db6 0x253c3ba81a506ca 0x1dfc3b980c50042) (w 0x161c2ef84510f02 0x251c0d581b903f2 0x1dc14380ad006e 0x7412382cb0f0a))))) (q (q (q (q (w 0x1df4318862d002a 0x364008808b0eda 0x114200ec001034e 0x5e401482830a42) (w 0x173c1e485ae8043 0x1dfc0228933129e 0x5a40bd80890eea 0xa0c14282e1030e)) (q (w 0x143c010866d048a 0x7406c80110efa 0x251c0dc81b70356 0x1e14000808b0eda) (w 0x8c2ca4021802a 0x2b430c87750eee 0xa14170818702d2 0x36400882450506))) (q (q (w 0x1db40dc8781036e 0xde00a80010116 0x5e401480a70505 0x23143bf80370cda) (w 0x364008877d0042 0x1e140db81ab003a 0x1db44a381b905d2 0x82a010c0010116)) (q (w 0x5e41414037844e 0xb2c4a380d90022 0x22c3b680010042 0x1de4b382ae808b) (w 0x25b40b780e90a81 0x248c00081a711ca 0x1e043b7829708ce 0xb4c3c289470372)))) (q (q (q (w 0x22c3b6802105a2 0x18043d740898002 0x2243c386350f06 0xb4c173801d0c66) (w 0x13cc022866d05a2 0xec39781b9129e 0xa1405681b7031e 0xa0c0b686d905f6)) (q (w 0x6ac06c80110596 0x1db40108001128e 0x8c49b40898116 0x181c304850f08ba) (w 0x224049862b0022 0x9c417d874b025e 0x5a40b680ad0db2 0xec14182850e5e))) (q (q (w 0x6ac3b780d90022 0x8416582e7036e 0x4045876d128e 0x22606182848077) (w 0x1dfc049c17b0505 0x19b404487750076 0x4401082cb008a 0x44a381b701b2)) (q (w 0xb0a010c08b0eda 0x2824142817b031e 0x6e401082470c26 0x22c3b68947036e) (w 0x8600080d90022 0x79428889bf1125 0xee01080690f06 0x2824315801f11fd))))))) (q (q (q (q (q (q (w 0x22c3b680d90022 0xec3c38a51003f 0x1d2c36c81750efe 0xbe417a84d50b9e) (w 0x17342e382e703aa 0x63c33682e10176 0x40c00a828502d2 0x22c3b686131412)) (q (w 0x7400080d90022 0x18dc021403b8042 0x7d40e040458042 0xb8419d861703a6) (w 0x1db431b8015008a 0x8400080110116 0x5417040458076 0x7d40e08617002b))) (q (q (w 0x22c3b6833b03a6 0x29e01080010022 0x1db405386270029 0x8c4a440158116) (w 0x8cc449870d10f2 0x1dfc33680890eea 0x261c36c817502e6 0x1e1c00a81d505ea)) (q (w 0x22c3b68169008a 0x1e0c00080d90022 0xec3c2802100d2 0x5606c80110506) (w 0x7343bf817f0a95 0xba451489870f0e 0x1df422886b303a6 0x1a43c1801d034e)))) (q (q (q (w 0x416b82cb0042 0x91433682470f0a 0x22c3b680d9002a 0x1df425082b68047) (w 0x8ec010801d0022 0x914336802302e6 0x22c3b680d9002a 0x1c344bb82f28077)) (q (w 0x12bc073874b0eee 0xa1c3bc84ad0972 0x261c3c381210036 0x44514833b0672) (w 0xb2c01080690f06 0x19b40b982470f0a 0x1db406c8015048a 0x401d81c10116))) (q (q (w 0x5406f802302b6 0x364045876d0efa 0x5d422840158042 0x1e0a00dc285050e) (w 0x8e01080691396 0x4f4064403b8ee6 0xb4c142833d008b 0xa0a053c62705b2)) (q (w 0x1b641f987850146 0x36400882e104c6 0x15c0d881b70042 0x1db400a81bd0f02) (w 0x28e2f480010116 0x22f2073c17507dd 0x39c3bf8511129e 0x114401d801d0ee6))))) (q (q (q (q (w 0x1e0c2b082e90efa 0x28c0de8781048e 0x240d88433014e 0x8403480150006) (w 0x1db400880d90002 0x184c051403b8116 0x364045876d048e 0x5d4019877e814f)) (q (w 0x1a43c181a701b2 0x1db400a81bd0042 0x1e142f480010116 0x253c4ba4033814e) (w 0x1a43c181a70a22 0x540de87810042 0x8c000808b0eda 0x178a073c0a70ee6))) (q (q (w 0x1134287878b0a8e 0x1434282835d089e 0xcc14380e70efe 0x443be84510ac2) (w 0x840348783003a 0x1dd43c0805b0362 0x1dcc01180d90076 0x540de80a705d2)) (q (w 0x8e000808b0eda 0xce16980350679 0x4401180a30c4e 0x400a81b70042) (w 0xca011c08b0eda 0x400a81b70022 0x1e1c31b808b0eda 0x322019c0210046)))) (q (q (q (w 0x59c14380d7088a 0xcf4228819d0326 0xd631b82e11452 0x5d400f85cf08f1) (w 0xa0c0c0874b0086 0xd417382cb05f2 0x1e1c31b80330c66 0x6dc0d880570046)) (q (w 0x540018009037a 0x400e802100d2 0x22c3b6801101b2 0x197431040018efa) (w 0x232432f4011891e 0x8743894015899a 0x7e1ce860c803b 0x6e400e40218c0e))) (q (q (w 0x8e1b985b0803b 0x68400d818d0505 0xce0ba85050a1a 0xd630985f7142d) (w 0xee02b805b0a9d 0x1cc2021c60f0c65 0x1c3a1800b001a 0x1c007405b8e86)) (q (w 0x28e42e800d0016 0x532053c1ab0f31 0x151206bc00d000e 0xa9c15180e78892) (w 0x2c003879a81d3 0x210a07ec827001a 0x1a62083c8230736 0x23c42da41739362)))))) (q (q (q (q (q (w 0x3400387a282eb 0x2bc3f941818016 0x6020c2c7370eda 0x1c3394181909e) (w 0x61e42d800b001a 0xb920c6c00d0901 0x189c0de855d0166 0x18ac2a380fb0c52)) (q (w 0xfac2fc8a168167 0x6cc05241998c4e 0xca414e80e9034b 0xcb43f041cd8c4e) (w 0x18a431383d905be 0x166c0ee41cf8372 0x76631486270aae 0x189c1248a930509))) (q (q (w 0x189c4e18a9283cb 0x7ce153828283e3 0x2108c28f0295 0xc640004215861a) (w 0xd941cd8864845b 0x81a119c3d1079e 0x29212fc2df04f2 0x171a0d8c2f70362)) (q (w 0x5844de4281848e 0x4e00989848523 0x1c4214ac17b0da9 0xfcc1d042b38c82) (w 0x202c0cc824704c6 0x22c18583090fe6 0x207a0ccc1e90c4e 0x12d433042b79466)))) (q (q (q (w 0xaee10a880a8573 0x273a161c83d0c72 0x155c12e81d903c6 0x76631486270372) (w 0x189c2e78a170b25 0xb3611687bc8593 0x22c3f9858903b2 0xb4e26a883b0586)) (q (w 0xb262f782c901b1 0x15140c781b7141d 0x91c4f98a09114e 0xa2c06c8627142e) (w 0x210216ac08b0fe6 0xb2604587f30592 0xb2438a864b056d 0x15843de851105aa))) (q (q (w 0x18e441a8199107a 0x135c41f82151016 0x135442082d30a6e 0x18dc15d419989e6) (w 0x283a0ccc199056f 0x28242a2818f037a 0x285c12389f3114e 0x12dc15c42bb87d6)) (q (w 0xaee31382ba8573 0x152c1dc815b0065 0x42a019c62902f6 0x18a401988c502f6) (w 0x42e2f584ca8067 0x20dc06c80330599 0x1fcc0cc883909aa 0xb0c2c482b70116))))) (q (q (q (q (w 0x6660db819e8067 0x296c141802b1385 0x6740d085210772 0x23140bd850d0a96) (w 0x283c2a2419f8c52 0xb0e07b8758856f 0x2674164c1bb0411 0xdd2169c6290c4e)) (q (w 0xb564dc850d1516 0x1732012c6290049 0x1c3216cc249135e 0x18a44c942db8c7e) (w 0x18a41dc80248613 0x18a403888f2804b 0xc5e373853c8617 0x6e400e8147139d))) (q (q (w 0x17c218fc6290c4e 0xa0c14582a50306 0xc8625c87588307 0xc8e17382f91356) (w 0x12bc25c82c31065 0x2ce1d480b28587 0x18a401481790415 0xcbc19b89ce8697)) (q (w 0x229a1a6c6290c4e 0x7340e783d9012a 0x85c22441cf848e 0x73c270831f003a) (w 0x7641a6803912b2 0x7631c86270372 0xb3201cc131083d 0x22c3f98837003a)))) (q (q (q (w 0x81a0e7c2151016 0x151419682f70ada 0x18a43138959014a 0xb820ecc2470c6e) (w 0x1c7419186230586 0x7640d3853d12da 0x1fcc0198627048e 0x3642b088350116)) (q (w 0x18e441e81cf1076 0x60a0ecc2151016 0x8dc025888102d2 0x187c01188390e46) (w 0x20fc1748593033e 0x3642b0803303b2 0x18dc42081cf1076 0x8544058639107a))) (q (q (w 0x73e0988a408307 0x25120c1c1830599 0x23320ecc6290666 0xa14141809502f2) (w 0xb8448a81ab03b2 0x1fcc313883705be 0x3640c182e70116 0xc5a0ecc2151016)) (q (w 0x16c44e78705034e 0x8ec41f85930942 0x76411b8247048a 0x20f4420883b0ac2) (w 0x202c31c8637003a 0x18a43138837042a 0xb9c04587f30066 0x7616680d90306)))))))) (q (q (q (q (q (q (q (w 0x1fca019c51f0c0d 0x18940b541838116 0x23f4497801082d7 0x39611180e48023) (w 0x7662ee82b10c11 0x1562161c4af0c41 0x270a0efc1d303be 0x296c14183b90f4a)) (q (w 0x9a455e42cd82f6 0x271c156431788f2 0xc8e1dc87e2863f 0x293a1a7c0bb1199) (w 0x9ac141435b8342 0x5b4200435f84ca 0xdae056828686cf 0x11420efc05503bd))) (q (q (w 0x52c144436f8356 0x114400680070016 0xb940ea830486e3 0x15621b9c62f05c2) (w 0x2a0d9c1b30ae2 0x149c28543758c86 0x65e0d5819686f3 0xdee10f816d0415)) (q (w 0x35a1bec0730f2d 0xa7c1b840d78016 0x632154c2850552 0x52c141418d90c2) (w 0xe0e003800b06ff 0x1bf2154c4510551 0x1144512438587aa 0xe763178a4a870f)))) (q (q (q (w 0xdfa1c1c68f0705 0x8fc1f0437f829e 0x654304429f853e 0xb5631882d4832b) (w 0xe8e41585611059 0x2c003800d0d09 0x1c0068680874f 0x135c4c843b18016)) (q (w 0x143c4db43b586ca 0xefe2ee8606876f 0x282a1e2c1270ea9 0x3ec17243c78962) (w 0xf2e07987968793 0x1ff440085971009 0xe0e0068382879b 0xf66152862b14bd))) (q (q (w 0xf8e11680690031 0x8b400c43e58c56 0xfbe1f2894687db 0xfce096812b0e71) (w 0xfe609681350e5d 0xffe09581270e59 0xffc39781310e95 0xec642f83b087ff)) (q (w 0x100e39d84711061 0x105639b84711009 0x105e18a84c70e7d 0xc8636784c70641) (w 0x21f220cc4b90ec5 0x1334267840307ba 0x106e15188d48807 0x20ba20ec35f0801))))) (q (q (q (q (w 0x207c3ab8821116e 0x2124089884a884b 0x2074426875b0f3e 0xebc31b8a7a8853) (w 0x8a419c442f8d1e 0x1a5a218c13b0453 0x137415d44358c6e 0xbdc0d244418b72)) (q (w 0x113e2c18a66889b 0x27da229c0df1449 0xc6143845b0062 0x11a614e868f01d1) (w 0x19fa218c3010861 0xe4422c446b8276 0x45a236c03f1406 0x3a208bc15d087a))) (q (q (w 0x13fc0e840e9853a 0xa144ed82a707d6 0x54221ec2470c26 0x245a237c0c3018a) (w 0x14040bf845b0812 0x11240d8846f13b6 0x11f6180895088f7 0xe1a23fc08b1009)) (q (w 0x18e4153895b00f2 0x98e11d8262870f 0x23e31c82a3011d 0x18622a806108b5) (w 0x114a22dca770fe9 0x23c1c3422f845e 0x6940e883ea870f 0xbc22389e4834b)))) (q (q (q (w 0x16c17f83fe888f 0x4e423e833888a7 0x1206045880088fb 0x24211ec0bb0479) (w 0xf8422a80db084e 0x2af420040918182 0x99451240db92b6 0x28944cf8400884f)) (q (w 0x123604587fc8917 0xb8224bc08b04b1 0xb410840f181e2 0x37c00d8283122a) (w 0xbe419e83390862 0x98c27f85448423 0x184c1238a091422 0x1d7c1d34431889e))) (q (q (w 0xbe409c8338874f 0x6f60de837e8273 0x73a114c2f70451 0x55c23444998ac2) (w 0xfa080c1010546 0x1f603e8081071a 0x20143a985d10179 0x1b7404587371006)) (q (w 0xe7c4f5438d8116 0x299a234c05b075e 0x68c1c9449f8afa 0x71e30881c68347) (w 0xca140c6130501 0x86418540338c6a 0x1b631b806c8617 0x285a188c85b0621)))))) (q (q (q (q (q (w 0x185c0e443938c26 0xdd627883748393 0xa3a0d9c6170365 0x8ec01a428f812e) (w 0x7c600281f0806b 0xc8a166c5870599 0x26c44a943238c62 0xfae30983ea8957)) (q (w 0x2f2037c14500dd 0x91c0e640bd8262 0x516274816a8263 0xc5a0b5c95b1579) (w 0x211421441cd92b6 0x21e0458086862f 0x2a3a214c29d0975 0x13bc34744b580aa))) (q (q (w 0x12de4ac855705be 0xe7c1d385611331 0x27e225dc0a30762 0x27c4207842306aa) (w 0x20f445b8760881f 0x21a211c86f1092 0x1b1c47288d912ee 0x1cdc3fa845b1486)) (q (w 0x1ff44018791100a 0x22c3ff87f30fde 0x90c0184087862a 0x41c32c4243850a) (w 0x14e2083c8231086 0x1fca260c92f1312 0xa8c24b40a98152 0xbfc18083ae8987)))) (q (q (q (w 0xbdc17a83ae898b 0xbdc17a818c8997 0x134604587f6899f 0x62269c365108d) (w 0xa402244e5843a 0xa1c12282cb040a 0x640b684010506 0x8b4272833b02ba)) (q (w 0x2a0401140458546 0x158426b816909cb 0x1f1c274c04b0ba2 0x1f343e587cf0f92) (w 0x23940b787be89e7 0x214c083885089eb 0x2462083c83510ae 0x1fda27ec16d0b0a))) (q (q (w 0x9140a74087810e 0xa2c234818089ff 0x21e045808688d3 0x218442f81eb10b5) (w 0x7ae11b8451057a 0xc5c2c989290465 0x1a5421183dd0d8e 0x3840838425099a)) (q (w 0x1cc0ab824505ba 0x6ac1de806b00e2 0x21c367828b0242 0x21e18a812104ea) (w 0x1d2442680af1115 0x21cc42c88410f0e 0x4843678469010e 0xcec09d82a5062a))))) (q (q (q (q (w 0x6402282231262 0x7ac42e4087845a 0xb1c00c410788a2 0x2f41d341eb845a) (w 0x55a13ac39f00b6 0xef403882bd80e6 0x186413a81ab014e 0xa9414e828b071a)) (q (w 0xb7a18bc3310276 0x1fdc11b86190356 0x21ec26b808b0f52 0x215442988510ba2) (w 0xa2c18b818110ae 0x3ec15e4317853a 0x6ac05383bd05c6 0xebc23f82bd8c32))) (q (q (w 0x7ac14e8331062e 0x8b400c8045010e 0x5ec2c3854a810f 0x1141748087062f) (w 0x12da043c22d0032 0x108e2c286170372 0x10963f984630fed 0xe32234ca670fed)) (q (w 0x22c234813b14ce 0xb1c152828b0b0a 0x21e1168019010e 0xb6e2b084d705b5) (w 0x108e21182170b95 0x224c38688e502f9 0x1ff40c284670ba2 0x1cdc3f988031002)))) (q (q (q (w 0x1584520417d900a 0xe7c231841e88d3 0xbdc0c083a70f3a 0x12de17382f905ea) (w 0x1fdc3a9846308d1 0x22c3ff87f31002 0x125a280c12108d3 0x12dc28082ff0602)) (q (w 0x6d2280c2e70242 0x4843b18a41027a 0x21b42b084c510b2 0xb9c280884110e2) (w 0x13162e8841e836b 0x1fdc3a9850188c6 0x22c25b87f31006 0x6e412e44b785ce))) (q (q (w 0x140e2c2861705ee 0x11fc09d8121096d 0x6d627081b50a06 0x161c319835f09b1) (w 0x8b400c81b502f6 0x1160438327008a 0x1c8c4408893030d 0x16c2b084670c3e)) (q (w 0x28c3ce839f0762 0x21e17382f505ee 0x24f417a82f70de1 0x1160348044836b) (w 0xc9e045838d0fed 0x60203bc0770955 0xa741ed838d84ea 0x85c10e833d0516))))))) (q (q (q (q (q (q (w 0x21e04384ca89b3 0x138410e84d90a06 0x60413a83ae89b3 0xd0417b828b0546) (w 0x136626c89d5067e 0xc4439184630d59 0x60425d83af073e 0xbd428189010762)) (q (w 0xd0419e8473043a 0x6427084d9054a 0x1ec42a544bb8582 0x161c31982e90472) (w 0x28a11cc44f02f6 0xc5421183b1117e 0xf6c107821706c2 0x240c145829d0336))) (q (q (w 0x12ec17c833d067e 0x11418d823909c2 0x125a11cc22d0032 0x108e10b821d053a) (w 0x112426d829d0679 0x85c10e831709d6 0xa2c1528326889f 0x125a25dc2230682)) (q (w 0x12ec211833d05fe 0x130a211c217043a 0x275419f83410602 0x6411c84bb0846) (w 0x2b1211cc045045a 0x140c05185610dc2 0xb9c10784e10622 0x76c17a821d0762)))) (q (q (q (w 0x50e0da81428623 0x8942c089d502e5 0xc7a0a1c41b0286 0xcfc49e81e303aa) (w 0x50c0b1822b0e32 0x11611680450472 0xfac2a284291411 0x91c30980190692)) (q (w 0x88c49e41439422 0x5ce11680450286 0x4ec2f9891d0ea5 0x20043fb87fd0a22) (w 0x10a115c8050242 0x246c3f842398b0a 0x20042b087f7063f 0x2a4288808b0ffe))) (q (q (w 0x22c40288010ffa 0x50c49e82390242 0x201220dc045045a 0x106a211c08b08d2) (w 0x984009441b827a 0x9cc4e2843901d6 0x1e9c08f80d301aa 0x1b9432786451102)) (q (w 0x1fd42b0853d0dd6 0x1e4439b80a90ffe 0x1fcc40087f90fde 0x2140458001100a) (w 0xa2405687a50192 0x71418b84d50b7e 0x70c14582a50546 0xee403582cd034e))))) (q (q (q (q (w 0x161c308820b040e 0x5cc20d85e702f6 0x50c49e82390242 0xc7a009c045045a) (w 0x21611c87ff0ac2 0x2069c30104b1 0x14443fb80850256 0x2004402893d0ffa)) (q (w 0x50c04580a90e6e 0x962042c22d008a 0xcfc10382a303aa 0x5ec2c382cd13aa) (w 0x24f40458085089e 0x4c11680450286 0x2a618088f4810b 0x161c19f83b90a65))) (q (q (w 0xdb206ac44f02f6 0x4c04280eb854a 0x1141168143127a 0x2dc141401380d2) (w 0x12f4379823710f2 0x174426b85610b1e 0x1f1c3e687c90a22 0xcc411687cb0f9e)) (q (w 0x43c2794045841e 0x7441318544810b 0x73a05bc613048e 0x1cc4087c56108e2) (w 0x8140388685001e 0xe9a0a1c16d0402 0x43e051805b021e 0xa0c12282cb0285)))) (q (q (q (w 0xbd4173810f02da 0x21f401c410f85f2 0x43c24187470ec2 0x139201cc2f905ce) (w 0x174426b856102da 0x215442888530302 0xbd4173803910ae 0x26ac46484028073)) (q (w 0x2164438886d0832 0xcec17382f90072 0x4841f684730446 0x174426b80228073) (w 0x132c1cf83108047 0xcf41a082f5043a 0xe61f684730072 0x16c0c08471117d))) (q (q (w 0xd841ed80a30762 0xa2c18d820f042e 0x9d2087c2a3053a 0x24920a1c1810276) (w 0xd541bb8487057a 0x1cc0f384e306a2 0x50c0d583bd00ea 0xa8c14e828b067e)) (q (w 0xbe41c64075821e 0xa74145807505ee 0x236c50540758546 0x21343b188310806) (w 0xcfc15e813b0936 0x132c43683af0256 0x43c03a88590e92 0x401c829d0546)))))) (q (q (q (q (q (w 0x61a01cc3ed0026 0xec41cf85ef0a22 0x43e2c28a6680eb 0x28240ff89590a89) (w 0xfac50882470c26 0xfb408781d10072 0x64c11481068073 0x50e123820f008a)) (q (w 0x132a042c22d0109 0x1140c9833d0286 0x91c0608287010a 0x4c01c82a507c2) (w 0x144426b81ee8287 0xec41cf845110b6 0x5b41d780a3031a 0x8ec11b814308e6))) (q (q (w 0x91c060828702d2 0x4c01c82a507c2 0xe408783ec8073 0x10040c9848a8073) (w 0x50c0ae84268287 0x1160428045067a 0x21610b821d092d 0x11601c82230089)) (q (w 0x20043ff84e90ff9 0x13e20b9c08b1006 0x5a413f809f120e 0x27e132840104a2) (w 0x11fc0b9c2e702e5 0x11602280390676 0x1ba0e1c039127d 0x14f4562818b008e)))) (q (q (q (w 0x25b432584f70a76 0x1c3438a825710f2 0x25e40e283cd0f52 0x1744288856109ae) (w 0x1fe43ff87fd04b2 0x11e04588031002 0xa2c01c81c303d2 0x11fc02282a3053a)) (q (w 0x105418f40458072 0x1fda037c1210fee 0x71c22d418b88e2 0x70e30f86230b9e) (w 0x1444042806f0681 0x24fc04587ff0ac2 0x1b4c3f8406f8072 0x23720e3c7f50ea6))) (q (q (w 0x172438e83e911b2 0xbfc13887530386 0x4111833b05ce 0x1bc11f80cd0fea) (w 0x1ffc2b0804503a2 0x4c01c893f0116 0xa7c0428a5e80df 0xe4009893f00de)) (q (w 0x120401c848d008a 0x21449f406f8072 0x216037829d0072 0xa2c3fb84150455) (w 0xc040e140cd854a 0x4c066833f05ce 0x1584042804503a2 0x1bc151829d04b2))))) (q (q (q (q (w 0x62c2f940458072 0x1cdc02287231102 0x1bc152828b0072 0x1ffa022c08b0a22) (w 0x123401c80450116 0x11fc01c84810072 0x27c1f040458072 0x107c38e841510f2)) (q (w 0x88c19d82e70cbe 0x4c11684b9127a 0x1fdc28888030ba2 0x1ff440087530242) (w 0x88c512406f8072 0x76c0c9830304ca 0x1bc19e8341083a 0x24fa037c08b0072))) (q (q (w 0xe403780858472 0xe4066406f808a 0x197a04fc08b00de 0xcfc30a82e708b6) (w 0x24fc2c282170c66 0x17441e6870f11fa 0x22c145880304b2 0x1bc151829d008a)) (q (w 0x114042809f0072 0x5741b3406f8072 0xc0410b833a813f 0xbfc1118142819b) (w 0x1bc09d833d0682 0x11ac12c41438072 0xa7401c806f0116 0x172037c1430546)))) (q (q (q (w 0x2140374143872a 0x11fa022c039008a 0x40201cc0450072 0x30c2a284490362) (w 0x45c1318431018a 0x91c3098587087a 0x128a022c5b91422 0x152a037c4050c22)) (q (w 0xa0c16685bf043a 0xb32042c58702f6 0x81a0c5c2a3043a 0x179c17485530446) (w 0x161c0bd818b062e 0x11ba0c9c3ed0072 0xa2406a83310772 0x13742df8045010a))) (q (q (w 0x161c0c583170326 0x4c1f6817b0bce 0xa7434640138072 0x11615283408073) (w 0x27a009c0690025 0x144448d40858546 0x3565618206813f 0x290a0c5c4251009)) (q (w 0x1ccc25c84710226 0x1f0409d813d0e9e 0x1e243dc87cb0f9a 0x48411687cf0f86) (w 0x64e12280888227 0x44e00986390225 0x53207ac4b901e9 0x40c1708915012a))))))))) (q (q (q (q (q (q (q (q (w 0x44c12388a7014a 0x4c313832f066a 0x3d609380f48227 0x4e20d8ca1b0df9) (w 0x4ac39982a5045e 0x6c607a874f0362 0x298c3e385110ed2 0x1ee43c487c50f86)) (q (w 0x17443e086390f96 0x4c11687cf0f9a 0x23940b780f08387 0x1c34057817f04f2) (w 0xa8c2f887330a96 0xba4108828b054a 0xbe42e887c50582 0x1f2c3e680f50e9e))) (q (q (w 0x1f3c3e187890f72 0x2bc07b84f481e3 0x17c439986b30e1a 0x84414582a51306) (w 0x1da407a874f01e2 0x1f343e085d10386 0x1f143c487b90f96 0x8b453187cf0f86)) (q (w 0x18e43148627003a 0x6c2078c1130026 0x1ee43c487c50f86 0x1f1c28887cd0ba2) (w 0x4e20bfc7cf0f96 0xa9404883e101be 0x5fc22e84710e66 0x1f3c3e287c10ed2)))) (q (q (q (w 0x44c0098639045a 0x1f1410840df81e2 0x12bc17987be8273 0x4ac4f58977095a) (w 0xa942f887330e1a 0x1d3c17c81390516 0x1ee43c487c301ea 0x17443e086390f96)) (q (w 0x24209cc7690f9a 0x11c439982a50422 0x1f143e0813908ba 0x3c406f822d0f9e) (w 0x2902048c1130026 0x1b6c25c81270566 0x24dc27b874f06c6 0x5a40c482e705f2))) (q (q (w 0x135419c80ad0002 0x8d44538a090742 0x1f1c09882bb0a22 0x1ee43c487cf016e) (w 0x37e3e086390f96 0xae433083df0215 0x17542eb851b02a6 0x1ccc13985f10be6)) (q (w 0xa9444088d10e3a 0x1b94374896d0516 0x69c0e9853d0672 0x158405284d5038a) (w 0x1f240da85450de2 0x37c220811704c6 0x1e243dc87cb0f82 0x8b453187cf0f86))))) (q (q (q (q (w 0x4c31c8627003a 0x37e04882470226 0x137c1a8822d01d9 0x6f451780590ab2) (w 0x229c081808908de 0x2dc22681310576 0x4c31c86290c4e 0x2de06f8091048e)) (q (w 0x45c131847b0a89 0x91c06f80b70882 0x24fc00986270122 0xd340db837e8123) (w 0x2de19b83350696 0x37e06480950bbd 0x2dc122895f050a 0xcbc19a83370696))) (q (q (w 0x41c43140ed8c4e 0x77419c40f188a2 0x21a083c5030372 0x88c31c802502da) (w 0x1a0423180f4810f 0x19f40a086650cce 0x21c4af86850d0e 0x88c18483390696)) (q (w 0x138407681070002 0x7431386290122 0xb7a043c0130c72 0x3c4085c28303ea) (w 0xce41078217043a 0x189c083808705f2 0x3b427086390c52 0x35a043c0130122)))) (q (q (q (w 0xb6c03a40ed8356 0xebc1d880a3030e 0x97c0d381ab031a 0xccc15183290b96) (w 0x21c03ac28b053a 0x4c31c86290c4e 0x2541bf40878122 0x3c631382e1122a)) (q (w 0x3c417a82f701cd 0x229c504810302da 0x3a2073c627048e 0x91c0738329034a) (w 0xc241bf40e78c4e 0x2dc187832d0696 0x24407380870326 0x189c03a40878026))) (q (q (w 0x1d607386390c52 0x874073c4510215 0x3c41424107842e 0xce41a580b7048a) (w 0xa1a05bc627020e 0x5b41dc82831386 0x2dc19681470696 0x18a403a8087109e)) (q (w 0x128203ac0910026 0xa0c16682450476 0x6ac12f408782f6 0x21c199832904aa) (w 0x189c03a819f09d6 0x24400986390c52 0x21e111809080eb 0x1e4440180f50ea5)))))) (q (q (q (q (q (w 0x105404587f90fde 0x423f84810116 0xce431c813b027a 0x3c603a8013010e) (w 0x8fc0a7830b092d 0x224c24040f58492 0x1b2c440848d08fe 0x2542e78601099a)) (q (w 0xc5406481e50132 0x3d4142813d0c72 0x189c09d802502da 0xd2c19c812101e2) (w 0x4c0488075010e 0x40e387fe820f 0x100c36388d90116 0x8240dd803b154e))) (q (q (w 0x41c044837f00e2 0x4f4012816d01ea 0xd2c09080f10276 0x18e431480870672) (w 0xee03a80910026 0x1fec18082ff0d31 0xee2043c08b096e 0xc0434c40f182da)) (q (w 0x41e124808881eb 0x18a4042808708fd 0x24401d832d00ea 0x6ec21140878026) (w 0x1c4005820905fe 0xb9c31c86290616 0x44e04587fb065a 0x107c12c83010ea5)))) (q (q (q (w 0xdfc0f285cf04e2 0xd2c173808b0226 0x44e196802502da 0x44a08bc0710591) (w 0xec043801d08c6 0x11fc009809100ea 0x994121408780ea 0x45c1bf80c30112)) (q (w 0x4c31c81728113 0xd2c314808900ea 0x24401d832d010e 0x1d423f80750026) (w 0x1f414f84968113 0xc2c0388209009a 0x5b4044810706fe 0x1d43148087004a))) (q (q (w 0xec196834b065e 0x1d4a03ec0910026 0xf9c1ab847d0116 0x25cc026803d0102) (w 0xc2c03884530412 0xcbc19686390c52 0x34a01ec1270256 0x22c39b8753047a)) (q (w 0x4ac093803d06fe 0xec196834b0002 0x24403a808500fa 0xf4000404d8026) (w 0x9c407a83fe807b 0x18a40f288a509e2 0xf41bf4081865a 0x134012816d0102))))) (q (q (q (q (w 0xec196834b00ea 0x134403e80910026 0x88c166402580ea 0x9601280910077) (w 0x1d431c808b02f9 0xf601282a50026 0xee413c830b01d1 0xccc314804d8202)) (q (w 0x31c350407d8c4e 0x22c40087fd0a22 0x7440d7820702d2 0x1f412488b101d2) (w 0x189c00e8315007a 0x1d404886390c52 0x9415283330516 0xb4c3c9403d8026))) (q (q (w 0x13840f4808b008e 0x4ac1c28082808f 0x1db403385110ba2 0x200c39b8259082a) (w 0x22c19388010ffa 0x18e402380c308da 0xa7414580750122 0xa8c15283350666)) (q (w 0x11e009803d004a 0x19e44783dd0fe1 0x24431486270099 0x11c00980250666) (w 0x171c2158060809b 0x102434e82490186 0xf4023804d00c3 0x9415280130c4e)))) (q (q (q (w 0x18a41a2807508fe 0x4c01283330122 0xffc3008694807b 0x2340f8810d0b9e) (w 0xa2418a8099012a 0xa2c313824900c2 0xee419482a5066a 0x9540d782e903ae)) (q (w 0x18a4199817b040e 0xa8c048803d062e 0x11e0098639004a 0x189c02380730201) (w 0x6bc174820b0772 0xccc0bd820704aa 0x24401e83170c52 0x4c31c80250546))) (q (q (w 0x1d4268807508fe 0x1dba01ec947004b 0xb72023c3f307f2 0x4d439b404d85fa) (w 0x7fc50740618fda 0x1f641f585451412 0x1d630982470692 0xd60e880350a89)) (q (w 0x1f61238613145e 0x20612389d113b5 0x1ff439b829700cd 0x9404587ed1002) (w 0x21e48d880880cf 0x11c42888561008e 0x1ce44098817102a 0xf40878001061a))))))) (q (q (q (q (q (q (w 0x274a044c0250c76 0x251a046c2450186 0x1fb203aca1100ea 0x19a048c08b042a) (w 0x224012808b00c2 0x14442b0808680c3 0x43c10a8813102a 0x85440b40678c76)) (q (w 0x944a38067010f 0x1eb4031814280cf 0x1d540db80f300e2 0x204c40c8797102a) (w 0x43c000830d024e 0x2022031c10512be 0x18c033408994e6 0x9431d8947010e))) (q (q (w 0xfa445c406380c2 0x14442e884d706ba 0x2054060845908aa 0xc3440588131032) (w 0x251c043810f0002 0x18ec031845d08c6 0x245a030c061004a 0xfac1bf40638182)) (q (w 0x1d4030406782a2 0x22b2030c0250c76 0x25941614075804a 0x940484087895e) (w 0x2d2030c061018f 0x4141f040d393a2 0x118c238880b0e72 0x1d5407783ca81d3)))) (q (q (q (w 0x53207ac76f024e 0x40617182e1048a 0x1dba083c0c1069d 0x11540c1410d878a) (w 0x1cc2089c45d08c6 0x2d2083c095020e 0x18c39841178186 0x6e412282e480c7)) (q (w 0x56406782be824f 0x33e031837f02aa 0x434099812d0e95 0x4b6096866c821b) (w 0x12fc40441318f2e 0x4b2099c815101a 0x4b608680f501de 0x9440d830d0f0d))) (q (q (w 0x184c4ee406180c2 0xd4c2108926826b 0x38c45b41398822 0x2064405875508c6) (w 0xc344064141861a 0x54e1cd88088287 0xf403081b705dd 0x4012814282ab)) (q (w 0x133426086c88287 0x205407483f50ba2 0x34a0b9c8191016 0x23406740d3848a) (w 0x9142578172811b 0x55401282150f2e 0xb740fa807682e7 0x27244bf826b0c4e))))) (q (q (q (q (w 0x5b40828291061a 0x2d412281930002 0x940b980cf0186 0x18401e858102aa) (w 0x6e40a782e482e7 0x5cc0bec617024e 0xd20b9c155007a 0x91c30982e50372)) (q (w 0x173c2318086806b 0x299c03381f1003a 0x20404681c10afa 0xb9417381d5006a) (w 0x5cc309824705c2 0x50c0aa8061004a 0xd609c89f6803b 0x3c200ec01d018d))) (q (q (w 0x53c2a240818442 0x3c6307815102b2 0x12bc043831d0d29 0x22c3f688030ba2) (w 0x4e60b68206810f 0x1fd20a1c5810442 0xa6c08041518116 0x1c140d38a788203)) (q (w 0x27241ca85af0286 0xbf417d84a707d2 0x25bc3aa84ad1596 0x251c08082e7083e) (w 0x206440a84d70c32 0x556012881300c2 0x49c0be83a9151d 0x2320acc9470c32)))) (q (q (q (w 0x5641d680b302fa 0x7403081550afa 0x55601288190ba2 0x41444e898f050d) (w 0x205426b85af0e0a 0x2cc24f41599026 0xfa4203879702b2 0x30422c845506ba)) (q (w 0x118c238880b0e72 0x20642e8815508ba 0x85400e8061004a 0x19a059c0250122) (w 0x94048807d80fa 0x2cc30884a50816 0xff41404155803a 0x91c03e82e10816))) (q (q (w 0x9400e80910c22 0x203200ec0b302aa 0x1f610a80010282 0xbc41f8839909cd) (w 0x285424882530bda 0x27243aa85d10cbe 0x204c40c880d102a 0x1b1c46c88070f2a)) (q (w 0x1b2c44086c911fa 0xbba059caa7099a 0x18401e801d00ae 0x1e8406588cc8283) (w 0x32c077807c8197 0xa4405940cb81c2 0xa240b68215020a 0x26c04a80ef0326)))))) (q (q (q (q (q (w 0x940a080cb019e 0x2ce01e801d01c2 0x4060830d0e71 0x94079807d08aa) (w 0x2cc238845d003a 0x32c083845480fb 0x117400e802500fa 0x1f6059847108c6)) (q (w 0x27f4228821501d1 0x18c1ac80570102 0x1f404e84130822 0x7401280b308e2) (w 0x1f6030803d0b02 0x9404580870fe9 0x274089408180fa 0x11c40c18063020e))) (q (q (w 0x1f40a0808108c6 0xc343cb4063803a 0x24407c80fb0cda 0x18e00e802500c6) (w 0x185c4cd80ab0119 0x185c4cd80250196 0x138403180610afa 0xbb4280407d803a)) (q (w 0x33c33e8797119a 0x1f407b80f90d0a 0x7401286171336 0x184031857d09c2) (w 0xada031c0250122 0x27420680cf00ae 0x184c4f983930d76 0x18c00e8025048e)))) (q (q (q (w 0x173203ec0c703a2 0x19a040c09b013a 0x184404080c701f6 0x1f4031801d03a2) (w 0x57423083a080fb 0x3cc48a8969060a 0x127c033805900ae 0x22b4307857d048e)) (q (w 0x1f4030801d004a 0x34c03a406780c6 0x19e00e8067012a 0x164028805704ed) (w 0xeac2ac40758afa 0xd54224856f035e 0x171c13783d702da 0x27404082850512))) (q (q (w 0x1d4078809b012a 0x15f400e80670472 0x18c03e860f00c2 0x22441ea85a4810f) (w 0x1124298821b0ade 0x9bc1eb816d06a6 0xa2408985cf0516 0x3e404085c7050a)) (q (w 0x3c404d8095013a 0x21c033823900ea 0x18c03e857d0c1e 0x4b200ec061003a) (w 0x242031c10d01e6 0x19e01282ef036e 0x11c098810512bd 0x7401e8067018e))))) (q (q (q (q (w 0x3b200ec02500c2 0xf6105820d0336 0x18618388f30015 0x19e4fd83a50945) (w 0x4a03ec08b0fe1 0x1dba040c6270c5e 0x21e3aa87390246 0x18ca046c1290e59)) (q (w 0x49404640918b0a 0x26e1cd89fe811b 0x203c3ae81250ef1 0x4bc3a540b3821a) (w 0x21e043808d0e5e 0x26a046c3a30c39 0x14f2063c6c10dce 0xde2065c82b0746))) (q (q (w 0x1e6a067c58702e2 0x292069c0f301de 0x532076ca7100ae 0x3c614488950186) (w 0xcc31a851f003d 0x11442308284803f 0xa1a019c62f06e2 0x18c4019816d1512)) (q (w 0x53c013820c8067 0x14a083c24504fe 0xb144a54053804e 0x8cc41d410d8c62) (w 0x221414741138736 0x4dc064800d05ea 0x256c228828503e6 0x1e61538079011e)))) (q (q (q (w 0x23e0dc85730351 0x48e15083470c11 0x66c1ad84fd05d1 0x296c144829108a2) (w 0xdba092c17b0b0e 0xa1c51b82050556 0x140628179112a 0x17e122805e8253)) (q (w 0x2c2096c5810a29 0x2406440f781ee 0x2412640c98006 0xfe1c8803e825f) (w 0x4ca098c3dd0b41 0x46608c811d0ece 0x24bc1e9811b0265 0x10ec35a86b111a6))) (q (q (w 0xe6c3b781198232 0x46e24483650a6e 0xa041a4826f0079 0x202208ec10313e6) (w 0x42414041338bfa 0x143428782e90be6 0xbc09988131272 0x119c3cb80af0512)) (q (w 0x3c440d80f91016 0xa84137897f102e 0xf40db822708a2 0x8340cb820b06f6) (w 0x10b415a876f1022 0x41439c828b128e 0x42604587ed0c32 0x2bc1458133102d)))))))) (q (q (q (q (q (w 0x4ce3b781050e72 0x206c0998581006d 0x251c40982b50542 0x4ce10c8204806f) (w 0x4de15589c91462 0x202440b85fd1036 0x204401b803d0b02 0xad44a3808b0fda)) (q (w 0x1ce405788130516 0x4da01bc76f020a 0xdc233881b0542 0xad44a3808b0fda) (w 0x202201bc1050e72 0xd741f480e30aee 0x115440688150eaa 0x185c17e88191212))) (q (q (w 0xb743f3862f0c32 0x204c0b4876f05ca 0x28c44e4824502f6 0x5e40a581930542) (w 0x251c0b6808b0fda 0xe040414137856a 0x273c09f837703c2 0x115444f8a010c5e)) (q (w 0x4dc077809d08ae 0xa844e48a310432 0x64c082816d02f6 0xad44a381790296) (w 0x203a041c08b0fda 0x1174041881b01d2 0x251c0bc814b048a 0x3a604587ed056a)))) (q (q (q (w 0xd7440b84d71135 0x22d415788150ba2 0x185c40c81f51212 0xb7431786270c5a) (w 0x9bc135897f0496 0x20c40d8291057e 0x64c082817b1026 0x5e40a5824501d2)) (q (w 0xad40b6808b0fda 0x135c4c54137928e 0x20641f488150ba2 0x206c12580a10c2e) (w 0x9bc136826b12fe 0x1fb415a82450542 0x2052050c28b0116 0x185c40b87550932))) (q (q (w 0x22ec40782e705fa 0x28f430182dd05ca 0x2844e482bf1462 0x204c0b68811026e) (w 0x41439c824502f6 0x251c0bc814b0326 0x3a404587ed056a 0x205450588088143)) (q (w 0xe5436381b311b2 0x203c2588149099a 0x20441488083147a 0x203407080e90ede) (w 0x3bc043875501f2 0x22c3f68193020a 0x52c050809d113e 0x20e4a382b502f2))))) (q (q (q (q (w 0x205209bc1530291 0x7409b862f011e 0x206c14084e1101e 0x2724150826f04d6) (w 0x20343aa80870106 0x3e4077809d020a 0x3a4050819301c2 0x5e404587ed0296)) (q (w 0xad44a3816d02f6 0x6dc0a680c30107 0xad40bc808b0fda 0x11c42624087928e) (w 0x1ce440d88190eaa 0xa0417382fb00c6 0x111422580c10c12 0x118450782df05ca))) (q (q (w 0x272422880870066 0x1fb4408817902da 0x18ac15a89470116 0x1c43cb40638c5e) (w 0xcc1068027010f 0x45c31889471022 0x22c3f682b500c6 0x286039803c811f)) (q (w 0x3c4062823b050e 0x45c04781b7029a 0x22c3f6881100c6 0x18e31882b5128e) (w 0x45c086837d0419 0x18c0d58631056a 0x23e04587ed128e 0x20c074c071032d)))) (q (q (w 0x18c44a3808b0fda 0x55a09bc08f00c6 0x4dc061827f0332 0x1fb4031808f02f2) (w 0x18bc15a89470116 0x18e40784c90c62 0x18c15a81090505 0xdec347408f8c62)) (q (w 0xad4408808f0476 0x1fb4318820d0356 0x1a4a047c9470116 0x4de04587ed036e) (w 0x2d409b8a3f0065 0x251c04587ed1022 0xce0478631056a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,30),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,1032517559593652374729445048346),(9,1153057858948440247),(10,36574249231379233027620896),(12,1153053458955616302),(13,69823878640316744065187990),(14,74961887318280646809296993),(15,9187568552323835166900),(16,9445854495102983405748),(17,36574249280927076272537650),(18,136354341593271),(20,101167351849095),(24,69521425950599285541626006),(25,1004408281161187392),(26,599232500440088165882096926854),(27,69520319010822682072244288),(28,9445602261084834889885),(29,1040437629144195247),(30,589328374371474593181169139854),(31,977373488317800582),(33,1153055111243456734),(34,9445602261084499345561),(35,105563317608481),(36,1071952929991475339),(37,36574249303445074409390118),(38,6899884019420209848474),(39,8929246549407895470222),(41,8781474434036232544391),(45,810742502202212376),(47,6936818045461833425043),(48,589328374592813001318297878667),(49,122610177802304),(51,75566497802060897743159435),(52,1974465),(54,9187347846252058771629),(55,8966117539901095993546),(58,77682708367773493808554123),(59,5192910949640875513076108271911080),(60,5192913425823296129112424846909592),(61,1121502422705234089),(62,1523790),(64,138005353865399),(65,7932964734642850709568),(66,8929093428670369226921),(67,7084337934513204150336),(68,1035945574924869696),(69,59),(70,14020606488580473978958),(71,1004408281161121856),(72,1153058959332720815),(73,1040432681274720431),(77,13355951674954057736271),(79,299615645646426783814875996192),(80,589328374371474593181169139847),(81,1053941280395296874),(82,1094478076094898346),(83,9224218816400804126867),(84,9445602256686251507869),(85,8670987648018593210506),(88,619038935314314707081465405594),(89,12886179873),(91,636370096085693487159627407535),(92,6899906541816393212043),(94,4464634536724558749721),(99,12802549352742771187791),(100,117657945956491),(101,13356523701925722046506),(102,9445602261634188157085),(103,1121523314097250473),(104,101167352135815),(105,842259452384034894),(106,71939720181063231424790694),(107,1026919682631098536),(108,182),(109,5192913425823259307678022973710516),(110,9482747978299311702166),(111,619034704110857561172987797638),(114,1153027620096827549),(115,41542999723190232451696673058490515624),(116,1071959527396843659),(117,9445602261084432236697),(118,9224466514930870706315),(120,64986515114354248252702858),(122,58035339121917383789772833),(123,619038936494924349344346079389),(126,98967590600782),(127,539802914745270831757384581259),(128,75564800543959785588080774),(129,1094477526137757831),(130,1515673),(131,589315982734222566295573029002),(132,71939166805767565100564544),(133,619026846056123071536842547375),(134,8228090126223656927371),(135,1153050712122810543),(136,6936818046012461760659),(137,6774904233079173723743311811403790),(138,75564763636960839488323731),(139,968376736504135827),(140,38884340917397657594373273905351098399),(141,475401317651699871476204822592),(142,4929190097820775482731085324992647),(145,9445854480806043885734),(146,41210976784453689770216333021700882582),(147,75566534537902714285932691),(148,5050919223204984701856975389048967),(150,1085463729074946190),(151,1071953480082743435),(152,34155733468823776454246414),(153,788225053955506318),(154,1094477526070542490),(156,8781474434586324058281),(161,1085468127255675049),(162,277331515939561726010775109666),(163,589328374592853540312551121064),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,14631256154),(171,95117554827398),(179,1121523865061171383),(181,633900564675690833456655663271),(183,103367622207080622914215958),(186,1562812299193499698),(187,1121530462130938039),(192,98967590600800),(194,963872585039691799),(195,1035926881885814886),(197,1117010367815032890),(198,1089970077414260850),(199,116009685147786),(201,968376736571383955),(202,633900563716334017194692632755),(204,75566645218364407764328587),(209,128103306305670),(212,9224430507025579237546),(223,1094498968963571890),(228,8670987630975357599883),(230,633900564675690833456655655079),(232,15705358563),(236,9445854495651665551541),(239,75566645434536639987835019),(245,1153053458955731128),(246,34156102417216048856277018),(248,9482725465796585349258),(249,1121502422369714342),(256,96218677321863),(265,36574249204354882658869273),(266,65),(278,47),(280,792729753094504587),(284,1153055111042023599),(288,9445602261084432310432),(295,98967724851368),(301,1071958428422062249),(302,75566719235055623102365866),(303,5071191717198030884435351578206378),(307,8781713157805590405290),(320,1099011913835569335),(326,70428415436174596618125454),(329,963853893275631759),(330,8744797145060078903469),(332,8596970961753272008843),(340,68915671624570731414888598),(342,1085464278964977830),(346,1573046),(355,1153027620096901295),(358,1040432681274704047),(362,8523413698179507732623),(364,9224466535821390307475),(372,16242262243),(373,4827778040735130712100415426609286),(375,132502896590987),(387,71939498851661743459262606),(395,74962256293718160435437736),(400,1004388485320908886),(401,8228076619823022727334),(405,1040432130981970059),(417,247614002861602096447494873094),(420,16040878255),(431,103916131229862),(437,101167352037399),(438,1153027619828392096),(441,67404698835511979269128346),(442,9039909001650465210507),(447,828762946549137542),(449,8412544060560386654376),(451,616567288468572639522555617454),(453,9445818439364976763049),(457,1099011914909311159),(459,9224435015571264102539),(462,8228090130622240235674),(463,9150675030637351862389),(471,1116991675178483832),(472,1080962878159519856),(474,284758551601733291994249576486),(475,77379222313531567311233088),(477,1026940026280878283),(479,9445854495652739219637),(480,9224430485583491883162),(481,125359158403281),(483,104576031436796394391986205),(484,9224358427989453914251),(492,1004408832058065049),(496,968375087236792473),(497,17181450414),(498,14966857902),(502,140753596063918),(503,1826990),(507,1080992019110232232),(510,136355885326525),(511,85772108308513),(519,5071201634622283518270374233129098),(522,9150422813660022513722),(523,9150589446846235230297),(532,633900865099126101271438024871),(534,1058448728514674830),(535,58337460008971333556043896),(538,1121502422705299616),(543,299615645683329272013247643682),(545,1117024664621220008),(547,14564253847),(548,124806650757288),(552,8412557571359201657000),(559,163425616307353245215308726278),(560,1126002723596443818),(565,140750441783453),(569,9445602263284059594925),(570,134706416476340),(571,1080992019110232231),(572,77380440032895240448180391),(575,16644522104),(576,16107651184),(586,8412584591307564245127),(587,102266662387880),(590,77378373745326615828979879),(592,68915892971992665942253714),(597,633900262407333437754310000808),(602,41543283761114278759868030221299081355),(613,9150454359204419666040),(615,8929093430319905046642),(616,1523808),(617,8486484108109022879815),(624,16242229475),(638,8670811988390934077609),(639,842273747645841542),(643,833262149740863630),(662,579413066993516285054074077322),(666,1130538209128112274),(678,9445602263833815408809),(693,255044967790932805512935505942),(698,71939720181062681064751242),(701,8191345281055680061587),(736,13355924648408021327914),(801,1103504516803109003),(807,3547423),(815,1711434386572542012),(828,1040432130981970062),(832,1080944184179867760),(834,702641815480746012),(837,1094478076094660755),(839,1026919683100868776),(842,36574286124867380446691360),(844,71939498793112749145948328),(855,3514715),(871,14631010397),(873,12765628834200219279389),(875,1062978718233223343),(883,3481963),(897,3449203),(901,4464630030378300047416),(912,27808651554922487624187926),(969,837749804301860922),(971,864771402066083904),(977,80273610948704),(978,1071953480082710663),(979,3449175),(980,36574286205938771480215602),(986,279805582297415733729370046486),(1084,3383655),(1088,3449209),(1102,3481959),(1112,9224489063168194584754),(1113,9482666894264565645481),(1128,3514721),(1132,3383643),(1134,1558295504352436253),(1135,77378373736319416909693084),(1139,3088727),(1140,1697905443869343766),(1144,3039579),(1149,2892119),(1150,3416445),(1161,77380476696670666726195373),(1172,3383631),(1173,6789226069126523510922),(1176,9445602263833748349104),(1178,42540123643161972552212563801826230440),(1179,31435871735624143372337174),(1180,1044962120432017583),(1182,12483674158),(1183,1523886),(1185,9261130318940826394688),(1187,1573038),(1189,8228094636420488282251),(1195,8781519474430888452238),(1197,140754200338616),(1198,842274297670189203),(1199,842274297670213779),(1206,3383659),(1211,3383667),(1215,1126002723596443802),(1217,7121276478999942758446),(1226,633900564749477784462659281063),(1229,9224444022773874122891),(1232,1071960626908471438),(1235,864795044317896860),(1236,633897239760607875672899977280),(1237,1711429987989159996),(1240,1153054011731779760),(1249,98416425255046),(1250,13872496542762007986201),(1252,864790096045736000),(1255,75566645222872955261149354),(1260,981870491076845706),(1272,75566497802060347382907018),(1273,1094498968359362743),(1279,1630365194696540234),(1282,29319698144468883111936022),(1284,1094477526137757862),(1300,1121502422705299632),(1302,3984933613069542883357),(1304,58035339234529919429312576),(1322,1126036812215468254),(1324,9445854489054595702953),(1325,1040432681274695830),(1331,1153052362262954171),(1337,8486466149785069477952),(1341,140752857792632),(1343,12618090910408166268950),(1345,134706416558269),(1348,1071958427885191337),(1349,1071983720074961031),(1356,75566645218362758362513550),(1376,12987016787981905813536),(1379,12765628834750780792858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1319549 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3dc083809506e5 0x56c0d5810d02ae 0x22c3f6881102c2 0x18c431782b5128e) (w 0x91404a82e4816b 0xd7449c8a72821b 0x1fb40868086826f 0x18bc15a89470116)) (q (w 0x21e019808f004e 0x4c409fc3d51351 0x340d08137140a 0x1ce4023897f08ca) (w 0x53419180bb012a 0x2d404381b703ee 0x1ac01980ad004e 0x22c3f68811011e))) (q (q (w 0x18bc31582b5128e 0x131c405880f0c62 0x15aa006c0631012 0x18c431587b5027e) (w 0xaa407487968067 0x2bc39c810512be 0x22c3f68811015a 0x5e440586310ede)) (q (w 0xad44a3800d02da 0xca023c063098e 0x1ed42878817044e 0x202c4078047126e) (w 0x22440981691012 0xad44a3800d02f6 0x12a2019c063098e 0x91c541805508ea)))) (q (q (q (w 0xdd417281011532 0x1e5c32181b701f6 0x206c082895f0c12 0x117423284630e72) (w 0x18bc315808b0fda 0x131c405880f0c62 0x340b6817900c6 0x3da023c2b5128e)) (q (w 0x3d41ce80879462 0x5b402380330166 0x203c031800d02f2 0x251c04587ed1022) (w 0x452006c62f056a 0x13f2019c62f048a 0xe6c40a8047843e 0x251c04587ed07a6))) (q (q (w 0xdac21d4063856a 0xfd403186a30f4e 0x251c0b68a091032 0x18e04587ed056a) (w 0x29cc09b819d0599 0x20541cd81188113 0x224031806b085a 0x202c1fa84890ede)) (q (w 0x251c0b68a091032 0x202404587ed056a 0x91416b840e80c7 0x2644f840898c32) (w 0xa0a047c61901f2 0x282400681b70112 0x1fb415a894702da 0x2ce031880d0116))))) (q (q (q (q (w 0x81205ac201128d 0x1e5c07d84b5043e 0x2824006810d016a 0x18c406861902da) (w 0xad4059808b0fda 0x251c0b68287128e 0x22c3f68047056a 0x251a023c2b5128e)) (q (w 0x1e5c0db8231043e 0x11c0c98287018a 0x251c04587ed02da 0x7b440b4047856a) (w 0x269c17380e3055a 0x2c4080827f0eaa 0xad43b7881105ca 0x22c3f681b70006))) (q (q (w 0xbbc40b4063928e 0x1fb40db81ed0167 0x2d617389470116 0xb7c13f813308a1) (w 0x1440798755016a 0xad4408806301c2 0x251c04587ed036e 0x9fc4d3823080c7)) (q (w 0x3ec07b82e50202 0xad44088063101a 0x1fb40db8003008e 0x117a05dc9470116) (w 0x16d41b481cb07f6 0x1c0c27d85c10a76 0x1b0435f889d0dce 0x1d5440981690da6)))) (q (q (q (w 0x1440798679041a 0xad4116876f100e 0x22c3f681b70082 0x2d2020c39b128e) (w 0x272405c875501c6 0x83413f82dd1342 0x1fb40db82b50ede 0x10403889470116)) (q (w 0x2ec3168619101a 0x251c04587ed008e 0x1344e440419032 0x22c3f680b901e6) (w 0x1b9c04d80b2809b 0xf2204dc6d30d82 0x26c40680b38c32 0x10411b804d0eaa))) (q (q (w 0x6dc02382b50ede 0x1064a3808b0fda 0x10426b832b1025 0x22c3f681b7056a) (w 0x832020c819128e 0x9fc228820703be 0x26e2c28617036e 0xb94028804f1335)) (q (w 0x205430b85850136 0x11c15a88110082 0x251c04587ed036e 0x13e06386d28083) (w 0xfa41fa80311015 0x16d447884928137 0x205426b839b0136 0x3ec02c880d0352)))))) (q (q (q (q (q (w 0x1384409800d01c2 0x104142823714b6 0x22c3f681b71032 0x1b4a05ac2b5128e) (w 0x343b7809b02ea 0x251c52d881309ae 0x295440d40b9856a 0x26ac32f8203102e)) (q (w 0x17425384ad050e 0x20540f082e7001a 0x269c22881e3072e 0x206414280030202) (w 0x204415a81b70162 0x251c04587ed008e 0x27fc096881680bb 0x1c7402e839500aa))) (q (q (w 0x135c38289770dce 0x11440f18397102a 0xa140018101134e 0x11c40881b70162) (w 0x296c409808b0fda 0x15640c82b5128e 0x4b410286291329 0xc440d84b51342)) (q (w 0x16c41f485cf0ba2 0x2e440680550b6a 0x78c1cb881509ae 0x2c40808755134e) (w 0x24001800d016a 0x114411b8a5b1026 0x6dc40c8041050a 0x11c40882b5128e)))) (q (q (q (w 0xed2018c08b0fda 0x20540b4880b0136 0x185c1438035101a 0xa1411b80310c32) (w 0x20640208a5b1026 0x24001800d056a 0xc64a3808b0fda 0x3ec020c0631019)) (q (w 0xad4123861305ca 0x22c3f68947036e 0x16441ee880e80ab 0x1d42af820f102e) (w 0x161411c86d7025e 0x4437a8055102a 0x1643aa880d0966 0xa1402680e101f6))) (q (q (w 0x3b412382e505ce 0x1fb40db80310c26 0x3415a89470116 0x49c0e84011808e) (w 0x5ec0c7809513e6 0x184c0818a090f2e 0x1561fa811a8063 0x64c055880b102a)) (q (w 0x5ec3cb881309c2 0x251c04587ed02f2 0x20642448011056a 0x64c062879680b3) (w 0x143202ec08b0fda 0xba402a88130b0e 0x9c017842d102a 0x20644a3808b0fda))))) (q (q (q (q (w 0x1544e1828280ab 0xc402c805d1016 0xad44a3808b0fda 0xa1415a40558022) (w 0x164143407580aa 0x1fb402a8075048e 0xad202ac2b50116 0x25743cb4059850e)) (q (w 0x1fb4008805902f2 0x16615a89470116 0x186407c8127011d 0x1144044813280eb) (w 0x5e4013842d1022 0xad400680750f2e 0xa0c04587ed128e 0x17403a879702f2))) (q (q (w 0x15440680590062 0x251c04587ed0022 0x46023800d056a 0xa140bc82450295) (w 0x444044031850e 0x206c00e880e8023 0x1fb4518801d8542 0x5e4008800d0116)) (q (w 0xad44a3817b02da 0x20341098754808f 0x184c30c805f1032 0x17a415f846104d6) (w 0xad43b7808b0fda 0x15600881050e72 0x1c0c27b83b70b5d 0x1b0435f845d113a)))) (q (q (q (w 0x38c25988dd0e42 0x186440689430c4e 0x2054309881909ae 0x16604587ed0c2e) (w 0x203a02ec2fd00bd 0x202c057872108ca 0x1dbc00881050e72 0x17e4533405f8966)) (q (w 0x173414081d10692 0x203402f83f51032 0xb9407080f9013a 0x272402e875500b2) (w 0x11c02a881b0542 0x52c409880b015e 0x5e40bd816d0106 0x22c3f6828902d2))) (q (q (w 0x3415a89470ede 0x11e00881050e72 0x206407183f500bd 0x22c3f682b5048e) (w 0x1563aa876f0866 0xf406e802b1271 0xae2c381250c66 0xda02cc8e71389)) (q (w 0x251c408802b00e6 0x9e411d8247001a 0xad40238245029e 0x44082808b0fda) (w 0x17431680a080bb 0x9e411d89471022 0x11c122814f0022 0x17604587ed056a))))))) (q (q (q (q (q (q (w 0xfd408d80ab1029 0x202404587ed0912 0x185c1748a8a80bf 0xae2c3802b007a) (w 0x20e30c8811010d 0x206c28885d10f51 0x160440b82370516 0x10b440a84d7007a)) (q (w 0x9140a7802b1026 0x44082823b04f2 0x20644088947001a 0x1fb415a8047048e) (w 0x864003402b8116 0x53c01582ab0252 0x11c123823b048a 0x1fb44a382b50022))) (q (q (w 0x17440588110116 0x11c122814f00e6 0xad44a3808b0fda 0x11e4a380710057) (w 0x206426b804f1011 0x4b44d08817014a 0x1d5433c88130ede 0xad41068279009a)) (q (w 0x6dc00880470a0e 0x251c04587ed0056 0x13400e800a809b 0xc0068811101a) (w 0x11c28382b50cf2 0x1fb401581b70022 0x9e405989470116 0x6dc00882b5041a)))) (q (q (q (w 0x251c04587ed0056 0x269c102401d808e 0x20c172810104f2 0x141c00182b501f6) (w 0xac0db8461008e 0x22c3f68011128e 0xd402a880a809b 0x204409a82e50162)) (q (w 0x19e40048003001a 0x440238507056a 0x22c3f6802b036e 0x18b4026880d128e) (w 0xd401b880a809f 0x44006824704f2 0x11c33c80090006 0x1fb401581b7056a))) (q (q (w 0x18b402689470116 0xb7c17381ec806b 0x3840798755006a 0x205c026880d009e) (w 0x7431685811012 0x22c3f6802b036e 0x6644e4401d928e 0x1614216846104f2)) (q (w 0x141c00e88150c2e 0x1fb401581b7008e 0x4415a89470116 0xae0ed89c8803b) (w 0x118416f825b040e 0x22c3f686170372 0x7413d827d128e 0x1e5a01ac011056a))))) (q (q (q (q (w 0x1fb408682e500a2 0xad400e827b0116 0x1c44a340478022 0xb74135802a809b) (w 0x81c0268797012a 0x1fb4029825b041a 0x9ec13e89470116 0xae00882b5003a)) (q (w 0x20344e288e714fd 0x186440c85d108ce 0xa844bf868b1036 0x1ce41458a3104d6) (w 0x3c440580ad020a 0xad4008827b04fa 0x251c04587ed036e 0x162026c01d012a))) (q (q (w 0x206421b804f8ba2 0x22c3f686131286 0x119c00e80ad0516 0x15600881050e72) (w 0x23a2027c04f02dd 0x173c45989c506ba 0x206445881f103a2 0xd4056828b009e)) (q (w 0x18cc082873908ce 0x134155881b00aa 0x9ec13e80f11016 0x22c3f6802b036e) (w 0xad400e800d128e 0xac0db87970022 0x9c4a3808b0fda 0x1c2c40c404f803a)))) (q (q (q (w 0x15ec25683fd03e2 0x37c173804f101a 0x206c23380550c66 0x1e5c04c804d0556) (w 0x1ce4145800d004e 0x9f4078880b020a 0xad4008801d04f6 0x22c3f6802b036e)) (q (w 0x424206404f928e 0x110c1748353023a 0x18cc285850d0b3a 0x206c3cb8055005e) (w 0xdc0cd82a1009a 0x202c027820b007a 0xd401581b701e2 0x251c04587ed1022))) (q (q (w 0x7413d827d001a 0xda015c011056a 0x9f408284330526 0x161c00882b5003a) (w 0x141a01ac9470056 0x20340db8063008e 0x202c06281bf0f2e 0x1fb44f98099006a)) (q (w 0xad400e827b0116 0x20241a4862d0022 0x251c0158585102a 0x3ec2838040806f) (w 0x1e5c0db82e5008e 0x22c3f68117018a 0xad400e827b04fa 0x2054404862d0022)))))) (q (q (q (q (q (w 0x1064a3802b0b0a 0x17c01a80751019 0x2064020880b0192 0x161c1a48813006e) (w 0x44082801d0056 0x1fb44a382b5001a 0x185c1e0400d8116 0x7647d84388023)) (q (w 0x1e005800705d5 0x82a005c2150019 0xf3a006c631060e 0x9942e3402b8226) (w 0x153201ac62f04e2 0xcea01bc62b0546 0x11cc317803701ce 0x59417a80418c56))) (q (q (w 0x13617c80e4808f 0x6ac17b8217139d 0x15615883be809f 0x16630983131001) (w 0x11441d8826b0509 0x2a02ec16d10be 0x17602e805f85ee 0x2a031c58504cd)) (q (w 0xb7413c807388e6 0x5e408086270356 0xa74005407580ba 0x11441d882850107) (w 0x1d60b6885f00ea 0x21e07780f30d01 0x22608880b70939 0xa9c1d88081014d)))) (q (q (q (w 0x5b442f8089053a 0xa9c04082de811f 0x734142409984f2 0x26402080b7004a) (w 0x23c3408057014a 0x5e402e80750016 0xa1c020c85f02f6 0x2a240ed83b080af)) (q (w 0x9202ec26b040e 0x252c03ac00b054e 0x1743188074811f 0x1040db8057011e) (w 0xa8c17b83b080af 0x15c018800b04d6 0xdc02786988063 0x28a4012862f0c62))) (q (q (w 0xa24122823b0942 0x10442f80310016 0xec4151800a8063 0x1444ec40378106) (w 0x17402982dd010e 0x217c3168619007a 0x584018827b04fa 0xb7a01ec0370356)) (q (w 0xdc0d5803d00be 0xa0c01bc03104f6 0x1c17a800a807b 0xec2020c85f1342) (w 0x18a400582f51226 0x5e434080510082 0xdc172803d02da 0x2a01ec031021a))))) (q (q (q (q (w 0x18c431480418026 0x8340388106809f 0xc401e827f009e 0x13e250800a807b) (w 0xb7c42f8051040a 0x1254005405185c6 0x1444e18027040a 0xf416f823b04fe)) (q (w 0xf6018885f021a 0xf431786270081 0x63c0e889f2807b 0x6dc0dc8a0902f6) (w 0xbd44ab80068083 0xf40d5885f0016 0x1c0fe8282800f 0x1e01e80370596))) (q (q (w 0x6dc01b81fd1255 0x8ec02740578062 0x217c1058283048a 0x13e01e8057006e) (w 0x5e434080890015 0x6dc42f8007009e 0x2a003c03d006e 0x7e414182cb0676)) (q (w 0xf4003862903fe 0x9c41d84007806e 0xa0c0b689950112 0xc442f89c30d02) (w 0xdc003863708e6 0x1ec1658204807b 0xa0c11d84510942 0xf4002802d004e)))) (q (q (q (w 0xc442f863708e6 0x160058007006e 0x1d8403386d31091 0x128417c84750646) (w 0x16c438386af0016 0x13840e4886b09ae 0x14004885f10ce 0x8ec11b886f0f06)) (q (w 0x173c4168283059e 0x9e01b8a091506 0xf652c8447019d 0xf401382990c0d) (w 0x1c00281b70062 0x1cc2284027806e 0xdc141885f004e 0x1443168048804f))) (q (q (w 0x1401381b70012 0x1601b82830476 0x1431b830d102d 0x24c2002c783000e) (w 0xec417a80098446 0x5b4005863708e6 0x1601b8007000a 0x189c14e84790101)) (q (w 0x18ac31b8024804f 0x18ac0a389348063 0xa7402340378c62 0x6ac17b825e807b) (w 0x18bc3158473042e 0xe3c1fb40478c62 0x36c303815d0093 0xa3403f404f8c4e)))))))) (q (q (q (q (q (q (q (w 0xc41f640518346 0xd4c1c7819480af 0x8ec123802107ee 0xab410d868e80bb) (w 0x1eea02fc23b0286 0xb2c19d4067845a 0x256c1f684a1040a 0x91c005803100f2)) (q (w 0xa413f823b048a 0x13fc06280bf04f6 0x17e0db805e80e7 0x17c00f83870015) (w 0x91c039827f12b6 0x7e11d827b0c6a 0x19e4102821f00b9 0x1cc0db827b04fe))) (q (q (w 0x1760398071003e 0x1744a3801f0031 0x18dc0054019845a 0x14ac01040198032) (w 0x6c0e6401f8556 0x1a3c155801f050e 0x6e00c823b048e 0x7aa00fc04707c9)) (q (w 0x89412740218c56 0x18ac19d80210716 0x51a010c01f0476 0xfbc11281431362) (w 0x17616586310c56 0x216c05185610045 0x1124217831704ba 0x18c4317868f031a)))) (q (q (q (w 0x87409c4023846e 0x91c31880070046 0xb2c02e83ed0476 0x7c315802105ce) (w 0x21740dc8062800f 0x1c344bb85b109ae 0x11c442d89830be2 0x13b42778505045a)) (q (w 0x6041d7839f00b6 0xa8c347818d0892 0x1c1458279054a 0x8ec12382370c62) (w 0x29ec00d4007803e 0x7c00385e9054e 0x5b41c140078c56 0x244c1f1801b807a))) (q (q (w 0x17a453d862f003f 0xa9c00381f30c56 0x18bc315801e8043 0x217a00fc0070506) (w 0x7d403b80a30096 0x18ac04a8033024e 0x6340b486310c5e 0x59427884eb0726)) (q (w 0x8e42d886302be 0x6dc1728223025d 0x18c417380230296 0x244c06882850506) (w 0x1f14049862f0c56 0x42c19d4023845a 0x7c11687c50046 0x84003862f0c56))))) (q (q (q (q (w 0x2f4026875e803f 0xe4c116839f1306 0x58c431884f0e86 0x8431584eb09e2) (w 0xa8c14e82a50516 0xc9416f4021803e 0x18bc023803701ae 0x841f182a3053a)) (q (w 0x1e3158007003e 0x8740b682a30645 0x105404f87f0803f 0x112010c7fd1002) (w 0x1c23f4023827a 0x48431580ea8067 0x2a424b403787fe 0x90401b80398072))) (q (q (w 0xf649e862b0242 0x24f431582410071 0x11600f84968073 0x18ac1f08265058d) (w 0x4ec01c404d853a 0xd41634039800e 0x51202dc29d0c56 0x6441d9843f158e)) (q (w 0x17b430e82f10fe2 0x174400a83f10d2a 0xfa4248805b1006 0xe43a988dd01c6) (w 0x1e443f7804504a6 0x1b2447e86c711b2 0x12bc26686cb1102 0x24f4019803d0116)))) (q (q (q (w 0x1c045876d000e 0x1054026818a8073 0x24f4022808b0072 0x8c20a4039800e) (w 0x8e00382170c56 0x82026c21707b1 0x15642af82950ade 0x12443ff8395035e)) (q (w 0x18c431780e3078e 0x16e23587528043 0x1fc43b6804d0042 0x133436388d90c56) (w 0xf401c84af0046 0x22c003893d0066 0x20041b281308043 0x1ff43f987f10316))) (q (q (w 0x2684255806b0116 0x33419d803703c6 0x1c00f86310c56 0x133200fc4c7042e) (w 0x6140958365003a 0x1fcc3b687f10e6e 0x2a401b401d8ffa 0x7a011c62b0242)) (q (w 0x22c0c5801d054a 0x7e0038151098e 0xd7406581310901 0x17cc287850b0b46) (w 0x1b1c365896d1102 0xa9426a8417099a 0xb540d381af0516 0x34103832300d6)))))) (q (q (q (q (q (w 0x131c00f829502f6 0xcc318862b02a2 0x8c10b816302c2 0x1c268400d800e) (w 0x3425c805a803f 0x7a4003862b0042 0x2b043f8400d8116 0x173c310872711a2)) (q (w 0x1a425c89951002 0xc8c17380230ea6 0x341538a29019a 0x85c003862b0116) (w 0x22006c00709a2 0xa74315828504ca 0x12e409e801c8013 0x1c045818b0ea6))) (q (q (w 0x88c19d82ff003e 0x11e200ec29d0c56 0x9c41af801d00d2 0x18ac14e82230676) (w 0x212c20b8014803b 0xd40bb80330042 0x112c22280c10642 0x9c400e8433098e)) (q (w 0x88c19d82e705fe 0xa7400f81e90c56 0xa7401d81210012 0x26315829d06da) (w 0x17a41538a7b0705 0x340038044802b 0x1c49f80098012 0xe642898342800f)))) (q (q (q (w 0x13ec00b83f507e2 0x47c247849109ee 0x1c7432788d910f2 0x1d5c259808d0e52) (w 0x208407080d309ae 0xb742e78121105e 0x10d441586130c32 0x43c21482f5004e)) (q (w 0x20a400d80fd004a 0x20b40bd816d08e6 0xc6441288270f76 0x2c0b4803100d2) (w 0xb413f827d0002 0x12c265400d815a 0x5ac0c384cf0146 0x5ec0b680110082))) (q (q (w 0xbdc17a8067000a 0xc403482e705a2 0x9f413f81690016 0x7d43dd4005801a) (w 0x9f400680050676 0x400580310632 0x360038012800b 0x46005803103e6)) (q (w 0x2c01880190019 0x340028010801b 0x1142002c0d900fa 0xa1c142847302da) (w 0x11c07e400d8062 0xa7415382a30026 0xc40028827001a 0xc643dd800b01b2))))) (q (q (q (q (w 0x604587f10002 0x1634c816d01a9 0x11da006c0590f05 0x76402a81f3071e) (w 0xa1a008c031047e 0xa9c0f980138032 0x4e0098282802f 0x1ba00cc0690015)) (q (w 0x1c012401b898e 0xf442698832800f 0x54003401d8056 0x154c2ba40158062) (w 0x5200fc0530a1a 0x1c0368a2905ea 0xa4017801e8043 0x296c00b86331386))) (q (q (w 0xc40bd85870126 0x48a00fc007054e 0x1e941838535009e 0x29ec2c280430122) (w 0x2400f80310bd2 0xa1c04b801700ae 0x1c153802903e6 0x48c02486068047)) (q (w 0xc406d808504d2 0x15c004801f054e 0x96003801703e6 0x8c24a852d1451) (w 0xa9c2f48a7b0052 0x9400880170062 0x1c02b8009003e 0x7cc143809706fe)))) (q (q (q (w 0x7200bc007054e 0x2b041ee86c71252 0xdfc00680c309a2 0x16dc30886cf050a) (w 0x484002816b019a 0x28a41a0802104e2 0x1ac10181fb0c66 0x5b400085e914f6)) (q (w 0xc400b847902f2 0x15c004801f054e 0xa9c16c4005800e 0x1584516400d800e) (w 0x3c3c9868507ba 0x18b400687a30d02 0x237c51481211342 0x54066821708e6))) (q (q (w 0xa9c00080310022 0x5c0bc816d000e 0x15c004801f03a2 0x9c41634001800a) (w 0x11e4000816b000b 0x2400f82a70062 0x602b8017000e 0x1614021800501b5)) (q (w 0x5c23c8001021e 0xa9c02b8009003e 0x82000c031000e 0x4c02b816d0446) (w 0x3fa002c007054e 0xf0c1dd84850036 0x59c01f807f0712 0x176c0ff806500a2))))))) (q (q (w 0x9c406d8061002a 0x17a453d847902da 0x403880050006 0xd0409e813b1452) (w 0xc400382a70446 0x8140d683028007 0xd0409d800306be 0xc411180711452)) (q (w 0x140008007054e 0x15a000c03107da 0x400382a70076 0x580d90032) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h123 h126
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1171,Z2093,Z3115⟩,⟨(R u72 Z403 72),(R Z1388 u95 95),Z2269,Z3613⟩,⟨(R Z668 u79 79),Z1540,Z2636,Z3835⟩,⟨Z964,(R u98 Z1826 98),(R u127 Z2841 127),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1215,(R u98 Z2145 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z455,Z1424,Z2320,Z3682⟩,⟨Z777,(R u31 Z1612 31),Z2679,Z3875⟩,⟨(R u82 Z1011 82),Z1877,Z2906,Z3998⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,Z1268,Z2200,Z3319⟩,⟨Z548,Z1447,(R (R Z2378 u112 112) u126 126),Z3738⟩,⟨Z830,(R Z1657 u95 95),(R (R Z2726 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨Z1072,(R u98 Z1938 98),Z2958,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u8 8),Z4148,(R (R Z273 u2 2) u8 8),(R (R Z273 u2 2) u8 8)⟩,(R u18 Z1308 18),Z2228,Z3489⟩,⟨Z618,(R Z1496 u95 95),(R Z2538 u97 97),Z3801⟩,⟨(R u82 Z910 82),Z1752,(R u62 Z2755 62),Z3957⟩,⟨(R u82 Z1119 82),Z2028,Z3007,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4067 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1179 u95 95),Z2106,(R Z3120 u123 123)⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),Z2276,Z3633⟩,⟨Z695,(R u63 (R u31 Z1560 31) 63),(R Z2644 u123 123),Z3848⟩,⟨Z970,(R u98 Z1836 98),Z2859,Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4108 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u72 Z1222 72),(R u98 Z2154 98),(R u127 Z3250 127)⟩,⟨(R Z509 u66 66),Z1428,Z2327,Z3703⟩,⟨Z783,Z1645,Z2690,Z3879⟩,⟨Z1044,Z1898,Z2910,Z4006⟩⟩,⟨⟨⟨Z218,Z4129,Z218,Z218⟩,Z1277,Z2207,Z3333⟩,⟨(R Z560 u79 79),(R Z1472 u61 61),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),Z2733,Z3938⟩,⟨(R u18 Z1082 18),(R u98 Z1950 98),(R Z2962 u123 123),Z4029⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4156,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1323 82),Z2235,Z3496⟩,⟨Z628,(R u62 Z1504 62),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z917,Z1765,(R u62 Z2768 62),(R Z3963 u79 79)⟩,⟨Z1129,Z2064,Z3071,Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z1189,(R Z2115 u97 97),(R u127 Z3162 127)⟩,⟨(R u65 Z440 65),Z1407,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z720,(R u63 (R u31 Z1568 31) 63),Z2652,Z3860⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R (R Z2883 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,(R u98 Z2163 98),(R u127 Z3260 127)⟩,⟨Z521,Z1433,Z2333,Z3718⟩,⟨Z790,Z1649,Z2696,Z3921⟩,⟨Z1057,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z4014⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4135 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1286,(R Z2217 u123 123),Z3341⟩,⟨Z571,Z1481,(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2739,Z3944⟩,⟨(R u18 Z1094 18),(R (R Z1983 u47 47) u55 55),(R u62 Z2966 62),Z4034⟩⟩,⟨⟨⟨(R u72 Z329 72),Z4163,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u82 Z1332 82),Z2242,Z3524⟩,⟨Z651,(R u62 Z1520 62),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z950,Z1782,Z2789,(R Z3967 u79 79)⟩,⟨(R u31 Z1140 31),Z2070,(R (R Z3094 u59 59) u64 64),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u72 Z1211 72),(R u34 Z2122 34),(R u127 Z3166 127)⟩,⟨(R u65 Z447 65),Z1414,Z2311,Z3661⟩,⟨(R u31 Z736 31),(R u63 (R u31 Z1573 31) 63),Z2656,Z3866⟩,⟨(R u82 Z1000 82),Z1860,Z2898,Z3991⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,Z1256,(R (R Z2195 u47 47) u59 59),(R u127 Z3299 127)⟩,⟨Z533,Z1439,(R u62 Z2345 62),Z3726⟩,⟨Z815,(R Z1653 u95 95),Z2706,Z3925⟩,⟨Z1064,(R u34 Z1922 34),Z2946,Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4139 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),(R Z2221 u123 123),Z3439⟩,⟨Z612,Z1491,Z2511,Z3784⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2750,Z3950⟩,⟨(R u82 Z1109 82),Z2014,Z2989,Z4039⟩⟩,⟨⟨(R u72 Z388 72),Z1369,Z2257,Z3560⟩,⟨Z663,Z1529,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z960,Z1799,(R Z2804 u126 126),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1159,Z2080,Z3110,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1174,Z2096,Z3117⟩,⟨(R u72 Z405 72),(R (R Z1389 u95 95) u123 123),(R Z2270 u112 112),Z3619⟩,⟨Z671,(R Z1551 u126 126),(R Z2641 u123 123),Z3837⟩,⟨Z965,(R u98 Z1827 98),(R u127 Z2843 127),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4105 u103 103) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u72 Z1216 72),(R u98 Z2148 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z471,Z1425,Z2323,Z3683⟩,⟨Z778,(R Z1632 u64 64),Z2680,Z3876⟩,⟨(R u82 Z1012 82),Z1886,Z2907,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4124 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1271,Z2201,Z3325⟩,⟨Z554,(R u31 Z1448 31),(R (R Z2379 u112 112) u126 126),Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),Z2727,Z3933⟩,⟨Z1074,(R u98 Z1942 98),(R Z2959 u123 123),Z4026⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4150,(R u72 Z275 72),(R u72 Z275 72)⟩,(R u82 Z1316 82),Z2229,Z3491⟩,⟨Z622,(R Z1497 u95 95),(R Z2539 u97 97),Z3803⟩,⟨(R u82 Z912 82),Z1754,Z2757,Z3959⟩,⟨(R u82 Z1120 82),(R u72 Z2053 72),(R Z3013 u126 126),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1180 u95 95),Z2109,(R Z3121 u123 123)⟩,⟨(R u1 Z426 1),Z1394,Z2281,Z3635⟩,⟨Z697,(R u63 (R u31 Z1562 31) 63),(R Z2645 u123 123),Z3854⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),Z2872,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4109 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1223,(R u98 Z2157 98),(R u127 Z3251 127)⟩,⟨(R Z510 u66 66),Z1429,Z2328,Z3706⟩,⟨Z784,Z1646,Z2691,Z3881⟩,⟨Z1051,(R (R Z1900 u97 97) u103 103),Z2911,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1280,Z2209,Z3335⟩,⟨(R Z561 u79 79),Z1478,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1719 34),Z2735,(R Z3940 u79 79)⟩,⟨(R u18 Z1083 18),Z1955,Z2963,Z4030⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,(R u82 Z1325 82),Z2236,Z3500⟩,⟨Z633,(R u62 Z1510 62),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z938,Z1768,Z2776,(R Z3964 u79 79)⟩,⟨(R u31 Z1131 31),Z2065,Z3085,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,(R Z2116 u97 97),(R u127 Z3163 127)⟩,⟨(R u65 Z441 65),Z1410,(R (R Z2302 u47 47) u61 61),Z3644⟩,⟨Z721,(R u63 (R u31 Z1569 31) 63),Z2653,Z3861⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,(R u72 Z1227 72),Z2170,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨Z522,Z1436,(R u62 Z2339 62),Z3719⟩,⟨Z793,Z1650,Z2697,Z3922⟩,⟨Z1058,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4136 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2218,Z3368⟩,⟨Z588,Z1482,(R Z2461 u64 64),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2744,Z3945⟩,⟨(R u82 Z1103 82),(R (R Z1984 u47 47) u55 55),(R u62 Z2972 62),Z4035⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4165,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u82 Z1334 82),Z2245,Z3525⟩,⟨Z652,Z1521,Z2594,Z3826⟩,⟨Z951,Z1792,Z2795,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u31 Z1146 31),Z2074,(R (R Z3096 u59 59) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1212,(R u34 Z2125 34),(R u62 Z3194 62)⟩,⟨(R u65 Z449 65),Z1415,Z2313,Z3668⟩,⟨(R u31 Z738 31),Z1606,Z2664,Z3868⟩,⟨(R u82 Z1007 82),Z1866,Z2900,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4119,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1262,(R (R Z2196 u47 47) u59 59),(R (R Z3316 u112 112) u126 126)⟩,⟨Z541,Z1440,(R u62 Z2348 62),Z3733⟩,⟨(R u72 Z817 72),(R Z1654 u95 95),(R (R Z2721 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨Z1065,(R u98 Z1932 98),Z2947,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),(R Z2222 u123 123),Z3458⟩,⟨Z614,Z1492,Z2513,Z3786⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2751,Z3951⟩,⟨(R u82 Z1113 82),Z2016,Z2994,Z4040⟩⟩,⟨⟨(R u72 Z399 72),Z1370,Z2258,Z3582⟩,⟨Z664,Z1532,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z961,(R u34 Z1800 34),(R Z2805 u126 126),(R Z3973 u79 79)⟩,⟨Z1161,Z2083,Z3111,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),Z2102,(R Z3118 u123 123)⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R Z2271 u112 112),Z3620⟩,⟨Z674,(R Z1552 u126 126),(R Z2642 u123 123),Z3839⟩,⟨Z966,(R u98 Z1828 98),(R u127 Z2847 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4106 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,(R u98 Z2151 98),(R (R u62 Z3203 62) u64 64)⟩,⟨Z472,Z1426,Z2325,Z3684⟩,⟨Z780,Z1643,Z2681,Z3877⟩,⟨Z1021,Z1887,Z2908,Z4003⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4125,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,Z2203,Z3327⟩,⟨Z558,(R u31 Z1450 31),(R (R Z2381 u112 112) u126 126),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),Z2729,Z3934⟩,⟨Z1076,(R u98 Z1943 98),(R Z2960 u123 123),Z4027⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4153,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u82 Z1319 82),Z2230,Z3493⟩,⟨Z625,(R Z1499 u95 95),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R u82 Z914 82),Z1763,(R u62 Z2762 62),(R Z3961 u79 79)⟩,⟨(R u82 Z1121 82),(R u72 Z2056 72),(R Z3016 u126 126),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1181 u95 95),(R Z2112 u97 97),(R Z3122 u123 123)⟩,⟨(R u65 Z434 65),Z1401,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z718,(R u63 (R u31 Z1563 31) 63),(R Z2646 u123 123),Z3858⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u72 Z1224 72),(R u98 Z2158 98),(R u127 Z3254 127)⟩,⟨Z512,Z1430,Z2329,Z3708⟩,⟨Z787,Z1647,Z2693,Z3918⟩,⟨Z1052,(R (R Z1901 u97 97) u103 103),Z2912,Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1282,Z2211,Z3337⟩,⟨(R Z563 u79 79),Z1479,(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1723 34),Z2736,Z3942⟩,⟨(R u18 Z1087 18),(R (R Z1979 u47 47) u55 55),(R Z2964 u123 123),Z4031⟩⟩,⟨⟨⟨Z315,Z4160,Z315,Z315⟩,(R u82 Z1328 82),Z2240,Z3517⟩,⟨Z634,(R u62 Z1516 62),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z948,Z1769,Z2782,(R Z3965 u79 79)⟩,⟨(R u31 Z1134 31),Z2067,(R (R Z3092 u59 59) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1203 u8 8),Z2117,(R u127 Z3164 127)⟩,⟨(R u65 Z443 65),Z1412,Z2303,Z3649⟩,⟨Z722,(R u63 (R u31 Z1571 31) 63),Z2654,Z3862⟩,⟨(R u82 Z998 82),Z1852,Z2896,Z3987⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4115 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u72 Z1228 72),(R (R Z2191 u47 47) u59 59),(R u127 Z3295 127)⟩,⟨Z525,Z1437,(R u62 Z2341 62),Z3721⟩,⟨Z796,Z1651,Z2699,Z3923⟩,⟨Z1059,(R u34 Z1912 34),(R (R Z2938 u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4137 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),(R Z2219 u123 123),Z3380⟩,⟨Z590,Z1483,Z2488,Z3773⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2747,Z3946⟩,⟨(R u82 Z1107 82),Z2011,(R u62 Z2977 62),Z4036⟩⟩,⟨⟨(R u72 Z381 72),Z1341,Z2252,Z3546⟩,⟨Z653,Z1527,(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨Z952,(R (R Z1794 u97 97) u103 103),(R Z2800 u126 126),(R Z3970 u79 79)⟩,⟨Z1156,Z2076,Z3108,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,(R u34 Z2126 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u65 Z450 65),Z1421,Z2315,Z3670⟩,⟨(R u31 Z741 31),(R u31 Z1607 31),Z2665,Z3873⟩,⟨(R u82 Z1009 82),Z1867,Z2903,Z3996⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4120,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1264,Z2197,Z3317⟩,⟨Z542,Z1444,(R u62 Z2349 62),Z3735⟩,⟨(R u72 Z820 72),(R Z1655 u95 95),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨Z1069,(R u98 Z1936 98),Z2948,Z4023⟩⟩,⟨⟨⟨Z244,Z4144,Z244,Z244⟩,(R u18 Z1303 18),Z2223,Z3467⟩,⟨Z615,(R Z1494 u95 95),Z2525,Z3789⟩,⟨(R u82 Z907 82),Z1746,Z2752,(R Z3952 u112 112)⟩,⟨(R u82 Z1114 82),Z2019,Z2995,(R Z4041 u112 112)⟩⟩,⟨⟨(R u72 Z400 72),Z1375,Z2259,Z3593⟩,⟨(R Z666 u79 79),Z1534,Z2630,Z3831⟩,⟨Z962,(R u34 Z1802 34),(R u127 Z2834 127),(R Z3974 u79 79)⟩,⟨Z1167,Z2086,Z3112,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1177 u95 95),Z2103,(R Z3119 u123 123)⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R Z2275 u112 112),Z3632⟩,⟨Z694,(R u63 (R u31 Z1557 31) 63),Z2643,Z3840⟩,⟨Z967,(R u98 Z1829 98),(R u127 Z2850 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4107 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u72 Z1218 72),(R u98 Z2152 98),(R u127 Z3248 127)⟩,⟨Z489,Z1427,Z2326,Z3686⟩,⟨Z781,Z1644,Z2682,Z3878⟩,⟨Z1023,Z1888,Z2909,Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1274,Z2205,Z3328⟩,⟨(R Z559 u79 79),(R u31 Z1458 31),(R u127 Z2420 127),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),Z2732,Z3936⟩,⟨(R u18 Z1077 18),(R u98 Z1948 98),(R Z2961 u123 123),Z4028⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4154,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u82 Z1322 82),Z2233,Z3495⟩,⟨Z627,Z1500,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),Z1764,(R u62 Z2767 62),(R Z3962 u79 79)⟩,⟨Z1126,(R (R Z2058 u103 103) u112 112),(R Z3017 u126 126),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4070 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1182,(R Z2114 u97 97),(R u127 Z3161 127)⟩,⟨(R u65 Z437 65),Z1404,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z719,(R u63 (R u31 Z1566 31) 63),Z2647,Z3859⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4111 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u72 Z1225 72),(R u98 Z2160 98),(R u127 Z3255 127)⟩,⟨Z519,Z1432,(R u62 Z2332 62),Z3716⟩,⟨Z789,Z1648,Z2694,(R Z3919 u79 79)⟩,⟨Z1053,Z1905,(R (R Z2933 u59 59) u61 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4134 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1285,Z2214,Z3339⟩,⟨Z565,Z1480,(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2738,Z3943⟩,⟨(R u18 Z1089 18),(R (R Z1982 u47 47) u55 55),Z2965,Z4032⟩⟩,⟨⟨⟨Z318,Z4162,Z318,Z318⟩,(R u82 Z1329 82),Z2241,Z3521⟩,⟨Z650,(R u62 Z1519 62),(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨Z949,Z1780,Z2783,(R Z3966 u79 79)⟩,⟨(R u31 Z1137 31),Z2068,(R (R Z3093 u59 59) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,(R u34 Z2119 34),(R u127 Z3165 127)⟩,⟨(R u65 Z446 65),Z1413,Z2309,Z3651⟩,⟨(R u31 Z727 31),(R u63 (R u31 Z1572 31) 63),Z2655,Z3863⟩,⟨(R u82 Z999 82),Z1854,Z2897,Z3988⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4117,(R u72 Z174 72),(R u72 Z174 72)⟩,Z1235,(R (R Z2193 u47 47) u59 59),(R u127 Z3297 127)⟩,⟨Z531,Z1438,(R u62 Z2343 62),Z3722⟩,⟨(R u72 Z814 72),Z1652,Z2700,Z3924⟩,⟨Z1063,(R u34 Z1916 34),Z2945,Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4138 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),(R Z2220 u123 123),Z3424⟩,⟨Z598,Z1490,Z2499,Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2748,(R Z3949 u103 103)⟩,⟨(R u82 Z1108 82),Z2013,(R u62 Z2978 62),(R Z4038 u103 103)⟩⟩,⟨⟨(R u72 Z383 72),(R u31 Z1342 31),Z2253,Z3553⟩,⟨Z654,Z1528,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z953,(R (R Z1795 u97 97) u103 103),(R Z2801 u126 126),(R Z3971 u79 79)⟩,⟨Z1158,Z2077,Z3109,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4103 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u72 Z1214 72),Z2140,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u65 Z452 65),Z1423,Z2317,Z3680⟩,⟨(R Z746 u47 47),(R u31 Z1611 31),Z2678,Z3874⟩,⟨(R u82 Z1010 82),Z1875,Z2904,Z3997⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4121,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1265,Z2198,Z3318⟩,⟨Z546,Z1446,Z2362,Z3737⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1656 u95 95),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨Z1070,(R u98 Z1937 98),Z2956,Z4024⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4146,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u18 Z1306 18),Z2224,Z3488⟩,⟨Z616,(R Z1495 u95 95),(R Z2537 u97 97),Z3791⟩,⟨(R u82 Z909 82),Z1751,Z2753,Z3954⟩,⟨(R u82 Z1115 82),Z2025,Z3001,Z4042⟩⟩,⟨⟨(R u72 Z402 72),Z1381,Z2265,Z3602⟩,⟨(R Z667 u79 79),Z1538,Z2633,Z3833⟩,⟨Z963,(R u34 Z1810 34),(R u127 Z2837 127),(R Z3975 u79 79)⟩,⟨Z1168,Z2089,Z3114,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
