import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550824091) (lf 647215) (lf 13087801408)) (node (lf 100615985504407) (lf 8486430125394151096454) (lf 1139544861982818492) (lf 16107044970)) (node (lf 106113677910173) (lf 119311441649815) (lf 3490145) (lf 106113677910173)) (node (lf 133602945179827) (lf 6510321753) (lf 113260301500446) (lf 133602945179827))) (node (node (lf 13355901063) (lf 106115557073053) (lf 16443662547) (lf 1597546)) (node (lf 119307817394327) (lf 14832738507) (lf 3490079) (lf 119307817394327)) (node (lf 1859747) (lf 119311441764505) (lf 3424633) (lf 1859747)) (node (lf 16443220149) (lf 1908965) (lf 15033720928) (lf 16443220149))) (node (node (lf 113259295359110) (lf 106115221553312) (lf 9298276040563618513076) (lf 123159664394326)) (node (lf 87421711769739) (lf 50033618214931) (lf 3506491) (lf 87421711769739)) (node (lf 1035920284480454790) (lf 9150593986187708924056) (lf 102264782405656) (lf 1035920284480454790)) (node (lf 35737953558553) (lf 1908841) (lf 14630469678) (lf 35737953558553))) (node (node (lf 99516339626131) (lf 1745101) (lf 1121530463204868280) (lf 126458870415456)) (node (lf 6936696433977169445004) (lf 14295916693) (lf 3293515) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 123709890978005) (lf 100066027552796) (lf 12685025453)) (node (lf 136901614297241) (lf 1941613) (lf 123157516910646) (lf 136901614297241)))) (node (node (node (lf 1597575) (lf 68723839311931) (lf 132507057856689) (lf 126456722931776)) (node (lf 118209782161559) (lf 15638143177) (lf 3350935) (lf 133057014022256)) (node (lf 123708011454623) (lf 118761685926038) (lf 3178857) (lf 123708011454623)) (node (lf 6863008549520194945170) (lf 123709823844512) (lf 126454441230366) (lf 6863008549520194945170))) (node (node (lf 1138699) (lf 139100905906333) (lf 16309182643) (lf 16913031292)) (node (lf 972878684850667668) (lf 14832738445) (lf 3227941) (lf 972878684850667668)) (node (lf 1417385) (lf 136903762043081) (lf 3187075) (lf 1417385)) (node (lf 1396146674501828630) (lf 7047274535) (lf 1335402) (lf 1396146674501828630))) (node (node (lf 10134659219) (lf 811075) (lf 2039929) (lf 14362165334)) (node (lf 120407060603019) (lf 133605361377491) (lf 3408193) (lf 120407060603019)) (node (lf 860201) (lf 1558295504352788506) (lf 117657945423896) (lf 860201)) (node (lf 35737953542169) (lf 132506789404841) (lf 15435874350) (lf 35737953542169))) (node (node (lf 954862087250813074) (lf 1630279) (lf 1990875) (lf 138553498501216)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 3424599) (lf 8117414155484147122316)) (node (lf 3154468903) (lf 121510733455517) (lf 113260167282716) (lf 3154468903)) (node (lf 136902151184553) (lf 139104396091597) (lf 138550679928886) (lf 136902151184553)))) (node (node (node (lf 1335443) (lf 68723839311901) (lf 16175136944) (lf 138551351017536)) (node (lf 100615985488007) (lf 120410416455883) (lf 3383707) (lf 100615985488007)) (node (lf 123708011454617) (lf 53332287348821) (lf 3309933) (lf 123708011454617)) (node (lf 7852204085) (lf 1035953273856082082) (lf 1335342) (lf 7852204085))) (node (node (lf 10403045515) (lf 175926223011896) (lf 66528306159701) (lf 15369617486)) (node (lf 32437673631771) (lf 13893189774) (lf 3326259) (lf 32437673631771)) (node (lf 1876149) (lf 136903762026649) (lf 3416479) (lf 1876149)) (node (lf 101717107957911) (lf 128108608643239) (lf 16912769148) (lf 101717107957911))) (node (node (lf 10403111059) (lf 1859779) (lf 1693419987324829752) (lf 123159932829786)) (node (lf 120407194820747) (lf 8929188018558074372242) (lf 3547567) (lf 120407194820747)) (node (lf 12416589993) (lf 53332555817045) (lf 126454038577176) (lf 12416589993)) (node (lf 94300641436780481642561560) (lf 136905372803241) (lf 16643981358) (lf 94300641436780481642561560))) (node (node (lf 47830836387863) (lf 113812943986823) (lf 1711436585663037532) (lf 16108003440)) (node (lf 19193389082) (lf 1761367) (lf 3391835) (lf 19193389082)) (node (lf 105564995944616) (lf 139103322218701) (lf 15369207836) (lf 105564995944616)) (node (lf 9150449853405299277976) (lf 925803) (lf 117660227125306) (lf 9150449853405299277976)))) (node (node (node (lf 10134610055) (lf 139101174472891) (lf 1666395641519816786) (lf 15033983072)) (node (lf 7895918115861830975622) (lf 981896882577490058) (lf 3522845) (lf 7895918115861830975622)) (node (lf 811043) (lf 53332287332377) (lf 3342709) (lf 811043)) (node (lf 16443154611) (lf 860261) (lf 1597603) (lf 16443154611))) (node (node (lf 112161729912970) (lf 106115288670369) (lf 136905641320629) (lf 133054732320846)) (node (lf 32437673615371) (lf 794701) (lf 3211577) (lf 32437673615371)) (node (lf 100616656707719) (lf 9150593986187843240136) (lf 86871619387416) (lf 100616656707719)) (node (lf 101167352135830) (lf 127558852821158) (lf 548910) (lf 101167352135830))) (node (node (lf 14161240211) (lf 1745091) (lf 136905574121688) (lf 131956025983066)) (node (lf 10478164998020038606868) (lf 7852499029) (lf 3293509) (lf 10478164998020038606868)) (node (lf 94569476931722) (lf 68725718605853) (lf 138548666662936) (lf 94569476931722)) (node (lf 106115288719529) (lf 7315742795) (lf 13087719478) (lf 106115288719529))) (node (node (lf 47832447049751) (lf 118211393151111) (lf 16980549821) (lf 15435907174)) (node (lf 87971601793166) (lf 1540279456911474710) (lf 3318163) (lf 87971601793166)) (node (lf 63225878470707) (lf 139103053652125) (lf 136349911810076) (lf 63225878470707)) (node (lf 1414163272302936090) (lf 876623) (lf 12483117114) (lf 1414163272302936090))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 1974385) (lf 113262583201856)) (node (lf 118208171548823) (lf 8486466154191170060422) (lf 3162371) (lf 16241279082)) (node (lf 123705863954589) (lf 118211661586583) (lf 3514795) (lf 123705863954589)) (node (lf 102816619585683) (lf 193520556802136) (lf 117658348077086) (lf 102816619585683))) (node (node (lf 13356032135) (lf 139101174472877) (lf 16443662515) (lf 16107724912)) (node (lf 119309428072601) (lf 15906480331) (lf 3522847) (lf 119309428072601)) (node (lf 10773348927599370633250) (lf 123709622509769) (lf 3449251) (lf 10773348927599370633250)) (node (lf 16443154581) (lf 1941733) (lf 1876131) (lf 16443154581))) (node (node (lf 3422724115) (lf 581699) (lf 9150688575524852891828) (lf 14362124374)) (node (lf 102815008792731) (lf 102158438002440724053245970) (lf 3522875) (lf 102815008792731)) (node (lf 3825541159) (lf 1558296054712647754) (lf 105563317338136) (lf 3825541159)) (node (lf 66524816023607) (lf 13282160193960349040680) (lf 15033172014) (lf 66524816023607))) (node (node (lf 117108525670547) (lf 1876173) (lf 2072819) (lf 15033253984)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 3162451) (lf 8117288054694580748428)) (node (lf 11879686285) (lf 123709890977997) (lf 102265050841116) (lf 11879686285)) (node (lf 106115288703129) (lf 68727060930667) (lf 12214681654) (lf 106115288703129)))) (node (node (node (lf 1204363) (lf 68723570860085) (lf 16175169768) (lf 12885770304)) (node (lf 100615985488019) (lf 1663051) (lf 3449251) (lf 136355548954736)) (node (lf 106113677893785) (lf 118761685827734) (lf 3211625) (lf 106113677893785)) (node (lf 8929061900174174208146) (lf 15101296800) (lf 10604068894) (lf 8929061900174174208146))) (node (node (lf 5033385995) (lf 9298010295745849426076) (lf 1099011914909499570) (lf 117661569302606)) (node (lf 972878685320454294) (lf 1695823) (lf 3326245) (lf 972878685320454294)) (node (lf 1482921) (lf 119311441666201) (lf 3219847) (lf 1482921)) (node (lf 1396146674501730326) (lf 57731273252903) (lf 16107462768) (lf 1396146674501730326))) (node (node (lf 10403094675) (lf 1630403) (lf 1693419988130267224) (lf 131955757547606)) (node (lf 102815008776339) (lf 120410953375891) (lf 3440961) (lf 102815008776339)) (node (lf 11879653543) (lf 14698569931) (lf 119856968712216) (lf 11879653543)) (node (lf 35737953443865) (lf 136904835915977) (lf 868398) (lf 35737953443865))) (node (node (lf 954862087519248530) (lf 12027736546106338197510) (lf 1990843) (lf 15436914790)) (node (lf 1302559) (lf 14832803989) (lf 3490135) (lf 1302559)) (node (lf 166029410254886) (lf 121510733389981) (lf 117658213859356) (lf 166029410254886)) (node (lf 136902151184537) (lf 139104396091565) (lf 105565599039546) (lf 136902151184537)))) (node (node (node (lf 1597587) (lf 106115557187765) (lf 132506990739632) (lf 13826023502)) (node (lf 118208171532423) (lf 113813212455051) (lf 3375389) (lf 118208171532423)) (node (lf 1008894837821505688) (lf 66526963769431) (lf 3285391) (lf 1008894837821505688)) (node (lf 12416622771) (lf 1089996469384528034) (lf 12215148598) (lf 12416622771))) (node (node (lf 13624270987) (lf 21475369020) (lf 112434528969722038816768052) (lf 126457662455886)) (node (lf 50029859676187) (lf 13893157006) (lf 3359031) (lf 50029859676187)) (node (lf 1026919682631073954) (lf 136904298930377) (lf 3441021) (lf 1026919682631073954)) (node (lf 101717107859607) (lf 128108608413863) (lf 12214255662) (lf 101717107859607))) (node (node (lf 12013723795) (lf 1459221260487196738) (lf 136905641238745) (lf 15369715802)) (node (lf 120409073901723) (lf 8929206032956583854226) (lf 3178821) (lf 120409073901723)) (node (lf 15637815465) (lf 53332555817037) (lf 10201415704) (lf 15637815465)) (node (lf 106115288719541) (lf 8855486620552901755048) (lf 16912449582) (lf 106115288719541))) (node (node (lf 47832447000599) (lf 127008023060679) (lf 1711436585663037500) (lf 16242221170)) (node (lf 19193389078) (lf 48934106587159) (lf 3440987) (lf 19193389078)) (node (lf 131953275011240) (lf 123709890863261) (lf 126454307012636) (lf 131953275011240)) (node (lf 32439015923739) (lf 925799) (lf 119859250413626) (lf 32439015923739)))) (node (node (node (lf 11208351879) (lf 103916399665309) (lf 1666395641519685682) (lf 1876163)) (node (lf 7896026202252887867526) (lf 630859) (lf 3359007) (lf 7896026202252887867526)) (node (lf 1368227) (lf 66526963769369) (lf 3252619) (lf 1368227)) (node (lf 12685090997) (lf 893029) (lf 13825761358) (lf 12685090997))) (node (node (lf 113810124955787) (lf 106115490054320) (lf 139104933028053) (lf 136353267253326)) (node (lf 50031738740763) (lf 925793) (lf 3277113) (lf 50031738740763)) (node (lf 127005875314855) (lf 8265118743802991411352) (lf 10939990040) (lf 127005875314855)) (node (lf 101167352037526) (lf 1044962122311188646) (lf 1597486) (lf 101167352037526))) (node (node (lf 14161436819) (lf 1679561) (lf 136905574121656) (lf 136354072559706)) (node (lf 1279072875734867994) (lf 14564368595) (lf 3342661) (lf 1279072875734867994)) (node (lf 7315234859) (lf 68725987057749) (lf 86871887822876) (lf 7315234859)) (node (lf 106115288719513) (lf 7315742763) (lf 113261912113206) (lf 106115288719513))) (node (node (lf 87421443301523) (lf 127007486173319) (lf 16980484317) (lf 131956831289446)) (node (lf 87971601760398) (lf 1540279456911376406) (lf 3375457) (lf 87971601760398)) (node (lf 92487031301390908245950482) (lf 8265136760400524181660) (lf 138548935098396) (lf 92487031301390908245950482)) (node (lf 1414162721943142426) (lf 876591) (lf 131953878499386) (lf 1414162721943142426))))) (node (node (node (node (lf 1204359) (lf 1548349) (lf 925805) (lf 119859653066816)) (node (lf 100615582834823) (lf 14564270279) (lf 3187075) (lf 16643981418)) (node (lf 106113677910169) (lf 118761685926086) (lf 3539297) (lf 106113677910169)) (node (lf 133603213631667) (lf 123709890961569) (lf 119857371365406) (lf 133603213631667))) (node (node (lf 204807) (lf 139101174472861) (lf 16309313747) (lf 16241942642)) (node (lf 828750302635278484) (lf 13758980237) (lf 3178789) (lf 828750302635278484)) (node (lf 1384611) (lf 136904298930391) (lf 3506553) (lf 1384611)) (node (lf 1499191) (lf 2007269) (lf 15436374118) (lf 1499191))) (node (node (lf 1812127763) (lf 614467) (lf 9298262528114529304756) (lf 15369683030)) (node (lf 120407194837147) (lf 120410953392339) (lf 3350935) (lf 120407194837147)) (node (lf 7046766631) (lf 1558296054712647706) (lf 13087473688) (lf 7046766631)) (node (lf 66524279136297) (lf 136905372803303) (lf 827438) (lf 66524279136297))) (node (node (lf 99516339658901) (lf 1876181) (lf 2072795) (lf 131956428636256)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 3359063) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 139103322218715) (lf 105563585773596) (lf 15906250925)) (node (lf 136902151184565) (lf 68726792233005) (lf 131953610063926) (lf 136902151184565)))) (node (node (node (lf 1335435) (lf 68723570860077) (lf 132506990739632) (lf 131954281152576)) (node (lf 118208171532435) (lf 58829979639883) (lf 3514795) (lf 138554572243056)) (node (lf 123705863938201) (lf 118211594469526) (lf 3309929) (lf 123705863938201)) (node (lf 7852171315) (lf 15101264032) (lf 138549069316126) (lf 7852171315))) (node (node (lf 9597722763) (lf 1581121) (lf 2007157) (lf 119860592590926)) (node (lf 972878685320454292) (lf 113813078204559) (lf 3359023) (lf 972878685320454292)) (node (lf 1482925) (lf 136904298930389) (lf 3375485) (lf 1482925)) (node (lf 1396146124410372118) (lf 6913024071) (lf 16241680498) (lf 1396146124410372118))) (node (node (lf 12013707411) (lf 1663171) (lf 1693419988130267192) (lf 136353804124246)) (node (lf 120407194820755) (lf 133605092909203) (lf 3506497) (lf 120407194820755)) (node (lf 12416524455) (lf 990912328639266970) (lf 123155503644696) (lf 12416524455)) (node (lf 66524816023593) (lf 136904835915945) (lf 16107044910) (lf 66524816023593))) (node (node (lf 1237015) (lf 118211393167559) (lf 1794235) (lf 868453)) (node (lf 157232243359766) (lf 16443416725) (lf 3539287) (lf 157232243359766)) (node (lf 132504104607917) (lf 139103322218709) (lf 119857237147676) (lf 132504104607917)) (node (lf 9150449853405433594024) (lf 132507057627309) (lf 13087752250) (lf 9150449853405433594024)))) (node (node (node (lf 873787397950750854) (lf 106115557187757) (lf 1990771) (lf 14362894422)) (node (lf 118209782210711) (lf 120410416439435) (lf 3391773) (lf 118209782210711)) (node (lf 1008911880453062808) (lf 53332287348761) (lf 3359091) (lf 1008911880453062808)) (node (lf 12685058227) (lf 1876069) (lf 12483584058) (lf 12685058227))) (node (node (lf 13624369291) (lf 21475369016) (lf 139104933028083) (lf 13825294414)) (node (lf 50031738724379) (lf 113813011087502) (lf 3424567) (lf 50031738724379)) (node (lf 1368103) (lf 123709622395033) (lf 3539325) (lf 1368103)) (node (lf 100617327796375) (lf 127008828350631) (lf 12482723886) (lf 100617327796375))) (node (node (lf 14161207443) (lf 1646787) (lf 136905641107641) (lf 126458467762266)) (node (lf 8043618171440365453450) (lf 8929206034056095482002) (lf 3195205) (lf 8043618171440365453450)) (node (lf 58827831877675) (lf 68725987057755) (lf 131951596797976) (lf 58827831877675)) (node (lf 101717107974297) (lf 9150634525732254580904) (lf 102266795671606) (lf 101717107974297))) (node (node (lf 47830836371475) (lf 118210990497927) (lf 1711436585662906428) (lf 16644874360)) (node (lf 88521357582479) (lf 1540279456911474758) (lf 3490139) (lf 88521357582479)) (node (lf 1466419) (lf 139103322218653) (lf 10469851164) (lf 1466419)) (node (lf 1414163272303001642) (lf 925743) (lf 123157785346106) (lf 1414163272303001642)))) (node (node (node (lf 13355835527) (lf 106115557138589) (lf 1666395090623021106) (lf 15436636262)) (node (lf 7896026205551422750854) (lf 7315497035) (lf 3408159) (lf 7896026205551422750854)) (node (lf 1400995) (lf 123709622509781) (lf 3375481) (lf 1400995)) (node (lf 16443187381) (lf 958565) (lf 14362632278) (lf 16443187381))) (node (node (lf 113810124955783) (lf 106115490054304) (lf 139104933028021) (lf 138552290541646)) (node (lf 50031738707987) (lf 1728595) (lf 3359035) (lf 50031738707987)) (node (lf 127005875298439) (lf 9150562459341049888920) (lf 10200924184) (lf 127005875298439)) (node (lf 100617260679318) (lf 127558852591782) (lf 13825065006) (lf 100617260679318))) (node (node (lf 7748434236364146507923) (lf 1745097) (lf 136905573990584) (lf 138553095848026)) (node (lf 103914386186389) (lf 14832804051) (lf 3162439) (lf 103914386186389)) (node (lf 7315365933) (lf 68725987057741) (lf 10940022812) (lf 7315365933)) (node (lf 136902151184567) (lf 59930565173323) (lf 117659958689846) (lf 136902151184567))) (node (node (lf 118207768879251) (lf 127008023044231) (lf 16980484285) (lf 136354877866086)) (node (lf 87421510402190) (lf 1540278906820018198) (lf 3408225) (lf 87421510402190)) (node (lf 102816619602099) (lf 9298154428528259072156) (lf 10603577374) (lf 102816619602099)) (node (lf 12685107379) (lf 843855) (lf 136351925076026) (lf 12685107379))))) (node (node (node (node (lf 1335431) (lf 35738222026781) (lf 925801) (lf 123158187999296)) (node (lf 118207768879239) (lf 15638012103) (lf 3326211) (lf 16912449642)) (node (lf 123705863954585) (lf 972895731106496662) (lf 3342691) (lf 123705863954585)) (node (lf 133602945163411) (lf 15101296856) (lf 123155906297886) (lf 133602945163411))) (node (node (lf 335897) (lf 139100905971869) (lf 16309313715) (lf 16644595832)) (node (lf 7969822190145161576596) (lf 15906611405) (lf 3195173) (lf 7969822190145161576596)) (node (lf 1482915) (lf 123709622509721) (lf 3539321) (lf 1482915)) (node (lf 1396146674501828646) (lf 1892455) (lf 868387) (lf 1396146674501828646))) (node (node (lf 5570453523) (lf 680003) (lf 9298276040562678857908) (lf 126458199326806)) (node (lf 102814874558611) (lf 133605092925651) (lf 3375425) (lf 102814874558611)) (node (lf 7046897705) (lf 1558296054712582170) (lf 113259898847256) (lf 7046897705)) (node (lf 66524279136281) (lf 132506789404873) (lf 1876014) (lf 66524279136281))) (node (node (lf 117108525703317) (lf 1026937276964864194) (lf 2072763) (lf 136354475212896)) (node (lf 8117414157133615939724) (lf 14564368533) (lf 3408215) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 123709890977949) (lf 13087506460) (lf 15906349229)) (node (lf 106115288604825) (lf 110016382146554406048989228) (lf 136351656640566) (lf 106115288604825)))) (node (node (node (lf 1597579) (lf 68723570860061) (lf 16175169712) (lf 136352327729216)) (node (lf 118209782145171) (lf 99740291179273090748661770) (lf 3547567) (lf 138555109113976)) (node (lf 123708011454621) (lf 1777753) (lf 3244397) (lf 123708011454621)) (node (lf 4094107701) (lf 106993846205060452603936802) (lf 376867) (lf 4094107701))) (node (node (lf 13624254603) (lf 175926223011896) (lf 68727597867123) (lf 123159127523406)) (node (lf 1269787) (lf 13893189830) (lf 3162419) (lf 1269787)) (node (lf 1876141) (lf 123709622493337) (lf 3391869) (lf 1876141)) (node (lf 101717107957927) (lf 128108608643271) (lf 16644333688) (lf 101717107957927))) (node (node (lf 14161191059) (lf 1728707) (lf 1693419988130136120) (lf 138552827412566)) (node (lf 102815008776331) (lf 8043744303020015894674) (lf 3522881) (lf 102815008776331)) (node (lf 15637749927) (lf 1810525) (lf 15369175064) (lf 15637749927)) (node (lf 66524816023577) (lf 136905372803273) (lf 16241279022) (lf 66524816023577))) (node (node (lf 30238650343447) (lf 127007486189767) (lf 138554707230906) (lf 1876074)) (node (lf 157232243359766) (lf 9003002018649834406036) (lf 3359067) (lf 157232243359766)) (node (lf 132504104607913) (lf 123709890928797) (lf 123155772080156) (lf 132504104607913)) (node (lf 9150418326558640242840) (lf 1135037413527748780) (lf 113262180548666) (lf 9150418326558640242840)))) (node (node (node (lf 4764917767) (lf 106115557187741) (lf 64329148424243) (lf 14631329882)) (node (lf 118209782145159) (lf 927853687049044106) (lf 3490077) (lf 118209782145159)) (node (lf 417827) (lf 66526426882073) (lf 3539315) (lf 417827)) (node (lf 12148170901) (lf 827491) (lf 12886237248) (lf 12148170901))) (node (node (lf 95118293049483) (lf 106115557171377) (lf 136905641320661) (lf 131955220676686)) (node (lf 32437673615379) (lf 794703) (lf 3522871) (lf 32437673615379)) (node (lf 30239724199943) (lf 136904298930329) (lf 3383707) (lf 30239724199943)) (node (lf 101167352135846) (lf 127558852821190) (lf 12885426222) (lf 101167352135846))) (node (node (lf 12013756563) (lf 1679555) (lf 136904835801273) (lf 14630600794)) (node (lf 8043618172539877081226) (lf 5704933397) (lf 3260741) (lf 8043618172539877081226)) (node (lf 58827831894059) (lf 53332555816989) (lf 136349643374616) (lf 58827831894059)) (node (lf 136901614297269) (lf 9150666052578913616040) (lf 105565330604086) (lf 136901614297269))) (node (node (lf 47830836371463) (lf 127008023109831) (lf 1711436585126035516) (lf 16913309820)) (node (lf 87971601793174) (lf 12617969311018801217558) (lf 3539291) (lf 87971601793174)) (node (lf 32439284441139) (lf 139103053717661) (lf 131951865233436) (lf 32439284441139)) (node (lf 1414163272303001626) (lf 876647) (lf 15369453626) (lf 1414163272303001626)))) (node (node (node (lf 11208417415) (lf 139101174472885) (lf 16443662563) (lf 868419)) (node (lf 1253401) (lf 761933) (lf 3440927) (lf 1253401)) (node (lf 1466531) (lf 136903762043093) (lf 3408249) (lf 1466531)) (node (lf 12685058197) (lf 1876195) (lf 14631067738) (lf 12685058197))) (node (node (lf 86871016292486) (lf 106115489988768) (lf 136905641074869) (lf 119861129461846)) (node (lf 87421711769747) (lf 63228026216531) (lf 3391803) (lf 87421711769747)) (node (lf 819747502366670982) (lf 9150593986187843141784) (lf 100065759117336) (lf 819747502366670982)) (node (lf 1515577) (lf 127008761233574) (lf 14362001454) (lf 1515577))) (node (node (lf 99516071190675) (lf 1876169) (lf 136904768684216) (lf 15369764960)) (node (lf 121508719730837) (lf 16443416787) (lf 3342663) (lf 121508719730837)) (node (lf 11879686315) (lf 68725987057693) (lf 10469359644) (lf 11879686315)) (node (lf 136901614297257) (lf 7181262891) (lf 119858981978166) (lf 136901614297257))) (node (node (lf 87421443301511) (lf 7896134315035445444742) (lf 139104664527037) (lf 138553901154406)) (node (lf 88521357631641) (lf 119311441748119) (lf 3440993) (lf 88521357631641)) (node (lf 100617462112403) (lf 1843297) (lf 102265185058846) (lf 100617462112403)) (node (lf 12685107355) (lf 843823) (lf 138550948364346) (lf 12685107355))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee33d83f50b91 0x19ec1f983ff0b99 0x19ee29b849a87e7 0x1a4e1198691898e) (w 0x1a2c332831b0aa9 0x1a5605d80ee8ccb 0x8d4267c48f099d 0x8d424684cc8d2f)) (q (w 0x148c29046998942 0x113434ec4cb0d37 0x64159444d846a 0xcae19582668d3f) (w 0x1472256c5370959 0x13fa350c0f30cf6 0x1a9629086a38a46 0x3cc353c67b09f5))) (q (q (w 0x1aae29b851c8d53 0x8d225ec5370979 0x148424586ad8996 0x148c26546af889e) (w 0x1aae35584b28d63 0x6e2359c269055d 0x9dc15746b5837e 0x1ae60a783d68d6f)) (q (w 0x1a0235dc0330565 0xa4c13346bd8576 0x1b0624685248d7f 0x128a361c0310561) (w 0x1e434a44a3891e 0x1b1e05d80f08d8b 0x5ec2528529095d 0x25407e44a58246)))) (q (q (q (w 0xa1c1d983d4895f 0x1b2e14982ae8d93 0x111a366c209045d 0x12f42634447833a) (w 0x8cc34880f28d9f 0x1b4619a838c8d23 0x1b4e297853109f9 0x5236ac08301f5)) (q (w 0x14b230ac6150b3a 0x140c28044918922 0x1182266c4cd0a03 0xe9433a81eb066e) (w 0x5bc12044618742 0x12d624584b48daf 0x1322248c4910935 0x8cc24dc52f0a62))) (q (q (w 0x13be29b84ee8db3 0x123426046db89f6 0x12fe29884be8dbb 0x1b7427a46df893a) (w 0x185c2cf80148dbb 0x185e277852c8b3f 0x1b862d886290029 0x165e30085970029)) (q (w 0x16862d086190029 0x16562f685950029 0xe2a30cc1610455 0xcd4197826706e2) (w 0xdb413346e3871a 0xc8419546e586e2 0xcae1b2838a8643 0x168e13385a30029))))) (q (q (q (q (w 0x113a259c5370965 0x1a7422746c18d82 0x1ba625984c68dcf 0x127c291c52309d1) (w 0x1392376c2fb0dd7 0x1bbe28e84e58a6e 0x52378c4b5093d 0x2922c9c5d90b26)) (q (w 0x13aa379c1db0102 0xc4c2f344eb8d82 0x14ba2eec5e10bba 0x123425046c18a62) (w 0x181c0e18666891b 0x14ac25344a18bc2 0x3e2253c1230972 0x1bd606784b98076))) (q (q (w 0x1676322859d0265 0x4ca322c4d304a5 0xf0a2d8c6770b62 0x12aa37bc3f507fe) (w 0x3da244c1230912 0x1be606584ab80f6 0x8ca37dc43508b9 0x47c0de46fd899a)) (q (w 0xfa420546ff8236 0x92c127830c8e03 0x1c1629884f08e07 0x1bc4076470789ce) (w 0x1c2e13b82b28e13 0x1162076c4a301d9 0x1b941c54435886a 0x6840a981328e1b)))) (q (q (q (w 0x1c3e0b0845d08be 0x88c388c16d047d 0x46c08f81b68e27 0x112419b84610e1e) (w 0x76c088823d0482 0xbac06f806a88c3 0xcc01f40df833e 0xa0a387c2b3055e)) (q (w 0xa8413347158496 0x1c5e1c582af049a 0x16fc38cc6ed01e5 0x12406f471b8afa) (w 0x12605680ab0712 0x67c02580dd00d5 0x1bcc02480f705ce 0x76c088823d0102))) (q (q (w 0x824103857a8093 0x3761fd85f88097 0x8442e940df8b6a 0x1a6407943898abe) (w 0x16442dd80148de7 0x1c0c37f80148b23 0x184c2cd80148dff 0x1ae0cb806a8b37)) (q (w 0x62a0a0c11b0281 0x116a38ec1990846 0x104238fc3a1074a 0xfec2e647218512) (w 0xfc42e547238d02 0x1742391c72307ea 0x198a392c5bf0626 0x1ca62e1872787f6)))))) (q (q (q (q (q (w 0x15bc33483590ca1 0x1cb6217844e8e57 0x1042397c27b0565 0x7e2398c4510782) (w 0x1042399c20f02ae 0x14dc28a47358472 0x14de1f0840e8a2b 0x3da39bc2790565)) (q (w 0x5440b8473981fe 0x92c12682ae8e77 0x1cfe24d82308e7b 0x14ca325c2bb0c95) (w 0x122e29084750916 0xaca299c3a307dd 0x10c422747418042 0x1d0e18d844e8863))) (q (q (w 0x8ca3a2c3e10815 0x70c3054747898e 0x120c00047498d0a 0xa541584483890a) (w 0x1d2e01182b2890b 0x6ac355c6ab08a1 0x1d3e10482328e9b 0x155a3a8c6d908e9)) (q (w 0x16da3a9c1c10386 0x130a3aac5b30386 0x71c3a1448f891e 0x1d0e25e852c8987) (w 0x8d23abc03d01f5 0xaec31b47598386 0x1d7635284508eb7 0x189a2aac2bb0aa9)))) (q (q (q (w 0xaba300c6010386 0xb94221475f84da 0x8c437481a88ec3 0x1bc38481a88dd3) (w 0x5e40fb4709838e 0x1ac635882308ec7 0x134e269852909c5 0x1642271c10901ed)) (q (w 0x4d40d54765807a 0x1da60ba81b88ecf 0x6e2307c1c70c1d 0x99a3b5c141029a) (w 0x83c2b2476d86c6 0x7c011830c8acb 0x1dc617182668edf 0x102c207815307a9))) (q (q (w 0xc7419182668ee7 0x1dde13c830c8eeb 0x99a3bcc1030715 0x4a40f8477b8666) (w 0x117c0ce84448efb 0xd843b6419d88b2 0x1dfe29884e68edb 0xe1a3c0c317089d)) (q (w 0x92c15747838eea 0x1e1e3b581bc8f0b 0x14ee2a2853b0029 0x8fa3c4c3250719) (w 0x523c5c2410336 0xcf41c64125824a 0x8f23c6c25b04c2 0x58411e478f83b2))))) (q (q (q (q (w 0x70429e47918482 0xe7c1c847938b66 0x1bf637e83828723 0x1be23cac03b01f5) (w 0x124c06d4797820e 0x1e6635383828927 0x6e23cdc07101dd 0x14c424e479d82fe)) (q (w 0x1e8636f80f08f3f 0x124e10880b30925 0x2c43cd86df03f1 0x6a437880f28f47) (w 0x1b9e37382308f4b 0x10421f7c2a707dd 0x42c11e47a7878a 0x13c63cf84f08f53))) (q (q (w 0x1e7e05d83470d2a 0xcd619a832f04cd 0x1dea3d5c1cf0469 0x2cc1a3477b865a) (w 0x5941f747ad851a 0x3ba3d7c4110816 0x9dc18647b18162 0xacc00d870e8f67)) (q (w 0x1b0e01a86c28f6b 0xd1436dc6db0705 0x1ee606280f88f6f 0xe0a378c6f10351) (w 0x3ca274c4e90d46 0x1eee17c86a38dd6 0x1bb603c86ed01dd 0x1ef609d83c90771)))) (q (q (q (w 0xe0a26dc4db04a5 0x89411e47bf8636 0x14c427e83828f83 0x85c3d447c38a5e) (w 0x14bc3bf82fa8f8b 0x1dfe11287a88a5f 0x3f23e3c03b0561 0x126c23b47c98076)) (q (w 0x1f2e08886e28937 0xe323e6c2bb0b99 0x134425b47cf820e 0xac400e82ae896f) (w 0x1f4e10781f68fa3 0x148622886b10a41 0x8ea358c30f070d 0x1f4414147d582de))) (q (q (w 0x1a9c0784283855e 0x1f5e19283868d4f 0x1f662af81030af9 0x6dc0dc801f0281) (w 0x173415d85c28fb7 0x1f7e03c80ee8fbb 0xbe23f0c2a7070d 0x1540dc47e38a46)) (q (w 0xee40a6845e8fcb 0x4ec1dc47e7879a 0x13ec1c147e9879a 0x1b6e36d83428fd7) (w 0xedc1dc802304fd 0x1fbe13d83be8fdb 0x1ae61db86b9077d 0x7ea22cc3c508b1))))))) (q (q (q (q (q (q (w 0x53c1e947f18176 0xc3404483408fe7 0x136412947f5860a 0x134e269825289b3) (w 0x13d23fbc3c10815 0x73c29044f58a06 0xe2c171838c8a43 0x1fee13b83048ff3)) (q (w 0x11723fec3c50815 0x13403547ff83ba 0x1ae0908390809b 0x4fa0c5c11f0315) (w 0x93c167413f8236 0xe461d28442859f 0xe4a221c3a50889 0x92c13f43938242))) (q (q (w 0xb4e12782d284ff 0xb420acc11d02b1 0x93c16a42d1849e 0x11161d086c885ab) (w 0x1102140c24b0501 0x47c0c44441874a 0x111e1d284468313 0xa5a14cc24d0531)) (q (w 0xe841e94297849a 0xf5e1d083d687a7 0x1c721eac3a107a9 0xec3b246c9823e) (w 0x1d861d287608e3b 0xa3a1e1c3990785 0xe742194245848a 0x5ee08b817a851f)))) (q (q (q (w 0xb0a1cec39b07cd 0x90c13542c3848e 0x46608c838e8487 0x1292135c3990ded) (w 0x96c38b4117822e 0x62438000871f 0x94a091c4a90245 0x135c129439989aa)) (q (w 0xf9e298849484a7 0x1262219c503092d 0x14a426e448789a2 0xe662958398892b) (w 0x94a091c51b0245 0x13e427042538a26 0x126627c84d8892f 0x2252c4c50961))) (q (q (w 0x46c00a4001898a 0x49e09380148237 0x52090c1210029 0x47c00a411d823a) (w 0x12a62d28014823f 0x52258c5ad0029 0x157400a44c58b56 0x13562d7801489a3)) (q (w 0x4ca00ac5a90029 0x340994007800e 0x460088132801b 0x462099c5990265) (w 0x1aa08cc3970492 0xe7c1c9406b84a2 0xe4e0a784448493 0x4ca090c2510241))))) (q (q (q (q (w 0x187425441338c36 0x111631284b0872f 0x1342254c6230989 0x189c26a44b18ace) (w 0x563108014898b 0x8ca131c263071d 0xf54208438f899e 0x134629981650252)) (q (w 0x2d43e944d58ee6 0x13661fb85c889af 0x6c0de44dd8b96 0x34003811e89c3) (w 0x15f405d879a89f3 0x140e08681030a7a 0x8c2289c74f0b6d 0x1b1c2be451b840e))) (q (q (w 0x14ae08481708a53 0xbe2298c2ff0371 0xa0a2aec44f0dde 0x2cc3ef45678522) (w 0x1e922ccc55f0afa 0x3c42be45a580f2 0x16ae01982988b53 0x14ca2d6c2b3055e)) (q (w 0x14ce205841102ca 0x3cc03b80750001 0x16be1c4823280eb 0x2d423b8617068d) (w 0x1e7a30dc20f06b2 0x15f429e835900e2 0x43c08481110abe 0x189621b84588c47)))) (q (q (q (w 0x30407c802d01c5 0x244045812081c7 0x172c1fc85bc8ddf 0x14b41ec84768def) (w 0x10ac0ba81f7097a 0x1c8c1578533075e 0xba41a785cb0516 0x2d42e9820f05ba)) (q (w 0x16da3b2c36f0abe 0x133c1c686230466 0x16fc3b2834709ee 0x157c3fd820f016a) (w 0x174c1a7836f05ba 0x1e6c24884768ecb 0x14f41078359016a 0x424088855f0afa))) (q (q (w 0x1d941c34491821e 0x188c1ec84908ecb 0x16dc10485208923 0xe2c29983c10922) (w 0x16fc29e85d10e46 0xc74171832f0ef6 0x172c37b8765061e 0x16ec2e3826709ba)) (q (w 0x11ac2da84630ba6 0x1eb2248c4690b82 0xe3c27b452186b2 0x1b6636c8476871f) (w 0x16f23b2c055059d 0x1eb6145828d0d6e 0x2ec10487a103f1 0x15f41ef846b0b6a)))))) (q (q (q (q (q (w 0x8d434e84508f43 0x200620583c10fa7 0x200e00880070b21 0x78c0b68805801a) (w 0x171c11e823f03ce 0xf0409a83bc900f 0x1406a480984d2 0x203605783489017)) (q (w 0x14f42af80b30f35 0x7e2407c111021e 0xd1c27b848f07b6 0x1d0c0fc48118c36) (w 0xd3c1ec83df08ee 0xdcc2af820f016a 0x83c05a834f1022 0x172c24883730abe))) (q (q (w 0x11ac2da84630ba6 0x4443d085b687b3 0x172c3d6833d020e 0x174c248826109ba) (w 0xf641c5838708c6 0x20461c783468f43 0x157c1c480bb06b2 0x41c08685b70afa)) (q (w 0x174c2df833d0c46 0x7dc11c87688713 0x173424785b3081e 0xf8c27b806d00de) (w 0x186c1a3879f07c2 0x157c05d8359041e 0x1da6084810f0afa 0xd642af81030b51)))) (q (q (q (w 0x2d43ec45a9868e 0x19ec27785a90176 0x8240e78231098e 0xc9c29e87690b6e) (w 0xe1c1c587a10712 0x9842e585d107b2 0x16d423185d30922 0x22c0dc438988d6)) (q (w 0xf143d743d9830e 0xe2c3b4c7230b53 0x171c3b447a18b8e 0x15f4038871a8fb3) (w 0x1b62409c53d0b7e 0x1b661e2840b07c2 0x157c10483590e46 0x204c08481030b6e))) (q (q (w 0x1f641c3830f066e 0x1eb42de82af04d2 0x174c2e5828b051a 0xf8c30d47d98f42) (w 0xdcc2d4855f0b9a 0x204e2e985cb0b8e 0x186c36c83e30b99 0x45a1f1c20906b2)) (q (w 0xb040e081c90396 0x7dc1a4823102aa 0x12fc38284c703f2 0x15f424e867b0176) (w 0xf8c2af81030a06 0x14f431185b70412 0xe1c3eb83370b7e 0xe243d087d91026))))) (q (q (q (q (w 0x118c23585d30b6a 0x13742e584150b8a 0xc5c3f141178922 0x11a42e04155893e) (w 0x25c2c84117822e 0x52c0db41c9811e 0x9f613e830c8397 0x2012160c0730ab9)) (q (w 0xe262e381e503d2 0x2cc3cd84f10689 0x424088857d0a7a 0xfbc09483d487c7) (w 0x99c1b687730a66 0xfbe39185bb0b8e 0xd0c20c83dd08e1 0x147c27785150d82))) (q (q (w 0xd121eec42f0a3a 0x15f424980b309de 0x14f408881070b6e 0xf041ee844b062e) (w 0xafc2e5838d0a66 0x157c171834f0b7e 0x10bc1b085c106de 0x174c08b85cf0ba2)) (q (w 0x16ec2e3826706da 0xfe42e5436d8e46 0xdb43fd86f687bb 0x99c16e82e307de) (w 0xaca1b6c5bb0b8e 0xfbe01980030e2a 0xdb4391845909b9 0x171c13382e305d2)))) (q (q (q (w 0x105c1a2436d8b76 0xe1a248c47509ae 0x1c7407c449386da 0xd6410887508a3f) (w 0x1c40aa455d885e 0x15f415f880f02ab 0x1736088853d0212 0xb021b6c36d0715)) (q (w 0x122c22742c1838e 0x122e21783590422 0x13942be807105f1 0xeb61d684188c37) (w 0x1eaa20cc0330b21 0x1bde33d8623898e 0x5b40b7821d1005 0x1d462e38241047a))) (q (q (w 0x90411e816102e5 0x34406685908f43 0x1474081861a8f57 0x10bc245844f0abe) (w 0xd22245c1cf057e 0x12f427781f907be 0x81c05a8231098e 0x16d437b85030abe)) (q (w 0x122c2e984670b96 0xafc2e685b7039e 0x127436084728463 0x2c43d180ef07b6) (w 0x157c2be820f00e2 0x1b9a245c10f0212 0x122c2db81cf0412 0x172c2da85d3085e)))))))) (q (q (q (q (q (q (q (w 0x8c42e0846d08ca 0xcbc2df853d06da 0x99c249830f063a 0x173c2e885bb0b8e) (w 0x85411f4231822e 0x137c121431d82da 0x2d4248436d8002 0xcb4249448b86b2)) (q (w 0x16ec2e382670462 0x2cc1ac83448463 0x12460ed87a8865b 0x112a249c01d0619) (w 0x13cc34d84df8fee 0x2012281c28b0686 0x134c161461b8b8e 0x51e0a383c28587))) (q (q (w 0xdde1bb837904cd 0xc2c182805505a5 0x134e287839c86f3 0x9cc287c3c7076d) (w 0x11c41e087448f47 0xa1c20547d78896 0x14f4038857c8fb3 0x1f8e11e87a90202)) (q (w 0x142c2258147089d 0xe6628e81478732 0xbd213ec09704f9 0x1f0c23a450b89d2) (w 0x13602680a88f87 0x200e1df82870771 0x1642402c07901e5 0x6e203ec08700fa)))) (q (q (q (w 0x43c1c5408780ae 0x204e1028474901f 0xde612e827306f1 0x205612d83c70a65) (w 0x1f5e360869b0fad 0x99a40bc185036d 0x8ea1b4c36b06d2 0x8c09f436b83ba)) (q (w 0x62a40cc3b9076e 0x64e0de81bb0326 0x99a40dc091027a 0xeda18fc329063e) (w 0xa143f643cb8796 0x66422147ed876e 0x16cc0f0845b0372 0x1b403880790a7a))) (q (q (w 0x207e0f58240903b 0xf1422c82e90339 0xba6221845c833b 0x116a410c6cd0b6d) (w 0x6f2411c43d03ae 0x98411848258306 0x8a430d482784ba 0x82437e4227844e)) (q (w 0x20ae0eb861a9053 0x1b62416c7e71031 0xfb430d46d98412 0x85610a823a905f) (w 0x122a359c28b0d65 0x1acc1a1448b841e 0x20c627284ef05ea 0x20ce18787eb8fd6))))) (q (q (q (q (w 0xfdc39183c50b91 0x9dc1db48358b96 0x142e15f850a906f 0x9843d5881d0af9) (w 0x1ebc29982a3069a 0xbec15e85c70816 0xe0c27d84e505ea 0x16f413d8269061e)) (q (w 0x16fc28585c107ba 0x17241db883704d2 0x172c12483f70e46 0xf742de85bb106a) (w 0x142e18785cf0b86 0x1eae15782850505 0xc7c41a87010e45 0x1c0628585c70b76))) (q (q (w 0x1c042df82bf1065 0x173c2e183dd0b7a 0x20ce14886b68e03 0x142c38084650b81) (w 0xac022836c8a17 0xbd41a18345002e 0x1a7c185404585f2 0xa54157436d84f2)) (q (w 0x20b40b2882a8d3f 0x20d4205841108be 0x20b2380c7e70e46 0x1c02415c45f03c2) (w 0x137428585bb0492 0xdb420c82b28a17 0x166220cc2770d6e 0x166640387a9020a)))) (q (q (q (w 0x90a416c07b0e39 0x5e17c82f5002e 0x9dc20c80550615 0xafc02244198ff6) (w 0x13f43eb84fe808b 0x114241cc3830faf 0xd0c279869b0d6a 0x7243fa82bd00b6)) (q (w 0xa642c8813f04c2 0xc3c14480330036 0x106435b82b30f5a 0xf042e5850b0ba2) (w 0x20dc13b83bf029e 0xf742de85bb0492 0x23c3d941c98b82 0x99c2c8813f058a))) (q (q (w 0xa2414882950036 0x16ec20c86b70566 0x13ce0a782770b8e 0x9dc41b83bf0392) (w 0xf742de85bb0492 0xf743f585bc8393 0x20e235ac5c1057e 0x1c8c23285d3085e)) (q (w 0x1ad62e785bf0d6a 0x1ad23d6c42f08e9 0x17442e181c90e4a 0x1a941c141c98a16) (w 0x7260e484dc8a17 0x20c2352c4170351 0x1ec28f46b5857e 0x20e60ee823c8a3f)))))) (q (q (q (q (q (w 0xc2241dc2a10ee1 0x102a41ec2cd011e 0xf1435b883f8546 0xac401d85289083) (w 0x28440342938526 0x11d419d81b9040a 0x116c21684370846 0x1b0436c85b703ba)) (q (w 0xf142e1838309fa 0xc7c42084dc8a53 0xf742de85c70b76 0x6fc3b383bc9087) (w 0x10dc17d845b04d2 0x16fc29e833b00e6 0x166421688128ecf 0x1b043b381eb08b6))) (q (q (w 0x16cc25184b709ca 0x141427d84fd0b6e 0x170c1c186d90a52 0x11ac2da83c50b7e) (w 0x210c40a84690b82 0x13743ee81c90ba6 0x16663cc86c68a53 0x14cc21c8151105d)) (q (w 0x116422f840b0822 0x1d9e2e584d9078a 0x14a63ee81c90a52 0x14a42e8830f0ecd) (w 0x118c3ee85d10392 0x6c1df45298392 0x1ecc16684250b22 0x9dc15986cb00fa)))) (q (q (q (w 0x96c130834109b2 0x14a422483dd0b7a 0xaca03ec1c90b96 0x16ae13b86b70b56) (w 0x724234807d09ba 0xce203ec3dd0b7a 0xaca365c25b04c2 0x1a54134857d105a)) (q (w 0x1d423b3c06d05f6 0x157c2be80ff01c6 0x16cc3aa84d700f2 0x6fc3b382fb0376) (w 0x123c272869b08a2 0x141427d84ff0946 0x5d41ee85bd0706 0x9a41d783930856))) (q (q (w 0x16f429983c10b5a 0x16d42e9844907ba 0x38e23485c108d6 0xad615a803501f1) (w 0x1d560df81db1041 0xb8c16d82e701c5 0x205419c833f05ca 0x1f740e485c309ba)) (q (w 0x1f436585bf061e 0x7d203ec5290892 0x38e104847707b6 0x1d9e12d826d0b59) (w 0xf742de841909b9 0x134615184d08f33 0x6fc2db81010ea1 0xf042af84510e9e))))) (q (q (q (q (w 0xd1c205857d016a 0xabc14582a30d8e 0x204e1ee85bd0526 0xfc29e8105100d) (w 0x11dc1588073040a 0x6f41f082a30b66 0x10ac1d783b50816 0x15f2403c06d04f6)) (q (w 0x1cc362853d0e72 0x15c26b85b30abe 0x11ac2da8175030e 0x208603684690b82) (w 0x164441088070a25 0x204c134827b05f6 0x16d41ee85bd0526 0xa4e23485c108d6))) (q (q (w 0x16dc0c4821d0fc5 0x135c07181bb0abe 0x6fc0ba882100da 0x9a4228842b05f6) (w 0x16b41e083af0726 0x1a6c21682930a66 0x123c27284ef0d82 0x13fc3eb84cf0946)) (q (w 0xe0c28284fb09fa 0x172c22483dd0b7a 0x170423585b50ba6 0x5b420740e388d2) (w 0x1c9407185be8313 0xaf43f540e38892 0x16f423485c101c6 0x112439285bf07ba)))) (q (q (q (w 0xa4e41f853281c7 0x13621d7c4d10ee5 0x38e3cc85cb01c6 0x11a42d682870a65) (w 0x1f407144d184b6 0x14a43ee81c90b86 0x2b203ec1c908c6 0x13bc02240e3833e)) (q (w 0x1161c184fb09ca 0x9dc41b84f3077d 0x13ce1e288368393 0x144e18682ad0699) (w 0x172c1fb81c90b91 0x174c1aa85c10492 0x16f42dd85c300fa 0x1c6a0e4c5bf07ba))) (q (q (w 0xcc4415452985e2 0x14a4038881d0a7a 0x20d42e483b704d2 0x9242e580eb07ee) (w 0x1a840a343318b76 0x51e20185b90b8a 0x6ea294c7b5077d 0x133c29483930eaa)) (q (w 0x16f41e0844b0a4e 0x170423685b507ba 0x170c03e85d306aa 0x19405446a18ba2) (w 0x1b2c1f6861b03aa 0xee409d85330816 0x1c42d9853d0d42 0x17240a3806d00f2))))))) (q (q (q (q (q (q (w 0xcc42e8842f07ee 0xd7c2af835d06b6 0x92439185cb01d6 0x174c2dd85c300fa) (w 0xe042e781c905e2 0x144a032c5c300fa 0x2a638e808d0596 0x51e10481790dd1)) (q (w 0x2542db85b30f26 0x3f408080ff00da 0x16d406280a901f2 0xec3a840a988da) (w 0xac40b88389020a 0xa441f6814b0676 0x14cc205841104c2 0xedc1dc826f0e02))) (q (q (w 0x1f342dd8249078a 0x157c032857d0152 0xf742de834f06be 0x1f41aa85cf0b82) (w 0x3f20e4c5c30ba6 0xaf4036834d055a 0xcfc22082ee83ab 0x3dc02e80ff02fe)) (q (w 0x4fc133808b00c6 0x6c1a582910e3a 0xefc15782b30792 0x92406285c7076e) (w 0xbd202ec8150b76 0x17413482fb03aa 0x1744217839909ca 0x16e42e283a70392)))) (q (q (q (w 0x16fc06287cd0806 0x157c032857d0152 0xf742de834f06be 0xd6c1ae85cf0b82) (w 0x170c2e9807d06aa 0x3da02ec5cb09b2 0xc5429e80ff0a3e 0xd3c05485bf00ba)) (q (w 0x3142e783dd0b7a 0xd542e080650afa 0x1f42e9835f0abe 0xd542e084690b86) (w 0x1762e1807d0ba6 0xef2032c13d0fdd 0xb4a054c13d04f6 0x643d981c985b6))) (q (q (w 0x106415980330b22 0x1fea0eac2770d6e 0xbbe13b830b00aa 0x3a409f804f0fe9) (w 0x754152801b04c2 0x53c35b82b30b56 0x16ec12483b7077e 0x1e8c0a7822704ee)) (q (w 0x9241df83b709e6 0x1741a785bb0fba 0x1f42e083570abe 0xf742de82770b86) (w 0x1443d9404f8b7e 0x13c0ea805980b2 0x13741ee85bd0b7e 0xedc14486b8809f))))) (q (q (q (q (w 0x186c411813e83ab 0x1044205814b02ca 0xf141db83b904f6 0x13bc40680e884f7) (w 0x10b41c883990346 0xa2c15282270902 0xabc1e4826107d2 0x16e42e283b70b5a)) (q (w 0xe9c2dd82490b82 0x89a0d1c5d10806 0x89e20584810792 0x2fc01c806301d1) (w 0x1b1c2be871d0076 0x19c012853c80c7 0xa407480bd0002 0xa6401a802f0692))) (q (q (w 0x99c03182b10516 0x89c1f583e908fa 0x1c141cc842d09b6 0x13b427384e50946) (w 0x68c134826f05ea 0x17142e384670b6a 0x157c1a7858f0b72 0x9ec2e8840306ae)) (q (w 0xd4c1a883a70e46 0xafc2dd824900fa 0x17402785cf0b82 0x13641ee85bd0b86) (w 0x1f42e183810b96 0x94232805c804b 0x13e13783ca804b 0x92031c14b027d)))) (q (q (q (w 0x116a012c05d08c6 0x1ada02ec3cd03be 0x9c415940678546 0x2f615f82f880fb) (w 0x173a0d1c2bf05e9 0x1b9a113c2bf08d6 0xafc3dd4271885e 0x19c2e4427b80e2)) (q (w 0x172c39183f71002 0xc943ba85d1039e 0x16f4012827b0b7e 0xc3c2dd85c707ba) (w 0x1c437b80f280cf 0xccc19185d10b7e 0x170403385cf022e 0x1c6a033c53d004a))) (q (q (w 0x16fc157807104d2 0x16ec3bd83250522 0xa962be830f0b8e 0x73c17ac42f0d5d) (w 0xe1c18782a50ba2 0x14f408785b70206 0x173a198c38b021a 0x15f4033833108d2)) (q (w 0x43c081810d0b6e 0x16f401283870716 0x3da033c5d307ba 0xd9c2d643318116) (w 0xdcc118838d050a 0xf742de802500ce 0xd0c38382fc8667 0x1c43cf85b5044e)))))) (q (q (q (q (q (w 0xa2c134826d0b7e 0xf742de82b10566 0x89e29e80250462 0x1400c82d3060d) (w 0xbf2183c26d0e1e 0x1c1429183430d66 0xafc079849d093e 0x105418385bf00e2)) (q (w 0xf742de8025104e 0x1c3a183c57d0b82 0x16d219fc26d06da 0xabc145879f08d6) (w 0x1c42e783dd0b7a 0xfca1a1c57d0a7a 0x16fc1a1826f09a2 0x89c18385cf067e))) (q (q (w 0x40c086857d0a7a 0x8c42e08333070a 0x19c1a7837306ce 0x19e1ee85bd004a) (w 0x89e12d82490d71 0xc9413b877307e5 0x171c1ee85bd004a 0x1e5c3b4878c860f)) (q (w 0xcb42da857d0e3a 0x139c24787050916 0x20c40d1852d09da 0xc1c2df8283057e) (w 0xa8415382690562 0xc3c1be825b04c6 0x94413838d0716 0x16ec2e383dd0b7a)))) (q (q (q (w 0x157c2e985c106b2 0x9dc113430780ce 0x171c1ee85bd07e6 0x3d43d942278b76) (w 0x140c1df82bd0f6a 0xabc15183af0492 0x9dc26e43338566 0x174421782270666)) (q (w 0x9419283230eea 0x16ec2e383dd0b7a 0x174c2e08359082a 0xc3c18380670abe) (w 0x16dc26385ae844f 0x16fc15f83e31062 0x16f4012830f044e 0x174c2e0835907ba))) (q (q (w 0x89e18380670abe 0xdf415086b707e5 0x209c113838700ce 0xcce1ee85bd004a) (w 0xccc20588350ee5 0xa843f0825b0d6e 0x89c1c3806706fa 0xf742de85c7104e)) (q (w 0x1b740fc4333804a 0x6742ae85d0867f 0xafc1f185b70e46 0xa8419985bf0506) (w 0x89c1c3837d04b6 0x209c2e08359060e 0x171c1ee85bd004a 0x1054033855f0b76))))) (q (q (q (q (w 0x1adc26e419d8ba6 0x16f401287750522 0x89e2dd85c707ba 0xc1e11882890a65) (w 0xa941f6814b0a55 0x14f420584110772 0xd8c1c58337078a 0x1b0c168834c854b)) (q (w 0xcf4083803f0016 0x1f441588249054a 0xd8c14885670716 0x89c391830704b6) (w 0xf742de8025104e 0x89e0ce84150b76 0x1c8c2e5881509b1 0x89c1c383630462))) (q (q (w 0x16b20cec025033a 0xdf41c38227850a 0x19c1ee85bd104e 0x6742e7811704b6) (w 0x6742e78469004a 0xfa441a840a80cf 0x19c2dd85c70ef6 0x73c4004117804a)) (q (w 0xefc3da81090b6e 0xc3c19382770a7a 0x5841c88480833b 0x16fc2e68171025a) (w 0x102c3b98153033a 0xfa41c58249081e 0x171c41382310dca 0x16f401280670b76)))) (q (q (q (w 0x173c08b85d107ba 0x67612d8226822f 0xf742de8723022e 0x9bc26c41178b82) (w 0x1b941b885cb0b5a 0xf742de8117070e 0x9403385bb0b8e 0x19c232806708c6)) (q (w 0x99c153840a804b 0x45e13b852880cf 0x102a118c3c5076d 0xb9422142a588a6) (w 0x1f0a199c45b060f 0x4b40b9434386be 0x2d41a2434b8256 0x5ce0b1817286a7))) (q (q (w 0xe1600f80550235 0x176a1c4c2790615 0x20a21ccc5e307f2 0xc9c18543cb86aa) (w 0xf8e0e785e687bb 0x11da1f6c2070465 0x126c3a74419841e 0x126e34980f08883)) (q (w 0x605b80b90001 0x99a0c8c19108e9 0x18a1b7c37306de 0x83c1a140638036) (w 0x178c1fd85b289b3 0x139e16d82ce89bb 0x11ca281c3fb0bc5 0x1c438c43db87b6))))))))) (q (q (q (q (q (q (q (q (w 0x147e16d87648a27 0x874295c1e30479 0x157610e823c8a7b 0x3c22afc0b50e65) (w 0xfc15845678166 0xc141c2830a8afb 0xf0409a874c8b1f 0x47a2d7c3b7077e)) (q (w 0x1b0c07e45b380a6 0xc2414282808b6b 0xec15a4281861a 0xefc0a7813e856b) (w 0xf4397413f876e 0x16ee04680f68b73 0x4fa2dec277077d 0x62c0dc45c384ee))) (q (q (w 0x64c0a0812b029a 0x130421980da829b 0x5e420d443383ee 0x171638f86748837) (w 0x19aa0d3c179034d 0x171e1cf83a1106e 0xef22e4c16d0429 0xa1c18545cb84ee)) (q (w 0x6c0c945cd8512 0x741df45d1829a 0xd0418446a18036 0x24404586148d5f) (w 0xc005809a8d97 0x6dc04885b28dbb 0xa1c15946e78376 0xf141dc42878a66)))) (q (q (q (w 0x1c0613786e48def 0x1112383c3cf0815 0x1116339800d000e 0x17dc00680070b29) (w 0x1c6606684aa8b2b 0x165238dc2b70bdd 0x142c22745958022 0x9fe401827e8a17)) (q (w 0x1c760de80570661 0x18f2392c2dd059d 0xadc3ad474d856e 0xd541ab857a8ea3) (w 0xb2616480d48eab 0x152a3adc2db0681 0xf523b2c65b0636 0xd3423747698b9a))) (q (q (w 0x2fc2dd4297852e 0x16ee06585ba8ee7 0x1bfa3c9c42f0a15 0x115c41b4799812a) (w 0x3a408a47c385de 0x16cc02080fc8f9b 0x98416986ae8fa3 0xadc31646af84b6)) (q (w 0x15b41af865c8faf 0xaec34547558eaa 0xdee171837a8fbb 0x2f23f0c1590405) (w 0xaa401c44e989d2 0xdf201cc0e101ca 0x1caa072c25b04ba 0xadc31a42a98eaa))))) (q (q (q (q (w 0x396072838a86fb 0x116c22e82890fe5 0x9743f9845e8e57 0x110e395844305ca) (w 0x10423aac3c50819 0xfdc2c547e387a2 0xa341a345898b12 0xb0618b82c08fd7)) (q (w 0x120210ac1dd0429 0x6da3f7c3770452 0x8c2c747f383ba 0x201e0b3840e8feb) (w 0x1532406c1dd08bd 0x199a409c313062e 0x199e4098557062a 0x1526320831b0a91))) (q (q (w 0x46a320c08b0e39 0x193238ec0cd01a2 0x18522a4c6670a92 0xc542a9464d8dfe) (w 0x3408d46678cc6 0x6dc029818a9027 0x7f40db481d8376 0x96c1434821903a)) (q (w 0x7ac10b823c84b7 0x208e1b3838a850f 0xe12124c2510491 0xbfc28f4385849e) (w 0x1b2e04a86ca8a3f 0x20ea29ec10b0a79 0x42c1434827849a 0x13e600884f8850f)))) (q (q (q (w 0xb0a131c26104c5 0x1440d4247848e 0x1cae38f872a8587 0x13e23f7c12f0fdd) (w 0x17dc2ca44f98266 0x124e00c84928b2b 0x13ae0d1842f09d5 0x87403080bf0071)) (q (w 0xc40540398016 0x17de0e9823a80c3 0x6e23cec08b0f39 0x140a0480b832a) (w 0xe8c206481b8316 0x640dd48298742 0x20b605f83309057 0x20be04581870379))) (q (q (w 0xf5a418c5230345 0x421ebc3b91006 0x21c198479d8f3a 0x10bc1a140878116) (w 0x20407b4343841e 0x1f0608087c0906b 0x157241dc14b1041 0xf1422d483f8202)) (q (w 0x1f601e807c9087 0x211622d81990371 0x1312423c20f0f59 0x19d4003800d0022) (w 0x9fe13f83be9093 0x1c0a425c08b01f9 0x185600486150d96 0x103a365c3550c21)))))) (q (q (q (q (q (w 0x185c23a484d87d6 0x5b410a4617865a 0x2c02887e0842b 0x1f8604481b880a3) (w 0x19da3bac3730ee9 0x19d633a8673085e 0x1314370842f0889 0x19d4003800d0022)) (q (w 0x340088120898b 0x13e21cfc39f000e 0x4408d467582fa 0x1b86099800d0cef) (w 0x1a26346842f0d11 0x36a3c2c7850f55 0x5f4101402b8056 0x31c101421b8436))) (q (q (w 0x19d40dc40c7842e 0x1dc209cc01f0272 0xc241868703050a 0x1eae18b80bc8ee3) (w 0x26200dc01b1055 0x8ea415c325066e 0x23c0dc484f9042 0x6ec09d867490a3)) (q (w 0x1b4c3d648538372 0xccc40646d38706 0x117a42ac3d10667 0xf3442bc45b060e) (w 0x5e40d443cd83d2 0x22c048853a90b3 0x34008853a90b7 0x14ee2a780070a9e)))) (q (q (q (w 0x4400680070029 0x1c08e485d8cde 0x1c2cd411d8022 0x166e3188011001a) (w 0x1644318c3fb0029 0xffc1fd86788b23 0x15b2430c02510bf 0x3c436388638162)) (q (w 0x116c1e2886090cb 0x21a61e2881890cf 0x5b4435c3fb0c35 0x1f54433843d10ba) (w 0x21723eac23b02da 0x1f5410f822310d6 0xe841d1840a90cf 0x116c23f84128747))) (q (q (w 0x219c0b787d507a2 0x18bc146865088ff 0x1f5605d88628c5f 0x7a40f283eb0c35) (w 0xfac42e83fb08fe 0x218e23f81e903ca 0x19aa433c3ff072d 0x219c003886b87fe)) (q (w 0x219e23f81e903ca 0x7a4433886b0019 0x42433c47f03ca 0x7a40f2886710d6) (w 0xe7c0ee886908fe 0x186c23f81e503d2 0x62423f81e903ca 0xffc33e418990c6))))) (q (q (q (q (w 0x92440c885e83d3 0xfec42e447f804a 0x11fc33ec1d30c37 0xfec32b447f804a) (w 0x4400385a090c7 0x54423f45a1801a 0xc00487f488ff 0x2d405d855a8feb)) (q (w 0x21ae059856290cf 0x102c1f5847f0821 0x11f4206447f88c6 0x168632f85a090db) (w 0x8ea32fc007072d 0x102a436c47f10da 0x11f6084823d08fa 0x1112437c21f0479))) (q (q (w 0xc043f644458022 0x11f623f847c8fdb 0x154c324831704f5 0x11f43e582770b16) (w 0x19bc3428635076e 0xfec42f86210d06 0x118c12481890802 0x11940128863004a)) (q (w 0x20dc31a447d8e52 0xafc200885f0c92 0x4142a9831b0f6e 0x87c1ab80b5047a) (w 0x217434186850aea 0x118c124818907f6 0x11f4012816d02de 0x37423f87c110da)))) (q (q (q (w 0x11944318467004a 0x20c424f447f804a 0x9a432480f10626 0x162c1db88370176) (w 0x10041fd885f0c6a 0x20c61fd86828f83 0x1f04436c3fb0d09 0x218c06e82491062)) (q (w 0x118c23e802508fe 0x11f60c4846708ca 0x1dc2223c2e5088d 0x5a40d5447f80da) (w 0x127c25f84b503f2 0xafc20d4169893a 0xa3c25285188837 0x18d20bdc18d02f6))) (q (q (w 0xa3e200818d87f6 0x129610883590c2d 0x1df228cc1070da1 0xcfc1a34617825a) (w 0x1df608480f8867f 0x12623e0c67b0d8d 0xd6c26d487186b6 0xd7443844db86ba)) (q (w 0x12ae05f84aa86bb 0xe122c1c0f10b05 0x2e42414871852a 0x120e19b845c8173) (w 0x15aa091c12309a5 0x1f043a344d38162 0x8842ce47478412 0xd7c219421d843a))))))) (q (q (q (q (q (q (w 0x3c2219c20f0162 0x58c07047c18cf6 0x66c0cf80a482c7 0x1f063e084c690e7) (w 0x1d8a123c319048d 0x69a18cc4c7097a 0x12f609a83c10d56 0x16fc355c3fb0c91)) (q (w 0x1c8415382668b7f 0x20541334875881e 0x2de05b80b884cf 0xd8c05cc77b0719) (w 0xdcc05c477b8716 0x1b427143738716 0x640204877815e 0x21d6171887490f3))) (q (q (w 0x21ee39581990885 0x21f60ca819b036d 0x14d4267c4cf0e9d 0x21fe1ac80da8a6b) (w 0x1f6a2ccc3550b31 0x1582440c1dd078a 0x128c40248838386 0xe5c1fb8014910b)) (q (w 0x1e437887de910f 0x59c0b087548de3 0x1f7e44285048eab 0xcb2442c16f0fc5) (w 0xd543eb4889857e 0xf8c29f47d78706 0x183c2a143e38ea6 0x3408e453f8ea6)))) (q (q (q (w 0xd5c022411d8266 0x1a0c2ba861f0b4e 0x1d4e13481a28c1f 0x1112445c6eb1009) (w 0xfd431b44458ce6 0x46c0db46378802 0x1a341aa86588ce7 0x223609d881c8cb3)) (q (w 0x117a349c2070d25 0x92c1db445f878a 0x19d43ed488f84a2 0x195c189860e8ceb) (w 0x1406b460f8d0a 0x53c40e40d78006 0x19ce08f86729123 0x1021e4c3c90821))) (q (q (w 0x220c2bc4893800a 0x176c0e1863a9107 0x1c00884b08bb7 0xd5432b44b1801a) (w 0x10e442148958d0e 0x129e25381d0912f 0x1fc221cc43908b5 0x59c20647f182ae)) (q (w 0x4760af811c881b 0x57e2f988650b09 0x22662fc86c70b15 0xe7a44dc6c70b01) (w 0x157c32d489d82da 0x17f4342868f0af2 0x196e2b3815e8af3 0x1f82295c21f0a55))))) (q (q (q (q (w 0x158a026c089009a 0x227e432865b8cb6 0x195a269c4d30be1 0xfd425448999132) (w 0x228630786488953 0x5ea451c16d0475 0x122c23a804305ae 0x1b0406c84d7065a)) (q (w 0x12741f384bf0e0a 0x14e2021c20f0ace 0x3662a585410d8e 0x4400680070b3d) (w 0xb5e0b6884c82f7 0xadc2a3831b0c75 0x5ee329817a856f 0x17f2196c00d0cbd))) (q (q (w 0x364363848b8636 0xadc1c140d98eca 0x156418d868e8a73 0x152e32d857e8a8f) (w 0x1d32245c48b0a81 0x19622cfc38306aa 0xd542a346538576 0xc5432745398a72)) (q (w 0x14e42cf45478ab2 0x167e1fd88a08a73 0x52c0a988170665 0x1b5a32cc1d90256) (w 0x984299465b83b2 0x39c17580688a67 0x171427c40e181c2 0x144c134852881cf)))) (q (q (q (w 0x14a6124885f05d7 0x14a42e2c3fb0b15 0x1a1a32fc469051e 0x9bc3da474d87f6) (w 0x66421f81b70676 0x210c1e28333101a 0x64397481783ba 0x195c2cc85f88e5f)) (q (w 0x197c1fd884d8d0e 0x2286231865f862a 0x1a5232fc4650cbd 0x18e4375c0bd0dd6) (w 0x197c20085ef0c5a 0x18e64508071062a 0x228431c83150a51 0x14a231cc46b0a53))) (q (q (w 0x2254274465f88da 0x197c1fd86570d06 0x119c03883150c72 0x8842b545298a52) (w 0x17c40b684330476 0x44a219c59d0c9e 0x5b43c8823b0442 0xc3401182808227)) (q (w 0x1fac32440238376 0xd54363849d0e0a 0x193c2f8862b0176 0xca41e9462b8c7e) (w 0xca60ee87ff08b6 0x1f5a31cc28b0f3d 0x14e629c865d0eca 0x12fc27d87bf0af1)))))) (q (q (q (q (q (w 0xdfc154849d0cf6 0x57c05d87b68cbf 0xaa432f80d90a96 0x1eda06cc09f06fe) (w 0x21241aa80bb0636 0x57e0bd85b10b2a 0x58e110823902c5 0x1b42a5c6a90a71)) (q (w 0x1ffa3c8c1b90ecb 0x108621084290a62 0xec622d83b10855 0xc161828453076d) (w 0xc1418083b31019 0x6e43f983b1083e 0xc041df43058842 0xecc18643b1836a))) (q (q (w 0x116c1d881bb076f 0xc1421384230ffe 0x197c44f43058842 0x108604f87908763) (w 0x8ea229c09f0ec9 0x1d44298c16d081a 0xecc1a0826509f2 0x6ec186830904e6)) (q (w 0x10840c0842908a6 0x18ac04f837f060a 0xefa210c52908d2 0x1042229c1b30606) (w 0x5b41a0830b0766 0x6f43a8865f8f46 0xb1c212815f08a6 0x18ac04f837f057a)))) (q (q (q (w 0x7740e9852908d2 0x27c2a544258842 0x1d96172842a88a7 0xc2413983b50682) (w 0xdfc21281bd061a 0x1b4294862b013e 0x11a421081dd08a6 0x2bc353853884e7)) (q (w 0xec4110803701d2 0x1bfc17382e309f2 0x9f418483410742 0x10a40d788030772) (w 0x1b41398187084e 0x10840e981dd08a6 0x11a4315809f06fe 0x44c19440378a52))) (q (q (w 0x1f6c0c0842301ce 0x27c1bf844903ba 0xdc29484690c56 0x114c036802281d3) (w 0x11a431587db0852 0x44e07480370a52 0xd040b187210ea1 0xb1c06c815f00d2)) (q (w 0x1fd406b876f057a 0xdfc0de8787000a 0xdc294862b013e 0x44c0e9845300da) (w 0x1d42034c46901d2 0xd04132826109aa 0xc34184828104ea 0x114c03680690852))))) (q (q (q (q (w 0x27c1bf803701d2 0xde29484690c56 0x6ec03683050a95 0x1d42034c1d90276) (w 0x10a401140d7910a 0x35c2a5806d0372 0x18ac01b81d900d2 0x8e2348529013e)) (q (w 0xd141c18047048d 0x12fc38284fb0fe2 0x1e7c24e867b0536 0xde05d83550d2a) (w 0x5d40c084330c95 0x192401b806d0372 0x18fc32786430be2 0x194c1c14047882a))) (q (q (w 0x201c1b540698d52 0x108c19480d782da 0xc143ed818109f2 0xaec33240d98e3e) (w 0x1a604f837f00d2 0x16c42ca8395006d 0x3a627c817b10ba 0x6dc089c2770f69)) (q (w 0x14a423480470fb6 0xf54298415f8046 0x3a42de806909a2 0x57c0c081b5084e) (w 0x14a402380d9082a 0x1a603684690046 0x1eca06cc2770e1d 0x10a43bb40e98852)))) (q (q (q (w 0x6e40dd80e90282 0x58e0ea830a82bf 0x14a4023806902bd 0x1922023c02308d2) (w 0x193c32185f1006e 0x25c06c40378c7e 0x11a4011806d006e 0xde42f8529082a)) (q (w 0x193c2f885490b31 0x1a604f837f0c7e 0x3a413b87b50379 0x1e1c13c87b481b3) (w 0x14cc1a040e9837a 0x1da407484290612 0x27c1bf84d101b2 0x77403480370046))) (q (q (w 0x1c8c2948469008e 0x52c20887228047 0x76401b81bb029e 0xc7a011c46b0046) (w 0x13cc420880d04a2 0x3241a64037878a 0x7744228332808f 0x193414a86b680d3)) (q (w 0x174439b40c9827a 0x5fc35580c90282 0x9242de82968193 0x3643b4841081b3) (w 0x99413084f902da 0xc24142834105c6 0x2c02b805b061a 0x58a06cc193037a)))))))) (q (q (q (q (q (q (q (w 0x1ada074c2770b8e 0x1ae43fd837910e2 0xe9c13b85c703aa 0x4f4326415f87ae) (w 0xe9c07441638326 0x17443a5814c81d3 0x4ac446414d8326 0x44c451859c82eb)) (q (w 0x6e40dd817d03fa 0x6be08b86488227 0x75612483fb051e 0x19d2011c0230a52) (w 0x7f60ee871f042a 0xba2011c02310bd 0xccc1e9825d0512 0x91e0ee87db02fa))) (q (q (w 0x8ec095813b1041 0x215211dc1d902de 0xc2a128c1d90256 0x110c427427384ee) (w 0x228a13ac12b0cb2 0x1c33b42238446 0x752140c00d0266 0x102423e41d588c6)) (q (w 0x87c2fb81990902 0x8c0ea885e852f 0x62443640238a52 0xc34142834083ab) (w 0x774182429b8612 0xcec2688816858f 0x210c01b880d05ca 0xf2201bc1dd078a)))) (q (q (q (w 0xa8c2d642e782de 0xba613b86b7081e 0x7f2011c0230b89 0xfec34041fd84a2) (w 0x46c3f942bb8576 0x13e400383058022 0x14f4110800d0266 0xfec234884c8653)) (q (w 0xe56269858286f3 0xdc40687ed00d1 0x154a01bc231078a 0x28441c43b187f6) (w 0x203419980690342 0x186a1e4c3c51086 0x14f43d483d38442 0x1a141a185748843))) (q (q (w 0xfec3a685f90d06 0xec41e484210847 0xde61bc81750046 0xca638f83290f51) (w 0x203215dc3790575 0x10a41844379878a 0x21b2212c0890fc2 0xec421286ab0626)) (q (w 0xaec18783790046 0x109e01183b0884b 0x22418482c50099 0x127425f8732809b) (w 0x15ac32784d30be2 0x21b418983950c92 0x11bc2138421009a 0xc3c1bc842502ea))))) (q (q (q (q (w 0x1542026c7230576 0x54c40f42bb87fe 0x14f4199810b0652 0x1f6c40d881c8613) (w 0x1714026885e872b 0x1340ed83b0809b 0x1244213404d8046 0x132112c04d044a)) (q (w 0x754391442188c6 0x183c0d741d5809a 0x119420083fb051e 0xe9c0ea8449044a) (w 0x217c210804d0492 0x92401b8554809b 0xdfc23585450a9e 0x155c15d8023009a))) (q (q (w 0xf2443640238046 0x8c39181db08d6 0x11ac0264037809a 0x7f413a8246835f) (w 0x7a402681db0e3e 0x8e01b8023035e 0x192411d80890225 0xfec391828f0c1e)) (q (w 0x1f14235846d0802 0x76c0118449009a 0xee2011c3a7084e 0x217a01bc13b02a6) (w 0x15c425840238046 0x13423380228113 0x205421b833a8047 0x1361bc8843058e)))) (q (q (q (w 0x10a427c82650535 0x44e04a81b90302 0x6ec2988429076d 0x44e04a81130372) (w 0x40441f83d30479 0x7561738023035f 0x121c10780b501b5 0x17e434385750cae)) (q (w 0xaa41c183fb0a0a 0x44c2a4846903aa 0xdfc026802305ce 0x36e0b7861a809b) (w 0x35e22480d701cd 0xcea026c04d10bd 0x1a4089c2e50602 0xf144218231102a))) (q (q (w 0x108a034c24906f2 0x8ec0d781d58a92 0xdfc02680690046 0x324165818a835f) (w 0xa3c178823b0f66 0x6bc04a81b90376 0x217c026802308de 0x32606084b8809b)) (q (w 0x6be2a083150be1 0x19ca026c04d0e45 0x3dc07d80c10036 0x7a641680950e06) (w 0x17ec2bb868909b1 0x8963ee83f50d1a 0x91e339813d0dcd 0x1864194814b103d)))))) (q (q (q (q (q (w 0x2ac19c8839103e 0x60437f825504b2 0x6e40dd801b0ce6 0x3dc07d803107b2) (w 0x29a055c1050102 0x65c12a82590672 0x6c33981e90316 0x3dc07d80310372)) (q (w 0x414184882d0102 0x9044398618814f 0x41405580a7047a 0x8c1bf804d0102) (w 0x4044168630809b 0x20a43a840a78046 0x38411b8221001a 0x30407c803b005a))) (q (q (w 0x20b40ec81db03a6 0x1d5c147402d8202 0xb405380910202 0x15e2016c023009a) (w 0x13fc247869b0e62 0xaa4053c3830a0a 0x8e401681bf08d2 0x76c0ee837f0a92)) (q (w 0x25439180ab809a 0x152405341978046 0x1d92053c37f0552 0x6f4186829b076a) (w 0x1bfc0c382cd107a 0x6fc1bf8469014e 0x8e401681dd03b6 0x18c2053c197009a)))) (q (q (q (w 0x29c0a081bd030e 0x1c8c0cb804d03b2 0x7a601d85b4814f 0x18f213ac4010ad1) (w 0x1b0413a84190802 0x1c2a13ac53709fa 0x8e413a42bb8076 0x1c6c13ac4690552)) (q (w 0xdfc23482a90706 0x2ac02682bb005a 0x122a163c023014e 0xaec163853904ea) (w 0x774011837f08d2 0x29c02681db005a 0x1da439a40a78156 0x2ac053819703b2))) (q (q (w 0x29e391804d03ba 0x6f4055842904f9 0x8c0538091027a 0x8fa053c85f0e46) (w 0xf0430d816d081a 0x123c34d857908a2 0x15241c1850509fe 0x224a055c37f0552)) (q (w 0x3ec01880d500b2 0x11a4055809501ee 0x7740e981bf0046 0x1340ed802d03b2) (w 0x1bfa0cbc723014e 0x166018804100b2 0x1902055c4690155 0x3520a0c0050282))))) (q (q (q (q (w 0x11a407b80fb0062 0x74c0df80ab012a 0x50401681dd03b6 0x1340ec80a7032e) (w 0xb60cb83f30046 0x752053c0cd0661 0x8c08080ab86fe 0x1340ed81dd005a)) (q (w 0xd340198040819b 0x98416287710f66 0x197c165881281ab 0x1c7407e80d50536) (w 0x1c0c161824901b2 0x20a4066846f012a 0x7740ed81d306fe 0xb4026823903b2))) (q (q (w 0x33642f87230046 0x6cc13f803b0c61 0x1ee406280f70492 0x1c4206ac82d0586) (w 0x1e5408d40d98442 0x10041df859b0366 0x16740bd84eb04d2 0xb0c0df854901aa)) (q (w 0x21242228133105a 0x3da06ac39f0b62 0xbc404a81630182 0x74c41680d901aa) (w 0x3560ec81dd03b6 0x76c0ee802d0155 0x16407d40ab809a 0x2aa0b1c09501ee)))) (q (q (q (w 0x58c026837f01aa 0x8c066802d0586 0x3e401d863681ab 0x65e41684a90182) (w 0x58c2a480d5044a 0x76c011837f0586 0x334016804d03ba 0xffc335832c81ab)) (q (w 0x74c011882d01b2 0x13406a80cd03b2 0x174407d40ab8156 0xfca0a0c0950282) (w 0x33406a81410156 0xb402681d90046 0x77403481fc805b 0x1a6200859e809b))) (q (q (w 0x1a840de820101f9 0x13403440ab827a 0x11b423583a7020a 0x8c080837f005a) (w 0x994169829a819b 0x17240dc88530306 0x1cb434340d588da 0x1a6c1fd86850d06)) (q (w 0xada09ec38309fe 0x4f4187830b04ee 0x33404a80d5037e 0x134080846d0552) (w 0xb4011846b020a 0x20442d40cd86fe 0x4f6007861481ab 0x1420eac1d71089))))))) (q (q (q (q (q (q (w 0x4b401c405180a6 0x80609583cc8073 0x942110c3d11101 0x66c40542258312) (w 0x48e1cd81228337 0x21ea11cc1dd0665 0x41436a42518e3e 0x4e009813c84cb)) (q (w 0x21d201cc1010071 0xf240fe413d9052 0x13a2026c1dd009a 0x11140bd859d00da) (w 0x85c10980f70552 0x7f6236837f03fe 0x11ac18e823b0cf9 0x9d40fe823c84eb))) (q (q (w 0x11ac11d804d0a92 0x33418e837f0046 0x33c37f404d805a 0x2542dd80f70156) (w 0x3dc0ff823c8157 0x2ac026808103b6 0xb42358249019a 0xb6391885f0046)) (q (w 0x9043d082131075 0x34123404d847a 0x3840b9823e819b 0x7640618217105a) (w 0x1a2070c1db03a6 0x8c080846507fe 0x87c06d4069805a 0x36e11e82230482)))) (q (q (q (w 0x7640e987130c35 0x1a406dc72301b6 0x11e41b54069805a 0x1e7406641738296) (w 0x62439140cd8266 0x17da034c02d00d2 0x21ba0fec21f0696 0x118c03441ff83a6)) (q (w 0x1ecc3e84069805a 0x62c005805700b6 0x4ac0ec889080af 0x118c233847d0ed2) (w 0x1a401180950e46 0xdec185421f805a 0x33414b83930d5e 0x6e411181bb0f3a))) (q (q (w 0x11940828101012a 0x11f41d084630476 0xc2c3ad830c819b 0x74c02b81bd0726) (w 0x11f416185cd019a 0x1c8c233821f08c6 0x4c04a802d06fe 0x8c082806905e2)) (q (w 0x1cac0b98394819b 0x119c0c5800500ae 0x6ec0dc82f10026 0x6240fe809503ba) (w 0x1a401680cd08c6 0x76404340138046 0x25407d81410ba2 0x15c161805880af))))) (q (q (q (q (w 0x25407b80fb08ce 0x21c00d86fe80af 0x25407b80fb0062 0x4c231805680b3) (w 0x4e011802d00d2 0x1982011c6b50a59 0x4c393402d87fe 0x154a034c10900af)) (q (w 0x92442f828f05d6 0xfec2c5808787f6 0x33418b83b0819b 0x44443680cd8d56) (w 0x16120a0c06900ae 0x11ac234857f0abe 0x144c359879e82e7 0x17e418b807106b2))) (q (q (w 0x18d4324858b0cae 0x1a142a985750d0e 0x10041fd846908d6 0x444087814100d2) (w 0x118c0a0406980ae 0xd64021406980d2 0x21c18783788087 0x1184391858b0c92)) (q (w 0x424034885f07f6 0x2c4021408780ae 0x162c2ba85f90cae 0x6941fd84690d0e) (w 0x21c235810f0892 0x118c03480570212 0x5d43d04043810e 0x21e3fc833c80d3)))) (q (q (q (w 0x5d60728141871a 0x124236804d01c2 0xf5a026c04300ae 0x3860ec84e30366) (w 0xb0c07080d10951 0x392034c0a700d2 0x9240348141032e 0x1341f982c30092)) (q (w 0x158a026c04300ae 0x222034c5f306b2 0x2bc061834506b2 0x13bc3d5806d09c6) (w 0x1e0415f851d09ca 0x1314424817b0b3a 0x74c22285b10a76 0x21dc1a240a7837e))) (q (q (w 0x14b427284ef0f56 0x16741ac82bf0f5a 0x16c429d884902f6 0x85c1098089088a) (w 0x11b4053823d040a 0x226024865b063a 0x166c1c5834f0d69 0xc5c3c084010a3a)) (q (w 0x1314424817b0b3a 0x74c0b684450a76 0x196c11e823f037e 0x10c02b804d0092) (w 0x46c1dd8396814f 0x1f41448285001a 0x166c1c6814104be 0x8ac416840107fe)))))) (q (q (q (q (w 0x12432d839f0266 0x1f6021824102c2 0x12403e883f02e9 0x10c0268089014e) (w 0x1c84043407d80ae 0x1340248237071a 0x1f4053804300ae 0x50414487ae80fb)) (q (w 0x8ac098838d0716 0x8f412081611046 0xa240a040878092 0x8fc0b3838d0826) (w 0x21c0e9861b02da 0x196c024808900fa 0x3340218057009a 0x2172024c3fb0d0a))) (q (q (w 0x9040b0865b0426 0x11d2026c1db047a 0x1c5c1a782690a5e 0x1d34217828f0716) (w 0xc3c0368131040a 0x1b4443980ad065e 0x1ca4026822b033e 0x1aac009824102c2)) (q (w 0x76c02183fb047a 0xfec34187230092 0x11d4011817a809b 0xc3c1c5834f06ce) (w 0x16c4262859b071a 0x81429e821d088a 0x8c02686848047 0x8f412081610e52)))) (q (w 0x10041fd804903b6 0x10c00987230cb6 0x1c00683048047 0x84c32c813301ce) (w 0x5840ee871f0892 0x93 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100291544634567647238),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,106115153797167),(10,80273610948714),(11,103375185313602399407587406),(13,101167351849095),(17,76171477310770968465432623),(18,46),(21,10478165006268456214539),(22,126458870366255),(27,1040455771018895529),(28,869294244556415123),(33,963876435411607599),(34,19109721485375914416294164928947306530),(35,8117553796212875042955),(36,76171513983568989845381297),(37,1134992872366907451),(39,1121523315976560841),(40,846779545826812051),(43,123158255820847),(44,968375087236645023),(46,1121530463137489065),(48,981886983818403975),(49,100067437764751),(50,1040455772629557383),(51,72846340947973834312057026),(52,8043618171438351753274),(53,1884387),(58,123623216985055448724135946),(84,1044962121035997319),(85,69823804979442888060698783),(91,117570471193471488694116358),(92,9187505493131147100320),(94,12618090910408166268950),(99,7121285483450149871763),(100,932333094467510411),(106,824246153117777944),(107,616566984466023133708258009256),(108,1085473624679514269),(109,1139516820879048751),(110,12482723887),(111,1523770),(113,7969844721339317092505),(114,9298172442926029996188),(115,6789212565475876470904),(116,74962256293718162583183510),(118,238046348001302),(137,74054971570132142487961751),(139,1040455773166624926),(140,194620672491619),(141,873790146729820294),(142,1026919682966642856),(143,873796743799586950),(144,124804368777350),(145,277331515939561726010775109666),(146,873791246241448070),(147,873797843311214726),(153,107214464712872),(156,68915671629080378624761991),(158,1085489020795371696),(159,1040455772025569414),(160,9150598488137263218840),(163,37783174906860530037088278),(166,73148498521306361192693906),(170,10588976081698453446681),(172,11544125578),(175,5030636817228700979763500968902807),(177,8523364136589750165638),(180,710595718614070529746301829142),(185,777499792744494537431679483933),(196,139104932995265),(198,13825065007),(200,14020088496554242416693),(201,8929061901822569136274),(205,103916131229846),(206,119861331747017),(209,12618090910408166268998),(211,11437499272096421175334),(215,7896044216647773003834),(228,1089990971155439762),(229,828762948696940713),(234,1121523862846480534),(244,113810125013131),(255,1139516820879220896),(256,9298280542513239957673),(266,9187564022332975931565),(269,6899906541816393212058),(272,9187564044323611140274),(273,1139543209829400749),(274,9187568552321285021865),(275,981904029671588041),(280,1121528813870399686),(284,76171514204269011489185972),(285,8929309626192165789865),(289,1468229558850871302),(290,12175328513094859710474),(292,1982691),(296,623997044361407791257462661287),(297,1805998431794724930),(301,1135039611141693582),(305,1013423729370775712),(306,968380033428299918),(307,76171219006822038487269570),(309,197919139815464),(312,37783396492985339442855992),(313,1040450275608486038),(317,4243161012903637934105),(320,1026919682631073959),(321,8486466158039662133442),(323,1121502422637977753),(327,1687599),(329,138554640236747),(332,119860459298954),(338,1121531013564825817),(340,1135030266030686301),(346,932353985255563403),(349,1040449725315408011),(352,4464634531228745654297),(353,8929264565456209174663),(356,601703846640862854327546560650),(359,981902380739747986),(360,1089988771796639890),(362,1089990970954113170),(363,139104395731117),(371,132506654875817),(372,8892371094903123992752),(375,1040450275608486035),(378,4612231017210124443704),(387,1135041812513890484),(396,11843327642267988451354),(399,9187505488733838868674),(400,8412692696941886718105),(405,139103322202272),(410,8412728726838417309849),(415,27808651491857247890653210),(417,37783396492990288788676637),(425,12765561280206010277917),(430,14942425704640249831490),(436,8412710713539151020189),(437,1121502422705299632),(438,118761685901447),(439,8412728729037172129949),(441,9187505493130475733149),(443,9335079443521531822237),(444,9187564043225643098295),(446,13825294433),(450,116009685147786),(452,972895730904776839),(455,23287308348),(456,1117027414004367540),(457,136355079839911),(458,73148498426729669506531496),(460,13825916982),(462,13429734148749316948012),(463,124806650757288),(465,1974501),(470,13651113095330674655303),(471,76171477306276167280058568),(472,10200932376),(481,1621357445551800360),(485,4612122917624928018491),(490,1117020816129196200),(493,14020088509751536091179),(494,1013428126947156118),(497,1116992773347090489),(499,3416349),(502,175926223003677),(503,8486466158039729242251),(524,14020088505352482938909),(525,111829918476942290041921591),(536,13872496542212319518776),(538,1139547611231748312),(540,1121529913448792245),(544,4612172457769041363003),(547,1135043461982658745),(550,544999333566095416),(556,1121530463808970968),(559,1121528813870317752),(574,139104396050625),(575,8412710711340798935063),(577,1121530462734844057),(578,120410415939723),(579,3547421),(580,15089887040847405711394),(582,3514655),(583,3547451),(585,118211594018951),(586,3187015),(587,3318091),(588,1824012830304206914),(589,35738154688538),(592,9150593972441799458873),(593,3547423),(594,37783211917454912755327005),(595,2434136759790973803798492227059736),(597,720663362091032723),(598,3383599),(599,968374535870169230),(601,3383607),(602,3449143),(603,3547447),(606,576930535424586147048366473271),(607,3416379),(609,13872496542762679066649),(614,2892097),(615,238052656554043),(619,11585118278274758623261),(621,15053106169082507141186),(622,1490998),(623,13873037040690272305240),(624,824256598411174023),(625,1013416029702013078),(626,3383639),(627,981904030141407378),(628,34760196396652087829258262),(631,3383643),(632,2842911),(634,3514715),(636,1026919683100868776),(640,3514721),(641,12214255663),(645,4464634536726975152184),(647,1085494518957547718),(650,3383667),(652,123708548309145),(653,1441187618846343197),(655,119861331779735),(656,104576695564619044209549341),(657,3449175),(661,1139516820744831129),(666,209465354231867),(671,1116998270905163831),(675,9298122867041077305433),(676,1117015867252736089),(686,869295895300276381),(687,94905289007702009469853725),(690,7084252354570109820987),(691,157236269932573),(702,932356184144429190),(708,15436333086),(711,7969961822627082592394),(712,9799024774),(713,819735405792378934),(715,864771402066083904),(716,4612122917624927969311),(717,927840490828922958),(720,1008905284121591904),(721,64080595611984007657504902),(722,391843957598208031),(724,9298280541963484430557),(725,1040451375120113868),(726,119860660633798),(727,571996609764109550677930729494),(729,873796744135131270),(732,127007485845639),(734,1040455773166624934),(735,1753174),(737,8523413693780991590534),(738,10603585566),(741,1044962121573064870),(749,9150512902143969075257),(750,9150593984536427307062),(763,869298094457921712),(768,1116999922856960055),(779,1116998273120706712),(781,98967590600751),(785,226507516026905),(786,9187573055923462799573),(791,8265123242997524987979),(792,80273610948655),(795,16107814959),(796,7489792475123534782486),(800,824250002012627091),(802,1747451636638908482),(806,6752183951195412414550),(813,1085473625350676640),(819,1008889886528970839),(825,7158165463545855164550),(829,3383583),(840,35738154688534),(841,157784281145373),(842,1288079525166702614),(843,29058670648),(844,19260776504),(845,3449209),(846,3088705),(847,120410416398475),(848,127008760782983),(849,23018594326),(850,93696068076206599713513494),(854,28186255416),(856,15101296729),(859,127008023109834),(861,113813078196363),(862,16106995809),(863,68916594069877852527411339),(864,3416445),(865,13892804747),(866,10551947485560669921311),(867,157236270161951),(868,134702658117778),(869,9298023757610624966720),(870,1441220604597854264),(871,2629947),(872,123708548317337),(873,37783396492990289057349692),(875,1085473625417785504),(876,75264524642054433703206971),(877,3579082731499056414794),(878,963870386017198219),(879,2580767),(880,8412526040113757872262),(881,9335079445720152146073),(882,9335079445721964413122),(884,2398346976349900914710),(885,34759975017706603835285526),(886,3247018808627060531226),(887,1022417731398590602),(888,3209985700644520189978),(889,35737886253078),(890,932347937941610635),(891,1121528813870399654),(892,842261101920067731),(893,1139547611231617208),(894,436899747295928380),(895,7932924192900087103622),(896,626467483757213892971438072002),(897,14430003350),(898,3416411),(899,136905372827849),(900,4464359791307088150553),(901,127008023109774),(902,9335079445720555077792),(903,113812742324358),(905,1139543209829310624),(906,1035945575462789254),(907,68917073707743966135894176),(908,986376289995923603),(911,16711983288),(912,132505715417264),(913,240),(914,995415378779332754),(915,15033172015),(916,1835104),(919,127007485780103),(921,94905289007684416478355482),(924,716158662750707862),(925,105565532856492),(926,1695939),(927,209461327659064),(928,113809588076679),(929,3121467),(930,16175136877),(931,562999985562935327),(932,1116998267818156087),(934,16912449583),(935,175930249584699),(937,12618469225971206258775),(938,1121528813870096557),(939,932333094467453063),(940,175929981149239),(941,9150593986187641815192),(942,1589837195895308344),(943,118211393175753),(944,1117027414004408500),(945,11585073225236054728730),(947,119861197529289),(949,8486326530505945825414),(950,8412728729038447247554),(953,968361891486474387),(954,68917073748281861346967709),(956,123709823377565),(957,9187505493132153733280),(958,1013416029702013070),(959,1139516820946133145),(960,13872496542762007986201),(961,8412728728488423030978),(962,1035947225669820618),(963,1035928531555762310),(964,136904298913952),(965,106115020226720),(966,9150598488137598763160),(967,869298094457823392),(969,37783396492990289057349688),(971,1013412731167121555),(972,7932924197847889428614),(973,1288077324264357913),(975,3394610777814538117142),(976,1080970025790406816),(978,252231819058208790),(979,136905372786864),(983,1135039612819636445),(984,1288061931101593622),(985,1040449725517127830),(986,113812742398110),(989,396364601467592726),(990,1085494518957400233),(992,21542199322),(993,75264155684704447117074579),(995,113813010768011),(996,932332544376094859),(997,9335079445720152416409),(998,4543804502870635784723267683778700),(999,123709554942105),(1001,544992735422586936),(1002,981870484633411611),(1004,132506990485703),(1005,1035929081647349928),(1007,194069641224223),(1009,136905372336297),(1010,950360688727310483),(1011,1121523315976634537),(1012,1121523315976364201),(1015,76473561164692741804105885),(1017,1121502422369714342),(1019,16175169641),(1020,15101239456),(1021,1040450275608510671),(1022,136905372827879),(1023,1121530462130938039),(1024,8892393559566422908984),(1026,157236001693727),(1027,132503836164269),(1028,127000640020519),(1031,123709823656093),(1032,3394610777814941007898),(1034,138554640228553),(1036,1044962122311057576),(1042,842273746773524627),(1043,1026942225639629000),(1045,75263934283211826116313222),(1047,1094475325906346131),(1048,16241279023),(1049,1040451924875927757),(1050,824246703410593945),(1051,1044962122311327951),(1052,1121502422705299616),(1054,1094493471136735379),(1056,9187564043225576104141),(1057,1121530463808970936),(1059,114852565094406981989916701),(1061,824246153319178382),(1064,968375087236792467),(1065,69823878640316744065187990),(1067,9298280542513306992820),(1068,11437499272096421175318),(1070,98967590600810),(1071,1884207),(1072,230),(1073,14630469679),(1074,1288149350664855583),(1075,711654509138894875),(1076,9187564043226314096808),(1077,6862891406993494630427),(1078,16643981359),(1084,113259832270986),(1086,103916131229862),(1087,10478313633852252463130),(1089,9150404801458388541468),(1091,126453636219014),(1092,104576695600647841765384221),(1093,188572083085343),(1095,15571148995),(1098,1135026959979126877),(1099,9187573055923462537397),(1100,1288149352678932586),(1101,10552465438552627986491),(1102,8892353066758370107560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13609581530471 0x10c0ee82410f42 0x88422d407d8046 0x21e0ee81950342) (w 0x21c11c83c50729 0x904024804d00fa 0x10c01181dd1072 0x1e3a011c04301b6)) (q (w 0x89c0a0404d8086 0x186a03ec78d071a 0x8f411f81d302da 0x136021804d0e46) (w 0x22632483170aa5 0x5841c9887d10b9 0x1fe409e87af0e2e 0x19bc40a838d0716))) (q (q (w 0x1c9c42f828f0c42 0x134391865b07f6 0x8c23180430026 0x17d2021c0250047) (w 0x8fa026c5f10626 0xe0a053c16d100e 0x53c0af40cd86aa 0x34641b85bd01d2)) (q (w 0x36e10780b103ed 0x124a070c2c302c5 0x3a601880050592 0xc341da84470855) (w 0xb34320883d030e 0x3ec01880e90c9a 0x3a6178809501ee 0x4ae2e980130cd1)))) (q (q (q (w 0x1ada098c1d30ab9 0x4243da414f8516 0xa3c39482770b7a 0x10c12488610026) (w 0x15c0124153804a 0x45c14740578212 0xd64423415f8492 0x15e02b815e82c3)) (q (w 0x57c07082490155 0x2ae021886102a6 0x3861b0836304cd 0x158a055c0ab0049) (w 0xd4a0a9c5f30ace 0x18bc27a87b3057a 0x2d42af833f0982 0x19441548157041e))) (q (q (w 0x17d4095856f0cc6 0x4c04a81090202 0x1adc44d412b804a 0xcfc246828b051a) (w 0x5cc43383590982 0x162c2c28157041e 0x55e2bf855b0b1a 0x14841a3814f0bdd)) (q (w 0x54c059849d0e0a 0x17cc03485630bf2 0x83c43f40698bfe 0x53e1fd86870aea) (w 0x197432b87330ad9 0xf9c25f87d5029e 0x55c0348865093a 0x4ae0958069804a))))) (q (q (q (q (w 0x4c095810f0e4d 0xe7c350412b804a 0x2fc01880d90c9a 0x3dc07d81d301d2) (w 0xb9c178809500b2 0x16623480688063 0x16406c81310c35 0x11a4012812b0062)) (q (w 0x2ac430846b05ce 0x18ca018c7230086 0x72c3ed404387f2 0x13602685fc80b3) (w 0x94011846300ad 0x1c32011c03110c2 0x7fc38985a10266 0x8ec01280130046))) (q (q (w 0x11f41e383a108c6 0x8e43087230062 0x2142018c18310a1 0x23c3c34057830e) (w 0x1dac41240698306 0x36620387d28157 0x3a62158463088d 0x20d2095c8630b81)) (q (w 0x60c055413181fe 0x4ce1ff80248157 0x19e202dc05b0fc9 0xff431a40438086) (w 0x2142021c04307ee 0x9241df40e981d2 0x6f404081f0829f 0x49408d811f0ce6)))) (q (q (q (w 0xec242411f824e 0xebc1d0829282a7 0x163c09085bc82af 0x3820afc27705de) (w 0x18c20740e186ca 0x16f438585ab0546 0x1fc3ab40638d6e 0xee40a587e282c7)) (q (w 0x920a5c869078a 0x18dc0124167851e 0x182c1fc860282e7 0x5ee29f85d682eb) (w 0x62e2f783f90bf1 0x7600e80190615 0x65e34383f90c79 0x1a5427880bb0689))) (q (q (w 0x184c1fc8620833f 0x6f60e186cc8367 0x7ba0e5c7750719 0xfe4342410b8216) (w 0x1d0c26b41d98c76 0x3b427b416182c2 0x76e35182fc81db 0x3be077869510d5)) (q (w 0xfb20fbc01d02bd 0xe220fec0b10f82 0x2c40784097812e 0x87616587b283ff) (w 0x1e9a10fc43b08b1 0xbea0b2c7fd02ca 0x1fdc228422784d2 0x3da115c4cb0d36)))))) (q (q (q (q (q (w 0x13843c34237820a 0x8ee44582fc8473 0x16b2123c4f10691 0x169212fc73d0e02) (w 0xf14447426782f2 0x5740ad81f884eb 0x5761f1817a82b7 0xf4421a82490fcd)) (q (w 0x2ec12386c682f7 0x5ec0b2859a83f3 0x168a13ec459087a 0x3400383e9009e) (w 0x5943fe839f0022 0x5ec1d2843d04fa 0x116410f83c5111e 0x3615f8344800f))) (q (q (w 0x64a003c00710c1 0x180a008c0050122 0xdbc1c5404f8bb6 0x79421c417b8da2) (w 0x87e08386e283cb 0x5ea13ec357068d 0xf04226410d821a 0xc1c22f417b8816)) (q (w 0xa84157427f9086 0x8f40a8811c851b 0x2d413e411d847e 0x4f609e838a82a3) (w 0x209a13ec2b90c89 0xa1615882b3050a 0xa5e34383590ae9 0xa6e2fe81c30bd5)))) (q (q (q (w 0x12fc36083db03e9 0x20e4024824083eb 0x1b7c06d404983ba 0x8ee03c823a8543) (w 0xaa619284830131 0x5f4233827f10c1 0x11720d8c1b1030a 0xc0438a427f8552)) (q (w 0x6c60d887228553 0xade0ef83d110ad 0xadc0dd885304a1 0x5f40c284f903be) (w 0x1cf4309417d8362 0x9460eb8896830b 0xc5415bc07305f5 0x20e410c80488573))) (q (q (w 0x86615087b08093 0x1b2413f801b0e81 0x6e029802303ba 0xaca13fc1091055) (w 0x4600880f50552 0x74e0e9887d0479 0x74c120816d01cd 0x8c0ee80d683a7)) (q (w 0x4400d802c81af 0xf3c0e980d70302 0x1b2442187ff08b6 0x7743f981bb00a6) (w 0x1c8c01180130892 0x664421814c8023 0x7740da817f0302 0x264180870e8027))))) (q (q (q (q (w 0x25412d833a8037 0x28413f801b01ea 0xfc14982b08037 0x10fc00d800b0116) (w 0x88400f83791086 0x77400981b900b2 0x68442187da8027 0x774009836b032a)) (q (w 0x7c3aa86e08027 0x39a00dc1b90fb6 0x11241b5801b100e 0xa0200dc1dd0e3e) (w 0x77438f801b02da 0x4c04388388037 0x9400880230036 0x1f8c01140118e46))) (q (q (w 0x46391801102de 0xcac1c5819d0dc9 0x8a009c3a3071a 0x4639180110312) (w 0x46008818d0049 0x1fcc00dc1b10375 0x11ac008401f83ba 0x9fc0508112805b)) (q (w 0xde44218231102a 0x17dc02c824900a2 0xb411286e10426 0x8540be81390372) (w 0x1c7c0248189003e 0x8c391801103ba 0xb34047830c8023 0xc4c1c1401f84ee)))) (q (q (q (w 0x6e00d81b68047 0x1a2016c03d01f9 0x3fc255403f800a 0x1600280aa8093) (w 0xa0a028c3a30f5d 0x1c3a02cc3ef0e7a 0x31439c40698006 0x28615e823a810f)) (q (w 0x1c2a055c3ab0485 0x9206bc5c30d42 0x4600880e78802 0x17ba089c75d0199) (w 0x4e62c0862d0176 0x1a2a0a6c29b0ba9 0x5f62f2860d0386 0x12c2b182110bfd))) (q (q (w 0x5fe31185588097 0x14220c0c2090881 0xe8c086418d892a 0x19e1718066832b) (w 0x66613686bb0ebd 0x12020d0c3fb0049 0x11ec02841b1854a 0x115421541b58816)) (q (w 0x3a441e818700ae 0x61c166801f00d6 0x6842c5401f907a 0x1ae0bc816080af) (w 0x2042074c2bf0581 0xfc42fc4161816a 0x1d6434241878bf6 0x5ea0ddc60b0bc6))))))) (q (q (q (q (q (q (w 0x3b41a241d38386 0xacc019815e81db 0xbe20eec36d0d6e 0x84e27284b30d4a) (w 0x161a10ac2e71139 0x1de2110c5e10de2 0xfec305422586de 0x8ee01280110463)) (q (w 0x15ca120c1a10c15 0xe32108c67f0422 0x1d02121c3d50512 0xf14054426d8032) (w 0x2a6012885f0e46 0x9e613c803d0565 0x8da13fc4cd0d99 0xe7c37b42378106))) (q (q (w 0xc5436d42818502 0x3f408080608507 0x1dca030c09301f6 0x115c1c642938202) (w 0x44e18d81128537 0x1a12150c1350b79 0x20c42e742a587e2 0x2ac0c683c28553)) (q (w 0xae40d58113026e 0x12dc03981c7004e 0x8c27d84e50a0a 0xf4030402786aa) (w 0x1b443b6838a80c3 0x4f609e838c8157 0x7fa0c6c1c70355 0xada06dc0db0dbe)))) (q (q (q (w 0xa141c641ff862e 0x1bf41ad827c856f 0x442db42b98412 0xb1e0d085528583) (w 0x582164c4690551 0xaa20b0c20906b2 0x9dc0ee42cb88d6 0x104177803e83bb)) (q (w 0x76178801d0c9a 0x97a020c4630551 0x1b7443c425f86ca 0xb3600884e30efa) (w 0x922169c06f058d 0x441e2814b03ca 0xb8c10a841085c7 0x150210ac3c50296))) (q (q (w 0x42c38942e380de 0x4409681290446 0x5e43d2410b8312 0x88e1b8825e8313) (w 0x11e14a8369008d 0x92212fc4150721 0x107c1544249882a 0xb4620a82d085cb)) (q (w 0x11ba16ac41505a9 0x10543b042eb882a 0xbc631282a885df 0x64a161c4150585) (w 0x10541004193882a 0xbf637d82a88403 0xaa2068c41501a1 0x94415441e583ca))))) (q (q (q (q (w 0xc0620a885684a3 0xaa20e4c4150391 0x20bc154401f803e 0x53e20a814e8553) (w 0xb22182c7990b25 0xfc42f2430790b2 0x44416943098bc6 0x1e6c15f81548617)) (q (w 0x43c0e5880e82ab 0xc5e0df86f28397 0x69409681ed0159 0x6d424040ad8252) (w 0xfac3f782290512 0x6c20dac12d05de 0x4a443441b187d6 0x1c15580430253))) (q (q (w 0x1040d282490362 0x4cc30e40078452 0x4bc38383770363 0x1e00383eb02ca) (w 0x6c419c847f0b5d 0x189c300848106ea 0x93c125825904ae 0xc3c0da82ef04aa)) (q (w 0x9241f5812f025a 0x6c600382290216 0x694004824b027d 0x6d63ec850e8013) (w 0x6d4097800906ed 0x59a004c3eb0492 0x5340bd412f8ff6 0xc4c26f417b8bd6)))) (q (q (q (w 0x2b20dac5150a3a 0xe1c2c3854d01fe 0x145c25186c5036a 0x694074817b0836) (w 0x10b40d8810b08ce 0x1c096825f05da 0xfac11480090902 0x2b40e98604815b)) (q (w 0x1204216810b08ca 0x2b61f582290012 0x6c4056812f0b7d 0x1c096825f05be) (w 0xfac11480090902 0x2b60d086848013 0x10443080070012 0x146c1038318800f))) (q (q (w 0x15d430585f9016a 0x6843a480098cae 0x119c16b800708ca 0x4a443040078082) (w 0x6940208249000e 0x2d61f28476800f 0x8ba074c69709d9 0x1cfc239410b8386)) (q (w 0x12c2b286108253 0xe8c1f88670825b 0x11b416a412f8cde 0x9b404c417b8596) (w 0x66435f82ae8133 0xc5c3394199825e 0x2ec12341b18b2e 0xcc0d841b58d2a)))))) (q (q (q (q (q (w 0x154127806d0566 0xbfc04b80570022 0x15404c4033855e 0x21444340978066) (w 0x482042c055012e 0x15404283bf0e5e 0x1043434085870a 0x131c0d0860b0e9e)) (q (w 0x37c00880f30cf6 0x17e43498574812f 0x25a04cc1a10c16 0xcc03682d502f6) (w 0x21434f805500ae 0x9a415e81da8067 0xc0c02b806d0b7e 0x9b404e40338066))) (q (q (w 0x17aa019c03300aa 0x1b6a025c12d0096 0x7dc44340858626 0xbfc02a824f0032) (w 0xcc18182b30066 0x25c1818068812f 0x1db427340338066 0x41c28c838d0716)) (q (w 0x4bc02a824f0136 0x25e07a82b280d3 0xcc17f8303071a 0x2741368068813b) (w 0xb4416440698066 0xe1c16e8725013b 0xcc034809500aa 0x139c16d809c81eb)))) (q (q (q (w 0x1a404a805501ea 0x2542df40698066 0x6fc0db409d8066 0x9a407482f681eb) (w 0x27418a82bd00da 0x8ec12785b301ea 0xcc048838501aa 0x2441df885e8123)) (q (w 0xcc1c280250dde 0x6bc1c086d88123 0xbdc2a380590a92 0xb3c134804104ba) (w 0x13940a982b305aa 0x5ec01d82bd098e 0xbc17087cc80b3 0xac4167872501f2))) (q (q (w 0x81401d81530d86 0x1b400880590466 0x1c8c04e808100d2 0x15401980950122) (w 0x1043658282805f 0xa2c14a82d50c0a 0x150c1588011057a 0x154048803b005e)) (q (w 0xcc04a80810022 0xbe0348729013a 0xbc02a826d0135 0x98414882ce805f) (w 0x20601e874080b3 0x24618180970065 0x154127815f110d 0x24e17f80330126))))) (q (q (q (q (w 0xc0c04980910569 0x212017c033005e 0x195c2ba868506ae 0x1c8c39481a105e2) (w 0xaf407c80ff10c2 0x147c2df828b00d2 0xd401d82cf05aa 0xbc04180590532)) (q (w 0x164201ac0550066 0x15403f8035052a 0x52017c033005e 0xbc01981a10f8e) (w 0xbc157802100aa 0xbe0f386d68043 0xcd2019c12f0641 0x4bc2d44035825e))) (q (q (w 0x166097831e80ab 0x209a034c12f0f95 0x4bc1b94083825e 0x24609780e0810b) (w 0x432049c12f0ed9 0x4bc1424097825e 0x356097821e813b 0x19a070c12f0239)) (q (w 0x4bc15b4067825e 0x3d6097828081d3 0x2aa07cc12f0449 0x4bc3bd40ab825e) (w 0x2e609780b8821b 0x88a023c12f008d 0x4bc0e5411d825e 0x4b609787828243)))) (q (q (q (w 0x195c34281130d0d 0x44e0d087290aa6 0xca097c0730319 0x77435b840f0546) (w 0x1fec010827282a7 0x16642080590043 0xe1a0afc1a10c3d 0x1a64078417b823a)) (q (w 0x6360e0823481e3 0x8720d7c6c108e1 0x10444a408f811e 0x6de0e0851a8363) (w 0x94a03ac15f00e9 0x57c24c41cb82be 0x1160af804483a7 0xd72000c15f0001))) (q (q (w 0x57c26d41db82be 0x2de0af80b683bb 0xae20f3c15f04f9 0x1f7c066415f82be) (w 0x47e008811e83db 0x72601081c90f65 0x78634281e108bd 0x57c0f982f30839)) (q (w 0x46409a866302d6 0x154c2838193012e 0x1dc0388075016e 0x126c33685a70b7e) (w 0x1a4403681fd0aea 0x1454256867b0412 0x44305874f098e 0x1ecc162819880eb)))))))) (q (q (q (q (q (q (q (w 0x1a44036807504ee 0x824158803b0b16 0x3c0d086870c16 0xe9c00880290016) (w 0x37c14a82c9004a 0xa6232886108da 0x182c2fc81bd0d09 0x36a03ac6870bc6)) (q (w 0x17e42c5857502f2 0x1de0d086870bc6 0x2de12485c310bd 0xb2401280290006) (w 0x162c050804681b7 0x9a40d080770bc6 0x924430813f04de 0xc232846d0592))) (q (q (w 0x16fc242803b001e 0x113a001c02901b6 0x1eea007c1c30d4a 0x5fc347402980da) (w 0x12fc1ef81fa808f 0x11da050c49d036a 0x61206dc20d02b6 0x13c078411987f2)) (q (w 0x1b3c085404f8c06 0x1adc12140f18ec6 0xc94033808302de 0xe341c5813d0646) (w 0x20e155818500cf 0x178c295800710b9 0x1e082802f0022 0xdf40b180030029)))) (q (q (q (w 0xbec324413d820a 0x3ec132826900da 0x58c00a803b056a 0x13ec2728025051e) (w 0x41409e8657019a 0xe7424b851081f7 0x36c015829d048a 0x2bc107841902a2)) (q (w 0x100402480f70aea 0x1c6432b807b004a 0x123c27786c1020a 0x141427d84fd090e) (w 0x1c6432b8895019a 0x1a1c082840301f6 0x2172003c6bd000e 0xbc3c5823f100e))) (q (q (w 0x38c11e402b820a 0xac0b6885d03c6 0x1c1878105005e 0x58c1be40078d7a) (w 0x1bd41be402b820a 0x17e401586f9002a 0xa3a003c105000e 0x924008802501ae)) (q (w 0xac09986788057 0x1042cc86868057 0x1c2c58021061e 0x59c430802b0cae) (w 0xb2c2fc802b0592 0x7b4343402b8056 0xac324865708ce 0x1c2c580110bc6))))) (q (q (q (q (w 0x13ec0d88382805f 0xbc2fc86c50cf6 0x442f1802b0c92 0xbe32b80070b16) (w 0x1b1424e8405035d 0x12416585f88093 0xbf421686810d0e 0x7ac22e81b108be)) (q (w 0xbc18783130d0a 0x1c2c580110bc6 0x218432b802b0c92 0x1a141438574805f) (w 0x13a407683130166 0x178c03c8467112a 0xafc003858b0022 0xac3248657005e))) (q (q (w 0x6fc3bf85748093 0x67c378889506ae 0x1242fc81790176 0x1e432b802f057e) (w 0x442f1802b0c92 0x1194017c0070b16 0x83405a81ca8093 0x2ce0e884a70976)) (q (w 0xc44059818f0321 0x6b401183830286 0x1b0425a84fb10b2 0x5e424e849f0cf6) (w 0x8b433685a7100a 0x17e40248687013e 0x162c00885e300f2 0x8e0158649000e)))) (q (q (q (w 0x442f182670bf1 0xac32480070b16 0x178c09b8024813f 0x82c24440b38022) (w 0x2cc0008763041a 0x12d40d6814303ba 0x201424e849f097e 0x1243438023013e)) (q (w 0x19b42d385f902f2 0x178c015864900f2 0x11b4003858b0022 0x601782c9005e) (w 0x217a003c4650d0d 0x440128723042a 0xae25983068047 0x74c017c50d04d5))) (q (q (w 0xa7c16c80498292 0x14741c184c308a2 0xac18d81c709f6 0x1a140e380250cda) (w 0x178c00085530046 0x172c324402b8022 0x1a1c08980270782 0xa3c20081350082)) (q (w 0x6ac1ff885f07ea 0x941bf84b310b2 0x154c0118685038e 0x195c00885e30002) (w 0xd4402440278056 0x14741c18451053e 0xac32b802709f6 0x178c0e380250cda)))))) (q (q (q (q (q (w 0x8c342831b0022 0xb2a013c0010aa6 0x119c34388950f26 0xc6c00885e3038e) (w 0x42a980230d0a 0x9c2fc846d0bf2 0x54030837c804f 0x3dc06080c3018a)) (q (w 0x19242c582930202 0x9c036807300de 0x154c00885e30aea 0x1d9c3ad40278002) (w 0x217c14782730f66 0x1b4011802506fe 0x42a980730c92 0xd02015c0110bc6))) (q (q (w 0x1ecc23282db102a 0x1c8c42f828f04e6 0x8c1bf802b004a 0x178c039864900da) (w 0xae00085530022 0xd5c024c2c90cad 0x9a40ff4061804e 0xf042e583bd0c92)) (q (w 0x1a6c0d58451026a 0x13ec27f84b709ca 0xe0c42f828f0a0a 0xc6c0e3802500c2) (w 0x154c01186850056 0x18600885e30002 0x84c0d582a10c91 0xa3c28284fb096e)))) (q (q (q (w 0x941c1850b10be 0x1a14015831b038e 0x178c00085530046 0x603082490022) (w 0xd5c1af80070cad 0xf0a000c0270002 0x17e40d381450752 0x1a1c0e9850d08ce)) (q (w 0x1144218842f053e 0x132c259869b089e 0x182c06c866d098e 0x6940dd40238002) (w 0x8e00080230892 0x9c2013c1790359 0x1394311402b8412 0x1be13f80cc80c3))) (q (q (w 0x10bc02283ad0345 0x14542728355057e 0xbe204fc0cd09f6 0x1a6c25a8523001e) (w 0x2ce402849f001f 0x177c2f981c10311 0x1c6038827b0c0a 0x2ca05ac00f0d59)) (q (w 0x1e401340b380f2 0x31603c86ea804f 0x1a1a04fc313013d 0x3c206cc68d07e2) (w 0x3ac38740e38412 0xaba076c06504ee 0x127c14585230ea6 0x3ee15f86c703f2))))) (q (q (q (q (w 0x1ca40d086850626 0x92406f80ed0b7e 0x26444c40ed82ce 0x2ec0aa8553012e) (w 0x45c2fc86850b7e 0x3b40c282490342 0x26607380eb02ce 0x39c0758139009d)) (q (w 0x39e04b80ee809f 0x1e42fe804d0169 0x39c2a040b58b7e 0xc3c0078071093e) (w 0x16fc03c80b502f6 0x17f42ea814d00c6 0x26402785ed0bd6 0x92403140718492))) (q (q (w 0x5e403c80a080c7 0x2ec2f386850d8a 0x70c11040a1857e 0x3ec2ee831302f2) (w 0x31205ac0bb01d6 0x2d42eb86070626 0x31426e40a18142 0x16fc050817b061e)) (q (w 0x264027807100c6 0x1d1c343404f85d6 0xa342d640638c16 0x13e027804080e3) (w 0x37c01283fb00c5 0xc3c400404f809e 0xabc2d683870546 0x13c095406380e2)))) (q (q (q (w 0x1d3c34e844a809f 0x266217840b0782 0x2641f0853508e5 0x12f204cc42f0412) (w 0x842de8837061e 0xc3c010804c8143 0xc4c01085be809b 0x13c39140b5861e)) (q (w 0x31603c8146809f 0x3142bd40e78cd2 0x13a062c5611106 0x23c08d40ed88ca) (w 0x23e03280030b7a 0x28626e81c30141 0x149c22581db005d 0x10bc36984cf0626))) (q (q (w 0x68423286870412 0x16fc18981cd004a 0xbe124873d011e 0xbc01581a1000d) (w 0x23c2df831301be 0x1e05682490e7a 0x1ca400381a10cd9 0xcc17185ae800f)) (q (w 0x20cc2f6802104ee 0x119417a85fe805f 0x59c003804d029a 0x262019c0ad009e) (w 0x12840e185e90626 0x1c01980a10b7e 0x9240b380ad009e 0x99c2f4404d81da))))))) (q (q (q (q (q (q (w 0x1782077c3130056 0x3b402680ef01ce 0x2b401980a10b7e 0x13c0b380070492) (w 0xfec16040078e46 0x1c12040338c16 0x1c164804e800f 0xc148857c800f)) (q (w 0x1a1c0e7802a809b 0xfec1d885f90d0a 0x194012804d006a 0x24c1c3830f0492) (w 0x1cf402780ed102a 0xcc0b3800701d6 0xce02782c90e46 0xd9440a81b30125))) (q (q (w 0x15d2026c007009e 0x10bc26480b103ea 0x65c0bc810b01e2 0x12c0ec818b0732) (w 0x65a032c03301da 0xb4c232818b028e 0x19426e809702ba 0x1960198007009e)) (q (w 0x18a41a680af01c5 0x17b423286270bb2 0x134032824f049a 0xb240b98033009e) (w 0x16fa026c175009e 0x17f40a6802f0166 0xe1c26e830f0492 0x13c07688150126)))) (q (q (q (w 0x1c02682ab030a 0xb4c374402f8066 0x2c4376406582ba 0x16fc15780c504d2) (w 0x19401a83270522 0xbc0bc830f0096 0x2054049838709ba 0xaac0c2804f01da)) (q (w 0x12e0198007009a 0x6a40a384b3008d 0x12c04b815d05a6 0x61426e802f02f2) (w 0x3b402682ab000e 0xcc18440078066 0x1c0c3402f800e 0x5f40e182a4808f))) (q (q (w 0x12c0a380d88097 0x16fc0178079008e 0xcc124800701a2 0x13c16480ed009a) (w 0x262003c8610482 0x55c158402f8d62 0x444055403384b6 0x12e00884dc808f)) (q (w 0x1ac2026c1a10001 0x92c13782fb0126 0x9c09a814f04d2 0x201424f84b50a46) (w 0x1ca42df804b00f2 0x9e06f82c9009a 0x44013824901ad 0x1a6c3c040278592))))) (q (q (q (q (w 0x1eec3d2849f082e 0x13e0e38079100a 0xd02013c02702cd 0x1ecc38182db02a6) (w 0x1da032c0210e42 0x1c241d88069032a 0x1a1432b81790176 0x9400887290bf2)) (q (w 0x12c075873d0342 0x1a602680270e46 0x1de04b810f00f9 0x5a414e81c50245) (w 0x10643cf80db02ee 0x1a1c14b8219041e 0x1b0425f80bb0b4e 0x1e43628575093a))) (q (q (w 0x1a142fc85bf00ee 0xc2c31c40998cae 0x48403386b7052e 0x17e432b80410132) (w 0x1cf401283f50e52 0x68403485e30e46 0x9e0088027009a 0x59a026c04d0e51)) (q (w 0x9240a54027804e 0x16204cc01100d3 0x264391405984ea 0x59442e40ab804e) (w 0xf140f281a105ce 0x9e01387230156 0x142000c0010cc5 0xcac1c581410512)))) (q (q (q (w 0x11c041838d021a 0x214090807680a3 0xab43c24077821e 0xe341c5807101d2) (w 0x9c43040718106 0x3d2041c589004f 0xf140f2808582ca 0x7fc2a940ab8132)) (q (w 0x14403840ad8d0a 0x424021c04300e3 0x202409740838106 0x1ee03d80a48163) (w 0x15a052c2e70155 0x1ac2ba4027804e 0x195c2fc86850d0e 0x4c02883fb00ee))) (q (q (w 0x1c8c0138109004a 0x1ea028c167009a 0xec09381e300be 0x29c1fd809d10ba) (w 0xe342dc838b00fa 0x424021802500ce 0x10c16482e702ce 0x134013810900a2)) (q (w 0x29404140278e46 0x9e0268723004e 0x9c021c1190c41 0xd5436c40278096) (w 0x154c0db85748097 0x2b4058845080a3 0x17e2df80890aa6 0x15a035c0270481)))))) (q (q (q (q (q (w 0x195a02bc027000e 0x2842df804508ca 0x169c0d282490046 0x2d434287490082) (w 0x1c9c20085f90d0a 0x217c1fd828f07fe 0x1ee012806b004e 0x1a6c1f4812d00bd)) (q (w 0x132c11584b309ca 0x5ec028830f098e 0x4c06a8103023a 0xfec14780430bf2) (w 0x9403581c310be 0x21b4391807b00ae 0x6940344013804a 0x218402087230026))) (q (q (w 0x1d2405a802a8027 0xa3c39386870d0a 0x1ac06f802507f6 0x1464308013004e) (w 0x1d2405a806f0091 0x182c2fc86870d0a 0x941fd828f0e4e 0x218402880270026)) (q (w 0x24049802e80a3 0x1c8c43088150086 0x1a1c2fc80270c16 0x9dc03140098026) (w 0xa9c11540698592 0x1f3c1c5830f006a 0x24034805f020e 0x3e425984e50d36)))) (q (q (q (w 0x1a143a484c70996 0xa3c30580750b16 0x1c0d2802507f6 0x14440a8043004e) (w 0x1e391801310c2 0x1a1c02582490091 0x1c9c0a5860b0bf2 0x694013802507f6)) (q (w 0x218439180070026 0x70421681288013 0x17e42a988430412 0xfec39d874d0c16) (w 0xe1c1f08337004a 0x59420887fd00aa 0x1c1e28013004e 0x1e004872310c2))) (q (q (w 0x131c24a84e5002d 0x260e7823503ce 0x154a003c00709b9 0xd0c0e78575010e) (w 0x54343808b0056 0x119403583fb0bf2 0x21841618025016a 0x21b4001800700ae)) (q (w 0x6fc4004003804a 0x724032840900b6 0x9dc04a8837061a 0x154c03080bc8027) (w 0x30407e80ff00da 0x154a00bc03b0192 0x47c05f81310012 0xd5c1a88575002e))))) (q (q (q (q (w 0x4c2df8045057e 0xb0c12483a70556 0x1ac39180b500ae 0x169c3368861000e) (w 0xfec00186570c42 0x1c9c012886d004a 0x261648003804a 0x17e432b83cb0d0d)) (q (w 0x9c01280b50462 0xacc03682268027 0x4a00bc03b03d2 0x2184012804107f6) (w 0x1c9c43680090006 0xf437f4003804a 0x25400f82bb0e16 0x244017874c8013))) (q (q (w 0xaac0c2802508ca 0x1c8c06f806b10c2 0x73c03140138006 0x68a00fc277058e) (w 0xfec32b855300c2 0xcf413085ad04d2 0xc3c0ce801f0b7e 0x4c17580d502f6)) (q (w 0xaac391818500d6 0x21840018057004a 0x6041d987448027 0xabc01d811f0552) (w 0x1a1c0b0828b0562 0xfec32b82970aea 0x16e407c80dd0462 0x1c8c0c282c9102a)))) (q (q (q (w 0x9c00380130082 0x15c43080250556 0xe012886d0006 0x1e9c124803702e1) (w 0x1c013886102ca 0x172009c7230006 0x94407a87bd05ca 0x1c009886102ca)) (q (w 0x1eca001c7230006 0x1f0c02d4007812a 0x1e00480070492 0x1fa43d3816502e1) (w 0xe00181668013 0x11b4001401388ce 0xae0698002804f 0xa017c0cf0005))) (q (q (w 0x32c00140358186 0xee10b8002806f 0xa020c2030005 0x60c00140438596) (w 0x12e3cb80028093 0xa028c8250005 0x31c00140558436 0xfe01f800280af)) (q (w 0xa018c0310005 0x6c0014005800a 0x7600e80028037 0x1bca001c6f50005) (w 0x52c1fd860b0e92 0x35c2df80790e46 0x9443081670492 0x61fd800080b7))))))))) (q (q (q (q (q (w 0xfec1d8804f0d09 0x11c0498387061e 0x4c0a58001102a 0x59c12480d70b7e) (w 0x1c8c02d802510c2 0x195c4448574808f 0x12741fd87050d0e 0x11c0008077100a)) (q (w 0x92406b85bf00b6 0x21840b38013004a 0x9428180250b8a 0x77c09d801a8003) (w 0x6c0eb80848037 0xc3c01481d48037 0xf1400d845f0602 0x195c02c8649057e))) (q (q (w 0xfec0b38723004e 0x217c0008013004a 0xf7400f401b804a 0x3cc066806d0e4e) (w 0x149c29284a30a02 0x195c1e0830f0896 0x20dc13b8021085e 0x1a143058687011e)) (q (w 0x44009824910be 0xfec00d81670002 0x9ea00fc723004a 0x15d404b85530112) (w 0xafc04f84a50e4e 0x1a1c21780270cae 0x169c30586490026 0x6c1fd801f0d0a)))) (q (q (q (w 0x59c1558011004a 0x601285c50002 0xfa00dc0810059 0x2543e48799000e) (w 0x66c02040078152 0x59c05b8024803f 0x11401386568043 0x1d2434283130046)) (q (w 0x1c9c2f185a70296 0x842df824910be 0x10041fd83ff0e46 0x56402a4021804a) (w 0x28c30b81f1022a 0x144018803f0276 0x1f2407b8305003a 0x6940038095095e))) (q (q (w 0xc3c0f08666803b 0x22543438045013e 0x169c32486570026 0x7442f8727004e) (w 0xffc39180010042 0x59c012840107f6 0x760b380010036 0x401b802f0029)) (q (w 0xfec00e85b90043 0x8e0008167004a 0xe3a014c2790001 0x191c009800d0422) (w 0x19842b983570052 0x2bc01186550c12 0x7401080350056 0x59c01283ff07f6))))) (q (q (q (q (w 0x1b72006c04d0002 0x443e48003020a 0xe40708056803b 0x35c42f40218076) (w 0x8e0b38249004a 0x1a142658089001d 0x178c0a58073031a 0x1c8c42f860b0aa6)) (q (w 0x9401185bf07f6 0x1cec174400f8492 0x1401880d10c2e 0x25400387c90dfe) (w 0x1601380010492 0x94391800910bd 0x56400f40078492 0x8e409d861703e2))) (q (q (w 0x212c04580510372 0x5a004c00b0092 0x54044862309ca 0x182c2a986490d0a) (w 0x14003800907f6 0x40128167001e 0x9400d828e800b 0x18c2002c001000a)) (q (w 0x3dc03f81670006 0x94002804b020e 0x1e82002c00d0002 0x494093878903de) (w 0x234147800300ce 0x640848011004a 0x3400084e30efa 0x206414d87a08007)))) (q (q (q (w 0x2e2003c0110402 0x394003871504c6 0x3400081090026 0x1c04c8070800f) (w 0x924000800d0212 0x14c010802700fa 0x44001809b059a 0x138c3be80190212)) (q (w 0x18c2001c00d0002 0x12c11b828f003a 0x138c3be80190006 0x140068001004a) (w 0x940a5885e8007 0x18c2002c2490e46 0xbc01280050152 0x40018167006e))) (q (w 0xf42dc8032800b 0xbc01287230c62 0x59c0008003006e 0x602180050026) (w 0x93400040038496 0x59c00182ae8003 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h87 h95 h117 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u125 Z1492 125),(R u63 (R u55 Z2826 55) 63),Z4066⟩,⟨Z544,Z1795,(R Z3229 u128 128),(R Z4158 u117 117)⟩,⟨Z806,Z2205,Z3762,Z806⟩,⟨Z1265,(R u40 Z2446 40),Z3969,Z1265⟩⟩,⟨⟨(R u65 Z129 65),Z1540,(R u125 Z2944 125),(R Z4094 u117 117)⟩,⟨Z598,(R u98 Z1936 98),Z3465,Z598⟩,⟨(R u82 (R u65 Z866 65) 82),Z2253,Z3860,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z4000,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z1657 u95 95) u128 128),Z3013,Z4115⟩,⟨Z646,Z2077,Z3595,Z646⟩,⟨(R Z966 u87 87),Z2275,Z3924,(R Z966 u87 87)⟩,⟨Z1400,Z2647,(R Z4024 u87 87),Z1400⟩⟩,⟨⟨Z491,(R u98 Z1739 98),(R Z3123 u128 128),Z4135⟩,⟨Z718,(R u98 Z2152 98),Z3668,Z718⟩,⟨(R u82 Z1113 82),Z2356,Z3944,(R u82 Z1113 82)⟩,⟨Z1430,Z2753,Z4041,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1504,Z2898,Z4073⟩,⟨Z548,(R u98 Z1839 98),Z3328,Z4162⟩,⟨Z813,(R (R Z2219 u111 111) u123 123),Z3793,Z813⟩,⟨Z1282,(R (R Z2484 u111 111) u128 128),Z3975,Z1282⟩⟩,⟨⟨Z194,Z1546,(R u125 Z2957 125),Z4102⟩,⟨(R Z615 u68 68),(R u98 Z1949 98),Z3491,(R Z615 u68 68)⟩,⟨(R u82 Z906 82),Z2257,Z3866,(R u82 Z906 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u55 Z2601 55),(R Z4008 u117 117),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R u1 Z1669 1) 34),Z3071,(R Z4119 u117 117)⟩,⟨Z653,Z2102,Z3615,Z653⟩,⟨(R u18 (R u4 Z986 4) 18),(R (R Z2302 u47 47) u61 61),Z3929,(R u18 (R u4 Z986 4) 18)⟩,⟨Z1406,Z2680,(R Z4028 u87 87),Z1406⟩⟩,⟨⟨(R Z509 u66 66),Z1746,(R u127 (R u125 Z3162 125) 127),Z4140⟩,⟨Z722,(R u98 Z2160 98),Z3719,Z722⟩,⟨(R u55 Z1142 55),Z2362,Z3949,(R u55 Z1142 55)⟩,⟨Z1438,Z2793,Z4049,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1516,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4078⟩,⟨Z555,Z1880,Z3341,Z555⟩,⟨Z822,Z2224,Z3816,Z822⟩,⟨(R u18 Z1303 18),(R Z2537 u117 117),(R Z3982 u87 87),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2968,Z4107⟩,⟨Z621,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3561,Z621⟩,⟨(R u82 Z914 82),Z2265,Z3875,(R u82 Z914 82)⟩,⟨Z1370,Z2624,Z4016,Z1370⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3096 u59 59) u64 64),Z4124⟩,⟨Z659,Z2114,Z3620,Z659⟩,⟨(R u82 Z1007 82),Z2330,Z3934,(R u82 Z1007 82)⟩,⟨Z1420,Z2691,(R Z4032 u87 87),Z1420⟩⟩,⟨⟨Z519,Z1779,(R (R Z3198 u61 61) u64 64),Z4146⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2170,Z3735,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1229 u72 72) u87 87),Z2369,Z3954,(R (R Z1229 u72 72) u87 87)⟩,⟨Z1446,(R u63 (R u55 Z2808 55) 63),Z4054,Z1446⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1530,(R (R Z2933 u59 59) u61 61),Z4086⟩,⟨Z560,(R Z1903 u117 117),Z3458,Z560⟩,⟨(R u18 (R u1 Z840 1) 18),Z2236,Z3849,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3992,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1649,Z2995,Z4111⟩,⟨Z632,(R u40 (R u8 Z2026 8) 40),Z3582,Z632⟩,⟨Z951,Z2270,Z3919,Z951⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z4020 u87 87),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1732 98),(R (R Z3118 u123 123) u128 128),Z4129⟩,⟨(R Z694 u16 16),(R u34 Z2134 34),Z3639,(R Z694 u16 16)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2339,Z3939,(R (R Z1072 u87 87) u117 117)⟩,⟨Z1425,(R u55 Z2703 55),Z4037,Z1425⟩⟩,⟨⟨Z531,Z1790,(R u125 Z3210 125),(R Z4153 u117 117)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2193 u47 47) u59 59),Z3756,(R (R Z774 u95 95) u111 111)⟩,⟨Z1248,Z2375,Z3959,Z1248⟩,⟨(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2820 55) 63),(R Z4060 u117 117),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1494 u95 95),Z2859,Z4067⟩,⟨Z545,Z1796,Z3317,(R Z4159 u117 117)⟩,⟨Z807,Z2211,Z3763,Z807⟩,⟨Z1273,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3970,Z1273⟩⟩,⟨⟨(R u65 Z130 65),Z1541,(R u125 Z2945 125),Z4096⟩,⟨Z610,(R u98 Z1937 98),Z3467,Z610⟩,⟨(R u18 (R Z900 u2 2) 18),Z2254,Z3861,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z4004,(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),Z3015,Z4116⟩,⟨Z647,Z2088,Z3596,Z647⟩,⟨(R u18 Z972 18),(R (R Z2297 u47 47) u61 61),Z3925,(R u18 Z972 18)⟩,⟨Z1401,(R Z2670 u36 36),(R Z4025 u87 87),Z1401⟩⟩,⟨⟨Z492,(R u98 Z1740 98),(R u127 (R u125 Z3151 125) 127),(R Z4136 u117 117)⟩,⟨Z719,(R u98 Z2154 98),Z3697,Z719⟩,⟨(R u82 Z1114 82),Z2357,Z3945,(R u82 Z1114 82)⟩,⟨Z1432,Z2755,(R Z4045 u117 117),Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1507,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4074 u117 117)⟩,⟨Z550,Z1852,Z3333,Z4163⟩,⟨Z815,(R (R Z2221 u111 111) u123 123),Z3794,Z815⟩,⟨Z1286,(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z3976 u117 117),Z1286⟩⟩,⟨⟨(R u1 Z212 1),Z1551,(R Z2962 u123 123),Z4103⟩,⟨(R Z616 u68 68),Z1958,Z3496,(R Z616 u68 68)⟩,⟨(R u82 Z907 82),Z2258,Z3868,(R u82 Z907 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2604,Z4010,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1689 65) 98),(R (R Z3092 u59 59) u64 64),Z4120⟩,⟨Z656,Z2103,Z3616,Z656⟩,⟨(R u82 Z997 82),(R u125 Z2319 125),Z3930,(R u82 Z997 82)⟩,⟨Z1411,Z2681,(R (R Z4029 u87 87) u117 117),Z1411⟩⟩,⟨⟨(R Z510 u66 66),(R Z1769 u36 36),(R u127 (R u125 Z3163 125) 127),Z4142⟩,⟨Z724,(R u98 Z2161 98),Z3722,Z724⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2364,Z3950,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨Z1439,Z2794,Z4050,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1527,(R (R Z2911 u104 104) u128 128),Z4080⟩,⟨Z556,Z1882,Z3451,Z556⟩,⟨(R Z825 u72 72),Z2229,Z3823,(R Z825 u72 72)⟩,⟨(R u82 Z1316 82),(R Z2539 u117 117),Z3984,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2989,Z4108⟩,⟨Z622,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3572,Z622⟩,⟨(R u82 (R Z916 u66 66) 82),Z2266,Z3876,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1375,Z2630,(R Z4017 u87 87),Z1375⟩⟩,⟨⟨(R u65 Z446 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3111,Z4126⟩,⟨Z660,Z2115,Z3632,Z660⟩,⟨(R u82 Z1009 82),Z2331,(R Z3935 u117 117),(R u82 Z1009 82)⟩,⟨Z1421,Z2696,(R Z4033 u87 87),Z1421⟩⟩,⟨⟨Z522,Z1780,(R (R Z3199 u61 61) u64 64),Z4148⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z2174,Z3737,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1231 u72 72) u87 87),Z2370,Z3955,(R (R Z1231 u72 72) u87 87)⟩,⟨Z1464,(R u63 (R u55 Z2811 55) 63),Z4055,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1532,(R (R Z2935 u59 59) u61 61),Z4090⟩,⟨Z562,(R u40 (R u34 Z1906 34) 40),Z3460,Z562⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,Z3854,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3994,(R u82 Z1325 82)⟩⟩,⟨⟨Z341,(R (R Z1654 u95 95) u128 128),Z3003,Z4112⟩,⟨Z634,(R u40 (R u8 Z2031 8) 40),Z3585,Z634⟩,⟨Z952,Z2271,Z3921,Z952⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),(R Z4021 u87 87),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z4131⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z2145 98),Z3641,(R (R Z695 u6 6) u16 16)⟩,⟨(R u18 Z1083 18),Z2341,Z3940,(R u18 Z1083 18)⟩,⟨Z1426,(R u55 Z2704 55),Z4038,Z1426⟩⟩,⟨⟨Z539,Z1791,(R u125 Z3211 125),Z4154⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3758,(R (R Z775 u95 95) u111 111)⟩,⟨Z1259,Z2377,Z3960,Z1259⟩,⟨(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2821 55) 63),Z4061,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1500,(R u55 (R u40 Z2862 40) 55),Z4069⟩,⟨Z546,(R u98 Z1827 98),Z3318,(R Z4160 u117 117)⟩,⟨Z809,(R (R Z2217 u111 111) u123 123),Z3764,Z809⟩,⟨Z1274,Z2474,Z3971,Z1274⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1542,(R u125 Z2955 125),Z4098⟩,⟨(R Z612 u68 68),(R u98 Z1938 98),Z3488,(R Z612 u68 68)⟩,⟨(R u82 Z901 82),Z2255,Z3863,(R u82 Z901 82)⟩,⟨Z1341,(R u98 (R u82 Z2587 82) 98),Z4006,Z1341⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),Z3016,Z4117⟩,⟨Z648,Z2091,Z3613,Z648⟩,⟨(R u18 Z974 18),(R (R Z2299 u47 47) u61 61),Z3927,(R u18 Z974 18)⟩,⟨Z1403,Z2678,(R Z4026 u87 87),Z1403⟩⟩,⟨⟨Z497,(R u98 Z1742 98),(R u127 (R u125 Z3153 125) 127),Z4137⟩,⟨Z720,(R u98 Z2157 98),Z3716,Z720⟩,⟨(R u82 Z1115 82),Z2358,Z3946,(R u82 Z1115 82)⟩,⟨Z1433,Z2773,Z4046,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1509,(R (R Z2907 u119 119) u128 128),Z4075⟩,⟨Z551,Z1866,Z3337,Z4164⟩,⟨Z816,(R (R Z2222 u111 111) u123 123),Z3799,Z816⟩,⟨(R u18 Z1297 18),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3980,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1606,Z2965,Z4104⟩,⟨(R Z617 u68 68),Z1997,Z3536,(R Z617 u68 68)⟩,⟨(R u82 Z910 82),Z2261,Z3873,(R u82 Z910 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u55 Z2606 55),Z4012,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1692 65) 98),(R (R Z3093 u59 59) u64 64),Z4122⟩,⟨Z657,Z2106,Z3618,Z657⟩,⟨(R u82 Z998 82),(R Z2324 u111 111),Z3931,(R u82 Z998 82)⟩,⟨Z1412,Z2682,(R Z4030 u87 87),Z1412⟩⟩,⟨⟨Z512,Z1777,(R u127 (R u125 Z3166 125) 127),(R Z4143 u117 117)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z2163 98),Z3724,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1223,Z2367,Z3951,Z1223⟩,⟨Z1442,Z2795,Z4052,Z1442⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1528,Z2912,Z4082⟩,⟨Z557,Z1893,Z3452,Z557⟩,⟨(R Z829 u72 72),Z2230,Z3833,(R Z829 u72 72)⟩,⟨(R u82 Z1319 82),Z2541,Z3986,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2992,(R Z4109 u117 117)⟩,⟨Z628,(R (R Z2010 u111 111) u119 119),Z3575,Z628⟩,⟨Z917,Z2267,Z3879,Z917⟩,⟨Z1381,Z2636,(R Z4018 u87 87),Z1381⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1730 98),Z3113,Z4127⟩,⟨Z669,Z2116,Z3633,Z669⟩,⟨Z1032,Z2332,Z3936,Z1032⟩,⟨Z1423,Z2697,Z4034,Z1423⟩⟩,⟨⟨Z525,Z1781,(R (R Z3200 u61 61) u64 64),Z4150⟩,⟨Z755,(R (R Z2191 u47 47) u59 59),Z3739,Z755⟩,⟨Z1235,Z2371,(R Z3956 u117 117),Z1235⟩,⟨(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z4056,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1538,(R (R Z2938 u59 59) u61 61),Z4092⟩,⟨Z564,(R u34 Z1911 34),Z3462,Z564⟩,⟨(R u82 (R u65 Z862 65) 82),Z2250,Z3858,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3996,(R u82 Z1329 82)⟩⟩,⟨⟨Z344,(R (R Z1655 u95 95) u128 128),Z3004,Z4113⟩,⟨Z637,Z2064,Z3589,Z637⟩,⟨Z963,Z2273,(R Z3922 u87 87),Z963⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z4022 u87 87),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z455,(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),Z4132⟩,⟨Z703,(R u98 Z2148 98),Z3642,Z703⟩,⟨(R u18 Z1094 18),Z2343,Z3942,(R u18 Z1094 18)⟩,⟨Z1427,Z2706,Z4039,Z1427⟩⟩,⟨⟨Z542,Z1792,(R u125 Z3212 125),Z4156⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2196 u47 47) u59 59),Z3759,(R (R Z776 u95 95) u111 111)⟩,⟨Z1262,Z2380,(R Z3963 u87 87),Z1262⟩,⟨(R u125 Z1480 125),(R u63 (R u55 Z2823 55) 63),Z4063,(R u125 Z1480 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1503,(R u55 (R u40 Z2865 40) 55),Z4070⟩,⟨Z547,(R u98 Z1828 98),Z3327,(R Z4161 u117 117)⟩,⟨Z810,(R Z2218 u111 111),Z3774,Z810⟩,⟨Z1277,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3972,Z1277⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1545,(R u125 Z2956 125),Z4100⟩,⟨Z614,(R u98 Z1948 98),Z3489,Z614⟩,⟨(R u82 Z903 82),Z2256,Z3864,(R u82 Z903 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2594,(R Z4007 u117 117),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),Z3017,Z4118⟩,⟨Z650,Z2093,Z3614,Z650⟩,⟨(R u18 Z985 18),(R (R Z2300 u47 47) u61 61),Z3928,(R u18 Z985 18)⟩,⟨Z1404,Z2679,(R Z4027 u87 87),Z1404⟩⟩,⟨⟨Z498,(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3154 125) 127),Z4139⟩,⟨Z721,(R u98 Z2158 98),Z3718,Z721⟩,⟨(R u82 Z1120 82),Z2359,Z3948,(R u82 Z1120 82)⟩,⟨Z1437,Z2776,Z4048,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1510,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4077⟩,⟨Z554,Z1875,Z3339,Z4167⟩,⟨Z819,Z2223,Z3813,Z819⟩,⟨(R u18 Z1299 18),Z2511,(R Z3981 u87 87),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2966,Z4105⟩,⟨Z618,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3553,Z618⟩,⟨(R u82 Z912 82),Z2262,Z3874,(R u82 Z912 82)⟩,⟨Z1369,Z2623,Z4014,Z1369⟩⟩,⟨⟨(R u65 Z441 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3094 u59 59) u64 64),Z4123⟩,⟨Z658,Z2112,Z3619,Z658⟩,⟨(R u82 Z1000 82),Z2329,Z3933,(R u82 Z1000 82)⟩,⟨Z1413,Z2690,(R Z4031 u87 87),Z1413⟩⟩,⟨⟨Z518,Z1778,(R u125 (R Z3175 u117 117) 125),(R Z4144 u117 117)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2166,Z3733,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1226,Z2368,Z3952,Z1226⟩,⟨Z1444,(R Z2804 u117 117),Z4053,Z1444⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1529,Z2922,Z4084⟩,⟨Z558,(R Z1901 u117 117),Z3456,Z558⟩,⟨(R u18 (R u1 Z838 1) 18),Z2233,Z3841,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3988,(R u82 Z1322 82)⟩⟩,⟨⟨Z281,Z1643,Z2994,Z4110⟩,⟨Z630,(R u40 (R u8 Z2020 8) 40),Z3579,Z630⟩,⟨Z934,Z2268,Z3881,Z934⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4019 u87 87),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1731 98),Z3117,(R Z4128 u117 117)⟩,⟨Z670,(R u34 Z2126 34),Z3637,Z670⟩,⟨Z1038,Z2333,Z3938,Z1038⟩,⟨Z1424,Z2699,Z4035,Z1424⟩⟩,⟨⟨Z530,Z1789,(R (R Z3201 u61 61) u64 64),Z4152⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2192 u47 47),Z3741,(R (R Z773 u95 95) u111 111)⟩,⟨Z1236,Z2374,Z3957,Z1236⟩,⟨(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2817 55) 63),Z4058,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1539,(R u125 Z2943 125),(R Z4093 u117 117)⟩,⟨Z565,(R u40 (R u34 Z1916 34) 40),Z3463,Z565⟩,⟨(R u82 (R u65 Z864 65) 82),Z2252,Z3859,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3998,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z1656 u95 95) u128 128),Z3007,Z4114⟩,⟨Z645,Z2076,Z3591,Z645⟩,⟨(R Z964 u87 87),Z2274,Z3923,(R Z964 u87 87)⟩,⟨Z1394,(R (R Z2646 u119 119) u123 123),(R Z4023 u87 87),Z1394⟩⟩,⟨⟨Z488,(R u98 Z1737 98),(R (R Z3122 u123 123) u128 128),Z4134⟩,⟨Z716,(R u98 Z2151 98),Z3651,Z716⟩,⟨(R u82 Z1103 82),Z2345,(R Z3943 u87 87),(R u82 Z1103 82)⟩,⟨Z1429,(R u55 Z2716 55),Z4040,Z1429⟩⟩,⟨⟨Z543,Z1794,Z3221,Z4157⟩,⟨Z804,Z2200,Z3760,Z804⟩,⟨Z1264,Z2435,Z3965,Z1264⟩,⟨(R u125 Z1483 125),(R u63 (R u55 Z2824 55) 63),Z4064,(R u125 Z1483 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
