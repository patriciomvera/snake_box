import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 53328528793629) (lf 138554169589866) (lf 53328528793629) (lf 53328528793629)) (lf 127007486189767) (lf 1053968771944571042)) (node (node (lf 918828891648401546) (lf 138548666662936) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361732267) (lf 1504246261309063182) (lf 9298226494919463764140)) (node (node (lf 14161436819) (lf 16241680498) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 14832836821) (lf 66528306077785)) (node (node (lf 50029725442067) (lf 14362001475) (lf 50029725442067) (lf 50029725442067)) (lf 35738222026805) (lf 14698504347) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 88521357631641) (lf 14564270279) (lf 127008828350631)) (node (node (lf 113811198697611) (lf 128653330300956) (lf 113811198697611) (lf 113811198697611)) (lf 3288702989) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 30238650343447) (lf 15704899690) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 119311441748119) (lf 139104664527069)) (node (node (lf 120407060603027) (lf 136353267253326) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 123709890977949) (lf 3440961))) (node (node (node (lf 109961364447366) (lf 9664118800) (lf 109961364447366) (lf 109961364447366)) (lf 123708011454609) (lf 99739700883462732043010058) (lf 1925227)) (node (node (lf 114908697059465) (lf 10604027934) (lf 114908697059465) (lf 114908697059465)) (lf 97318524510351) (lf 8855446076609906966728) (lf 2007157)) (node (node (lf 963857191810515078) (lf 16107044918) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737953558581) (lf 103972048106303450790821912) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 128657491050586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808193998979228) (lf 9298167940976811278492) (lf 3342667))) (node (node (node (lf 13624270987) (lf 86871619387416) (lf 13624270987) (lf 13624270987)) (lf 1876141) (lf 7315529805) (lf 68726792478765)) (node (node (lf 1812111379) (lf 13825064995) (lf 1812111379) (lf 1812111379)) (lf 97318524526737) (lf 133605361377491) (lf 991347)) (node (node (lf 119307280490633) (lf 136351925076026) (lf 119307280490633) (lf 119307280490633)) (lf 136352328261812) (lf 9150593986187843240136) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 16107044965) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 680003) (lf 1585320401323098192) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 35736342749201) (lf 136355683172466) (lf 35736342749201) (lf 35736342749201)) (lf 127007486173319) (lf 860261)) (node (node (lf 17043571204103) (lf 11678220316) (lf 17043571204103) (lf 17043571204103)) (lf 102816082649227) (lf 936862535504150670) (lf 1657386792527921232)) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (lf 133603213615283) (lf 14832803989) (lf 136904835801273)) (node (node (lf 50029859659795) (lf 16241279043) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860085) (lf 53332555817037) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 106113677910169) (lf 14027399305) (lf 127008761233574)) (node (node (lf 7600842271574514024582) (lf 138548935098396) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686315) (lf 114912858316945) (lf 7852679219)) (node (node (lf 30238650327059) (lf 16912859260) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 14430134423) (lf 139104597410012)) (node (node (lf 102815008776339) (lf 14362124374) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138589) (lf 121510733389981) (lf 3547567))) (node (node (node (lf 1812062219) (lf 117657408552976) (lf 1812062219) (lf 1812062219)) (lf 8265006124671624741008) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 97317584773261) (lf 131951999451166) (lf 97317584773261) (lf 97317584773261)) (lf 792729753094504590) (lf 8855446076609906933904) (lf 139104933028083)) (node (node (lf 48932092846101) (lf 105565599039546) (lf 48932092846101) (lf 48932092846101)) (lf 66524279136281) (lf 136904298930391) (lf 3547567)) (node (node (lf 121506572230805) (lf 138553095848026) (lf 121506572230805) (lf 121506572230805)) (lf 35737953509409) (lf 1843359) (lf 3490127))) (node (node (node (lf 7453250302387237781643) (lf 102264782405656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338427527) (lf 14832738507) (lf 132507057873101)) (node (node (lf 3422773267) (lf 14630469667) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 1089990970954113170) (lf 942183)) (node (node (lf 119309428007049) (lf 117660629778496) (lf 119309428007049) (lf 119309428007049)) (lf 1414163272303001642) (lf 1558296054712647754) (lf 3440927)) (node (node (lf 17044242358287) (lf 16643981413) (lf 17044242358287) (lf 17044242358287)) (lf 1679561) (lf 1585320401054597152) (lf 3408225)))) (node (node (node (node (lf 89070240874630) (lf 3482023) (lf 89070240874630) (lf 89070240874630)) (lf 35736342732825) (lf 1646665) (lf 1941733)) (node (node (lf 43432789794823) (lf 10469531676) (lf 43432789794823) (lf 43432789794823)) (lf 6862972516324592599178) (lf 53331750412361) (lf 13577312604388730732592)) (node (node (lf 99516339626131) (lf 1425475) (lf 99516339626131) (lf 99516339626131)) (lf 1089970077883973778) (lf 5973401683) (lf 1121530463204868280)) (node (node (lf 50031738707987) (lf 119860592590926) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311925) (lf 68725718605853) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (lf 106113677893785) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 44532435656719) (lf 10603642910) (lf 44532435656719) (lf 44532435656719)) (lf 12685025453) (lf 132505178595473) (lf 134706483716275)) (node (node (lf 47832447049751) (lf 13825065014) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 53332287348821) (lf 1139544861982818492)) (node (node (lf 8043618172539944263826) (lf 131955757547606) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 139101174472861) (lf 139103322218701) (lf 3260741))) (node (node (node (lf 5033385995) (lf 15369109520) (lf 5033385995) (lf 5033385995)) (lf 1368227) (lf 1053962173398221003) (lf 129758144512202)) (node (node (lf 114910844690577) (lf 1425443) (lf 114910844690577) (lf 114910844690577)) (lf 1450033) (lf 63228026200147) (lf 139104664576181)) (node (node (lf 84122774184073) (lf 119859250413626) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023593) (lf 136903762043033) (lf 3326221)) (node (node (lf 121508719763613) (lf 128657893703776) (lf 121508719763613) (lf 121508719763613)) (lf 1441187618644951072) (lf 1761487) (lf 3277139))) (node (node (node (lf 95117487743115) (lf 119856968712216) (lf 95117487743115) (lf 95117487743115)) (lf 3288670247) (lf 15906513101) (lf 130307900154029)) (node (node (lf 10403094675) (lf 1876131) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 6241853525) (lf 843831)) (node (node (lf 7969822186296669536392) (lf 15369502784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 1558295504352788506) (lf 3178789)) (node (node (lf 1288046537603203086) (lf 128658296356966) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1876173) (lf 15101304993) (lf 3539297)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 53330676293661) (lf 5973352521) (lf 6913024071)) (node (node (lf 96216999387271) (lf 123155772080156) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 62127843434513) (lf 132506990739664)) (node (node (lf 954862087250813074) (lf 15033811040) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639445) (lf 5839151127) (lf 1711436585663037532)) (node (node (lf 87421711769747) (lf 126457662455886) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187757) (lf 53332555702301) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (lf 123708011454621) (lf 58829979639883) (lf 1117024664621465828)) (node (node (lf 88520417992845) (lf 113260301500446) (lf 88520417992845) (lf 88520417992845)) (lf 15906349229) (lf 132506252353737) (lf 134156727894194)) (node (node (lf 118207768879239) (lf 827446) (lf 118207768879239) (lf 118207768879239)) (lf 3825655831) (lf 66526426882073) (lf 3227907)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 9298023808194401697964) (lf 139103053652125) (lf 3211591))) (node (node (node (lf 11476770955) (lf 133050571571216) (lf 11476770955) (lf 11476770955)) (lf 10773348927599370633250) (lf 1679437) (lf 129207784521898)) (node (node (lf 7674638256168252850316) (lf 12482723875) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 102158438002440724053245970) (lf 136905641074869)) (node (node (lf 119309428007063) (lf 126456320278586) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 136904298930377) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115489988768) (lf 1843297) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 128653061865496) (lf 95118293082253) (lf 95118293082253)) (lf 10994520700901422022666) (lf 15906480269) (lf 139104127393965)) (node (node (lf 12013723795) (lf 15704809578) (lf 12013723795) (lf 12013723795)) (lf 1080969475564863632) (lf 14564368595) (lf 8121131097)) (node (node (lf 17044376608787) (lf 133053792796736) (lf 17044376608787) (lf 17044376608787)) (lf 103366643826842) (lf 121510733439179) (lf 3309861)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 56630151028807) (lf 1013430876934635680) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457387) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 18144022437905) (lf 133057014022256) (lf 18144022437905) (lf 18144022437905)) (lf 127008023060679) (lf 1089997568963535010)) (node (node (lf 918828892453707914) (lf 86871887822876) (lf 918828892453707914) (lf 918828892453707914)) (lf 102815948431499) (lf 1504246261309030414) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (lf 92487031301390908245950482) (lf 16443449557) (lf 136905641238745)) (node (node (lf 50029725442059) (lf 14630469699) (lf 50029725442059) (lf 50029725442059)) (lf 35738222026797) (lf 990912328639266970) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 88521357631633) (lf 15638012103) (lf 127558852821190)) (node (node (lf 96217938911367) (lf 131951865233436) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 62128917192721) (lf 1990771)) (node (node (lf 47830836387863) (lf 16107552880) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 14564384967) (lf 139104664527037)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 103916399599773) (lf 139103053766869) (lf 3473729))) (node (node (node (lf 1138699) (lf 102264245534736) (lf 1138699) (lf 1138699)) (lf 8264866511433774596240) (lf 99740291179273090748661770) (lf 59930564976683)) (node (node (lf 114909770817679) (lf 15369224222) (lf 114909770817679) (lf 114909770817679)) (lf 97318524477583) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 1253401) (lf 16241279030) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 136903762043093) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 131956025983066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1581121) (lf 1843419) (lf 3359055))) (node (node (node (lf 11476885643) (lf 10939990040) (lf 11476885643) (lf 11476885643)) (lf 1876149) (lf 5436448781) (lf 68727060930637)) (node (node (lf 5570207763) (lf 13825761358) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 133605092909203) (lf 991335)) (node (node (lf 119309428007061) (lf 138550948364346) (lf 119309428007061) (lf 119309428007061)) (lf 136351858458776) (lf 8265118743802991411352) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 16108003440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 811075) (lf 12986944727638820388896) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 53328528793617) (lf 138554706460786) (lf 53328528793617) (lf 53328528793617)) (lf 127008023044231) (lf 958565)) (node (node (lf 43431850270727) (lf 10469425180) (lf 43431850270727) (lf 43431850270727)) (lf 129205167055019) (lf 1712209) (lf 1657386792527921200)) (node (node (lf 10182981059645284720658) (lf 1425462) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602810945683) (lf 16443416725) (lf 136905574121688)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 68723570860077) (lf 68725987057755) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 106113677910161) (lf 15638143177) (lf 1908841)) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 132505178595529) (lf 64329148424243)) (node (node (lf 47830836371475) (lf 12482723894) (lf 47830836371475) (lf 47830836371475)) (lf 12416622741) (lf 14430036119) (lf 139104597409980)) (node (node (lf 102815008776331) (lf 15369683030) (lf 102815008776331) (lf 102815008776331)) (lf 139101174472885) (lf 139103053766813) (lf 3178821))) (node (node (node (lf 2885804043) (lf 119856431841296) (lf 2885804043) (lf 2885804043)) (lf 352291) (lf 129207314784459) (lf 1630361895557480490)) (node (node (lf 114910844559501) (lf 133051511095326) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688270) (lf 8855446076609772716176) (lf 136905641320661)) (node (node (lf 84626873552489231146975240) (lf 12482797626) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953542169) (lf 123709622509721) (lf 3383707)) (node (node (lf 121506572230797) (lf 15033213024) (lf 121506572230797) (lf 121506572230797)) (lf 1441187618913452080) (lf 1794263) (lf 3539279))) (node (node (node (lf 42333143965709) (lf 105563317338136) (lf 42333143965709) (lf 42333143965709)) (lf 95668720124038) (lf 15906480331) (lf 132507057873069)) (node (node (lf 5570256915) (lf 14631067738) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 5973385299) (lf 942167)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414163272303001626) (lf 12765561280206010400794) (lf 3473695)) (node (node (lf 1288047087694594070) (lf 16644874360) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1745097) (lf 12986944727638820388896) (lf 3473761)))) (node (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (lf 53328528777241) (lf 5436416071) (lf 2007269)) (node (node (lf 87420906365067) (lf 113260167282716) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 62127843434569) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 13825851470) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 5973401671) (lf 136904768684216)) (node (node (lf 50031738707979) (lf 123159127523406) (lf 50031738707979) (lf 50031738707979)) (lf 68723839311917) (lf 68725987057749) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 123705863938201) (lf 1663051) (lf 132506789404873)) (node (node (lf 44533509398541) (lf 102265185058846) (lf 44533509398541) (lf 44533509398541)) (lf 11879686285) (lf 132506252353741) (lf 134706483585203)) (node (node (lf 87421443301523) (lf 14362001462) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 53332287348809) (lf 3162371)) (node (node (lf 8043618172539944263818) (lf 133055269191766) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139100905971869) (lf 123709890863261) (lf 3293509))) (node (node (node (lf 5033517067) (lf 126453501706256) (lf 5033517067) (lf 5033517067)) (lf 1400995) (lf 981897982156300426) (lf 129758144512170)) (node (node (lf 6493974569610265067656) (lf 1425571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 63228026216531) (lf 134706483601589)) (node (node (lf 101715094462613) (lf 123157785346106) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 136904298930389) (lf 3457297)) (node (node (lf 121506572181645) (lf 131956428636256) (lf 121506572181645) (lf 121506572181645)) (lf 106115288670369) (lf 1761439) (lf 3293523))) (node (node (node (lf 112709673787531) (lf 123155503644696) (lf 112709673787531) (lf 112709673787531)) (lf 3825606697) (lf 14027432077) (lf 139104396091597)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 1080969475564880044) (lf 7852466261) (lf 712759)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 102816351084699) (lf 14832853203) (lf 3195173)) (node (node (lf 10805829775) (lf 131956831289446) (lf 10805829775) (lf 10805829775)) (lf 1876181) (lf 15101272273) (lf 3162467)))) (node (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (lf 53328528744465) (lf 7047159881) (lf 128108608643271)) (node (node (lf 96217938927759) (lf 10469810204) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 62128917192781) (lf 132506990739632)) (node (node (lf 954862087519248530) (lf 1425509) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 5839052823) (lf 1711436585663037500)) (node (node (lf 87421711769739) (lf 128656685744206) (lf 87421711769739) (lf 87421711769739)) (lf 106115557187741) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 9663963152) (lf 110511187370119) (lf 110511187370119)) (lf 106113677861009) (lf 50033081278475) (lf 1080992019110461640)) (node (node (lf 97316511015053) (lf 117658348077086) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 123709085524113) (lf 134156727763122)) (node (node (lf 711652314142883974) (lf 1876022) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691405335) (lf 53332287332377) (lf 3260675)) (node (node (lf 33537051025429) (lf 14630559834) (lf 33537051025429) (lf 33537051025429)) (lf 9298023808194401697948) (lf 9298167940976811344076) (lf 3342663))) (node (node (node (lf 13624254603) (lf 136349106503696) (lf 13624254603) (lf 13624254603)) (lf 1417379) (lf 5436448843) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 12483584058) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 133605092925651) (lf 139104664330421)) (node (node (lf 101715631349909) (lf 128655343566906) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 123709622395033) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 15435874405) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115221553312) (lf 53332555800657) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 10994736873683535806474) (lf 8707854109071898132620) (lf 9298240007368016167116)) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 14832804051) (lf 8121131065)) (node (node (lf 17044376608779) (lf 136352327729216) (lf 17044376608779) (lf 17044376608779)) (lf 103366643761306) (lf 121510733439131) (lf 3326245)) (node (node (lf 18144022470681) (lf 131957099724906) (lf 18144022470681) (lf 18144022470681)) (lf 56630687948871) (lf 1859683) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (lf 127007083520135) (lf 1089999767986790562)) (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 1504245711217672206) (lf 1974385)) (node (node (lf 29138736029715) (lf 16644333688) (lf 29138736029715) (lf 29138736029715)) (lf 92487031319405306755432466) (lf 14564368533) (lf 136905641238713)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 1810525) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 106113677910173) (lf 14564335817) (lf 127558852821158)) (node (node (lf 113811198697607) (lf 133051376877596) (lf 113811198697607) (lf 113811198697607)) (lf 7315365933) (lf 101553901283135817486237712) (lf 7852679267)) (node (node (lf 30238247673863) (lf 16241770610) (lf 30238247673863) (lf 30238247673863)) (lf 12148170901) (lf 14564384919) (lf 139104664395965)) (node (node (lf 120407060603019) (lf 119861129461846) (lf 120407060603019) (lf 120407060603019)) (lf 139100906021037) (lf 121510733455517) (lf 3506497))) (node (node (node (lf 1006739467) (lf 105562780467216) (lf 1006739467) (lf 1006739467)) (lf 8265006124671624773784) (lf 99740291233316286277107722) (lf 1630362445917470794)) (node (node (lf 97316510998665) (lf 126454441230366) (lf 97316510998665) (lf 97316510998665)) (lf 96218744414351) (lf 8855378520966094717072) (lf 68727597867061)) (node (node (lf 31337759301653) (lf 16643981366) (lf 31337759301653) (lf 31337759301653)) (lf 35737953558553) (lf 119311441764505) (lf 3482023)) (node (node (lf 121506840682651) (lf 133055537627226) (lf 121506840682651) (lf 121506840682651)) (lf 35738222010417) (lf 1843415) (lf 3408207))) (node (node (node (lf 13624369291) (lf 11678187544) (lf 13624369291) (lf 13624369291)) (lf 125356406571170) (lf 7315628109) (lf 68727060930605)) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 133605361344659) (lf 991319)) (node (node (lf 101715631349897) (lf 12885450816) (lf 101715631349897) (lf 101715631349897)) (lf 1531963) (lf 9150593986187708924056) (lf 3359007)) (node (node (lf 1302559) (lf 16241279077) (lf 1302559) (lf 1302559)) (lf 696393) (lf 1585320401323098144) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 963883583378350214) (lf 1876195)) (node (node (lf 43432789811215) (lf 102265050841116) (lf 43432789811215) (lf 43432789811215)) (lf 129204361715851) (lf 53331750412365) (lf 1657386792527724592)) (node (node (lf 86321931657363) (lf 12483674170) (lf 86321931657363) (lf 86321931657363)) (lf 133603213598867) (lf 9003002018649834406036) (lf 136905574121656)) (node (node (lf 50029859659787) (lf 16912449603) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860061) (lf 53332555816989) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454623) (lf 14564270217) (lf 66528037642281)) (node (node (lf 44531361898509) (lf 10940039198) (lf 44531361898509) (lf 44531361898509)) (lf 11611234445) (lf 114912858284177) (lf 7718199347)) (node (node (lf 30238650327047) (lf 12885426230) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 972895731106496662) (lf 139104597278908)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 106115557073053) (lf 139103322218709) (lf 3195205))) (node (node (node (lf 5033287691) (lf 123154966773776) (lf 5033287691) (lf 5033287691)) (lf 417827) (lf 129206509461643) (lf 130307900334251)) (node (node (lf 97317584773257) (lf 136350046027806) (lf 97317584773257) (lf 97317584773257)) (lf 96768768655502) (lf 1728595) (lf 136905641320629)) (node (node (lf 84628054252200188107210772) (lf 113262180548666) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023605) (lf 136903762043081) (lf 3211529)) (node (node (lf 121508719730843) (lf 15369764960) (lf 121508719730843) (lf 121508719730843)) (lf 1441187618913452064) (lf 1794255) (lf 3211601))) (node (node (node (lf 9887797121271134789642) (lf 113259898847256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 126455515504802) (lf 13758980237) (lf 139104127639757)) (node (node (lf 5570453523) (lf 15033172003) (lf 5570453523) (lf 5570453523)) (lf 132504104607917) (lf 7852433491) (lf 942135)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 1558296054712647706) (lf 3490079)) (node (node (lf 1288047087694594062) (lf 16912449637) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1876169) (lf 15101305049) (lf 3490145)))) (node (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (lf 35736342732817) (lf 5973286983) (lf 1892455)) (node (node (lf 96216999387275) (lf 117658213859356) (lf 96216999387275) (lf 96216999387275)) (lf 8633913990596238000266) (lf 62128917192783) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 14362722390) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 5973401623) (lf 2072701)) (node (node (lf 85231410240267290920763402) (lf 13825253454) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 68723839311901) (lf 53332555767837) (lf 3473723))) (node (node (node (lf 9740205152083120300038) (lf 83572547584016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677893777) (lf 50033081294923) (lf 136904835915977)) (node (node (lf 82209907356971112272592904) (lf 105563719991326) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906250925) (lf 123709085556881) (lf 133605898215603)) (node (node (lf 118207768879251) (lf 14630469686) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 66526963769431) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 136353804124246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139100905906333) (lf 139103322218653) (lf 3342661))) (node (node (node (lf 9597722763) (lf 128652524994576) (lf 9597722763) (lf 9597722763)) (lf 1466531) (lf 1053962173263995018) (lf 129758144315562)) (node (node (lf 7674566190327676371080) (lf 442403) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 50033618214931) (lf 139104933028053)) (node (node (lf 119307280507029) (lf 12483076154) (lf 119307280507029) (lf 119307280507029)) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3277077)) (node (node (lf 121508719730837) (lf 133055940280416) (lf 121508719730837) (lf 121508719730837)) (lf 106115490054320) (lf 1695903) (lf 3211609))) (node (node (node (lf 95118293049483) (lf 15369175064) (lf 95118293049483) (lf 95118293049483)) (lf 7046832169) (lf 15906611405) (lf 139104396091565)) (node (node (lf 14161191059) (lf 15436374118) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 5973385237) (lf 13798705061769037660214)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846779546229620890) (lf 14832853195) (lf 3227941)) (node (node (lf 10671579287) (lf 133056342933606) (lf 10671579287) (lf 10671579287)) (lf 125358554317000) (lf 15101272225) (lf 3195235)))) (node (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 53330676293657) (lf 5973286921) (lf 128108608643239)) (node (node (lf 113811198713999) (lf 15369207836) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 53331750395921) (lf 132506990543024)) (node (node (lf 1237015) (lf 1876142) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 14564384979) (lf 1711436585662906428)) (node (node (lf 102815008792731) (lf 131955220676686) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 10939924496) (lf 110511187435657) (lf 110511187435657)) (lf 123705863905425) (lf 58829174300683) (lf 1117020816129425608)) (node (node (lf 114908697059469) (lf 119857371365406) (lf 114908697059469) (lf 114908697059469)) (lf 8707709976289488486540) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 963857191877664914) (lf 15435874358) (lf 963857191877664914) (lf 963857191877664914)) (lf 11437233557518980268054) (lf 53332287234073) (lf 3293443)) (node (node (lf 51131384569883) (lf 15369715802) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3162443))) (node (node (node (lf 10403045515) (lf 138548129792016) (lf 10403045515) (lf 10403045515)) (lf 1482915) (lf 6241755211) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 12885426211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 133605361361107) (lf 9298262528114529304756)) (node (node (lf 119307817394325) (lf 131953878499386) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184537) (lf 136904298930329) (lf 3375389)) (node (node (lf 8117414157133615939732) (lf 15436914790) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 581699) (lf 53332555735073) (lf 3473755))) (node (node (node (lf 112711552868493) (lf 133051108442136) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 1695823) (lf 9298240007368016167084)) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 16443416787) (lf 8121032793)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (lf 102816283967642) (lf 14698569931) (lf 3162411)) (node (node (lf 18144022470673) (lf 133056611369066) (lf 18144022470673) (lf 18144022470673)) (lf 56630151012359) (lf 106994141352965631956762658) (lf 3342697))))) (node (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 127008023109831) (lf 827491)) (node (node (lf 17043571204107) (lf 10940022812) (lf 17043571204107) (lf 17043571204107)) (lf 129204227498123) (lf 14027448463) (lf 62129722499121)) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (lf 102816485367955) (lf 16443482325) (lf 136905641107641)) (node (node (lf 32437673615379) (lf 16107044931) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311931) (lf 53332555817045) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 15638077641) (lf 127558852591782)) (node (node (lf 7600770206283894702214) (lf 136349911810076) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7315234829) (lf 132505178595533) (lf 7852679251)) (node (node (lf 47832447000599) (lf 16644423800) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 14430134471) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 139103053766861) (lf 3522881))) (node (node (node (lf 5033271307) (lf 113259361976336) (lf 5033271307) (lf 5033271307)) (lf 8265006124671624773776) (lf 129206509478091) (lf 1630362445917470762)) (node (node (lf 114908697043081) (lf 128653464518686) (lf 114908697043081) (lf 114908697043081)) (lf 96768768688294) (lf 8855446076609906966672) (lf 112434528969722038816768052)) (node (node (lf 48932092846103) (lf 16912449590) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023607) (lf 123709622509769) (lf 3514795)) (node (node (lf 86322065875085) (lf 136354072559706) (lf 86322065875085) (lf 86322065875085)) (lf 35738221944865) (lf 1843407) (lf 3457359))) (node (node (node (lf 13624500363) (lf 10200989720) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 14027432139) (lf 139104396091627)) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 981902380739747986) (lf 991287)) (node (node (lf 119309428072601) (lf 113262583201856) (lf 119309428072601) (lf 119309428072601)) (lf 33539064422427) (lf 1794139) (lf 3408159)) (node (node (lf 18144022454287) (lf 16242221170) (lf 18144022454287) (lf 18144022454287)) (lf 11953940565911115726914) (lf 1585320401323032608) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 18143888220177) (lf 1035941177416278150) (lf 1908965)) (node (node (lf 43432789794827) (lf 105563585773596) (lf 43432789794827) (lf 43432789794827)) (lf 129205167022219) (lf 62127843434573) (lf 1657386792259289136)) (node (node (lf 99516071190675) (lf 12886327360) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 1761367) (lf 136905573990584)) (node (node (lf 50031738740763) (lf 117661569302606) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977629) (lf 68725718605909) (lf 3211577))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 88521223381137) (lf 15638012041) (lf 108807751456828358694338600)) (node (node (lf 26940249612303) (lf 11678236702) (lf 26940249612303) (lf 26940249612303)) (lf 15906218155) (lf 132506252353743) (lf 134706483716307)) (node (node (lf 47830836371463) (lf 548918) (lf 47830836371463) (lf 47830836371463)) (lf 12685058197) (lf 1777753) (lf 139104060407996)) (node (node (lf 8043492070650799079562) (lf 128657222615126) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139101174472877) (lf 123709890928797) (lf 3227973))) (node (node (node (lf 2885902347) (lf 9664503824) (lf 2885902347) (lf 2885902347)) (lf 811043) (lf 129207314768011) (lf 130307900137643)) (node (node (lf 114910844559497) (lf 138549069316126) (lf 114910844559497) (lf 114910844559497)) (lf 96218677297294) (lf 50033618231379) (lf 139104664576213)) (node (node (lf 88520954929301) (lf 117660227125306) (lf 88520954929301) (lf 88520954929301)) (lf 35737953443865) (lf 119311441666201) (lf 3326217)) (node (node (lf 121506840682645) (lf 126458870415456) (lf 121506840682645) (lf 121506840682645)) (lf 1441187618913386528) (lf 1794207) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 117657945423896) (lf 86321394720907) (lf 86321394720907)) (lf 126455045701766) (lf 14832771277) (lf 139104127639725)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 5704933397) (lf 843863)) (node (node (lf 7969822190145161576596) (lf 12885729344) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414162721943142426) (lf 1558296054712582170) (lf 3522847)) (node (node (lf 1288047087694561294) (lf 16913309820) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1745101) (lf 15101305041) (lf 3514795)))) (node (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (lf 53328528777233) (lf 7047028807) (lf 7047274567)) (node (node (lf 113809185431691) (lf 119857237147676) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 53331750412305) (lf 132506789224625)) (node (node (lf 810733705035423890) (lf 14631157850) (lf 810733705035423890) (lf 810733705035423890)) (lf 7852171315) (lf 5839151175) (lf 68726792364093)) (node (node (lf 85232590957988797898440714) (lf 15369617486) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115557187765) (lf 68725987057741) (lf 3506491))) (node (node (node (lf 9740205152083657170950) (lf 85771570872336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863938193) (lf 58829174317131) (lf 136905372803273)) (node (node (lf 82209907429036952849072136) (lf 10603749406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 132505178579089) (lf 134156727894226)) (node (node (lf 87421443301511) (lf 15033172022) (lf 87421443301511) (lf 87421443301511)) (lf 3825655859) (lf 53332287348761) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 138552827412566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7084401006900703232156) (lf 139103053717661) (lf 3162439))) (node (node (node (lf 10403029131) (lf 131951059927056) (lf 10403029131) (lf 10403029131)) (lf 1859747) (lf 1053962173398212746) (lf 1062978719843958954)) (node (node (lf 7674638247921714299016) (lf 1335350) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672337) (lf 63228026183699) (lf 139104933028021)) (node (node (lf 101715631349911) (lf 15369453626) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 136903762026649) (lf 3424537)) (node (node (lf 121508719730829) (lf 136354475212896) (lf 121508719730829) (lf 121508719730829)) (lf 106115490054304) (lf 1008926177661403294) (lf 3293529))) (node (node (node (lf 112711552835723) (lf 126454038577176) (lf 112711552835723) (lf 112711552835723)) (lf 1400875) (lf 14832738445) (lf 132507057627309)) (node (node (lf 10403111059) (lf 15704342563) (lf 10403111059) (lf 10403111059)) (lf 1080969475564880016) (lf 7852433429) (lf 2039929)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 103366643826858) (lf 14832853147) (lf 3260709)) (node (node (lf 720663361889681550) (lf 136354877866086) (lf 720663361889681550) (lf 720663361889681550)) (lf 1630279) (lf 15101206689) (lf 3309923)))) (node (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (lf 53330676293649) (lf 14027399367) (lf 128108608413863)) (node (node (lf 96217938911371) (lf 126454307012636) (lf 96217938911371) (lf 96217938911371)) (lf 4094042157) (lf 62128917192777) (lf 132506722107568)) (node (node (lf 17044108140563) (lf 15436464230) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 119311441748167) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 139103322218715) (lf 3408193))) (node (node (node (lf 109960827576454) (lf 11678122000) (lf 109960827576454) (lf 109960827576454)) (lf 123708011454617) (lf 58829979607051) (lf 1117024664621449416)) (node (node (lf 88520417992841) (lf 123155906297886) (lf 88520417992841) (lf 88520417992841)) (lf 97318524510375) (lf 132506252353681) (lf 133605831098546)) (node (node (lf 963857191877664902) (lf 15704342582) (lf 963857191877664902) (lf 963857191877664902)) (lf 1515577) (lf 66526963769369) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 126458467762266) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3244363))) (node (node (node (lf 11476787339) (lf 85772107743256) (lf 11476787339) (lf 11476787339)) (lf 1482925) (lf 7315497035) (lf 68726792478797)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 133604958691475) (lf 9298276040562678857908)) (node (node (lf 101715094446217) (lf 133053390143546) (lf 101715094446217) (lf 101715094446217)) (lf 105565532881048) (lf 136903761928345) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 15705350250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 614467) (lf 53332287299617) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664843) (lf 1504246261309063238) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 16241279011) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 14295916693) (lf 8120901689)) (node (node (lf 50029859676187) (lf 13825065027) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 14698569883) (lf 3244331)) (node (node (lf 35736342749213) (lf 136355146301546) (lf 35736342749213) (lf 35736342749213)) (lf 98531217821732469624815622) (lf 133606435250403) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283e41f82dd121d 0xfd2508c49508fd 0x1bbc4da4a13884a 0x1d964198764942b) (w 0x28660f58a178f3a 0xf3a50dc8330f39 0x14fc43d4a1d942e 0x7aa50fca0513a6)) (q (w 0x1d243d34a21831e 0x1e92511c3d10f4f 0x28963b683d10e8e 0xfd2513c5ff0c45) (w 0x8342f44a298a9e 0x28b63b287e69457 0x1f9c517c8330f21 0x1ecc3f287789463))) (q (q (w 0x284a519c3e704b2 0x20cc4054a3588ce 0x12a425683f4946f 0x12b623d83f48953) (w 0x225a3b7c7490edd 0x22ca51cc3cd070a 0x26b251dc8af0516 0x27da51ec6e30dca)) (q (w 0x7b250aca3d142a 0x28fe1068a3d831e 0x290649386e51229 0x290e37286f31289) (w 0x290c4da86e71265 0x1b8c373893c948b 0x251437889f6948f 0x82442649f7948e)))) (q (q (q (w 0xc340084a47841a 0x208c3c24a4984aa 0xc0e12c83030ee2 0x1b7a3c2c3870795) (w 0x11c434d4a4b865a 0xb8c34d4a4d8d3e 0x293e32d865d1386 0x294616580610ca9)) (q (w 0x294e14082e30cd6 0x2956103812103dd 0x1caa52bc321061d 0x1e7252cc2ab055e) (w 0x8cc4b64a5b945e 0x199c34c4a5d8462 0x29862a8871294bf 0x7ba531c6c90d75))) (q (q (w 0x258a532c3cf142e 0x992533c97d0736 0xe9c4a44a6986ae 0x1fa2533ca670762) (w 0x42535c8291056 0xcfc0ba4a6d91ce 0x29c63a5882694df 0x1e94539c7ef0fd9)) (q (w 0xf3c53bc5e714eb 0x1f1e40887c694f3 0x1e2a3e4c7ef0f91 0x28b42f347438e86) (w 0x20a4415879e8f17 0x29f641987d894f7 0x1d1c3cb4a7f8fce 0x2a0e41587929503))))) (q (q (q (q (w 0x2a043ef4a858ece 0x23ae47580109503 0x179a543ca7d104d 0x24240084a898fd2) (w 0x237e46f80109517 0x42477c8ef0021 0x20243bb48db91b6 0x42e08582590eaa)) (q (w 0xf5c1ed82b1077d 0x16c42d683f48eab 0x1cbc15a83d8951b 0x15145144a8f875e) (w 0x6cc00581b09453 0xfd447880108363 0x1e2641987888367 0xbec1b548f18f3a))) (q (q (w 0x184430987289523 0x268437389309527 0x2a5e07b8140952b 0x25a454cc6f31259) (w 0x2a7637988ba9537 0x235c0084a9f9162 0x2a8613f82ca91af 0xebc551c2df07b1)) (q (w 0x24cc1a389b4954b 0x1bcc4a34aa792d2 0x2aae2d383f49553 0x1db2556c82b1051) (w 0x1544387476d8e8e 0x22d453c88be955f 0x25b41a389d69563 0x20943b94ab3926e)))) (q (q (q (w 0x275a3c7c2590f1e 0x99255ac9a70dca 0xf9a473c9ab11ce 0x9541bb4ab78f56) (w 0x184c3954ab984a6 0x2ae45348abb8c22 0x27bc484826494d3 0x253c37289609213)) (q (w 0x22ec37288cc9573 0x152c2ae8a44957b 0x22c437388cc957f 0x9643a0877a9583) (w 0x1dee02e82ce8e83 0xdda561c6c90e1d 0x2b161cc83d50552 0x1834563c6130d71))) (q (q (w 0xde403183769593 0x2b3653a83ce9597 0x1952567c28b058d 0x1b9c4bd4ad18516) (w 0x1b9c4eb4ad3925a 0x1fb42f38ad5926e 0xb9c1ea47478e8e 0x2b6636486b895af)) (q (w 0x194a538ca710f85 0x20cc3e14adb8bfe 0x120c56fc7e715bb 0x2b8e41587da95c3) (w 0x281a572c5ff0d7d 0x15b2573c9f90c62 0x1b243854ae989a6 0x2bb63e3876a95d7)))))) (q (q (q (q (q (w 0x18c44d64aef8906 0xbb41ec4af19362 0x14240ea811a95e7 0x22a20eac0ef065e) (w 0x257a57ac387070a 0x7ba57bc8a5070a 0x1e3c1aa4a25944a 0x1dec1bd435593d2)) (q (w 0x234c008477b8512 0x14240e4811a8f1f 0x238c0084af981e2 0x2bee192811a91c7) (w 0x26e257ec5a903b5 0x1ada57fc89902fe 0xb2a580c60d0c26 0xb8c5264b038512))) (q (q (w 0x16e41da81e0949b 0x1bbc37489b2960b 0x23140be889e960f 0x184c3864b0992b2) (w 0x10ac34f4b0b8c1e 0x1d144074b0d884a 0x27642c889b8961f 0x18cc2184b119132)) (q (w 0xae432a4b138956 0xfbc2654b158556 0x20cc3ff44cb87d6 0x2c6612f8362962f) (w 0x1ffa58dc65b0d35 0x97c1b04b1d9436 0x2c8653d83cc963f 0x1a02591c329077d)))) (q (q (q (w 0xca41bc4b258c22 0x296c1b54b278642 0x1cca595c3cd1653 0xc3b88b2d9046) (w 0xb4434e4b2f84b2 0x2cce282811a9663 0xa59ac42d007d 0x191a399c7350e66)) (q (w 0x192239ac74b0ffe 0x2ab440647ff8ffe 0x1ffe3a587fe901b 0xa5259bc6c10e35) (w 0xd1c43f4b398552 0x296c1b64b3b868a 0x9b6128826c967b 0x1e6259fc4ab07e9))) (q (q (w 0x196c38f47498e92 0x95c30686028f33 0x2d0651788268c07 0x2d0e03180650cb1) (w 0x2d1602f80610cb1 0x1e8a3e1ca370f85 0x9dc16747458e8a 0x1d163a2880e946f)) (q (w 0x2aaa407c6670e51 0x20444014aab8b46 0x1e563258795168f 0x2d2639783310e51) (w 0x2d2e15582b10595 0xdaa5a6c3ab0e59 0x20ac4004b4f8602 0xdfc32d872e9003))))) (q (q (q (q (w 0x2d4e319869896a3 0x1f3e3d588230f9d 0x11043d588230f79 0xe7439647bd87ce) (w 0x283e507892296ab 0x25ea5abc65d0e3d 0x197434643498692 0x2d6e1c6888e96b3)) (q (w 0xbe25aec50107e9 0x18f434c4b5f84be 0x2d8615883b68c7b 0xfd25b1c55907e9) (w 0xcb436e4b6589f6 0xeda5b3c70b0e26 0x1b043854b698646 0xc841af4b6b8c56))) (q (q (w 0x2dbe31d870a96db 0xf62431c8630021 0x1c7a5b8c3db0652 0x1eaa3a5c74b104e) (w 0x2cb61f38003165a 0x2dce39283310dbd 0xfd25bac36307ad 0x184c5b34b778972)) (q (w 0x18ac3864b798e16 0x2df61cc837a96f7 0x2dfe1ed82b107ad 0x2e064d281851129) (w 0x1032300c60d0c01 0x2b342f24b838842 0x16fc1f785c0959b 0x170625185e88b7f)))) (q (q (q (w 0x1ada5c2c7ef1025 0x167c3964b878a0e 0x2e2e17282ca9713 0x2e360f58a2d0bc9) (w 0x1d9a5c7c12303d5 0x2a140f64b919056 0x2e4e1c3820906d6 0x2e5621a843b1659)) (q (w 0x2e5e213841f0c4d 0xdb25ccc5ff0d6d 0x5f45c78b9b950a 0xca415c8264973b) (w 0xf325cfc70f0e52 0x11d43404ba1872a 0x15a43a587d88d03 0x120456f85e08e97))) (q (q (w 0x19743224ba3892a 0x2e9e318869e974b 0xf5a5d4c5150bc9 0x2e443ed4bab8462) (w 0x63c2b78a210fb7 0x13542678b2c9723 0x156c2aa83f489ab 0x2d8e2a98b62975b)) (q (w 0x15ba5bbc4b316ed 0x1a025d7c43902fe 0x2ec634f8699056a 0x200e40188110fb9) (w 0x2ece21c864b0ad2 0x9a4008827f04c9 0x1a6c33b83f4976b 0xcc41bb4bb7961a))))))) (q (q (q (q (q (q (w 0x28b42f44bb9864e 0x125c5dec1ed1777 0x5f40f54bbf811a 0x36400c80409783) (w 0x162c2b74bc381ba 0x2f1e53f85e4978b 0x2e143f64bc98ada 0x18b416d868a8fdb)) (q (w 0x234c13586288c5b 0x24c11381f6970b 0x17a456f847e8127 0xc8433582649797) (w 0x247a5e6c70f16de 0x2eec0f54bcf8de2 0x2f3e5e7890a97a3 0x1b2c2a18bcd0d75))) (q (q (w 0x2f4e24a8688979b 0x2f325eac6f11215 0x248a5e6c6cb1732 0xec41eb4bd7892a) (w 0x2f34379891497b3 0x17925e6c8d3123a 0x1b9c4934bdb8fd2 0x103c2964bcd979a)) (q (w 0x2f365e6890a97bb 0x2f7e49386e71215 0xf9a5f0c3a71111 0x29ec38f47b58f6a) (w 0xe1c10e83cd17c7 0x1f9c24585e697cb 0x2fa6349870a97cf 0x179a5f5c28f1491)))) (q (q (q (w 0x28b40f54a319462 0x1fc43d38ba0945b 0x1e363d4878c97db 0x2fbe48a86ef123d) (w 0xdaa5f8c3210e1d 0x1fb42f04bf3871a 0x20a438f4bf58d12 0x8fc1eb48299056)) (q (w 0x2fe63e1868897ef 0x20fa5fdc52f0e25 0x2bc0fc82d101b2 0x12545fa40af810a) (w 0x1afc193826497fb 0x19c45e785ff0d6e 0x24744698bcd07ea 0x2ffe53f85e6979b))) (q (q (w 0x2192600c13103d5 0x208c3d54c03847a 0x9923d5c3e70fe6 0x13f436683f50ce2) (w 0x2ff2602c70f0fe7 0x174431189130c56 0x1bcc4854bfd8a4e 0x162c5fe8c07922a)) (q (w 0x2f3c2ff8bcd0cb6 0x2f342708c0697fb 0x13ec5cf872c9813 0x19b436483f509f2) (w 0x114c002840c973f 0x30362e28c069817 0x19c41fa84db180d 0x1fcc35c832104ca))))) (q (q (q (q (w 0x24645fe852f180a 0x245c5cf8929181a 0x2f3448e88d31812 0x1fce4918bcf0bfe) (w 0x1c623d7c7af07cd 0x1be45cfc689101a 0xac2064bfd8dfa 0x30263118c058c4a)) (q (w 0x2902607c63f0c45 0x1fcc6078bcd0a4e 0x1fce48e8bcf0bfe 0x2904608c6310e15) (w 0xfd426d84f909fa 0x2f3448e87f30cd2 0x1b2439447f3979e 0x304e01c80d4979b))) (q (q (w 0x15ba60ac6c10e39 0x1ecc1f34c17831e 0x1afc19386de8f67 0x2b7c2f34c198d6e) (w 0x82c60dc08d0902 0x2fc435d4c1d892e 0x5fc5f0890c97e3 0x1f3c1f34be1831e)) (q (w 0x2b8657085e88f9f 0x1f623efc7ef0fbd 0x168c39447d99436 0x286e5f685e48b47) (w 0x194c328806708a5 0x162c394892897db 0xe6c1bc4c1f8b0a 0x2a343944c21833a)))) (q (q (q (w 0x19c2e184529847 0xdc41558290984b 0xfbc2e38c24984f 0x18c46018a0e984b) (w 0x1e743b383cf171e 0x1e443c988331056 0x243c0c7838706de 0xa140fc83d5121a)) (q (w 0x1c1413285f90552 0x245460488af0e06 0x24a460c85c50b92 0x111c23389170e5e) (w 0x30941fa844b08d2 0xc9c17d8277123a 0x19440338c270d6e 0x2f3c56d85ff0d7e))) (q (q (w 0x29023c8c8d30fe6 0x1b2c03384530b96 0x29023c9c6b707de 0x2b6c36587930ba2) (w 0x1fcc2ff86510d6e 0x2d0438e4793979e 0x2434487838706d2 0x994154828507aa)) (q (w 0x9dc48e88d30e0a 0x20ce19382fb0d82 0x188c312802b04d5 0x24a460c858b1066) (w 0x19c61386b70e5e 0x24644698adb0d7e 0x112c48b84690f22 0x194448e879307ea)))))) (q (q (q (q (q (w 0x1e465e787f30bfe 0x7b23c9c6310d31 0x2bbc0f64833811a 0x19422948d3811a) (w 0x283e0798afa921b 0x9aa300c2570c01 0x184c36e426b84a2 0x181612b86048dbb)) (q (w 0xa42188c2550621 0x94c14a429184a6 0xa4e1298292852b 0xc3a137c25104dd) (w 0x184c525430f84aa 0x1b7e30986de9483 0x18e233fc6110cfd 0x183c31d46398c1e))) (q (q (w 0x18fe307863e8c77 0x19ea341c6110d05 0x184433e467b8c22 0x292e12a8a568cfb) (w 0x2dca52bc2531671 0x92c13d4aef8a0e 0xffe1ee83fe84f7 0x110a222c3df0889)) (q (w 0xf7c220444387be 0x18be304862e8883 0xc12363c60b0d8d 0xf8426c4305849a) (w 0x9e6125827889b3 0x2c122fec24f0bf9 0x10045894afb80fe 0xc0e1268302960b)))) (q (q (q (w 0x2ed21aac90306a9 0xf7c5ca4b1384a6 0x13561f084d49673 0xa5a0c2031441) (w 0x1cfc001473d8e7a 0x1cde39b80028e7f 0xa39cc7390005 0x1dc412c40038e76)) (q (w 0x1dc63b982588e77 0x9623b9c77504b1 0x1de412c47758eee 0x1dde3d683e684b3) (w 0x1bd21f3c7b107cd 0x20ac3af46f5903e 0x1d5e41087568ebf 0x1d823a9c8110ea5))) (q (q (w 0x1ea43ac47618fde 0x1d8e3d487628eb3 0x1df23bcc8230f6d 0x20943fa477d9046) (w 0x1cde41287368f53 0x1dda3b8c8250ee1 0x207439c4777904a 0x1dce40e87728e73)) (q (w 0xa3d6c81d0f5d 0x20243ba40039012 0xf9e40483e68eeb 0x1f5a3d7c7e50fa5) (w 0x1f9439e47b18fca 0x1ece3f287b28e7b 0x1d423a7c79b0e9d 0x1e6c3c147518f36))))) (q (q (q (q (w 0x1cfe3cd873e8f07 0x42128c2510021 0x95c008425d84ba 0x94e129801084af) (w 0x4212ac2550021 0x22b4008425b84b6 0x1ede47a80108f37 0x423e9c9010021)) (q (w 0x221c00847d791fa 0x1fbe48280108fcb 0x423fac8f90021 0x241324011907a) (w 0x3600682648013 0x17f2007c00f04c9 0x1812132c60707c6 0x184c57743e38c1a))) (q (q (w 0x18161ce8a688bfb 0x2efa303c1fb1739 0x102c27348098416 0x1f12408c10104aa) (w 0x2a0c1b5481d95c6 0x20860c28bf2903f 0x208e40a876f1681 0x2096006800904a9)) (q (w 0x1a72415c3850799 0x1064519483d88ea 0xd9e1b38648910f 0x22b61e787450d19) (w 0x1e1a47ac7db03d9 0x207c3b347878e7a 0x23f627d8b8691f3 0x240635c84fd0d7d)))) (q (q (q (w 0x2c92482caed03d9 0x29a634c869f056a 0x2bbe39682b90cfd 0x7bc097812b0e7d) (w 0x2dce1c987408257 0x15ba097c12f09a9 0x16440c2871f150e 0x1b2c60844d5871a)) (q (w 0x2e561d683d8970f 0x2e761c38745079d 0x1a325dac591175d 0x17ec3224bbf961e) (w 0xf3a601cb1717e7 0x3ec2734be397c6 0x309e2fd8ba4984b 0x1aea614c10109cd))) (q (q (w 0x203438d4c2b8dbe 0x200e4018570985b 0x1e3a617c2d1079d 0x1e3e006800f0012) (w 0xbec618c4cd0d75 0x241648284809867 0x1c0da4c35811a 0x23424c8904836b)) (q (w 0x30e604281ec986f 0x5fc5c74c3b8eca 0x30fe3188bb0987b 0x1a7c32d82d117c5) (w 0x1cba5f1c6310d32 0x154c5c34c41873a 0x3116556871c9887 0x11fa623c4d71671)))))))) (q (q (q (q (q (q (q (w 0x197421c871914e2 0x3116622876694e3 0x1d2e32e84390e95 0x312648e83590f1d) (w 0x15b2625c7db0ad9 0x1aae38e88210d56 0x11fa626c6ed1215 0x2492627c6890f86)) (q (w 0xe9c3964c4d989a 0x1964157868298a3 0x315632d868898a7 0x1a3a62bc02304a1) (w 0x19743444c5985a2 0x31763a4882098b7 0x1ca262fc17703d5 0x318636a8aef95de))) (q (q (w 0x3022631c6d50e51 0x1b043874c658c62 0x6143554c67867e 0x1d1434746ab8b22) (w 0x16442b64c6987a2 0xcc43974c6b82fe 0x77c078811898db 0x174c4574c6f83c6)) (q (w 0x2fb4234865098e3 0x2fce32d8bf298e7 0xed43c7c91d0f1d 0x307c39786d118eb) (w 0x163444485850ce6 0x31e610c8acc98ef 0x15a23e7c7cf09b1 0x5c1ff4c7b8872)))) (q (q (q (w 0x31fe53985e098fb 0x32062db85b907e9 0x5fc5f088890e5e 0x10cc2b44be1923a) (w 0x1e442ff84cd0ca2 0x321621c8bca9907 0x303a643c21d0799 0x197438c4c898a4e)) (q (w 0x100c31986229917 0x323e266856c991b 0xbc41ec4c9182ee 0x325620186229927) (w 0x136264bc5ff1919 0x109c34d4c9981d6 0x1ebc3fb4c9b8d3a 0x1914075826509b2))) (q (q (w 0x29f458b8bc50ad2 0x243a3d7c719104e 0x327616882f107a2 0x32665e28c990ad1) (w 0x31f62408c7d08fd 0x125c34e8c9d107d 0x1f1c63e848b0bbe 0x32643f087dd0f4e)) (q (w 0x1ddc1f387b90fa2 0x244448d87af0cbe 0xbc434f43e78872 0x246e2ff8c188bbf) (w 0x1ee426c83e518f9 0x3ac00187370fa2 0x15bc2b48049002e 0x2b7453e847f0902))))) (q (q (q (q (w 0x19421f2c5e10fce 0x136c35b4c998bfe 0x1b4435c4c9d8d9e 0x328611a83d8993f) (w 0x16763d687e30b39 0x1f8e334844b0ca1 0x1ff2651c00107fd 0x29ac2f24ca58e82)) (q (w 0x1792654c71d194f 0x1a0a655c3cd14ea 0x19643f982af07d2 0x1892656c5ff1932) (w 0xdea657c6290846 0xe1463c4cb1873a 0x32d619886de9967 0x17fc64c846917d9))) (q (q (w 0xdec1918310996f 0x1e2c0f54cb986fa 0x32f618486b89977 0xdea65fc6af0e55) (w 0xa3e1478cc18346 0x139a65fccbf17d9 0x1a0a661c4530016 0x331632c8651050a)) (q (w 0xf5c0b981d502e9 0x331e142837a83ab 0x29a2664c6630d11 0x31aa665c3e90c66) (w 0x180a666c76715c6 0x199c52f8bed0c66 0x5d4077811a999f 0x2bb42404cd182e6)))) (q (q (q (w 0x312e62581ea95db 0x2d9a40dc7411035 0xb4458d4cd387d6 0x335619f83cc9637) (w 0x16962d485a507e9 0xcfc66bc6c10e19 0x1e9c55683cd0e3a 0x122c2f387f10fd2)) (q (w 0x1dfc13d4be397c6 0x18c45f14cd98ee6 0x12043e1868c97c7 0x179c535871e99b7) (w 0x9aa66ec59b071a 0x19cc3944cdf8056 0x189466f862299c3 0x338e297870e99bf))) (q (q (w 0x1c32672c33f07a1 0x19a43284ce7867e 0x33ae31b83f499d3 0x33b62a6854307e9) (w 0x3252677c6350c45 0x10846044c958c6a 0x1e9c6724cf18c46 0x157c2ab83f499cb)) (q (w 0x33d61ae83da99e7 0x284a67bc50716cd 0x1cba509c50108de 0x1c4a67cc66f162a) (w 0xe1c1e64cfb86ba 0x33fe1c383ce99fb 0x340633783a50e5d 0x340e36b83a10e59)))))) (q (q (q (q (q (w 0xddc1bd80fd0621 0xfac2138b668623 0x1cec3be82789a0b 0x342631586229a0f) (w 0x2c3c38c8b6b0d11 0x2dae3f48aad0fd6 0x1cba685c3310db9 0x343e3378d0d876a)) (q (w 0x297a5cecb9d0d1d 0x2dac2f34d1196ee 0x31d61d98c749a27 0x15bc2e98be1115d) (w 0x311e2688c4697c3 0x15ba68ac3871599 0x1fa42f04d1794fe 0x320c4918ae3092a))) (q (q (w 0x245268cc7f30c62 0x346448f86ef0a3a 0x33c428f87909a33 0x147e51385ff0842) (w 0x120434780af0bcd 0x119c3e38b0f0fd2 0x2fb43ee8ae308da 0x1fcc64184950866)) (q (w 0x18c431a8923195a 0x162c2b3847d0bfe 0x1a72057c62b1252 0x2bc5e74c838916) (w 0x1c72057cbdf189a 0x17fc66f4b219642 0x2bc48586f1123e 0x172c60340af989a)))) (q (q (q (w 0x24640578cad922e 0x1fcc60f8d18815f 0x1e46297842b0f22 0x11f43c8851f179d) (w 0x32dc5e6451f8d92 0x1c2c5e786350fe6 0x246423e85670a3e 0x2aac5e6451f8d92)) (q (w 0x307e48e87f30f23 0x10ac2a68a2717dd 0x18d45f74d198842 0x307c68c870b0b96) (w 0x2bc364851f122e 0x2f5a057cbdf189a 0x244448f83e50c62 0x19745fa451f91a2))) (q (q (w 0x2f5428f4bd7892a 0x10e462686a30a1e 0x2f7c490852f0b16 0x2fd43188bee97eb) (w 0x2f7c3158bd71246 0x2fbe2c5852f1242 0x1b343f88ce50e19 0xbbc10e878f0bca)) (q (w 0x177c34f890f05a2 0x125424b8923107e 0x234448883e50916 0x2fd65ef8c4d0d46) (w 0x2f7c2a8886517aa 0x10e4297858b0a1e 0x19dc17786a0983f 0x2fbc60f892099cb))))) (q (q (q (q (w 0x307e1c38be297df 0x301a68cc4251995 0x2464057892917de 0x1cb463a888897df) (w 0x147c68dc5850b1a 0x180428e86b68a3f 0x29d42f44d1d8c2a 0x1254487821d079a)) (q (w 0x2224491837f0762 0x16142c68c770e5a 0x147c3868bf5067e 0x33b42a888651a3a) (w 0x10e4351891d0a1e 0x2f7c364852f1242 0xae4396451f989a 0x2fbc28f8c0697eb))) (q (q (w 0x31c228fc0af1232 0x29f4240856f03ce 0x1a242f3880b15ba 0x10e424a865d16d6) (w 0x18c45e741e78b16 0x2f7c0f38bcf9246 0x179a5f7c62b1242 0x13ac2b44c718fda)) (q (w 0x178441387af14fa 0x29c45b587190c2e 0x10e424a865d03ce 0x1e3a0f3c50f0b16) (w 0x122c53486990cee 0x1a8c468891107ca 0x162c4908439189a 0x196c1f343e59252)))) (q (q (q (w 0x1a8c29e853b0f5e 0xf9e2c58439189a 0x2c5c1e88b1b0c89 0x1ebe3f887e70f4e) (w 0x125c5348ce5107d 0x8343d785e70916 0x243c2fd85d3115e 0x21941ae8cdf0f1e)) (q (w 0x10e448f83e507ce 0xcfc366850f0b16 0x1b040f389230e26 0x24844948bef0e16) (w 0x2f545ef8c4d0d46 0x31545f041e7980e 0x1f9c3f58a7d161e 0x86448743e5892a))) (q (q (w 0x31d43c78889075e 0x300c47e43e78652 0x11d434483f51016 0xf9c396872b0cb6) (w 0x247c31a83e50bce 0x247424a890b0de2 0x1c2c315870f0872 0x2f3c5ef8c4d0d92)) (q (w 0x79c364870b1242 0x346c6038bdf189a 0x313428f81e70d92 0x2be057891917be) (w 0x32b20f3c12103d5 0x1eac13240af815e 0xf9e0d281da87cb 0x1aea28fc49518b5))))))) (q (q (q (q (q (q (w 0x1a723d5c6cd0612 0x1e406947af88de 0x21961588376907f 0x2f3439583a70b79) (w 0x19d439548898d92 0xfd43398bcc91a3 0x1adc61486b8921f 0x2be60680ae9223)) (q (w 0x1aaa48ec39907a9 0x19a41fa46ab871a 0x248e2038622923f 0xa423dec0530f79) (w 0x9c45194929855e 0x29a636c870e84e3 0xfd2538c66f0e55 0x318c1fa4b1b98c2))) (q (q (w 0x3e41bc4bcf9556 0x2f7e3f6868c97ab 0x16f25f0c44719d1 0xb6c3a04bef87d6) (w 0x4c40f74c0385aa 0x30a618a8302981b 0x1a2a626c4df07e9 0x1c341ea862b05a2)) (q (w 0x1ecc40c86c698ab 0x31863b78a2098b7 0x316a40dc81b0d8d 0x1ada18fc31f09e6) (w 0x31d626d8c638d96 0xc7e38f831f0e31 0x2cfa63bc4f90ac5 0x3e45254b3f894e)))) (q (q (q (w 0x288e51187f0995b 0xf62672c323061d 0xc341be4ce9844a 0x15bc3ed81f09a37) (w 0xc2c35d4d1d831e 0x2d962348b649a3f 0x2bc48985d1180d 0x301e31a870a815f)) (q (w 0x348634487ed0bd1 0x303a691c5350bd1 0x33ba692c6230856 0x1fb43474cef8802) (w 0x34a652483789a4f 0x1c3a695ca8106d9 0x4845c84d2d8dae 0x1e3c36b870c9a5f))) (q (q (w 0x1c2a698c2ed1892 0x1b443964d339426 0x34de3e488049a6b 0x19cc39487030d31) (w 0x34ee15a872a9a73 0x17062518bdf0b81 0x303a5efc1850ad9 0x9a43004d3d8bfe)) (q (w 0x345269fc28b059a 0x38c0854d158b16 0xa840a484f50632 0x70c0e0856d04e6) (w 0x1d8c53e83cd079e 0xe143f887e70f4e 0x5260cc88d68217 0x2b3250dc59b1435))))) (q (q (q (q (w 0x25126a0c3950b36 0x2b742414d4386a6 0x33fa6a2c3f70f3a 0x94a6a3c58b14ee) (w 0x17fc32c4d49804e 0x35361c6871e9a97 0x5226a7c2770595 0x1d145ac41498336)) (q (w 0x14fc1a98caa9aa3 0x61c0c5873e86a7 0xf3418d871c9aa7 0x2cf467f4d558722) (w 0x2741654d57870e 0x179c53f856a9ab3 0x16cc2d783f48ad7 0x35762c68cb29ab7))) (q (q (w 0x357e1c0834b0799 0xdec6b0c32306f9 0x3c00688d69ac7 0xe7c1bd4d659276) (w 0x35a617382c69acf 0x35926b5c58d1791 0x17ec6844d658012 0x140c27c86b69a13)) (q (w 0x35be04c82cc9adb 0xdea6b8c2e90595 0x345c2f04d738516 0x17fc6b64d75831e) (w 0x187434b82cc9aef 0x35ee17182ca9af3 0xb3a6bec4f909cd 0xc8c3964d7f84de)))) (q (q (q (w 0xb3452b82ce9b03 0x36160fc83d89b07 0x15a2612c4f91849 0x36262f28d8794fe) (w 0x114a6c5c30906ed 0x363632c865308d6 0x35926c7cadf0901 0xd5c1eb4d659276)) (q (w 0x2e526c9c3a91b23 0xb944854b9585d6 0x365e18683789b2b 0xe9c6ccc19f03b9) (w 0x36761d483d69b37 0x367e1d683a91ac9 0x78a088c1111b31 0x2f0a6ccc1df01e2))) (q (q (w 0x1cba6d0c0dd085e 0x314a6d1c2b1056a 0xfd2629cc990bfe 0x35dc6788da58856) (w 0x1b3435c4da78bfe 0x1c0438c4da98612 0x36ae11583da8e03 0x36b61cc83971ac9)) (q (w 0x36be1bd80fd06ed 0x18f26d8c2b10d39 0xadc0404db388ea 0x35926dac1db03ba) (w 0x5fc0f64db786ae 0x2acc2a888729b73 0x85c4414ab3868a 0x33de67b870a9b77)))))) (q (q (q (q (q (w 0xf026dec63b16cd 0x9526dfc2b10646 0xc9c1874dc181f2 0x360a6e1c6bf0d6e) (w 0x1c3a6e2c2cf00c6 0xa2465c4dc799da 0xb746a88cfe9973 0xe1c1bc894e9aa3)) (q (w 0x9441674dc986fe 0xabc34d4dcb84a6 0xe1410a83ce9b9b 0x2ace55989369b9f) (w 0x24a632c89290ca1 0x17ae5ac87ed0bd5 0x1cb439584750b79 0x1b04616868a9ba3))) (q (q (w 0x30b6389870f0c56 0x1c2a6e9cb0b13d5 0x27726eac6c10a5e 0x248e306860f1246) (w 0x375e01180250c51 0x18926eccb0d07e9 0xe241b44ddb8c62 0x19e43974ddd85fa)) (q (w 0x247e586891e9bbf 0x1a626f0c2bd0019 0x36943864de38c6e 0x36961878a4b04c6) (w 0xc8c32b8371061d 0x19b4394872b08d2 0x15e41b886569bcb 0x1cb22bcc7290e56)))) (q (q (q (w 0x15f432c83710ae6 0x10ac488870d1496 0x4046f283f519da 0x35b436486b90d6e) (w 0x22242a5835e9bcf 0x1cac2bc839d1222 0x98c3088dd3061e 0x379437b8d6d1bce)) (q (w 0x1b2435c86b70202 0x19bc1d2872a8af3 0xc8430788251bcb 0x15e4387870b1496) (w 0x1b2435c86b70202 0x194c23586588af3 0x37a624c88d29bcf 0x266649886f11331))) (q (q (w 0x18ea6f5c4990d1d 0x12546904ded8856 0x250437889f29a43 0x25cc378892c93e7) (w 0x12546c785e89bdf 0x22d410588449b1f 0xa1432b4df192da 0xfc422588250ce2)) (q (w 0x15f466246578642 0x1c3452585790cae 0x1ae435b81011bda 0x195c28e89108caf) (w 0x2e1232bcd6d0d6e 0x2e0e14880051706 0x33163f58b0f0d15 0x253445c817d1125))))) (q (q (q (q (w 0x37ce37989a69bdb 0x33146fac59b0bc9 0x331669089a31126 0x37cc66286f315e1) (w 0x348449b4cc58c56 0x331449889411be7 0xa400f816b03f2 0x9a4166862905a2)) (q (w 0x2e0c14682551bae 0xc8c184832503c2 0x18ac3848563104a 0x196c23c867107d2) (w 0x314c32c8cf10c22 0x15cc2e185cd1932 0x1474488857d0afe 0x1adc08085790c2a))) (q (q (w 0x195c6b6852f0d72 0xa143088824803f 0x369432886591b52 0x147448887e30afa) (w 0x1adc0808d6d003e 0x19ac329401f8d72 0x24d437989a48caf 0x375c16587f28e13)) (q (w 0x19641bd806504aa 0x2dbc32982b50572 0xc8441282850cae 0x1ae4080870f1496) (w 0x1adc00f870b0c1e 0x1adc2be89108fe7 0xdec2e8890c9707 0x1fcc1f58b8309c2)))) (q (q (q (w 0x379c32c86530572 0xc844128a4b050a 0x7c385860f0e1e 0x7e35c86b70202) (w 0x1e023f9c4950901 0x25e2486c2790e7a 0x1f4a5c1c85905ca 0x33164f3800d0012)) (q (w 0x20926d2c2df0011 0x2446d4df785be 0x12026fcc957001a 0x37ee2b7881d903a) (w 0x241298251058d 0x10e45d14dfd801a 0xb1c02e8c569bff 0x3c6fc4c578596))) (q (q (w 0x38066d78c569bf3 0xdea6fec00f1bf9 0x380e13e8e019c02 0x1e6a702c8c31bfa) (w 0x381e4618009001a 0x381a3e1c7c30901 0x237a703c8c3001e 0x25c4004800d001e)) (q (w 0x382e1718c569c13 0x290635c89011481 0x2c92706c0a311bd 0x1a6c34f8b2588e2) (w 0x383604f8e0c9c1f 0xb3413f80a304a5 0x5b2708c2e3058e 0x6ac46f4e13807e))))))))) (q (q (q (q (q (q (q (q (w 0xaac1bc4e158352 0xc841b04e1786fa 0x386e657840c9c33 0x25a270ec5ff0c51) (w 0xdda70fc97307f6 0xe941884e218652 0x389627d84e69c47 0x389e16782811b05)) (q (w 0xa04714c66f0ca5 0x9f45a5837a9c57 0x38861908e209c5b 0x38be24b84a31339) (w 0x38c62c5858d1151 0x217a719cc710d1d 0x21c271ac8a70a7e 0x1a7a71bc9c70a7e))) (q (q (w 0x16344464e3996ee 0x28c1374e3b92a6 0x99271ec2cb058e 0x11fa71fc7410ff2) (w 0x10e42404e418872 0x26c04f80109c87 0xb844124e458146 0x22723c9df10aa)) (q (w 0x125c2f44e4986b2 0x225c2cd89c89c97 0x1b243954e4d9c62 0x394632f87189c9f) (w 0x5aa3cccaad0f31 0xf5a599c1731666 0x11d433f4e53872e 0x1cb4395828b1cab)))) (q (q (q (w 0x6a409981f69caf 0x396e1458d8c9cb3 0x2c4272ec6c11861 0x3fc35d4b119c9a) (w 0x19744634d979b2e 0x1cac72a872c9c9b 0x170c2e284e69cab 0x398613e8e069cbf)) (q (w 0xb1c04c809504a1 0x232a730ce610596 0x22ec55e86eb179a 0x12d425d83f49cc7) (w 0x109c34984c09ccb 0x9c1664e6788e2 0xabc7034e698042 0x2a3455585bc9cd7))) (q (q (w 0x39b62838c8108de 0xae415a825f1c09 0x39c614086569cdf 0x131e26383e90991) (w 0xde2264c3ef0985 0xc9c1988bb900c6 0xabc15a82c69ce7 0x39de37988b09ceb)) (q (w 0x361273cc4950bcd 0xf40b64d8585a2 0x39f61ce83d49cf7 0x39fe1f58b771995) (w 0x120c20e8013006d 0xde24b80b70bd2 0x10763338c6d101d 0x326c636c2e3115d))))) (q (q (q (q (w 0x39b43974e818cea 0x1ab41814e6d8e56 0x9cc18c80e3066e 0x2f241e681c106d6) (w 0x42c3d387630e92 0x6142f38ab10fe2 0x86446088ab0b1a 0x1a6a071c8b5117e)) (q (w 0x233446283198c62 0x22f2558c6e10dd2 0x172c5bb80e381c6 0x122c3928e630d9e) (w 0x1c964618e6d06fe 0x1ca46118aab01c5 0x220c55888cb0e4a 0xed415883af1166))) (q (q (w 0x122c736837f074a 0x38e33a82971186 0x1a72392c6751b61 0x3a0433a80e318da) (w 0x2ac604282ca81c7 0x308e36b83a10e55 0x36a4636c6e91195 0x140460888c50c02)) (q (w 0x6e42ec85670b7a 0x36c454688be9b63 0x2aac64088bd1106 0x1b5c461869f0c6e) (w 0x308c3338d0308ea 0x230c3498d329b63 0x87451185e49a67 0xcfc1ac8861116a)))) (q (q (q (w 0x1c2c386852f19e6 0x288e2c286d71186 0x22fc54685590e15 0x36c416886951446) (w 0x340c61184751a66 0x22c2511c8c30dae 0x36c64658d338dda 0x22c2511ca231c0d)) (q (w 0x3044731c8c50de2 0x1caa741c6d71d03 0x3a0c7034e858cce 0x2d8c5468ce09d07) (w 0x2f346364e879186 0x33b437788ba98db 0x23144618c6d0ce6 0x2cc46ae4c6d8c62))) (q (q (w 0x19cc39583ab116a 0x140445e888307ea 0x31b45558c811426 0x1c0c7038e87117e) (w 0x288c45988c30c6e 0x1c32511ce830a5e 0x33b454e4b318652 0x1a6445888c30ce6)) (q (w 0x288c74188c31426 0x1b5c598872c953b 0x288c54e8e071663 0x2a7621c856e9447) (w 0x2312636c4bd07e9 0xa044574e838c62 0x3a261d9872c9d0f 0x289a745c58b1179)))))) (q (q (q (q (q (w 0x381a210c42b0842 0x17fc35b8e8d8d9a 0x4042e68d7c9d1f 0x3a4474686b89d23) (w 0x326433885ff1d1e 0x230c6bb83f5088e 0x2442747c401080e 0x3a462ff83ef0b9a)) (q (w 0x1134748857918a5 0x1ae460881010f36 0x101c2ff8e8f1d1a 0x111c6264e8d8812) (w 0xabc1438c990f36 0x100420488c31d1a 0xfd426f879a850f 0xa1c32c8de7089a))) (q (q (w 0x100420485ff1186 0x32643388e06850f 0x1b2c36683f5088e 0x17fc46182870d6e) (w 0xa3445742878802 0x101c1438abc8813 0x101e7438e06850f 0x1136206800709cd)) (q (w 0x19c620584e30f35 0x31361fa844b0899 0x330c272844f0f35 0x326473586589987) (w 0x17fc1f484051986 0x2b0436686cb050e 0x39ae7358c98880b 0x10141fa8c4d1bce)))) (q (q (q (w 0xa1c2ff88c30ce2 0x101656086cd0d96 0x28444418c5d0f95 0x3f407988bf03c2) (w 0xfdc206879b0b8a 0xc3a338c2fb1172 0x22cc3388c4d800e 0x232470382ab050a)) (q (w 0x11ac23688bd0f26 0x10cc225846708d2 0x230c1fa8de71cd6 0x2b0436686cb050e) (w 0x2a7a235c5ff0d7e 0x233c202846b0806 0x10142ff801e880b 0x17fc2bc44059582))) (q (q (w 0x337c7378e0688d7 0x194c6f383f50c6a 0x1b2c366830f17d6 0x2c00285ff1186) (w 0x7c560846b080a 0x330a338cac10bfe 0x19646f383f50806 0x101400282871186)) (q (w 0x240435f8ac108d6 0x101420485ff0ce2 0xfd2143cac108d6 0x2e12202c6690c66) (w 0xa1c2ff8005051a 0x404134879a8813 0x36a435b86b90522 0x18a412f8ac10d9a))))) (q (q (q (q (w 0x102620482870bfe 0x101a334c5850e5d 0x11ac56044078812 0x97c737830e8813) (w 0x1b7c35c8671915e 0xa1c513863f07d6 0x10246f3868304be 0x22be2ff84070ca6)) (q (w 0x18d41fa86711201 0x289c4618683115e 0x101c6f38653050e 0x2b02204c4090bfe) (w 0xa1c51384090c62 0x381c18589008813 0x289c4618657080a 0x17fc2038653050e))) (q (q (w 0x1b2c69e46718812 0x18d41fa48af87d6 0x381c33788af1832 0x230c080830b0d6e) (w 0x379c3298287144e 0x19c420485ff080e 0x381c33786de8813 0x97c3688682915f)) (q (w 0x24041fa8635115e 0x379c33884090d72 0xa1c51384070ca6 0x6da143c8c30bfe) (w 0x97c1de440780ca 0x14e443943bb8776 0x14dc4eb43bd8a6a 0x21ba1dec3bd10fe)))) (q (q (q (w 0x1312204c9a70a7e 0x26d229ac3eb07de 0x28021dec3bd0812 0x14dc4c744098872) (w 0xebc1ea453990da 0x128c719467185be 0x232416882e51072 0xb1a457cad707aa)) (q (w 0xea47034c5d80be 0xa345284cc3875a 0x317662e82cc94a3 0x3a0a719c2ed1c0d) (w 0x39ae4588ac10de2 0x232a737c3591c0d 0x247a741c8c5050e 0x1c4c707870d0a06))) (q (q (w 0x79e0fd81e6923f 0x1fd2743c35d17ed 0x277c724800d001e 0x27c5814e8d86b2) (w 0x183c2b1870a9d1f 0x3a461f6861307e6 0xde41bd82891b81 0xd741cd83d69b83)) (q (w 0x20e410f88be9d27 0xbb46b24a47948e 0x3a5e1758d649d2b 0x5d274cc01b007d) (w 0x86453c4e9b8226 0xd6c74d4a79870a 0x4dc46b4e9d99e6 0x10bc0ba4e9f8266))))))) (q (q (q (q (q (q (w 0x3a8e1f785629d43 0x14846124ea587d2 0x1a0630886808a43 0x364a523ca471be1) (w 0x8c47494c258462 0x168e36785a29b27 0x2092088c39f0221 0x12ac6f14825801e)) (q (w 0x30f60fd8c3c9be3 0x1012559c3c31565 0x2c0460c44058c22 0x1f3e1f087ce9833) (w 0x243262dc60b18b5 0x8646a0490d8496 0x3a4e1318e9c9a83 0x4fa5dbc261176d))) (q (q (w 0x365a09ec13d000e 0x2c65c413f861a 0x333e1f48cce9973 0x34c21a9c21d06a5) (w 0x6140854d3185ce 0x365e157867e8217 0x3a764ec82011151 0x1ae26fcc9571bf1)) (q (w 0x2c82753c9010dbe 0x17fc6024ea9872a 0x140da4c05944e 0xac30f826e836b) (w 0x3ab66fe878e9d57 0x2172757ca730bc9 0x224a758c9a3092e 0xa52759c837092e)))) (q (q (q (w 0x3ad61638c5d055e 0x114a75bc43909a9 0x3ad434d4eb988ce 0x3a8e75184c29d77) (w 0xfc475ec61117d9 0x1a6a760c60d1d7f 0x191a761c60f0c22 0x12546424ec58cba)) (q (w 0x3b1e0318c56990b 0x3b263128caf0c7d 0xa42765c8fd1221 0xa46329865100ce) (w 0x2f62084c1091465 0x32943174a33844a 0x32961128d9c97b3 0x264a6cec3310e19))) (q (q (w 0xf5a766c84d0932 0x379c3414cc39986 0x3c6e54ecf8ca6 0xb7c6d2800d1da3) (w 0x3400787ee9da7 0x18a23f7c9eb0012 0x10e42b84e1b9c36 0x3b5e21c864a9dab)) (q (w 0x2bb276cc0f7035d 0x11e40414aed8872 0xe641cb8dfc9db7 0x3b7e33a872e9dbb) (w 0x3b4a770c2af06ed 0x95a771c2e5014e 0x1834004800d001e 0x3b9e00782509dcb))))) (q (q (q (q (w 0x1b7248ec2df1239 0x12644cf4ee989fa 0x16444e34eeb90b2 0x13f419a4eed914e) (w 0x1940d744fd89fe 0x24fa777cdaf06f6 0x3bc632d865d15a2 0x180a779c28b1c01)) (q (w 0x138435b460384d2 0x5ec0bc873e89c3 0x305660a870e9deb 0x20365ab880d16b1) (w 0x1e6a77bc099059d 0xe947034ef98132 0x102c3134efb8652 0x2c3c5e94efd8c02))) (q (q (w 0x109c21287129dff 0xdf402e8b4a9e03 0xac462e4f0386ee 0x3b3c15a86529e0b) (w 0x15b472e871c9e0f 0x3c263ef88271cbb 0x3c2e46384391171 0x231a786c1ad18ad)) (q (w 0x6146fd4f0f850e 0x38847724f118872 0x3c561d083789e27 0x3c5e2e385c50819) (w 0x218a78cc35f0e1d 0x2443a800d001e 0x146c0f74f1b90ea 0x3400487f49e3b)))) (q (q (q (w 0x37aa78fc9df001e 0x1dac4698b0f0c2e 0x23424c8a3d031e 0x3c8613e8dae8c2f) (w 0x3c8e007800904a5 0x238a792cee51d4d 0x265c007800d0012 0x3ca60be88969e4f)) (q (w 0x2ba795c1ed147a 0x18c466f4f2d95ae 0x335e3158cd69e5f 0x9441298d690f1d) (w 0x374c007800d0012 0x3cb41d583af0dee 0x3cb6364870c9ad3 0x3cc64c984391371))) (q (q (w 0x2e42794c18f1e51 0x37f46244f338872 0xd6433a86110d2a 0x34c41634c499ad2) (w 0x2412982510f1e 0x184433a800f001a 0x31266248d6906b2 0x1caa698c39d06ed)) (q (w 0x3b0c6fe4f35873a 0x35a41ac878f05ce 0x96c1378c5c8f1f 0x1a6c38288d09e6f) (w 0x1e3c1d782ed1ad2 0x1bc44fa478f9892 0x4c4090886e91a3 0x23bc2c688ea9893)))))) (q (q (q (q (q (w 0x3400780090fca 0x3c00488ee9ad3 0x84c41a4f39801a 0x15c0404f3b842e) (w 0x2ba040c1e303ba 0x1bb44a24f3d85ce 0x1b9c4a14f3f9412 0xb2a79fcf3f0dc2)) (q (w 0x3d060028023052a 0x3d0e0c2818f1105 0x253a7a2c17f1119 0x3d1e43488b30246) (w 0x312443381231265 0x24fc72189309893 0x80c103884c9e93 0x3d3600680109e97))) (q (q (w 0x1eda79cc9cd1e71 0x2774006800f0012 0x27760078cc48f6f 0xf62662c17d03cd) (w 0xc2464f4f4f8456 0x38a61428e289ea3 0x3d4e1a282050799 0xda41b5804f04f5)) (q (w 0x4d409c82529eab 0x3d6632d8ada9eaf 0x7740ec807b0b75 0x1bb437989b29eb7) (w 0x10a4060803e9ebb 0x184c307870a8183 0x17c02a8de09ebf 0x22542d98bac9bc3)))) (q (q (q (w 0xc3a2a5c54b1356 0xb941ec4f618016 0x3c9a7b2c2411ec7 0x26c6b84f6786b6) (w 0x3dae17583d89ed3 0x15ba1fdc3fb0905 0x1b944d24f6d9a56 0x3dc637689329edf)) (q (w 0x3dce15d82b501b1 0x122c05880d91091 0x4dc0fb40b183f2 0x3dde3d38c869eeb) (w 0x2dca7bcc5930f65 0xb9448a4b738722 0x332624d8cc89ef7 0x2d5a7bec2770c91))) (q (q (w 0x1e741c38cff0bba 0x17764058b59104e 0x316a7bfc2e111cd 0xf342cb85930636) (w 0xc6e32e8b570e36 0x3e062cb85930f69 0x3de2227c44f0cb1 0x1b1471f4f798b2e)) (q (w 0x300c3fc46c38d86 0x38fe18383788d8b 0x127c344841b0bd1 0x1c0638085e09f07) (w 0x3c0a7c2cf790e31 0x67c5364f038512 0x2c604280b09f0f 0x263a7c4c52f1455))))) (q (q (q (q (w 0x3e3624a8f8b8b9a 0x1bc47ae85ff1359 0x3e4621c89a49f1f 0x179a7c9c28d0595) (w 0x2ab4539871f0d0e 0x2c0a343c79f0f4a 0x1a1c1e64b03812a 0x3e562c585e68d0f)) (q (w 0x3e5e39f87bb07fd 0x22527ccc4330fe5 0x2946c14f9b8b36 0x20bc37f8eae9f3b) (w 0x32aa37fc71d1642 0x1bee37f86fb0df2 0x24cc37fcf8f0d71 0x1bfc4d74cab935e))) (q (q (w 0x3abe318870c8dff 0x26b27cfc55d0e1d 0x1b344734fa18de2 0x26bc1408cab148a) (w 0x1a72655c9331eba 0xabc7074fa3880a 0x26c45788fa58632 0xd6c4734fa78c2a)) (q (w 0xb8c68c84f90ac6 0x26c47d38eaf1822 0x209c7c1831a9a33 0x2c5c3d38a731016) (w 0x19743238807100a 0x17641068d190637 0x190413b87151302 0x1478b86269a33)))) (q (q (q (w 0x3e9c73f8a57057e 0x18544d589b115e2 0x63c2e189a49cff 0x201c3a4836d1e2f) (w 0x269c73f865d0c8e 0x180452286e71a32 0x24cc35c86bb0bf6 0x22ec4b483870e2a)) (q (w 0x253c655864104ee 0xb8c4734d198d46 0x3ea64d88fa71cff 0xcdc13286c50f09) (w 0x2c5c1b48ddd0c8e 0x20c441387a70e92 0x26b47d4865d0e36 0x1b0452286f10d9a))) (q (q (w 0x24cc47289a91a32 0x9dc4b483870e2a 0x1a8c4a78cab0c82 0x1212362c9331eba) (w 0xcfc1e6847f0162 0x1c4c3d38add07ee 0xaec15a898f144e 0x108431a8831104e)) (q (w 0xfd438d88e719de 0x1b04366865b0866 0x379c32986591202 0x1bc47c789ad003e) (w 0xe1c49989ab148a 0x3d52058c9af12d2 0x3d74499477f8efe 0x239a058c0b11957)))))))) (q (q (q (q (q (q (q (w 0xb744244d198cee 0x3e867d089329bbb 0x3ea62c585cd1349 0x1ef27d5c20d17c6) (w 0x3e0c2cb85930b16 0x19745ab8ba50636 0x260423e8fab1362 0xc6e10686a31352)) (q (w 0x1b0424b8f891821 0x196c174871b1092 0x1ef631887930d3e 0x1c6c32d8e7f0631) (w 0x14bc60886c10d9a 0x1ef63de848b1456 0x1c6c3158dd51455 0x26c432e851f092a))) (q (q (w 0x2cdc35c4dd58f7a 0xc6c4d885fb0cba 0x29cc6ea898f1f56 0x1e9458b8aad161e) (w 0x1b9c3ce879f0f46 0x269c10683cd148a 0x1574624431b9266 0x2343b28c1103de)) (q (w 0x21243ce86cd0412 0xb8c174878511ce 0x18c46218e3905a2 0x200c3224b379356) (w 0x170c4d2818f0872 0x1ae435d85fb099a 0xf41fa48038cba 0x17e406e85b31f13)))) (q (q (q (w 0x22544738e6500f2 0x7fc1688abf1092 0x1e1443781f90412 0x20c43d38f53079a) (w 0x1b0436586cd0e36 0x2cdc4d8865d1006 0xc6c52285c7131e 0x22ec1c389331356)) (q (w 0x16ce68c87928637 0x28d45e881770b05 0x33c435785b30916 0x14bc67989a51f52) (w 0x16142c586cb0d9a 0x18c45f18eaf0e26 0x29922d9c20d1356 0xb3c042809d1bba))) (q (q (w 0x18742978d21131e 0x1ae4386870f0c56 0x11045d24803841a 0x1f045e98cc904ca) (w 0x300c0248bd90ff2 0x7bc0f58f8305aa 0x2c3c53983cf1442 0x20bc3d3876f162e)) (q (w 0x1c6c4188827105a 0x26c432e88030d82 0x269c10683390b66 0x1a8c1c388e51352) (w 0xd0c1a3833f0c2a 0x11061a2886f0682 0x263c5d285c31f21 0x1fe458b85c704ca))))) (q (q (q (q (w 0x30b438d8c03104e 0x1c4c3608af10cba 0x21bc220855d0e1e 0xcfc5538341068a) (w 0x1a8c7d086150636 0xe1c49988e51352 0x3d7405888bb12d2 0x2c64a789330d8a)) (q (w 0x37aa18dcbe31361 0x39e418d444185ba 0xf343d28a73148a 0x4cc0cc81f68637) (w 0x1afc48084e68333 0x9dc6b889b08b67 0xb2a362c64b174a 0x1e145ab82d11f4e))) (q (q (w 0x201c58b87a7104e 0x26bc21c8a450d8a 0x6642d985fb0bfe 0x21bc42488950136) (w 0x7e410e821f0432 0x263c1c387150636 0x17244d3858b0baa 0x1dfa3c2c5cf134a)) (q (w 0x1d24556877316ae 0x1fc43f482d5066e 0x26c424a8e791a8e 0xe1c47289a917c6) (w 0x1dce1a083430b16 0xda44d882771ed1 0x201c58b87490bba 0x26bc21c86c5066e)))) (q (q (q (w 0x6642d985fb0bfe 0xf2442488950136 0x1dcc0fc821f0432 0x1e14553834510de) (w 0x17244d2898f134e 0x24cc7d085cf0baa 0x253c0588969070e 0x9dc16882ca8163)) (q (w 0x24cc0588f5c8793 0x17762ea898e8163 0x31245d5835d1481 0x15b43f0876f1442) (w 0x63c38a86bf099a 0x1dfe13b8b8a8d8b 0x8c40428ed307b1 0x1e166248a3d184a))) (q (q (w 0x116c275841918b5 0x1c742f385e505fa 0x1f9c1b58bc50ada 0x1d945418ae3155a) (w 0x3c223e0c58b0ece 0xcec1b58797145e 0x162c37387c11442 0x2dea401c18f0d46)) (q (w 0x239c6f586cd06b2 0xb9416f89b11092 0x2dda51ac2d105ce 0x2b8c72e4b379886) (w 0xeb44734b8b955a 0x33261ec8b71185b 0x164444a8d198472 0x2c3c5228a351716)))))) (q (q (q (q (q (w 0x171c4c787670ed6 0x2dc45a588e69bbb 0x212411f8f6505ca 0x28f44198c49010a) (w 0x377272ec18f1442 0x171c4c78e5d031e 0x26044998803134e 0x26ac3c28a209007)) (q (w 0x190c17f836e8f0b 0x13ac18f89af0f9e 0x179422d84191f1e 0x2f142f386c50ada) (w 0x1a8c4d489810b16 0x190e49986e7031e 0x8e44c78a3507b1 0x291432189a70b8e))) (q (q (w 0x1d9c5568ae31506 0x1d943f3876b161e 0xdfc1c688950f0a 0x190e45d89a51006) (w 0x7b41b680851a9d 0x309461683d88d8b 0x2c3c51a47858462 0x21bc52a876b148a)) (q (w 0x2124473808d184a 0x200e49982e505be 0x212451ac2351991 0xea46164d4f811a) (w 0xc601880b4985b 0x3e043a88d5300da 0x179c2f484150b2e 0x212414b84970906)))) (q (q (q (w 0xf641ac823511ce 0x1f1c3f38c2d07aa 0x1dac3b28a450ea6 0x1e144378d4f14aa) (w 0x5f40c588951006 0x24cc47289a91302 0x39e26a9c0b1129e 0x166c3b28ddd8fce)) (q (w 0x26c442488951066 0x397617382e51006 0x8ec784ccf51489 0x7ac4198c491092) (w 0x165c62d871a9ecb 0x14f429d85e70cb6 0x29c40484971bc2 0xf641ac82351092))) (q (q (w 0x1e14616886f07aa 0x1a8c45d89ab1302 0x13dc62d4de1931e 0x70438e84610832) (w 0x166c2f2871f0bce 0x9a46f0889508c3 0x9dc4d682cb058e 0x291437386f105fa)) (q (w 0x2ab43f3836b06da 0x1d9c3b2875f1506 0x263c6a98e5d1eca 0x26042e185cd134e) (w 0x190c35188bb1266 0x1b26f0c94f0162 0x1d4401980b5008e 0x3de47c0859704b2))))) (q (q (q (q (w 0x125c29e85e70902 0x1d4c3e387e71012 0x21bc3b587651092 0xf643c281ed046a) (w 0x263c6a988031a9e 0x26042e185cd134e 0x225405888e51352 0xe341c4838b06fe)) (q (w 0x253c3218de1129e 0x2032019c8bb0162 0xb944d888490946 0x1b12023c2d105ce) (w 0x2912321c76f0e92 0x2d2c5914d4f86b2 0x2c8e1ec878507b6 0x1e1461282df11cd))) (q (q (w 0x24cc0198f5c9aa7 0x22546a9886e8067 0x397610082071bc3 0x7f44378c251129) (w 0xb7c42488e70406 0x7e47844f6585ca 0x2c445d80331eca 0x7ec61688949ef3)) (q (w 0x3d941ec8f7910de 0xcc0fc80b11176 0x166c02386fe8067 0xe3449985c9134e) (w 0xcc44a78c25112a 0xcc114835707ae 0x11e05882df11ce 0x1c3435d842b18ed)))) (q (q (q (w 0x291436683590e1e 0xb7c47385c90dff 0x11e02380b10066 0x1b3463bc3590e1d) (w 0x3e0e2518f949ef3 0x3d72652c3591949 0x1bfa023c933008e 0x1bfe5b8822d0452)) (q (w 0x263c5c584971511 0x173c2ea89a51702 0x212444a838d0b36 0x8ac1128a89934e) (w 0x17245444f91845a 0x33241df8b4b0136 0x3e441ec86ff0e2a 0x2c4023894f0066))) (q (q (w 0x269a37fc9331eba 0x212410b8a898b92 0x1e1459188950136 0x7e4664478583f2) (w 0x2d2c04d88489647 0x2c8c44a83bf041e 0xcc38a878510de 0x7e40238b7107b2)) (q (w 0x502019c0b10dfe 0xc840b78e9b0036 0x2cba00dc30b064a 0x4a41a1834105a6) (w 0x1e740f583cd079e 0x28bc04480870eda 0xe1c1b58b930f2e 0x26bc7c78f06808f))))))) (q (q (q (q (q (q (w 0x26b438a8dd50f7a 0x21e5228f8b0de2 0x1e7c5568933134e 0x1e9453987a3161e) (w 0x170c0fc82d1079e 0xda40c78277134a 0xf3c3ce8a2f06d6 0xe1c01982fb05a2)) (q (w 0x7e44a788bb12d2 0x1c2c35886228113 0x11c42618cf3083e 0x2c65d383190c62) (w 0xf3c3158d45144d 0x354416e8b9d135e 0x23424b80b11362 0x1bc44d685cd131e))) (q (q (w 0x269c1c389ab148a 0x2124023818f134a 0x26a4472893305f6 0x8cc11780b19302) (w 0x83e0fc894f0066 0x21413382770591 0x28bc0f7833d06d2 0x3d4c3ce87650f12)) (q (w 0x24cc4378c49068a 0x11c42442c9870e 0xd0423089a7047a 0x1e7441383cd068e) (w 0x1e5c517876114e6 0x83c44a817d06d6 0x26040fc80890592 0xbec49988e51352)))) (q (q (q (w 0x22ec4b483870066 0x24ca023c94f0d46 0x2c3c3cf8aad010e 0x9dc3d28a730f46) (w 0xdac0c789a506d2 0xb441e7879d145e 0x253c01982fb070e 0x2262e189a6810f)) (q (w 0xdac0c789a5010e 0xb441e7879d145e 0x253c1c3803305f6 0xce43438d56810f) (w 0xb2c51089b104ee 0x162c04e87c117c6 0x26044d285d7031e 0x1b9c45d85d9070e))) (q (q (w 0xfd2107c6f1135a 0x12dc25e8cf3170e 0x3d644d744c3974e 0xda46ea868d04ee) (w 0x28bc5568b0f14e6 0x1e743cf87a30f4a 0x1a1e24a8387079e 0x3e3c0428f990cb1)) (q (w 0x375413b89af0596 0x2ab45878a7306d2 0x1e8c3d28a2f15ba 0x26b41c3879d0f3e) (w 0x37547aa46ff8de2 0x2a0c5568b0f0fce 0xe1c3b3876b0eca 0x1e2604887328f0b))))) (q (q (q (q (w 0x7ac0f781870316 0xce439d877d0f0a 0xb6c37f83cd0682 0x130c4d8868705aa) (w 0x26b410785cd131e 0x26040588a450de2 0x24cc47289ab1352 0x1764351838705f6)) (q (w 0xce41e640b19176 0xca0c3ca210f3a 0x22ec4a780870162 0x1db40c340b192d2) (w 0x63c1b58797145e 0x2220c3c8bb134a 0xbec49981870162 0x253c4b483870066))) (q (q (w 0x76c01e8d5a8113 0x3f4079807902da 0x6c18788e701f2 0x269c4248895157e) (w 0x224106820903fe 0x22ec4b480331356 0x21c164401b808e 0x253c00d886f040a)) (q (w 0x22ec4b4803305f6 0xc6a00dc9331eba 0x162c1c389330ee6 0x26b42e789a50bba) (w 0x25a44998a450de2 0x11e00d894f1512 0x370c5eb8f8f135d 0x14bc6be862b15e2)))) (q (q (q (w 0x2914378870f0e1a 0x162c19385d5131e 0x6644d2830f1496 0x21bc424809b0b9e) (w 0x86410e821f112a 0x6c4b480331266 0x6c544804703f2 0x2cb200dc9331eba)) (q (w 0x13dc06f80150832 0x179c38e8463008a 0x7040f681eb0bca 0x1db453988270386) (w 0xdac3cb8a2f0ec2 0x11e1c6817d0b36 0x2882043c2e51941 0xf52044c18f0f82))) (q (q (w 0x160c61681011496 0x179c0bb84330b0a 0x1f1c3f3836b0902 0x1d9c3b587651506) (w 0x200c046849714aa 0x2244d285cd131e 0x312443789330dce 0x11c44a86a31aa6)) (q (w 0x26044d488e51cba 0xcc17d801b1176 0xb9451a4089929e 0x26c41738ba68163) (w 0x32ea06fc48b0946 0xcf20c3c18f0b16 0x1d0c0538e2704ce 0x1da4003800b11ce)))))) (q (q (q (q (q (w 0x295419f8a4b0642 0x263c401808d07aa 0x37c0c389a50b9a 0xdfc52286f1135a) (w 0x24cc05888490112 0x22546a98c4910de 0xcc17d8e5d008e 0x26044d488e5129e)) (q (w 0x24cc7ae88bb0036 0x3c5c47c81ea8113 0xb7c19088e68163 0x2c206fc3d907ae) (w 0x8e462480df06fe 0xcc17d894f1aa6 0x2244d388bb0036 0xb7c15582ca841f))) (q (q (w 0x8fc06f8323077e 0x2c40f68c49010a 0x2244d3801b0e2a 0x5f41b587970eda) (w 0x83c44a838d1176 0x2c601982fb129e 0x22540fd8f0910dd 0x2c40fc8f651a32)) (q (w 0x6c45d8089134e 0x89461680de8113 0x2c6044801b0066 0xc8c1df82df1e11) (w 0xcc38a822901be 0x2b5a107c0890036 0x1182112c3230642 0x29cc41381c1020e)))) (q (q (q (w 0x20843cb8a2f0ec2 0x1b9c2e789a51702 0x260411689a70b36 0x6c01982fb1266) (w 0x253c44a838d0112 0x2c4107886f0d46 0x3c4456d89ae820f 0x166c24b8e3d134a)) (q (w 0x269c4c785cf1092 0x17242ea80850136 0xb7c15582b90596 0x41c06f8323077e) (w 0x6c019894f0e2a 0x3d7405888950112 0x85c6f040b19266 0x269c04d88490436))) (q (q (w 0x3e407e85c903ee 0x7e406f8323061e 0xcc00d80890162 0xecc1da88e68037) (w 0x1d9451786c48067 0x2c653b83d08113 0x19d43978c9b1901 0x41e37389b481bf)) (q (w 0xcc4db420f9e5a 0xcd41ad81068593 0xb8c47386d10226 0x179c32d86688637) (w 0x1e945878a730d1a 0x11d467943bf8f46 0x1c3c727872d08c3 0xf4419f8aa70d92))))) (q (q (q (q (w 0x26c4261c4a3077e 0x26ac16882c90636 0x25a400d89b71266 0x177600d82c88637) (w 0x44c19a835b1489 0x1a1e3648a448cd3 0x1b2408346c58e5a 0x6c36289b6820f)) (q (w 0x59458285d68dff 0x3d04473833504de 0x326c39086671d6a 0x16ac64081cf161a) (w 0x26dc4d580df0dfe 0x212418d85dd0036 0x73e11989a7045e 0x73c4d882dd0985))) (q (q (w 0x8bc4d388490bba 0x26dc4b489ab0466 0x323c35d41cf8036 0x10bc214869e8987) (w 0x1b4415a88e68ee7 0x239a3bec72d0e5e 0x26d4170803d1d26 0x269c18d86e71092)) (q (w 0x1df464085b90b6a 0x26dc49989ab0066 0x4340a0431b8036 0x29123c2c17302ea) (w 0x2b8c26147bd9c9e 0x21451e84c38ece 0x63c4738a590596 0x1ef439086690f83)))) (q (q (q (w 0x1bfc2c285ab134a 0x253c0e7831b0bba 0x73e45d801b136e 0x239c36885f10e59) (w 0xc6e17482e3048e 0x1b443948695041d 0xba412385f1041f 0x28ac7c689a48cd3)) (q (w 0x5c43dec52f1aba 0x1d945398bc1023a 0xf3c4d3879d0f4a 0x26c417c823d019a) (w 0xedc194832f0cd2 0x22544b483850562 0x19a6168894f1176 0x11424f84f51659))) (q (q (w 0x126c5668129025a 0x269c5e081ed077e 0x1d9447289a91302 0x5f40e081c30f3a) (w 0xe141e7879f0ebe 0x39c27787ce877f 0x26940358bdf1442 0x2a342cf88490822)) (q (w 0x70c0e083bf047a 0x29f43af877d0b0a 0xf3c3ce879f0eca 0x26a4334831b1362) (w 0x26dc35189331356 0x5f44b483850036 0x253c45d81cf112a 0x6b85a2))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(13,963872586583744598),(15,1121530463943221474),(24,673463561068343382183501725703),(25,1139528366153769046),(27,3925385817382702699704222881551757502893400078),(35,20771215915279992755492794126762762269),(53,2709831855232799902805729989379878567138738208),(64,544755279439118145865691332752),(67,869298093920854161),(68,1022591671642417824964089733146),(73,5866758253904959512715),(87,174),(88,29319845686888028120154144),(96,114908562792582),(111,76473450448192904250106013),(113,1139543208487010334),(131,9335156016810763665463),(132,136125575894832257351907518491613175422997),(133,58654213782778251633642296189116481565),(136,8117409665079062012051),(149,8296213655892576140887563882840074),(151,16617195862012035563948715911994859530),(158,117658348617879),(159,1099011912359174291),(164,716158662817660982),(195,309514329630138465305336471574),(204,5903674262249740066958),(216,981886983952629915),(217,7822338331537795268742),(218,981886983818403975),(231,330790021390722644385391223054535595048992),(234,66801121396443998319747208),(243,10551785325185745502233),(263,42041764588985249588163239966220664887),(274,1085473625216540847),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(300,14905419600110310195234),(301,95117554827398),(302,99515601338502),(306,194621209362531),(309,11678310534),(310,15436464295),(311,15436406918),(312,16617053857906804222948496783695994914),(316,1342104577746755594),(317,1342130966025822218),(323,1094503917570736158),(327,1058449279075721355),(328,8707921672960638042284),(329,1053937981860438154),(330,1053944578930204810),(356,963874234643218518),(385,282280554095039643588122443794),(386,11289920815357093109778),(391,102266662445202),(392,1089974476467503274),(396,1121528814205984944),(399,517249969341432039186687935647780430217282),(420,9150449786876590481433),(425,4464548965583463874585),(426,614054529363309102598229131288),(435,109411771653769707727052827),(477,1135012671898730652),(478,1117015867252736089),(479,189337539502654120413200227038047415137537379753254941),(484,96216797290539),(497,16242262243),(498,282281160255261593010564563010),(499,66499000473371151367766155),(509,12322888959833724805134),(511,12027736550504451858438),(514,8892398125847945208020),(515,8043694749126906568850),(516,9298212923638247186507),(526,1139543212648267957),(528,1094503917571219657),(544,13577312602188029632529),(545,12175328513094859710474),(546,12175328519691929477130),(550,65894353330339971014918343),(551,1058470171944239243),(560,9187546027178201915545),(565,1139547611231772903),(596,1026937277300465809),(598,584376615431939793531317059724),(609,86749430662930185707020314),(611,1080987069898670224),(612,8265100726655300206736),(613,1080987070167130256),(618,4612172457219889520669),(620,12470512451469814947858),(624,1099011914909573335),(638,7859263338288086687922),(655,111225787599529900205940815),(656,119861331779735),(666,1080981022584717456),(668,7896134288640320413774),(677,8302030247994227081244),(693,240188176272891670371462545434),(700,1139547611231772898),(718,2515266406971510306941989988876316),(721,1139544312226996437),(722,1026942225773822109),(729,8966135553199758000274),(735,1135030266232520860),(736,34156139337730741036646417),(750,7896057746143587835990),(751,1085495067505336465),(757,2535581007247682056356713288040480),(766,136355885326525),(768,15705358563),(769,1089995916138832007),(770,9334921798841869369497),(771,26296350451642499535708185),(779,2292167328366708793777896890294289),(790,13577348635934797078569),(791,13282196222757367775272),(796,136355549880550),(797,131957033582792),(798,74962293209726508034818248),(799,136355549880520),(801,1072109273213833035960054702106),(811,1085496717980573866),(824,1139516820946280621),(829,1135039063399416012),(830,1135039063399415980),(831,1080994218401956012),(832,1135037413930541228),(833,1135039063399170220),(835,139104664576214),(853,940939013525403965817992208413),(865,2535600817310809674953263623241762),(866,1139544311153213628),(867,13724918087124272185396),(878,1135041812513849524),(879,1135043461982617780),(890,14905509706191610757174),(893,37783396411922745173442592),(895,73450361072854841400090710),(896,7708187196958688130282974519984208),(900,14631485530),(914,1139543210836074669),(921,14351864145614343323654),(922,1860046026913366058),(923,14499438098204019736582),(924,14647012050793696149510),(925,14315123789751604543522),(926,14942159955973048975366),(927,15089733908562725388294),(928,15089887040847405711394),(929,3449143),(930,3023169),(931,15828423431101860151328),(932,3547451),(933,309519165923766794971811274812),(935,3350793),(936,3350797),(937,3481873),(938,76169447916704787734986908),(939,3449113),(940,3547417),(943,3416349),(944,3514653),(945,3547421),(946,3383583),(950,3514655),(951,3547423),(952,14499591230488700059682),(953,132504641470601),(954,14794739135668052885538),(955,14499591248083033849922),(956,3187015),(957,846779546028261515),(958,76473524199154696525848662),(959,869290945081884715),(961,3350827),(962,4381530368342066326361855252037766),(963,11326598117525976858630),(964,963141229284086599958348816394),(965,1292586425543950368),(966,3547447),(967,139104932995265),(968,76473745663678469782593736),(969,1121528814205984976),(970,1418692713071067178),(972,1878131345130750012),(973,711649014735487006),(979,3547457),(980,3219811),(981,1121529911972421813),(982,14647165200672710262850),(983,1085497267401105584),(984,3318105),(985,14942313105852063088706),(986,15052993570294320398402),(987,126455918198886),(990,479153632274782481349444188099128846442525),(992,189339366703096989920730769583594644684840816953524255),(993,1661872248267030542),(995,3481935),(996,3514703),(999,282280555275775397087943393298),(1001,1089951383434608754),(1003,1080944184179867760),(1004,2842945),(1005,2842911),(1007,3514715),(1009,1085496717980950733),(1010,702641815480746012),(1014,3023201),(1015,136351522848888),(1017,12322934001327489499150),(1018,1053922586415644778),(1023,1860046026913169450),(1024,3416427),(1028,3579064710499651502097),(1030,37783101309053563100954672),(1031,1139544862318485724),(1032,69823509818040105039192202),(1037,2434178864865468816020628893401122),(1038,1562793056464879630),(1039,1878034033922162714),(1040,11585118278274758623261),(1041,111526764432600378628030481),(1042,125356406628524),(1044,1878069771338743868),(1045,11806208973589243494429),(1049,10551893412126692425745),(1054,1085489020191482032),(1055,53199119357155448965939336),(1073,684627416971264024),(1074,842270998732841130),(1091,16617155289764583561958767352223170594),(1092,5132066197314388150353245138157755),(1110,34156139261156903793066016),(1111,32071438946931412739111683587729260574),(1128,133056342933559),(1129,24181431293125797785845777),(1131,80273610948662),(1133,837749804301860922),(1135,864771402066083904),(1137,927821796849270862),(1139,117659825176662),(1141,981864992377716826),(1143,1008886590141939808),(1144,2629943),(1146,1562766664964194318),(1148,1292566082363998234),(1150,133605831188693),(1152,133605831123122),(1154,24181431311140196295327758),(1156,138550546104444),(1158,19949416044135956002979846),(1159,626472924476876542457211945160),(1160,9003105606939157643476),(1165,623996742166823858302160109778),(1166,869297544769167533),(1167,5111783787106310499644423416447148),(1169,125908511481958),(1172,8670987639222433071242),(1228,15436726350),(1262,1089996466230231154),(1273,16108011632),(1275,2031846),(1287,116560246309013),(1288,12322934001327489499206),(1289,125359158403281),(1290,16644882646),(1291,2629919),(1292,1445673074652561430),(1293,37782510927659966457446429),(1294,1292568831210160160),(1295,9150666047626010296409),(1296,10551947470165694996502),(1297,9335174030106943537182),(1298,19647110820264355939139598),(1299,1094503917638443206),(1300,1026940026482163865),(1301,12986944725439260139551),(1302,1589788262728417302),(1303,3383611),(1304,1418687215110324256),(1305,1139516820946149533),(1307,96218408665131),(1308,792347517355601883927392223264),(1309,1058439931279917086),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,9298276039463032791218),(1313,2031703),(1314,2031830),(1315,1008911880251637793),(1316,1094477525801844870),(1317,102266997989522),(1318,1085495067303862445),(1319,574470071142725062103885766746),(1320,1062978716488294539),(1321,1085496714558021771),(1322,10551974489564368805902),(1323,1053944579265749130),(1324,139104596893867),(1325,2629947),(1326,725165861937872960),(1327,1139543212648366288),(1328,1121523864993988761),(1329,1139547611231568050),(1330,19647258394216945615552526),(1331,851266649557827642),(1332,1121515068766748853),(1333,3121505),(1334,963850593868234838),(1335,7969714099905478328377),(1336,1139544861915447469),(1337,3514721),(1338,2892097),(1339,1445708812874547232),(1340,29319845686888028321480733),(1341,3121473),(1342,3383643),(1343,2892123),(1344,2842939),(1345,3416379),(1346,2580767),(1347,3121499),(1348,117658415267926),(1349,1134987379708313724),(1350,1139536065151606984),(1351,1139531664957218976),(1352,1414228693312036890),(1353,16980418780),(1354,16644685902),(1355,963857192078991494),(1356,12885614656),(1357,14362869824),(1358,12765628834750780792858),(1359,14362591262),(1360,792729753295634571),(1361,869298093920985248),(1362,1139516820342284448),(1363,1117010368217661497),(1364,16912449623),(1365,1139536064883155144),(1366,3416445),(1367,1121530462063755417),(1368,96768768688143),(1369,8265118744344961491001),(1370,136354475982944),(1371,14315123807345938333762),(1372,136353804664890),(1373,16980418748),(1374,136353804435486),(1375,15101272217),(1376,16644292638),(1377,1139547611231617208),(1378,869297544769192109),(1379,133606032556210),(1380,16309330098),(1381,103366643826827),(1382,29319845722916825407553568),(1383,1058448728581857446),(1384,1062978718233223343),(1385,16644571200),(1386,16644833376),(1387,1085473625686343855),(1388,1139547611231699122),(1389,1094504467595583658),(1390,3383631),(1391,2892111),(1392,29319698112943135964528654),(1393,3416411),(1394,1094503917571162290),(1395,9298280537558256320614),(1396,12765664863547799822362),(1397,1139547611231748312),(1398,10588913033502559690766),(1399,9335151511563212128460),(1400,9187528005075795230806),(1401,1085473625686253728),(1402,1134992872366907451),(1403,8929061886975671803965),(1404,121508115734677),(1405,9334975834338937225364),(1406,66196252509633430609363084),(1407,8265123215508995563547),(1408,16309330130),(1409,842269899086766219),(1411,16242098279),(1412,8486340030308973068315),(1413,16711983288),(1414,132505715417264),(1415,3481969),(1416,1135030266030686301),(1417,69823878608786598065922194),(1418,129206173802669),(1419,3383659),(1420,136351858401432),(1421,626472924366164552817562976456),(1422,2974017),(1423,136352328261805),(1424,37783211921949166198521888),(1426,1135037413930442924),(1427,102816753819802),(1428,1445688469694595098),(1429,19647258443769736931311642),(1430,2028448957264014187361744988487686),(1431,2028404384168011861222355525255174),(1432,1139547610493452469),(1433,455616342022563348727372857480),(1434,119306676412550),(1435,75264598474125008059506897),(1436,2028466290842674116885172300431366),(1437,1116976274834137143),(1438,1445688469694529562),(1439,1085492868750647503),(1440,86441553675596823252877329),(1441,129207784136843),(1442,129207784038539),(1443,3481963),(1444,139104060407989),(1445,103915594293390),(1446,1139544860908855477),(1447,11585073225236054728730),(1448,139102985756733),(1449,1085497268072218825),(1450,1139544860908855483),(1451,14020088508102268911676),(1452,13577366650333239574576),(1453,7084252354570109820987),(1454,1026942225639637192),(1455,1080969475833340048),(1456,7084401006900703273116),(1457,1121521666642092236),(1458,1026942225236975816),(1459,76171514204269013838266580),(1460,7084401006900636123292),(1461,874060931337305936670510252112),(1462,105565532872856),(1463,75264635363109006095352008),(1464,106115020226720),(1465,123617277192009961460531234),(1466,9150454358654194024600),(1467,1085492869623087313),(1468,9298280542513307254996),(1469,136905573728361),(1470,869297544030929050),(1471,106115221528736),(1472,8043744272225300602907),(1473,8929021365024385925136),(1474,1040455772025503878),(1475,9187573055923462799573),(1476,1139544861244612796),(1477,1032515441575152628765896966170),(1478,29319845722898681519357974),(1479,10551929440923711389721),(1480,27808651491856696322809878),(1482,869289846577012881),(1483,127007620407462),(1484,1099011915513651410),(1485,1292566082363932698),(1487,37783212016548400826384464),(1488,11806479192865420607517),(1489,34155733486843123370377230),(1490,13356005721448725102666),(1491,1121528813870252208),(1492,12986944727638752886807),(1493,869298094524833945),(1494,1026944424662892697),(1495,104576031414278396255133725),(1496,76171219020335037466517712),(1497,32342381650910976496230442),(1498,104576695564619044209549341),(1499,8892375597952793968813),(1500,134702725243050),(1501,1292586425275514912),(1502,29319698112917294823981070),(1503,1914091971287842864),(1504,10551803340134145040406),(1505,62871522110311706454532236),(1506,12765709902292852490266),(1507,1562802403186245664),(1508,29319845736440270149648410),(1509,29319698112943136233275424),(1510,1139547611231781084),(1511,76473745632148873740386504),(1512,29319698112917294823981078),(1513,13577312604388730871887),(1514,846779544618852499),(1516,2434149150677748454006948261855266),(1517,1873550777474809888),(1518,569517707998579937309006938246),(1519,12765561280206010277917),(1520,1085496717980852429),(1521,5050916748228279694518374927663136),(1522,309517654397557380915957006361),(1523,1855597951952060448),(1524,9187577559523492823249),(1525,8966176068551625236614),(1526,8707921672962785788108),(1527,8265136760399987286172),(1528,9187577560621595115701),(1529,1630433372470599754),(1530,1139544862049927341),(1531,1013416031648415897),(1532,1508768004824694864),(1533,136904768421977),(1534,37783396483989137116569680),(1535,1562802403186180128),(1536,10551929453568162258970),(1537,123616834470152191827386402),(1538,73450914556265487358607560),(1539,1121530463137759433),(1540,8560329705974331457736),(1541,65894353303314524758671559),(1542,10551929453568162258958),(1543,74962256293719262832951494),(1544,1121530463808970968),(1545,62870046267194771252543623),(1546,114857140314817161924935740),(1547,12765561280205473407007),(1548,9298276039463033012434),(1549,240188175867049786649616834577),(1550,3579082724901046706193),(1551,5050916748228279694518374927654944),(1552,869297544366383261),(1553,1139547610761617589),(1554,106115020071065),(1555,13356465095208189386826),(1556,282280554205729115229634494482),(1557,76171477315273469722001586),(1559,1441249191900184608),(1560,134156727500883),(1561,134156726722611),(1562,24181431311140196295327761),(1563,34155069322960886986653713),(1564,1288108110657085466),(1565,1860065263333138458),(1566,10551947485558790660121),(1567,623997044324487282064988283088),(1568,1139540462862344379),(1569,9187573055923462873301),(1570,1292601820317450300),(1571,2332724719933924086383570313297926),(1572,117657944973335),(1573,27808651527870649867649046),(1574,102266662445191),(1575,34156139369251542462447686),(1576,1139544860908806301),(1577,76171292834334579537576138),(1578,911199133549191299056666550380),(1579,792729753094414482),(1580,1657421977235554384),(1581,297140974714950986839901093940),(1582,96768768655499),(1583,1288114707726852118),(1584,15975290227836303171606),(1585,1121529913046376658),(1586,75264524642109967228846280),(1587,136903694131257),(1588,34155991687204313848217632),(1589,12765709898993713274909),(1590,8892357580805304320145),(1591,544757697290793403921059741836),(1592,1661881594988331040),(1593,8707921672962987213006),(1594,1121529913046393045),(1595,1121530462130938037),(1596,29319845722916825407553565),(1597,12765628834750780817487),(1598,827042477460455760500823244872),(1599,1932097572630626384),(1600,1139536064882999453),(1601,132506990280785),(1602,279806791223248859707182989344),(1603,11806353092076122865689),(1604,614090803558148201128545378504),(1605,14020088509751939129436),(1606,1085494518957662409),(1608,1558361479949549659),(1609,1085473625686147217),(1610,1121523315976626377),(1611,8966203116541158547657),(1612,1094504467595583690),(1613,132506990485680),(1614,1139544311555875029),(1615,1139544311555596466),(1617,12027736550504451858443),(1618,1121502422235340957),(1619,1715924790516842528),(1620,37783211944482009621430304),(1621,16242098262),(1622,102266997989527),(1623,127008761258150),(1624,1139516821147566234),(1625,29319845722916825340444701),(1626,1135043461982617789),(1627,73450951463264434129682638),(1628,1089973925906169995),(1629,29319845686869884500394006),(1630,1099011914909311157),(1631,5132051339918259620950751416254652),(1632,846779545692643467),(1633,7121271962754857803806),(1634,10551803352778528759833),(1635,1058449279075852442),(1637,9298244509318174605513),(1638,10588994098295986184221),(1639,626470808782878213465190285513),(1640,534854176828936409132123234440),(1641,76171514204269013838266569),(1642,1441253589946695712),(1643,136901546647657),(1644,262473513392650549699564290058),(1645,34156139261164601313984526),(1646,37782916796570231252451357),(1647,127558852821166),(1648,1139544862318362829),(1649,136905573728345),(1650,103916332540050),(1651,136905574121529),(1652,869298093987979421),(1653,9187564044325960188108),(1654,1121521666105204940),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,1121521666105114777),(1658,1121502421899804825),(1659,76171514204269013838307544),(1660,1139539913106604205),(1661,1121523865061171353),(1662,11806479192865622130720),(1663,11806479192865622065184),(1664,1139539913106481325),(1665,1139547609687875765),(1666,76171514204266814009647305),(1667,247605539200120032794440384522),(1668,127006881423459),(1669,1135041812513849533),(1670,1139540462862180509),(1671,1139539913106366621),(1672,76473450479742294387597524),(1673,5050854819189338533401534304747552),(1674,309514329630174497402702397472),(1675,1589821252104175642),(1677,1094477525197996179),(1678,27808651491856696255627278),(1679,1099011913835520147),(1680,34156139369260888915304480),(1681,12987052816778589241376),(1682,74962256293719262833090758),(1683,1589832797848731696),(1684,8965964399367460831366),(1685,1562782060006162458),(1686,1139547609419415733),(1687,227808473021290068920909422617),(1688,1139516821147631786),(1689,10604142622),(1690,1139544311153000629),(1691,2974031),(1692,76473745654662473696542925),(1693,1139544858761240749),(1694,614091710584585833374241325254),(1695,68613440138143526198296711),(1696,4612122915974116933661),(1697,1116928445541433369),(1699,309514329630138468605683433504),(1700,770207355635908746),(1701,1094503917571096746),(1702,14020088505352482938909),(1703,117660697698485),(1704,309519165923712737481087778833),(1705,7896075754493575372886),(1706,114859759342597481028821024),(1708,932341891634380945),(1709,1026944424931295389),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1712,851283146058317978),(1713,102816485294234),(1714,12081004598),(1715,842272647530389658),(1716,68917036841262571194646621),(1717,29319808829438021958082586),(1718,133605831155925),(1719,792729752825897095),(1720,1085463728873414798),(1721,1058449279075868826),(1722,240188176272918691969226989599),(1723,1094503917571219669),(1724,72846377854976078946623630),(1725,1085463729074946190),(1726,981904030141407378),(1727,1035924132972314758),(1728,1139544860908757171),(1729,8633913992245169733770),(1730,106115488948257),(1731,1589821252104241226),(1732,29319845736440270149992480),(1733,1094478076094881962),(1734,8670987648019868237962),(1735,34155733468823776722681870),(1736,869298094323531929),(1737,1121502422637977753),(1738,106114751537206),(1739,1080994218401956011),(1740,8117414157133615882380),(1741,76472675500278829288685715),(1742,1121523863249158325),(1743,106115556941878),(1744,70427603630808318149271692),(1745,139102986313901),(1746,8412584591307564245127),(1747,601709892008019875145216278732),(1748,1121529913046163637),(1749,869295894964723857),(1750,106115557187638),(1751,103366643761299),(1752,16241639454),(1753,614091105752709613889171071176),(1754,544755278406032920444406988938),(1755,869296444452053046),(1756,10551947455322220896270),(1757,5829873742162616893457),(1758,5111783787408652626005325860470984),(1759,9298023808193931911324),(1760,6936818041062713122950),(1761,1094498968359354514),(1762,8633913992245169840270),(1763,9187577552375190749368),(1764,64684099083895969310842941),(1765,788210208669253766),(1766,1085495065357689003),(1767,11806208973588706598929),(1768,76473561110659443088392348),(1769,15369437304),(1771,127008760782983),(1772,8892357583554284716208),(1773,1121528813870399654),(1774,15200626076827052007456),(1775,1139531665762648237),(1777,1121528814205796553),(1778,1139544861915439277),(1779,129207784546474),(1780,34155069304946488477171729),(1781,13577312602188029493265),(1782,7600896314770914394139),(1783,15436611648),(1784,1121528814205788361),(1785,554631293739219619095316447264),(1786,12987070831177165439005),(1787,68915892971992665942253714),(1788,102266662387770),(1789,27808651518889292021841934),(1790,1026919682899566764),(1791,279806791223253364956681854990),(1792,846779546095444138),(1793,846779546095444141),(1794,56826413414915840278773790),(1795,98967590518814),(1796,105565197271104),(1797,8892118868581959295122),(1798,7084337941660231131200),(1799,9298244509318241452204),(1800,8892118868581690892434),(1801,534850549165912247018506551430),(1802,7084391984856363483200),(1803,102816283992218),(1804,136352328261811),(1805,8523413693231168536710),(1806,1094503917571063974),(1807,8486466149785069477952),(1808,102816753819818),(1809,9335142475223274987690),(1810,995415378779332754),(1812,1139539913509134509),(1813,1139539913509036205),(1814,842269349196808334),(1815,1080977166776803345),(1816,1134992874514653275),(1817,8892199937224012447774),(1818,9150287705671201398812),(1819,9150566928848098377817),(1820,8892375604000980631728),(1821,8264979100320718872634),(1823,846779546430816403),(1824,12322906976431257542726),(1825,12322906976431257542670),(1826,788217355763310608),(1827,579410346652172238704782163984),(1828,9187505475537685807239),(1829,12986944725439192760337),(1830,8633787863964255625246),(1831,1139547611231781052),(1832,14020088509751536353357),(1833,869297544769216672),(1834,9335151511563211866284),(1835,626471413208682846405227020459),(1836,6899802946929194852494),(1837,71032730812578761746538634),(1838,64684652580778379609120799),(1839,123709286932626),(1840,463043982848657011876903919646),(1841,15436333086),(1842,1026944424327389329),(1843,1067481219825541326),(1844,96768768532615),(1845,132506788806686),(1846,9335115476167445512380),(1847,9187347845151808798750),(1848,1085496717980590253),(1849,134702725243019),(1850,130303873360038),(1851,10603913246),(1852,12987016787981905813536),(1853,65289410570967669760229521),(1854,1139516821147680944),(1855,8892294512816187367510),(1856,9187577559522083061790),(1857,1058432781501906974),(1858,1139544862318485692),(1859,1121520015226929305),(1860,1139544860908757149),(1861,8043492053604476100638),(1862,9187532497135450030186),(1863,842269899086880907),(1864,1121522216330772632),(1865,75263159357832243644145800),(1866,1085473625149415478),(1867,869293696008462390),(1868,109961297395849),(1869,65288783476248604570755208),(1870,9298167905236373741599),(1871,716156463526002742),(1872,70427898891316682862829716),(1873,554662729721712285920464666768),(1874,1008925627905581208),(1875,9298276039463032750258),(1876,37783211921949165929889821),(1877,15637995687),(1878,125356406603948),(1879,1121530463808970936),(1880,9298086833846011830353),(1881,7600761199081552486428),(1882,8744810635517526139046),(1883,37782916841612276182507549),(1884,981899631557959818),(1885,72846414752945283790135462),(1886,8671001163217602461900),(1887,1058471821681836238),(1888,129207985979598),(1889,16175112368),(1890,13356005721448725102634),(1891,792729752087707787),(1892,1117024664487215270),(1893,9003105606939359002838),(1894,8265069165717538734161),(1895,9298240006267967209642),(1896,68915413334124900717248646),(1897,8412584591307564245134),(1898,12765628834200420999194),(1899,13355924648408021327914),(1900,8043492070650799120522),(1901,1067447680156934282),(1902,8412584596256037666991),(1903,1139543211641372845),(1904,1067456478330634413),(1905,4624899479266078854838976766886022),(1906,15235186860),(1907,8412526040113690525830),(1908,1135041812513841332),(1909,8929151952371149840465),(1910,9150566931049000927325),(1911,65893947393870761792094364),(1912,61057653761021002545733686),(1913,1058449279075877039),(1914,123615100178952994481725446),(1915,788223404419457159),(1916,52896334436872588398510110),(1917,9334903784443359772702),(1918,8634121186418619629703),(1919,15680241428791619756111),(1920,136903225057464),(1921,842270998598623371),(1922,851276548451647627),(1923,9298240006267967250602),(1925,8634004054886834593822),(1926,8080516174183870578843),(1927,1094501713648107550),(1929,1022419932166848682),(1930,1139513522210095258),(1932,9187577545776577282200),(1933,98967590469656),(1934,10551929462364255281166),(1935,128654941454442),(1936,846779546028318867),(1937,1026919682631098506),(1938,9298276039459945726124),(1939,113261778665550),(1940,981870484633411611),(1941,86446239585456102966550542),(1942,1139547611231748280),(1943,1121528813870399662),(1944,8265123242997524987979),(1945,264946977058585753522872246294),(1946,1139544861982597307),(1947,8486295003659689410694),(1948,123157383315552),(1949,684626314707345437),(1950,16174817457),(1951,2031858),(1952,70729023428980979902242951),(1953,711654509138894875),(1954,6862891406993494630427),(1955,7896044219949998620695),(1956,100953939941839588544659470),(1957,1008885483583037465),(1958,68915413320599808318160912),(1959,869298093987979409),(1960,1139544311555645621),(1961,11806208974138932191257),(1963,968367938397724810),(1965,41875225666782005104206695762565955729),(1966,16242098231),(1967,16711983320),(1968,102266662445195),(1969,869298093920878737),(1971,9187406391946964574286),(1972,1085463728873529489),(1973,869298093786661009),(1974,27808651491857247890653210),(1975,119861129715802),(1976,14362239062),(1977,8744693534779314937998),(1978,5903674260600472584327),(1979,15975317252734481530905),(1980,1121529912375124149),(1981,963876435008823382),(1982,1630397080600928330),(1983,7896017208799139078230),(1984,123315045737123898500644930),(1985,106390084321065885076029457),(1986,8215316761691995404733564278341698),(1987,64684431138816591129526358),(1988,8412670172893012959369),(1991,1058470721363820599),(1993,1058442681200525451),(1995,2069018727022511956627962493747206),(1997,7895909093815544946774),(1998,70729798237268071574225031),(1999,1121530462734844057),(2000,15436791894),(2001,72846451650961772264423600),(2002,623997044324487282614945054891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc0b5801d1669 0x29e218dc329065e 0x1e7c3af81c3015a 0x295a056c385079e) (w 0xfc167841d000a 0x5ac18d8585085a 0x47404280ad02de 0x1e743b28bc103da)) (q (w 0x5f41c289a7079e 0xcbc19482d1129e 0x1a62056c2e91092 0x2a3425c855b1d42) (w 0x26ac056820f0e4e 0x2b619783291176 0x2f0408e87bd02dd 0x29cc3ce8765134e))) (q (q (w 0x83e1c283cf0f4a 0x2f0408e8abf02dd 0xf3c3ce8765041e 0xca419780ad1362) (w 0xb441c282b1076e 0x22ec0e7889500d6 0x24cc00d89b712d2 0x1c2c522406b929e)) (q (w 0x2b64d38cb30a5e 0x20cc107c7db175d 0x2e244c789a50637 0x199c4d780ad0b8e) (w 0x1cb439585850d2a 0xb8c42488e70da2 0x2b6168817d05d2 0x4a409684ef1671)))) (q (q (q (w 0x26945e08bdf182e 0x167c0e0898f0822 0x29f43af85c7151a 0x1e743cf83bf0eca) (w 0x26c43be83cf0b0a 0x26a4168806b015a 0x26dc49988e51356 0x5f44b483850036)) (q (w 0x253c45d81cf112a 0x17fc30e8eb480d7 0x3cb4387842b0c76 0x29141db8ad906b6) (w 0x6c4db87290572 0x6c34389b6815b 0x226044879c877f 0x1fc45228ce30bc9))) (q (q (w 0x5f41c283290c86 0x13ec2b985bc883b 0x1b1439584750d76 0x8c13744b98d0e) (w 0x199c3d7880e89df 0x18c4387860119e6 0x2a9c79686c915b2 0xf322adc9ab067e)) (q (w 0x6c4db855b0112 0x253c44a817d070a 0x15cc35d408992d2 0x161420e87c1134a) (w 0x269c04483bf015a 0x22544b4801b136e 0x3e7c5224089929e 0xae41db80ad8652))))) (q (q (q (q (w 0xefe00d89b70e52 0xf345a58c3b0f39 0x1b243688aa7076e 0x25a41c2801b136e) (w 0x10764a7889502fa 0x190c3f08c3117bd 0xefc2c2859f134a 0xe1400d89b7083a)) (q (w 0x253c44a817d12d2 0x1ac45d81cf0112 0xefe3648c308113 0x190c3f08a4517be) (w 0x1b142c2859f134a 0x1ac04484b902fa 0x253c0e78895070a 0x22ec4b4801b136e))) (q (q (w 0xb24083872c80d7 0x63c2618a208113 0x1cb42c285ab134a 0x26dc4a785dd0d0e) (w 0x1ac45d8c490036 0x1d943ce8f52820f 0x22541c2817d03ce 0x253c035886f020e)) (q (w 0x1ae45d89691266 0x2f7a083c03d01b5 0x44c19a41cf8b1a 0x10760358caa8593) (w 0x32ac4db80891265 0x12e60be836a8113 0x2da2044c01b0111 0x1b245e6872d0572)))) (q (q (q (w 0x26dc0448cab148a 0x26ca20ec01b083a 0x253c17d830100d6 0x116c596406b9266) (w 0x4b402684c389d6 0x15b42f285e70252 0x29cc5108a3d182e 0xdac3cb876d0fbe)) (q (w 0x269420889a7031e 0x26042d58c810b6a 0x22ec47289ab1352 0x5f4594455b8b0a) (w 0x4b402287328bbb 0x5f45e081ed0252 0x1db40e182a10e76 0xd041b587970ec2))) (q (q (w 0x26041e783cd0686 0x25a449988e51352 0x38e2022c17d0b0a 0x177402246438c6e) (w 0x22ec499855b112a 0x4b402584c2808b 0x15b42f285e70252 0x7ac0f6836f182e)) (q (w 0x1d945178a7d14e6 0x130e0c7879d0f4a 0x1341b78a81182d 0x4a409687330096) (w 0x12e0c781eb03da 0x15b42f284d10a81 0x1d9c3b28ae30fce 0x1ec456189b30096)))))) (q (q (q (q (q (w 0xd0c2af873b04b2 0x260419f8aa7068e 0x50c49988e51352 0x1364b4818f0822) (w 0x26c411784bd020d 0x1cec16c82db1092 0x26040f6804b010a 0xb440c788e51352)) (q (w 0xb6421c84a48097 0x96460187cd04f6 0x1ecc3da87770f02 0x179c02984eb08b6) (w 0xdbc60b856d0bca 0x1d945418ae30fce 0x1341e8804b0ece 0x10444d3818f0986))) (q (q (w 0x16ac64085b5134a 0xe0c1c28381112a 0x26ac4d48981008a 0x22ec4b4893311ca) (w 0x13ac13840458b0a 0x15b419e85e50706 0x3d4c6af83d108b6 0x32ec57187430fce)) (q (w 0x1d9c3b487650986 0x269c0c78a211722 0x32042da89a50822 0x26ac4d489810b56) (w 0x12e1a2858511ca 0xe140be88f91989 0x21bc624804b112a 0x253c035841d008a)))) (q (q (q (w 0x25a400d89b71266 0xcc37f40459176 0x26dc0ff88950b6a 0x11410689a70036) (w 0x24cc7ae88bb12d2 0x12e73285f8808b 0x1f3a026c21f1511 0x13ac20c82ff086a)) (q (w 0x2d3c1b5856f0bce 0x269c2c68d5d039e 0x17244c789a51702 0x29f453985d50b9e) (w 0xf3c3ce87a5145e 0xe1402289331352 0x25a44a78089112a 0x864544405385a2))) (q (q (w 0x2254022896900a6 0xaac1db40538112 0x41e364872c80d7 0x3d041948eaf04dd) (w 0x203c15c8eb5076e 0x29147ae86c9179a 0x14c00d89b71266 0xcdc1b540538112)) (q (w 0x1e9c3a4812d879a 0x3d72138ce790fe2 0x291402982ff820e 0x163410c82711362) (w 0x263c4d28b81134e 0xe142ea85cf0b92 0x24cc4a78089112a 0x1144b4801b136e))))) (q (q (q (q (w 0x13424b80b080a7 0x212436b8ce70113 0x18dc17182e911ce 0x3e3c48840b185a2) (w 0x1b5c395867f1eba 0xce170803311ce 0x3d74437855f1585 0x2124044833f068a)) (q (w 0x32042dc80b10066 0xb442c289ab0b6e 0x26c417488488067 0x86453c8271092e) (w 0xcc44a8b81070a 0x1c2a019c58505a2 0x18dc5868c9b0e42 0x393c32d8bd28113))) (q (q (w 0xb6c1bf838117b2 0x2c3c1e883cd053e 0x1fac3788f5d0f4e 0x23944d48e790fe2) (w 0x1e447340b18dee 0x26c01e80d31d26 0x13410e884910de 0x18d4796427183f2)) (q (w 0x1bc47ae833f135a 0x2244d882710162 0x26ac64085b90822 0xbec1df40898b0a) (w 0x2d3c1b581cf1366 0x221a058ca2f14fa 0xd0427a84630542 0x70c2f385e50686)))) (q (q (q (w 0x1f9c1e683cf0382 0x864058879d0eba 0x22444a8b81070a 0x26944d38a450066) (w 0x17542e785c9131e 0x25a402280530b0a 0x253c47289a91302 0xce00d89b71266)) (q (w 0x21bc6248b411349 0x2fda022cd530b56 0x328c222405386ae 0xeac1d788e68113) (w 0xcc00d89b70163 0x291449982ff039f 0x1c3a138c01b136e 0x114121872b08c2))) (q (q (w 0x179c1eb87f10ede 0x128c1d586d706b2 0xb9416f884911ce 0x1e3c4d885851356) (w 0x11645d89a71cba 0x21240c784a31975 0x16142d58235134a 0x29646ac429f9176)) (q (w 0x26cc24a86c9131e 0x90c0be8f711976 0x239c624829f112a 0xf641ea835906ba) (w 0x269c72e8045039e 0x29143c789b1129e 0x9c445d85850066 0x31da022c01b136e))))))) (q (q (q (q (q (q (w 0x26ac54685590dae 0xb7c2f883d8839f 0x11405881cf11ce 0x2914019801b136e) (w 0x2dec347404584e2 0x73c0fc8c70839f 0x128c36b835907ae 0xb9416f884911ce)) (q (w 0x73e3c789b105a2 0x1b240f98a590595 0xf541ac88e71eba 0x269c05881cf07b2) (w 0xb7c1ac88e6839f 0x2c411683d907ae 0x9c42c28045039e 0x6c4db8033148a))) (q (q (w 0x11d41fa401b9266 0xf5a019c69d161a 0x6c48a404586b2 0x2c636a8b3e8037) (w 0x22ea0e7c101061d 0x1404019422d9892 0x9c61ae8f9e8067 0xa7e2c5818f1715)) (q (w 0xa7a150c5ff1c35 0x28bc14fc18f1522 0x305a17fc79d0f3e 0xba434e43838872) (w 0x1ddc3ea8540877f 0x111666b871a883b 0x116e15482b50ca9 0x1a7434f867719d5)))) (q (q (q (w 0x118e25b8c6c88c3 0x3a461444a588c2 0x1caa261c36d06d2 0xb1a268c32d0652) (w 0x320227acc5d052a 0x2b0c79681070856 0x18cc25e869e8a83 0x13602688ba897b)) (q (w 0xc122adc91f0d35 0xe8c6b243058f0e 0xa2466045dd873e 0x19de372885a8cd3) (w 0xf0233fc09511ad 0x1bfe1bc837d0556 0x65e39c875b032d 0x1c6e15c82af06f5))) (q (q (w 0x2ba393c6e512f5 0xb34057474384fa 0xb4404282670ec3 0x93407483048ed3) (w 0x93616380ae81d3 0xdda182c2d907a1 0x1464516476d8e86 0x312a3becbc90bca)) (q (w 0x1df63be85110a2a 0x1c723c3c05903c1 0x17fc6f347af8b16 0x23c04881968f63) (w 0x1ef61458ef6832f 0x1f0635986b5003d 0x1f3644185cf112d 0x24f23eace310b36))))) (q (q (q (q (w 0xac418c48038dde 0x18c45fd480f8572 0x29605282ce910f 0x35c2472c6f3126d) (w 0xc9c38748f98186 0x3abc3588624923f 0x26ce5738626929f 0x26d649e86311281)) (q (w 0x38bc423849510ad 0x28d637589c4945b 0x253a540c17f1719 0x7141bc494f8c62) (w 0x1bcc4014a8983a2 0x162c24b89909007 0x158a553c5e50bd2 0x1c3c38685010856))) (q (q (w 0x2c1617082ca8857 0x350c4334b2384fa 0xd244354b299676 0x49c43043499676) (w 0x3c8a093c50f1892 0xd6c3874b2d801a 0x1b244884b3b8dae 0x2d3e7728ad89683)) (q (w 0x2da6007800d035d 0x2dee1d283a11e71 0x3b823a2c7450d15 0x16345404b81874a) (w 0x2e2658089e69503 0xa4e1bb8acb0525 0x194a4eec9e713b9 0x331a5c6cee5165a)))) (q (q (q (w 0xe9476f4b91874a 0xfcc2de8a929727 0x1fb473c4b9d87e2 0x39e43f68bd297af) (w 0x12546938e788fdb 0x21742c5884a97ef 0x30b62858a0e9853 0x281a618ce8b119d)) (q (w 0x6ba61dc8a3072a 0x2cb41be4c4b80ba 0x83c6dc4c6d904a 0x2cb45b4837c841f) (w 0x16642ca87b486fb 0x16663b78db88b2b 0x288a3bec18f0ef9 0x20945a740e381c6))) (q (q (w 0x222c37388a6969f 0xde3a6803696d3 0x24d23a6c6310e25 0x3b92638c9a50262) (w 0xc241494c7786b6 0x3286141837a991f 0x77a651c1a31f0d 0x1c0d74cab80f2)) (q (w 0xa143294cb3800a 0x20941be4cc18e36 0xdec15681d886fb 0xe8c6504cc58746) (w 0x240078f4c9943 0x33262cd88a4998f 0x335e1d083a518d9 0x6da673c3271049)))))) (q (q (q (q (q (w 0x76a675c005000e 0x1b543874d1980f6 0x350e1da8caa9a4f 0x5aa6a2c03d01b9) (w 0x16e46ef4d578226 0xecc0ee4d59876a 0x162c3be4dd58226 0x378603780d29bbf)) (q (w 0x103a028c0510885 0x110e229852d000a 0x1d94541879d0259 0xed4727412d8ece) (w 0x10cc64c4e278cde 0x19bc22986549c7b 0x172c2e88d59050a 0x3a2e79889d09cbb))) (q (q (w 0x3a4e2e685d51179 0x3a4c45c85cf1321 0x1ce43ad81949d27 0x173c49a40eb81d6) (w 0x87c41b41959162 0x193476547398432 0x23223adc72b0e5a 0x3a863158e6b0a3e)) (q (w 0x3a0e37886ed1d05 0x311e2b78c470ad9 0xd6c765c6cd0e1d 0xe8c1cf8e069dbf) (w 0x266c32e899c9dc3 0x29d653a8e789def 0x2682784c39f11cd 0x26da1a3c931068e)))) (q (q (q (w 0x200c7d04aa99552 0x3c5e73c8a049e23 0x34004800f0fc9 0xed41d98df89e47) (w 0x26b437589f49e9b 0x1b8c46249ad960e 0x3c3eb49f5919a 0x224a583c00d0012)) (q (w 0x162c4e04f558432 0xadc0ed4f599402 0xaac14843b98772 0x40452542918ca6) (w 0x1ae27b2c6b70d72 0x1caa7b8c6b7039e 0x194a7c3c3770d62 0x299c4474f8b8572))) (q (q (w 0x3e36366870c94cf 0x34f25f5cbeb1bcd 0x15d43974d3d87d2 0x3e56100888e9f23) (w 0x1e4a7ccc58d111d 0x16345d74fa18ce6 0x3ea615c869a9f4f 0x3eae0c6843f0ae1)) (q (w 0x237a7d6ca870e31 0xaa45964faf8346 0x3c37687d29f63 0x3ece6b28009001a) (w 0x3ed637686e91279 0x23467da88d11285 0x3e9c10085990fc1 0x10e40bf8c368b33))))) (q (q (q (q (w 0x209400785b29f6f 0xebc1d58ee49f73 0x36dc37387ee9f77 0x138c2964fbd86ae) (w 0x36e27e0c1351f7f 0x24d27e1c58d0f16 0x20da7e2c9c70dce 0x39527e3c2010416)) (q (w 0x16ca7e4c25f0756 0x174c7dc4fcb904a 0xcc435c4fcd8b9e 0x14740b74fcf8646) (w 0x31423d4fd18a52 0x3a7446740cf819e 0x3f367728fcc9d3b 0x239a792c8251e49))) (q (q (w 0x28327e9c37d0b96 0x36427eac9470dce 0x1ac46784d91872e 0x3f6640a8b589faf) (w 0x20e27edc25f05e9 0x2f026ddcfc71b76 0x1e6434e4fdd8402 0x3a0e74188b08f33)) (q (w 0x25827efc6e710b5 0x2cb27f0c92b0dce 0x3afe7728d8d1d7e 0x22627f1c39907ad) (w 0x1b944d04fe583fa 0x97c3688e549fcf 0x3dae1cc8f6a9fd3 0x3fae1bc8acb035d)))) (q (q (q (w 0x3fb643d821d12ed 0x3fbe106820710d5 0x3fc6106821d10c1 0x3fce4a086e71409) (w 0x3fd643386f110ed 0x3f2e0078ee51f95 0x3c006800911d5 0x20d41758f1a9fef)) (q (w 0x21fa7fcc20b040e 0x217a7fdc6e50246 0x220a7fec2070402 0x3ff67fe88610426) (w 0xf5c1ea82f10485 0x2c1e4f18b069fff 0x4006436853f1341 0x20d27fbc9bd1fed))) (q (q (w 0x400424b885b0a7e 0x3d3a801c5e50bce 0x2cb4698500585d6 0x21bc10d8848a00f) (w 0x402e4288cc6a013 0x3cec42f821b106d 0x40161d790049e77 0x40366a582af1931)) (q (w 0x403e440853f1419 0x2c442e58f9b136d 0x37b45c74f9b8bb2 0x166c4d1501190da) (w 0x162c75850139126 0x403a80ac5e90bca 0x405e80a90030b16 0x179c8008495143d)))))))) (q (q (q (q (q (q (q (w 0x218250fc5d90bca 0x20d2800c20b0436 0x40068008839040e 0x26fa7f3cfe7131d) (w 0x271a80cc9a50dde 0x1b9444a4f6f9ede 0x17fc4ad501b914e 0x268c77b871ea03b)) (q (w 0x77c2848118a03f 0x1ba44bc502183b2 0x374e6e98824a047 0x40961d683a91fed) (w 0x782813c2351925 0x40a61d683d50566 0x30a44e48e37154d 0x2722553d003202e))) (q (q (w 0x16ea71bc963031e 0x8d45ca501788de 0x25643718960972b 0x40b60c78842a057) (w 0x280a817c3ef0ac9 0x125c42c5031892a 0x11c4535033933e 0x262c48189e9141a)) (q (w 0x183c311490392c2 0x340048ee69317 0x3b9e1d7882493d3 0x29c269dcd3b1ca9) (w 0x38ec4a84a71875e 0x21446128cc69c77 0x2542663c20b1f8e 0xf5a7e3c88d02fe)))) (q (q (q (w 0x8044815035875a 0x288444b5037914e 0x227479150399782 0x40ee37588ba9e47) (w 0x40f6758859b1d65 0x3dca81fcb571385 0x3dce33e867b08e2 0x41064df86e3138d)) (q (w 0x3ea61768fa907b1 0x34c06c84290081 0x10a61d68af28083 0x302579c2bb1db5) (w 0x1bcc7c740c18032 0x32860d18ca09db7 0x3d327c7c35d1f79 0x8840cc4f4d874e))) (q (q (w 0x1f5638a87d48333 0x3fba72ecca11cb9 0xfb46824fbd9ff2 0x2f663048bd89a0b) (w 0x1b0a683c24b1a0d 0xfac321424f849e 0x1b0e0fe8fb68c87 0x1182023c201008d)) (q (w 0x984252446184c2 0x37e13080de894b 0x34122adcec30ab5 0x182c1274425884a) (w 0xce7618032849f 0x2a02252c2ef0949 0x86450d4a818402 0x34161008fc29437))))) (q (q (q (q (w 0x120206fc3b501bd 0xfac2644fb7892e 0x3f0e1578b2c8993 0x35aa7fcc825200d) (w 0x19d434e4d6b830a 0x410e1fb8430a00f 0x274233bc6771091 0x167c48850458cba)) (q (w 0x41260918bc0a08f 0x412e46481fb1145 0x386a1fdc49907f5 0x24006800f04a2) (w 0x411c549504d9dca 0x228a823c61307e6 0x413e43d88c92092 0x22fa3b9c773007d))) (q (q (w 0x36ee6dd884d1fca 0x3f964d8904f12b9 0x27e2827c58b0bc9 0xeb455150518dc6) (w 0x412e825887a9547 0xdb2829c1fb1131 0x240c4eb505584ee 0xdac6198bde9207)) (q (w 0xf5282bca2f14fa 0x416e1d6905985be 0x12e282ecaa3015d 0x23f460c44b9871a) (w 0x184441286b8a0bf 0x4186538872b1dca 0x22e2831c2e507a9 0x1b8c4eb5011a022)))) (q (q (q (w 0x29fc54e5065939e 0x419e0c2858d1cf2 0x2a72834c18f186d 0x9f4596506b830a) (w 0x3e4e04a8f92a0db 0x41be16582ad0081 0x41c67f78ff11169 0x3836706821f1c89)) (q (w 0x329e2c58ca70f5d 0x3902839c6e312e5 0x67c7d75075892a 0x385445a8201111e) (w 0x6a40ce87e49c2b 0x3e567ca88b49f5f 0x1aea227c28d089d 0x3e644b5507789b6))) (q (q (w 0x86410688829f33 0x83445c4f959f2a 0x834462507992ce 0x41f6371907b92e6) (w 0x25d44b58ed512cd 0x5bc59a816aa0ff 0x67c106879a966b 0x352840cf951c2a)) (q (w 0xb8c7fb5083807a 0x421e123816ca10b 0xc12844c0951ae1 0xe1c37d430586a2) (w 0x3602845c58b06a3 0xd444fc4d81864e 0x40ae81586e312e6 0x423607e80ff0d7d)))))) (q (q (q (q (q (w 0x423e4638a9d1171 0x38540d582191f5d 0x3e540d190809c2b 0x420647e85ba9f5f) (w 0x2112848c4f907e9 0x1ce639c888f042e 0x424e461820d12e1 0x42565418387053d)) (q (w 0xb3a84bca0f02d9 0xe54446506da0da 0x41de3679076a133 0x2a867698aa10019) (w 0x1afa84dc11903c1 0x15247af509d89c6 0x183c3088698a13f 0x103e211840ea143))) (q (q (w 0x25324c5c98b1a49 0x349645c88930972 0x21e2456c65b1159 0x9dc3ff50a38242) (w 0x429658b86448fff 0x20a093c1270459 0xe545ab422d8566 0x98c1af8b0aa14f)) (q (w 0x21042208940a153 0xd7c38950ab9262 0x42b660886310db2 0x42be4208d511255) (w 0x46a724ce4907ad 0x42c60b681730656 0x3f52859c2cb015d 0x24b285acb69071a)))) (q (q (q (w 0x2a744e443498692 0x114285bca011346 0x1bc44ac445188d2 0x270285dc92b2173) (w 0x42dc2b6903fa07e 0x1a7285ecaad15c6 0x9cc3ba50bf9d6a 0x355414c860b0fa2)) (q (w 0x1c7427684d919fe 0x197475b50c1879a 0x25ac4ba896712fa 0x430275bc977111e) (w 0x23441b50c381da 0x8240ff8836a18b 0x432637389fea18f 0x2172865c18f0ad9))) (q (q (w 0x433e24090cd811a 0x434651087db2195 0x26fa3e1c7c316b1 0x405a4dfc9350de2) (w 0x48449850d38992 0x3cc469788bea1ab 0x34be49b89d110e6 0x22fa86bc2e3015d)) (q (w 0x3d2e80088731e96 0x2742800c1211e65 0x264a86ccf33030e 0x8344ba5079a0f2) (w 0x8344b550db93a2 0x437e17480aea1bb 0x24fa870c4750d3a 0x39418150c9a192))))) (q (q (q (q (w 0x9cc16a83150672 0x33fc1e68a2106d6 0x20c43d3876f0e92 0x259c0c78387203e) (w 0x22e44ca899d1322 0x305c5438b568607 0x274479888bf070e 0xc564b689d31372)) (q (w 0x231a80fd0dd1179 0xea402250dda1b6 0x2143bf80ae808b 0x2d1c4268a3d0c92) (w 0x1f843ee8c370ede 0x22fc32e8c17031e 0x274c4dc89d11e62 0x30de17280d88eff))) (q (q (w 0x21746128b951211 0x29f454e50e39102 0x273c3788936a1cb 0x209c5ab8ff2a1cf) (w 0x3d0c7b650e994fa 0x7fc44b4f6d8872 0x7ec45a50eb917a 0x217a876c88f10d6)) (q (w 0x3cf401950ef840a 0x25d410e8878a1e3 0x25dc24a85eaa1e7 0x198440d4d159a2a) (w 0x9cc47d89e109da 0x33f45ab87af0e3e 0xd9a87ac3871aaa 0x43d44bb8b570cba)))) (q (q (q (w 0x2a7421c85691a2a 0x2c5c53e87f10f4e 0x17943f48aad0fce 0x25ac1c3903e9a2b) (w 0x31fe63f882ea1eb 0x43de4e190f5092a 0xc0e4d190790605 0x345460b908b1169)) (q (w 0x17943f38a7d0872 0xdb407390c0a117 0x63c51090cb070e 0x422c46388f712ea) (w 0x1dbc3a48a7d155a 0x1fc43f387e90f4e 0x31fc5ab40e78bca 0xe1c10688c9092a))) (q (q (w 0x22d424a8d7498ff 0x437421c8c7f12ee 0x39e2ec90f701ce 0x31fe4e183831191) (w 0x29f421c83671539 0x23452a4367962e 0x8d442589351aeb 0x2862845c7f10ede)) (q (w 0x3af250ccf530242 0x2a445c54ebd8c1a 0xfa41f585baa183 0x43e63668c10a1bb) (w 0x268287dc6f113f1 0x216a87ec9930df6 0x425437d87671066 0x63c1c390fd15aa))))))) (q (q (q (q (q (q (w 0x291c5608ad31f8a 0x42547458c16a1fb 0x1e743cf8e6b14fa 0x291c6f78e8b99fe) (w 0x11d434e82d1137e 0x30fc30088fd0b76 0x16148508bb121fa 0x1f6c54e50fda1a6)) (q (w 0x42543cf8cfca1ff 0x43f21a3c993068e 0x27fa880c5c50ba6 0x2b5437d882721ca) (w 0x1a740c7865b0e3e 0x3a2c560834705a2 0x16148508bb1187e 0x1d1c3cb4347870e))) (q (q (w 0x2b0417d818f06d6 0x13ec2838b870d76 0xd1c245846f0b76 0x3a2a1a3c3870b0a) (w 0x11d45d8869d05a2 0x23f42dd83f108de 0xd1e2c283470c02 0x23f42dd846f21c1)) (q (w 0x174c1a347478c02 0x307c3a343478b8a 0xd1c4dc86fb138e 0x44042e28585070e) (w 0x1c6437c831e868f 0x1244174869d0cb6 0x1794057848b091a 0x29f43f388270bce)))) (q (q (q (w 0x22d44ba818f153a 0x25ac4b3896512da 0x1a8c2c2834712de 0xd1e88085c50ba6) (w 0x1be64618e6b1761 0x11bc2dd8b871581 0x1be62e985c50df2 0x1aec23784fb0b75)) (q (w 0xbec360865b0d3a 0xdac38e871f05d2 0x29f43a48827015e 0x436c0c78a9d0fc2) (w 0x1be43a349658b0a 0xd1c83c910112ca 0x1be61c385c50ba6 0x18c45c384a51c1d))) (q (q (w 0x37bc05782e915a6 0x26e237cd1010df2 0x17141a386f9203e 0x11d484043478ba6) (w 0x1fa237cccb70bfe 0x351c2f382d10f32 0x22fc45c8839092e 0x2a4435d4747870e)) (q (w 0x20c427d85070e92 0x196c23a871f0b76 0x28bc86047998b0a 0x33fc4b2c79d0f3e) (w 0x63c3cc869d05a2 0xe1c2c290d30e8e 0x1a743358e068e8f 0xdac52d8cfc92df))))) (q (q (q (q (w 0x1aec38782fb067e 0x11bc2dd84fb0a0e 0x1e644fb90df0d3a 0x174c3a38e83031e) (w 0xe1c2e283470df2 0x174c74183468e8f 0x1e6410690e68f33 0x17141a386f90e8e)) (q (w 0x125c3c588328e8f 0xd1c37c8dee8f33 0x30523a3c7470b8a 0x11bc41e4a5b867e) (w 0x1be43a389be907b 0x432a1a3c5c5068e 0x417a3a3c18f1a56 0x2e1c80b4a918bf6))) (q (q (w 0x39bc7654bb1987e 0x20f460ac2ed1c66 0x2ec430088fd0b76 0x174c2e288c31582) (w 0x409c4204d2b868e 0x2dc47924e8b9b3e 0x216c1788b95046a 0x1b9c7454ecb93d6)) (q (w 0x2a543cc8ecb9d96 0x63c2df858515aa 0x2b541058ecaa02f 0x36ca765c5bf202e) (w 0x16ec1f88db388de 0x409e79e883ca02f 0x2ec430088fd0b76 0x17146958ecb1ebe)))) (q (q (q (w 0x1be44fa4d2b868e 0x3b2e2e985c51a56 0x39bc4b78b950991 0x16ec283870f06b2) (w 0x16fc7658c15107a 0x171469583470ba6 0x1b8e37189ce982b 0x439a765c6f913ed)) (q (w 0x417e2e28d2b0df2 0x214c860c6f11081 0x2dc2880c23521c3 0x1bc442987b705e2) (w 0x4404214c4291d16 0x3a2e0c785850f32 0x3a2c0fc820b0851 0x16fc60a905f1332))) (q (q (w 0x171469586f9068e 0x1c07c8bdc868f 0x1a8467a8da08853 0x11d423782f1046a) (w 0x2ec44df46a188ee 0x26fa5eec9bd1f8a 0x17141a38bdd0df2 0x20f43009080868f)) (q (w 0x2bc1748fd51762 0x8343cc885d13de 0x233c4e4818f12fa 0x2f762c289d91346) (w 0x30564fc86f1128d 0x17145ee8d2b8df2 0x292a5eec3470ba6 0x1be48284a4b8852)))))) (q (q (q (q (q (w 0x41461a38fd49d17 0x16ec3508eb1219d 0x1f7430087c711fa 0x280485b8bb10872) (w 0x27bc4ec85bf0b0a 0x9ea82fc9c91346 0x9ee1b7836b0536 0x1ed459c878301da)) (q (w 0x178c21d843509d6 0x2b8c3f38c172196 0xfe43b387651506 0x2174469883307fa) (w 0x27b44c689071d62 0x1c3a076c18f1346 0x13ec28386bb1496 0x217410580ec87f3))) (q (q (w 0x27e41fc85bb0d42 0x414482f86410df2 0x2724467818f17ba 0x43742e9834713b2) (w 0xd942c285c50b7e 0xd1e839897a81db 0x2b0486490e90705 0x197424a8bfc8707)) (q (w 0xff646388c9119a 0x83437d87e91e2d 0xc5407383fd212a 0x143c1c38a950ba6) (w 0xff656985850d46 0x20b458786fd0a3d 0x43d44e389c121ee 0xff44dc89911386)))) (q (q (q (w 0xff607685850b8a 0x202c2f38d8516b1 0x19741bf83670fce 0x3fcc8648383092a) (w 0x171454a85d315aa 0x3f141fe80ed0b0a 0x9dc21986548707 0x178e271830e87fb)) (q (w 0x7e411a879910a5 0x1a862e28eca8c83 0x106c5ec43838706 0xdb4861836a8837) (w 0x1fc43f48749217a 0x1bf673c8a6b1cf2 0x179c4c6c4910f9d 0x1e9453e8a730ad2))) (q (q (w 0x9cc40d4a4b8f3a 0x292c67e8cff1aaa 0x198421c8d1509e6 0x13ce38f871d0cbe) (w 0x179c275848d1319 0x20bc53e8a730ad2 0x10e468a84f3104e 0x147c13a841a89e7)) (q (w 0x1f9c4058b590bc2 0x25b432e8367092a 0x23744b3897712ea 0xe261c383890716) (w 0x13cc3a480e506d5 0x8343f087671442 0x232463f818f212a 0x39635188fb13c2))))) (q (q (q (q (w 0x259437e438b92ee 0x25d4463818f041a 0x106e35188f713f6 0x191428f83f71a11) (w 0x2b7458b8b0f1c82 0x197424a8827105a 0xe2c279c43916ae 0x174c18a83030836)) (q (w 0x18542e286f90712 0x3b435185850a1e 0x24fa181c3830dee 0x37ba1c4c9f10de2) (w 0x3eb454e438b870e 0x74c06c465f8cba 0x122c436822f02de 0x21408e8147108e))) (q (q (w 0x3e0c2f3833f05a2 0x33fc51f8a210bca 0x25943b387e919fa 0x41e41c3818f212a) (w 0x264c4ce89671172 0x186483d46618b0a 0x2c5c73c8e410c8a 0x12544138b6b15ba)) (q (w 0x10e40728b570cba 0x1bdc28783150836 0xdb40c78e8281cb 0x11a43a4865504ee) (w 0x1c742dd883108ea 0x198407286c10a0e 0xc0c2e285d30b7e 0x3962c280ed0706)))) (q (q (q (w 0x39420dcf5f16dd 0x171486e83030706 0x2a1c54e40e581da 0x3946f7461996ae) (w 0x396181838b0606 0x1d9c181ca83053d 0x1c2c30d86b68717 0x1bf609090d88cc3)) (q (w 0x29f451e8f0b0ad1 0x13343f887e70ede 0x39a4516852d0bce 0x3d2c04280a71a5e) (w 0xb7c5ca8c5d059a 0x2bc772861b0c3a 0x1c2c1ac835d1eca 0x3e0a40dc3650e1e))) (q (q (w 0x20bc4238a730416 0x3bdc7938719172a 0x20b64c9899d1172 0x215246ece4d1191) (w 0x23740c78799153a 0x1fa453e8aad0e32 0x1dfc51685e70fce 0x381a47bc1f9046a)) (q (w 0x197c5834965a0ba 0x25940c7905d1e3e 0x1b34416c82d11ee 0x16fc37c881b0d82) (w 0x39407685850b8a 0x178a40dc5d30706 0x1c3c35b86b906b2 0x106c360882c92cb))))))))) (q (q (q (q (q (q (q (q (w 0xeb422d83d8905b 0x19043cc90c0931b 0x8d40fc818f21ce 0x2e324f8c5850c83) (w 0x266474189f1131a 0x1b3423a8469105a 0x437420d83f907ea 0x174c40d85c50b7e)) (q (w 0x3d7c07683650b0a 0x407a072c38301ca 0x20bc5398e790ba6 0x17144dc86f921ea) (w 0x3b44e189910b0a 0xfe607289bf01ca 0x3ef240dc2770ca9 0xf5c45e835906ba))) (q (q (w 0x39e40fc85d307b2 0x40944e0865d16d6 0xe0c1fc85850df2 0x17144dc84950b7e) (w 0x3b407289c31322 0x305a072c0e5137e 0x10e41c1c20d17fe 0x233c24a8a0107f3)) (q (w 0x17142e989d90df2 0x25f44e489a30b0a 0x305407680e5140e 0xb7430b482d81ca) (w 0x23410390e28c2f 0x1f1c3f384811cf2 0x42dc21c87dd14fa 0x268c24a89c91402)))) (q (q (q (w 0x233c0c78d2b105f 0x17142e985bf13b2 0x3944e48a07105a 0x43ba072c58501da) (w 0x39c18a40ed83fe 0x42541068bda81cf 0xc564bd89d7119a 0x2f6a416d04513a5)) (q (w 0x263645c9079212a 0x1b8c83e83652055 0xcfc6434315862a 0x26444c689668dc7) (w 0x31ec463498d9326 0xda419b84c293af 0x1c7c13982a31036 0x1e9c3a48aad19fa))) (q (q (w 0x32a43f887e90c16 0x11d41c385e5159a 0xa8e2c2852f08d2 0x1fc43b790d503d5) (w 0x22e4103818f0bca 0x206e297858510da 0x1f9c3f483671051 0x27cc24a865d0bc2)) (q (w 0x12544e148298712 0xba487e49f19322 0x143c4c680e70066 0x174c29786a30b0a) (w 0x17b40578b011426 0x3b92525c0e50a3a 0x2a0e1188c251546 0x292c37c83151f89))))) (q (q (q (q (w 0x159460c80af1506 0x16fc2e9852f0b0a 0x14042f690dd0a3a 0x1c0c35b431581ca) (w 0x2c0461f86990c02 0x1a8c073898c9497 0x264c40d899081cf 0x3b9419083d69037)) (q (w 0x2e541bf86b70d76 0x7e47a586190d82 0x274c3bf818f0cbe 0x27ea3bfc9d1117e) (w 0x10e45d2498d98fe 0x21e437e893e9673 0x17ec4c68b39118e 0x1f9c35b8a7d162e))) (q (q (w 0x23dc80a8a2d0d82 0x400237ec1f9046a 0x27ec4648941040e 0xd9c27948f790f6) (w 0x3a321b3c8c711ba 0xdfc42a83d7172a 0x63c14f8809153a 0x1fa43a48a7d06ce)) (q (w 0x12542f087f10fce 0xa7e3bf86fd11ee 0x2ab41ec837f207d 0x17ac3f4908b05a2) (w 0x270c10384950bca 0x21c44dc89c1117a 0xa7c41443678b0a 0x206c2df83670efe)))) (q (q (q (w 0x16ec23a8a4b01ce 0x14745808a130a02 0x154428785850a5e 0x3942f685d3062a) (w 0x63c50c893681cf 0x21cc45f8387040a 0x37ba14fc9b912da 0x1a8c14f90710546)) (q (w 0x1be418a85510ba6 0x14042f685bb01ce 0x30dc420429f81ca 0x202409080af010a) (w 0x19040c78187147a 0x17843f8876f040e 0x3a0c7fa8495137e 0x43c4873899913e6))) (q (q (w 0x154407386f9053e 0x16ec5098477062a 0x17b42e98b010b7e 0x140429785850a3a) (w 0x15247ea40e781ca 0x305a14fc0e701ca 0x233a151c20d178e 0x10e415183158ba6)) (q (w 0x27644e489a31402 0x16145068e8b12fa 0xa7c07380e50a5e 0x42dc0c7831486cf) (w 0x17943f38a7d1392 0x14bc2a88881043a 0x25f41b38d2b0b0a 0x39414f80e713b2)))))) (q (q (q (q (q (w 0xd9e0738fd4862b 0x233c503818f105d 0x161428e85d31496 0xd9c69584751392) (w 0x16fc4ec85bb062a 0x39c4f78a13053e 0x4322072c0e50a02 0x29f47e28b6920d6)) (q (w 0xa7e87989d081cf 0x2da4864906715a9 0x7fc45f43159fe6 0xd9e7ca896d1132) (w 0xf3a2f5d0cb13ad 0x2bc7b680850792 0x39c1c285990f3a 0x2b045b48ad32192))) (q (q (w 0x17142c28ad5152a 0xba425e40e78ba6 0x19062e98ac08793 0x32046468bf316a5) (w 0x1f742458b472142 0x432421c8a9d0706 0x1bf60c7858515a6 0x183c58085270c45)) (q (w 0x1bf4320460f8c1a 0xfe237ec5c515aa 0x3fcc56990c9092a 0x161437e864107f3) (w 0x27dc2e28a9515aa 0x2b52320c0e501ce 0xfe456046fd8b8a 0xfe605785d30792)))) (q (q (q (w 0x1dfe4fa820d068d 0x1bf48498c8107f2 0x190483c8a4706ce 0x174c2e280e50b0a) (w 0x326a320cfc507f3 0x32742de481b8cce 0x20a665b85ff08ea 0x2322417c3e917dd)) (q (w 0x27da47bc8b9092a 0x176407289d79052 0x26445e989c29497 0x1fac53e8b0f2196) (w 0xc940b88a1f0fce 0x10bc2668529104a 0x2e6435c8e190c56 0x196c3378721144e))) (q (q (w 0x17fc1438c970806 0xfd42e98585196e 0x292c2dc8ebd0b6e 0x2d4e07286410dfa) (w 0x27da5b7c6d11dc9 0x3a6c7b84b5396a6 0x32dc2ff87211eca 0x1bf4838803d0efe)) (q (w 0x16e42db8ebd07ea 0x17142e98a4706ce 0xd943208b5303f2 0x3b34634464181ca) (w 0x298a3bfc96d13a6 0x9325a9c529195a 0xca41db82b114b2 0x186c29684fb1ba2))))) (q (q (q (q (w 0x2f1e2e28f650c3a 0x1c2a330c6610a59 0x2b0c5a986c9178e 0xac441e4bd986ca) (w 0x16f46e88321104a 0x180420d8c9d0d72 0x3d7c561882f17b2 0x3d925ecc5c50d92)) (q (w 0x320431a8bdb8c02 0x2b0c7af836517b2 0x39432086c90e16 0x11a45b2844297b3) (w 0x393c2688b8d162a 0x20bc414841b0cce 0x17143648f5f1586 0x2d9653e8ddc8887))) (q (q (w 0x27cc74190cb1332 0xdfc32d8cbe971b 0x1e9c58783cd17a6 0x270c73c87f10fd6) (w 0x439c5c6899112d6 0x1c2c3158ac3067e 0x439a5c6c4cd0d92 0x2d3c59d8b8d20e2)) (q (w 0x18d4211852d1c4e 0x110c2dc8c810c6e 0x17142e98b5317b2 0x1b245618f5f0e16) (w 0x3941b285850c82 0x2c042f186b88887 0x190654682630c1a 0xfd25c6c3151f89)))) (q (q (q (w 0x16b42d886410c26 0x98c30990608c83 0x186c3108eba97b3 0x89418780f90a5a) (w 0x20f42de88fd20ee 0xd9405785c505ce 0x370c21486be97bb 0x20bc1b28bdd0c02)) (q (w 0x409c2de4bdd8b8a 0x110c5ee84fb17df 0xc3a5eec5c501ca 0x13ec83b83ab0852) (w 0x36cc31e85bd1cda 0xd945ee88290cce 0x20bc0728b9d0886 0x80418a463d8b8a))) (q (q (w 0x2b545b48a951582 0x174c4eb8bdd9f8a 0x18f631e80e50b8a 0x133453e85eb1529) (w 0x34bc80186bb0fce 0x8d411886d1044a 0x37c1ec8dfd03f2 0x17142c282e71d86)) (q (w 0x110c31e83b10ba6 0x1c8435d40df81ca 0x3f1406f80ae8bd7 0x7e47b18f4a81bf) (w 0x3e3a5f9ca1f13af 0x2fcc1188bab154a 0x10e460b8a7d0fce 0x2b548648a951582))))))) (q (q (q (q (q (q (w 0x37c7e280af0762 0x18f42e985c50b0a 0x2dba06fc0e50886 0x206c5f6872b05da) (w 0x18ac5e9481b8cce 0x1fac32d8623161e 0x2fcc65b85ff0806 0x2b544fb8a951fe6)) (q (w 0x1c847b24b6f8b0a 0x2dbc5418bab17da 0x206c2e985c506ca 0x16e41d88ebd1902) (w 0x18f406f80af01ca 0x3d0c1b540df8886 0x13ec5a9852c8c7b 0x11d431a861b07ea))) (q (q (w 0x3eec5388e4f0c02 0x1c2c4b283591dca 0x37c3648ac31ebe 0x37e07283650886) (w 0x192a221cf5512cd 0x1ea439b82650496 0x5c3dc81930322 0x284463e8a9d07ba)) (q (w 0x1f9c56e8a7d162e 0x10e424a8ba30bc2 0x432454a8ff30c2a 0x292c832419193ee) (w 0xd9c07280e71052 0x3f142e980df0bda 0x64e21089f681cf 0x3940738c8107f2)))) (q (q (q (w 0x3f1406f851d1602 0x14042f68bee81cf 0x2c321fcc0e701be 0x151c320464b9e7a) (w 0xd9407280df15aa 0xfe42e98bdc8a8f 0x32021fcc5470bb2 0x39c1d88abb0c96)) (q (w 0x190606f83f901ca 0x104432086a30321 0xfe41d88abb1902 0x37c29785850a1e) (w 0x6462a380e501ce 0xfe60c88a4b0a8d 0xec45ec81931901 0x37c072819107f2))) (q (q (w 0x1aea073cfc501ce 0xdac17d81918a3a 0x61454e87e10e92 0x15244c989d11132) (w 0x12547f641938d92 0xfe62f285e10886 0x3d0c31e8c330ad9 0x1f9c53e87f10e92)) (q (w 0x18043c983f88887 0x14742e986b70886 0x11d423785510a5e 0x37441bf81930b7a) (w 0x39c2a486c90a02 0x64e2c280e501be 0x298a1fcc18520ad 0x3f241d7851d104a))))) (q (q (q (q (w 0x16f41f881930f1e 0x39436485011ba2 0x64e06f80e70a92 0x1e9c64383451269) (w 0x16144b585e50fe2 0x14046e8837f0a5e 0x225c10980e50d92 0x64c4dc855110e2)) (q (w 0x151e06f80e70a92 0x1e3c7e483af1fed 0x14046e881930a8e 0x39c36480df0a92) (w 0x3ddc3f0419381ca 0xdfc1d8856912e2 0x2aec266833f0872 0x2c0458589df10ea))) (q (q (w 0x32044e689bd132e 0x152407285850326 0x37c073854d0aa2 0x3b9419181908327) (w 0x11a43648651162a 0x14046e885bd08ea 0x152407281930d92 0x32022a3c0df01ce)) (q (w 0x64c2a385b91d7a 0x39406f80e70a9a 0x3962e285be81bf 0x220a073c17f0635) (w 0x43b407688610422 0x28045d788ce81db 0x79a0c9c9a31152 0x31ac45c41e782fe)))) (q (q (q (w 0x31ac46342119126 0x15a410884391142 0x224c6dc88b88423 0x151e77b87188637) (w 0x16fe184827d1049 0x7140e88a8906f6 0x190624b8c1a83a3 0x22cc42189530872)) (q (w 0x42840e8894d12b6 0x192e0fc858521a6 0x3aa39bc6691a51 0x15a454e80490116) (w 0x1f9c56e8a7d0902 0x22e21c84970bce 0x25845d8883d19d9 0x210c174892b0dce))) (q (q (w 0x16142e988b30c82 0x10e42e2895312ae 0x174c45940eb92b6 0x25244a980eb041a) (w 0x3ae06f85c5129a 0x22dc455808b1071 0x10e486447a9918e 0x1b9c420481b8c82)) (q (w 0x1ea440d887590b6 0xde240dcad5152a 0x206a2dfc37b0b7e 0x17142e981b90b0a) (w 0x30fa40dc0df01ca 0x1714869881b2142 0x25961348d6e9037 0x68c0cf825318ad)))))) (q (q (q (q (q (w 0x382437d8f389423 0xdfc2c289090fde 0x284439b83a3073e 0xe8c34083190fdf) (w 0xba44b28a110e6e 0x39407585c51036 0x37f48498f388d03 0x284439b839f0746)) (q (w 0x1a0452382e912ca 0x3942e280eb0ba6 0x434c61f8fc481d7 0xdfc5f14681937a) (w 0x259450887ef0e6e 0x174c80f868105d2 0x27244a889b912d6 0x37c2c285c501d6))) (q (q (w 0x43fc42a40eb81ca 0x2ba340c79903da 0x43fc0f640eb81d6 0x171486e90168fdf) (w 0x206e075860111fa 0x210c10f86410115 0x16ec4a9883d05d2 0x252c4a484390b8a)) (q (w 0x161446c894d12b6 0x23f407281b901be 0x372a045c0eb0c02 0x24007800d014e) (w 0xfc441e82e305d2 0x36a42e285d30b76 0x3ac30088fd0116 0x20f2045c0af1036)))) (q (q (q (w 0x17142dd8917210a 0x22c4a890411b52 0x37c075860111fa 0x2e543258aa28117) (w 0x18045c382251e4a 0x141c47e85010d76 0x3b0c41e85bb09f6 0x37c17385c50ba6)) (q (w 0x3ae072808b015e 0xb9c112c1d107b1 0x25444de839b015e 0x39404580df01d6) (w 0x1c64316824e8117 0x2c3c5a388271672 0x15a41c987dd14fa 0x3ae32e84390e96))) (q (q (w 0x202c41387010a3d 0x19744028b1714e6 0x2a4459c424f892a 0x13342e28953049e) (w 0x25244ae896101d6 0x16144a6895b12c6 0x2d1c59c40eb8c2a 0x18fc77e462d8fba)) (q (w 0x67c12b464184d2 0x1c0633487370c97 0xe8c79246418c82 0x3ac3078641073e) (w 0x23f46448c1881d7 0x4374057860f01d6 0x37c072808b0b8a 0x190624a89fa81d7))))) (q (q (q (q (w 0x202c73c83c716b1 0x12544028b1714e6 0x13c872880a878f 0x1e0c601827916b2) (w 0x2e9432482650ff2 0x12541c98391078e 0x254c21c84f30cba 0x25544b1894912ba)) (q (w 0x185446c894d12b6 0xb6c21f8d06809f 0xf445d286470726 0x2c5c5568d55079a) (w 0x1fc43f387e90f4e 0x21b410e83450bca 0x266c77b899d1262 0x264c4ca89a312ce))) (q (q (w 0xb3c13e8ee49037 0x102c134852d0042 0x25561d18ee49297 0x252e3d5894b0e02) (w 0x268c4cd8ef70c8d 0x27ec14f8e788c8f 0x1f9c3238bb313a2 0x1f7453e835b168e)) (q (w 0x9dc13e856d1dca 0x17ec1bc837702ee 0xa7c1cf8954853f 0x133435a86af0e1e) (w 0xa7e2e285851296 0x252e4b68ab30efd 0x2144a586810f51 0x5dc16782d1148e)))) (q (q (q (w 0x16fc13e82bd05c2 0x9a477e862b1dca 0x206c30681b90e02 0x11dc3d58ee50746) (w 0x1544676851d08ea 0x18342e9829f0a5e 0x1a8c2e2804f0bf6 0x9a4314429f8b0a)) (q (w 0x94c1bb46818816 0x19a439b8a49033e 0x7341d18c6c8e03 0x16ec1f886810e02) (w 0x13c14f88fd1b52 0x22c06f86a30b0a 0x13e07280eb0b8a 0x1902075c1a30c95))) (q (q (w 0x73624284830872 0x2762027c04f015d 0x3284006429f905a 0x192e5398e788c83) (w 0x6745e9901f17ad 0x9a431385bf0c56 0x1cde4de87010816 0x1cdc1cf83a31fed)) (q (w 0x245c4e189c10cba 0x27244a885c51372 0x37c2c2804f1322 0x9e2027c08b01ca) (w 0x138c3c188db0086 0x23f460c86810ff2 0x19242fd82650536 0x1974279824f174a)))))))) (q (q (q (q (q (q (w 0x25744b089530872 0x16144a6895b12c6 0x189a021c6150d46 0x1c0420582690c7e) (w 0x2bc2e280430736 0x37c04585c521ba 0x10e7e280e5009e 0x22cc0438c1d1085)) (q (w 0x10e427985d306fe 0x258c4ae8953015e 0x3922127c94d12b6 0x183c2df81c51546) (w 0x2bc13cc39b0e02 0x93e2e28585049e 0x93c4a88279122d 0x39406f804f0086))) (q (q (w 0x13e4fb80438116 0x5dc41387ff06f5 0x197421c865f0e32 0x133441286be849f) (w 0x93c1bf83a30e96 0xe243008da913e6 0x2c8213cc41b0d82 0x25b455988bf040a)) (q (w 0xa6c8388ca68537 0x3fd4360824f06fe 0x14741c486b713e6 0x305413c852f0aa2) (w 0x26641f890dd0ba6 0x171430088fd0b76 0x10c02780df2176 0x22e2c280e50116)))) (q (q (q (w 0xe6c3808da50449 0x16ec1f8808b015e 0x37c85d8da90b8a 0x10c30088fd01ca) (w 0x10e02189bf009e 0xf34168837f1c01 0x11d42348ad0809f 0x89635080428117)) (q (w 0x93e1f883f30b75 0x331213cc08b015d 0xc340e88ee51c16 0x141c47e87ab0d76) (w 0x22c2dd84fb0a12 0x3c62045c24f0516 0x74627d85070f56 0x42ec072808b015d))) (q (q (w 0x10c11285c50df2 0x141c20d408b81be 0x93c86e85bb19da 0x37c85d808b04f2) (w 0x171402186f9044a 0x22e04688428087 0x1fc41bf83451eed 0x15442f28dd110d2)) (q (w 0x8642c2852f0a02 0x2f1a072c953111a 0x394561870b16a6 0x39636489491256) (w 0x16e46408ced180d 0x3f8436490b901ca 0x171449589570086 0x37c7f040e581be))))) (q (q (q (q (w 0x93e04380ae844b 0x22cc7d3820117fd 0x25442c2888d0ba6 0x1e3c4ae849512b6) (w 0xa6e06f894d0086 0x32046768c072171 0x894364829b0b72 0x24ac4ab804301ca)) (q (w 0x39606f85c512a6 0x394112846b2171 0x37e02180df1256 0x396447820f12e9) (w 0x89604682dd1449 0x20f452490770b79 0x35c417489650512 0x3074042885b0537))) (q (q (w 0x2b0421c89270b32 0x2b548648b690dce 0x37c02185d30b0a 0xfc67e28a950b8a) (w 0x3e9a283c6e7138d 0x2da45608e7914fe 0x141c56a90c91fe6 0xfc42e98367152a)) (q (w 0x242a1f8c5c50b0a 0x307404288410536 0x16142e988b10b32 0x24d421c89371116) (w 0x141e2e988b08537 0x1f9c53e8599975e 0x86414d89411cf2 0x222c49b893f125a)))) (q (q (q (w 0x16141f889351262 0x27dc2e280df0086 0x10c2e288288537 0x220c10a883887e3) (w 0x13e02783d08b77 0xa6c1f8c3f113ed 0x24dc10688b08537 0x9f473a8f868d43)) (q (w 0x3bf43198fe90012 0x2aec38082690d02 0x27dc05786f9874e 0xa6c1d38abb1902) (w 0x209239bc04301be 0xa2c1bb874b8612 0x1cdc72e80af074e 0xa6c06f83a71576))) (q (q (w 0x37a4420429b8086 0x41da39bc8b11282 0xf4c41e85bd0e96 0xe747ff8b191576) (w 0x2dd41738c8e8b7b 0x3ffc58c85bd07b2 0x16f62e985c5073a 0x2bc17283631cf9)) (q (w 0x16f47f48b750486 0x10c06f829b073a 0x18122dec5d30b8a 0x2b5c17386059c06) (w 0xb7c7e94783873a 0x1ea43028e7c8f53 0x16f405787831fd2 0xa6c1ce8abb0a1e)))))) (q (q (q (q (q (w 0x16f62e9804301be 0x16f464086f913ed 0x37c14d839d1576 0xfc42dec0af0086) (w 0xa2c3a58d3087e3 0x3974057839d1576 0x37c02185bd07e2 0x1b0c45f429b8536)) (q (w 0x22644e889d3109a 0x14040e843f19372 0xe841d28fd283a3 0x1b2428781d11ba2) (w 0x7462e28b9d0ba6 0x9f472782b51c01 0x2cec057837d074a 0x174c5ce81d10aa2))) (q (q (w 0x10c14d80df0b8a 0x140628e8a6283a3 0x19842e98cb30275 0x20bc6e8841b09f6) (w 0x3f0c6588daf0b8a 0x33b4561835906ba 0xe7479a8abb08ea 0x1b2406f81d10f1e)) (q (w 0x7620e8c0430536 0x380405745bd8346 0x1c2c31b8d3b1b2e 0x1b241d38abb19da) (w 0x19bc3268f128c0b 0x16e42a086050af2 0x22241d38abb1902 0x7442dc85b70b6a)))) (q (q (q (w 0x10e02180df0536 0x37e21c881d0ad1 0x16ea0e8ccd51585 0x1bb4504429ba18e) (w 0x240c46645798dce 0x1816782877a8b77 0x42ca330c76f03d5 0xd6453446f9810a)) (q (w 0x1e0e549890e8e97 0x49e62481271161 0xc8c6e98399061d 0x3cf476147a987aa) (w 0x1ffe3068b768ff3 0x3ee2176c2ed08c1 0x3f2a40dc9110d9a 0x18dc15a870b0d9a))) (q (q (w 0x190e7af86431bc6 0x45a40eca51015d 0x45e28686bd01e6 0x13ec3878b6d0d75) (w 0x6421846bd8d96 0x2d8c3214829804a 0x244430687ff151a 0x1b242d685b10b3e)) (q (w 0x1c2c31b8a8c8b3f 0x1b242cf85491ebe 0x256c107888c8b3f 0xb32107c951129a) (w 0x190e1378c5d014e 0xb2a3ffc3591bf9 0x3d12277c2c709de 0x7ba41ec1eb1442))))) (q (q (q (q (w 0xa2c6a54869811a 0xa2c77786589113 0x243e2e88f5c9207 0x5fc493c5cb1389) (w 0x243c4cf84951976 0x36c4452887d0242 0x8ac11a823b13aa 0x8ae0fc8f5d0482)) (q (w 0xf5c16f83311f65 0x15441ae870f19ea 0x249a4a5c5791eba 0x36c4452808d1a0a) (w 0x8c442c8eeb13aa 0x252c11d823f0452 0xd743a68a03015e 0x243c4cf88d113ce))) (q (q (w 0x252e2bc8f5d0aa2 0x21a44aac5d31195 0x31a440a83390ede 0x216477582dd0882) (w 0x252c4bc890f133e 0x15443a68a0303f2 0x28262bc88d11eba 0x1dbc1e781bd03d5)) (q (w 0x31a440a83390f4e 0x6f624a868f17ee 0x1c72508c58d124d 0x5e43c44a4b872a) (w 0x7ac0f7873b02f6 0xaf20bcc3390682 0xf341bf8af704fa 0xfd47d9807d02f2)))) (q (q (q (w 0x292c50586d50dae 0x2c3c55686890cb6 0x1fac3f487a70ede 0xb6c5088e790fe2) (w 0x12540de82d105aa 0x8f46d888a513aa 0x279c5048227045e 0x267c47f898913ca)) (q (w 0x7e44a58979121e 0x1c3c360874d1406 0x154438986350c56 0x5ee46885791eba) (w 0x2f0419d83391655 0x229457b817d025a 0x28f4493412d92be 0x9f4188473b9eba))) (q (q (w 0x23439d895f0746 0x107239dc90f133e 0x179c20a845d09e2 0x1f9c24184811456) (w 0x1cec3b587650f8e 0x21648198db1011a 0x8cc117822113aa 0x1bcc373898913ca)) (w 0x25e40a1890f133e 0x39dc1f91296 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(13,14362820694),(15,1121530463943221474),(24,673463561068343382183501725703),(25,1085489020795486384),(27,4371425231985412696714233838344356115507191822),(32,53198639705774138227523718),(33,1094496220117393614),(34,1121502422235349149),(35,2535548817783202240660741470543901),(37,68917073743777711762178193),(38,7895593808851984695313),(39,96720965439677298989531168),(40,12175328513094859710491),(41,1013416031648391321),(53,7084401006900703223964),(64,544755279439118145865691332752),(67,869298093920854161),(68,54837267154132689459542323985201561671),(69,6862837357200896417807),(73,5866758253904959512715),(82,932341341542989959),(86,9003024535546848780441),(87,174),(88,76473745672688417816322255),(96,14026924169),(103,71334740848004539675189385),(111,32342160285473544417697806),(113,1139547611096924190),(114,38883813485617791311710777597212483598),(115,264946977058585738679398146065),(116,282270278373146871828672757766),(117,1022419930287661190),(118,864778000343957537),(131,1139547611231649980),(132,136125575894832257351907518491613175422997),(133,58654213782778251633642296189116481565),(136,8117409665079062012051),(139,40546383056589018126502645403584004248),(147,117658348617751),(149,8296213655892576140887563882840074),(150,599219199820633730400519454751),(151,16617195862012035563948715911994859530),(158,117658348617879),(159,1099011912359174291),(164,716158662817660982),(188,26125456912090011590527489207285648001337527623709),(189,73146801276722645929181239),(195,309514329630138465305336471574),(200,1099011914305560754),(201,7018337715373039016012984512905307),(202,6040240158),(203,14955417426364607916704153666395979791),(204,716158662683549838),(216,981886983952629915),(217,7822338331537795268742),(218,981886983818403975),(222,18777455051244962783115981449398050845),(230,827016490425324027076103684110),(231,116010960453811),(232,792358098888307043399165771808),(234,66801121396443998319747208),(243,10551947467966604615705),(263,38884340952089902338576044580126580750),(264,7018293141067373108565363972071506),(274,279798327561762279809043578897),(277,599221315625425135269046878263),(278,918831641232777354),(294,11812552870),(295,106115489833105),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(300,14905419600110310195234),(301,95117554827398),(302,99515601338502),(306,194621209362531),(309,11678310534),(310,15436464295),(311,15436406918),(312,1121530462734917785),(316,129207449002171),(317,94911671576630320557146122),(323,1094503917570736158),(327,1058449279075721355),(328,8707921672960839467182),(329,8633923006042299809964),(330,1053944578930204810),(333,711654512695713825),(335,9298240005718076661856),(336,73450914551752541345202310),(337,240188176272918688670088126495),(356,73751411801025943633633433),(374,9187564032779745763501),(383,794830952076878642830650073119),(385,1032515439619671655611281924127),(386,11806461178465904492561),(391,102266662445202),(392,1089974476467503274),(394,5030631863654896539083273448939552),(396,1121528814205984944),(397,708163967980821409511898349582),(399,517249969341432039186687935647780430217282),(419,136354878455872),(420,1116998270905221177),(424,37783396411922745173434400),(425,4464548965583463874585),(426,614054529363309102598229131288),(435,1008911880251736097),(446,68916815340722098231558300),(449,240188176272882659873069162527),(452,15705358442),(453,710651029405472784137509625887),(476,41875144472763757057525538908229812372),(477,1135012671898730652),(478,1117015867252736089),(479,1085497266528444561),(483,7362824205291480153206371719323709),(484,1085494517279613073),(497,16242262243),(498,282281160255261593010564563010),(499,66499000473371151367766155),(504,4868357728522675850205876942798927),(508,1022612225890252600466699935773),(509,100949475365900790123339790),(510,129758143275051),(511,12027736550504451858438),(514,8892398125847945208020),(515,8043694749126906568850),(516,9298212923638247186507),(519,1049465170840576134),(525,9187577558973267247304),(526,2434136767347830231678982132613144),(528,1094503917571219657),(530,1135044011537080521),(532,569517707998579937309007175827),(533,75264635291046463315312792),(544,13577312602188029632529),(545,7160294778276284340555670570369083),(546,114857140170669537115316284),(550,65894353330339971014918343),(551,1058470171944280203),(552,1053963823470985419),(557,129206173704365),(560,9187564032779745624237),(561,1085492868750647441),(565,1139547611231772903),(594,1121528812594897041),(596,1026937277300465809),(598,584376615431939793531317059724),(604,11585118260681968443421),(606,1085494517279621265),(609,52174511276858908223245567086349860904),(611,1080987069898670224),(612,1008923428546789520),(613,1080987070167130256),(616,139104060121269),(618,4612172457219889520669),(620,12470512451469814947858),(624,1099011914909573335),(631,126455649788074),(633,4685546137609459657245335354990652),(634,8633913992795529773222),(638,7859263338288086687922),(640,9335174031209475530930),(643,14428848158),(655,111225787599529900205940815),(656,119861331779735),(666,1080981022584717456),(668,7896134288640320413774),(672,76473745663674069051441309),(675,940906974040069923420387377230),(677,8302030247994227081244),(685,76171514199765411257778348),(693,240188176272891670371462545434),(700,16644980791),(714,123314123386407213708361757),(716,856719490896305049520977657885),(718,2515266406971510306941989988876316),(719,9335174031211086225629),(721,1139544312226996437),(722,1026942225773822109),(729,8966135553199758000274),(733,5111781306086415294320222111416352),(734,56826413324833400558813323),(735,8966144543904526360730),(736,34156139337730741036646417),(750,103916399468598),(751,1085495067505336465),(753,8966086009753687195827),(757,9335147006313444819122),(766,136355885326525),(768,15705358563),(769,1089995916138832007),(770,842269349196906635),(771,26296350451642499535708185),(775,133606166798551),(779,2292167328366708820805541968470033),(780,309519165923766794971609792538),(790,104878927046553096636031055),(791,13282196222757367775272),(796,136355549880550),(797,131957033582792),(798,94906506713487256108621874),(799,136355549880520),(800,1026923531458551947),(801,69520835479129298169888902),(803,896344759624742151614636867626),(805,15827815375333176762400),(811,1085496717980573866),(815,309520072839559989372977274906),(816,1950076232918056982),(820,846779546028187787),(824,1139516820946280621),(827,136353804320784),(829,1135039063399416012),(830,1135039063399415980),(831,6457018031068129837110),(832,1040455773166362759),(833,1135039063399170220),(835,139104664576214),(848,1008893182312103969),(853,940939013525403965817992208413),(862,75264598384044768167985304),(865,34156102417216046910119953),(866,1139544311153213628),(867,13724918087124272185396),(878,1135041812513849524),(879,1135043461982617780),(881,11806749426435853090841),(890,14905509706191610757174),(892,11812552719),(893,37783396411922745173442592),(894,16644759648),(895,76169411027718040785748122),(896,8965964399368870273158),(900,14631485530),(909,130304678666394),(914,1139543210836074669),(915,136352327458880),(921,14351864145614343323654),(922,1860046026913366058),(923,594258976739875425889424769050),(924,864776900026572833),(925,4908788835394734886249590332211255),(926,14942159955973048975366),(927,15089733908562725388294),(928,15089887040847405711394),(929,12550774955),(930,1445717610041507888),(931,27808651527886044909617183),(932,3547451),(933,1121515068766822581),(934,1121528813870317752),(935,3350793),(936,3350797),(937,3481873),(938,76169447916704787734986908),(939,3449113),(940,3547417),(941,626471413319574997075018350763),(943,3416349),(944,11812520078),(945,3547421),(946,3383583),(948,3288653839),(950,103366643826861),(951,3547423),(952,14499591230488700059682),(953,1085464276884332678),(954,14794739135668052885538),(955,14499591248083033849922),(956,3187015),(957,846779546028261515),(958,29319845736439718850330655),(959,39881383643388024099338071821437501472),(961,76473745663681218024734920),(962,4381530368342066326361855252037766),(963,66497856824778177679360139),(965,1292586425543950368),(966,3547447),(967,139104932995265),(968,76473745663678469782593736),(969,1121528814205984976),(970,1418692713071067178),(972,29319845682366284873023505),(973,711649014735487006),(979,3547457),(980,7121271973201426137208),(981,1121529911972421813),(982,14647165200672710262850),(983,14020088509750865256508),(984,1094503917571121322),(985,14942313105852063088706),(986,15052993570294320398402),(987,126455918198886),(990,8670811983992216232071),(992,1121529913650340019),(993,309519165923712745178675937294),(995,3481935),(996,3514703),(998,85767947010076),(999,282280555275775397087943393298),(1001,1089951383434608754),(1002,702630267856855070),(1003,1080944184179867760),(1004,2842945),(1005,2842911),(1007,3514715),(1009,1085496717980950733),(1010,702641815480746012),(1014,34156139369260889183739936),(1015,264946977058585738679398121486),(1017,12322934001327489499150),(1018,1053922586415644778),(1020,16175112385),(1023,75264044855604722401665196),(1024,3416427),(1025,1884247),(1028,3579064710499651502097),(1030,37783101309053563100954672),(1031,1121528813870096557),(1032,69823509818040105039192202),(1037,616567590220394196610598994092),(1038,129758144102539),(1039,1878034033922162714),(1040,11585118278274758623261),(1041,111526764432600378628030481),(1042,125356406628524),(1044,8560262142083443318919),(1045,11806208973589243494429),(1046,8855491120847081283680),(1047,1008927827197239452),(1049,10551893412126692425745),(1054,86445058993852977741291542),(1055,53199119357155448965939336),(1073,684627416971264024),(1074,842270998732841130),(1076,10551893412126692392977),(1082,16644177936),(1091,1121528813870055513),(1092,8966176092742424682671),(1110,71633024136651145304473632),(1111,32071438946931412739111683587729260574),(1128,1982694),(1129,24181431293125797785845777),(1131,80273610948662),(1133,837749804301860922),(1134,8855491084563197567006),(1135,864771402066083904),(1137,927821796849270862),(1138,15033172055),(1139,117659825176662),(1141,981864992377716826),(1143,1008886590141939808),(1144,2629943),(1146,1562766664964194318),(1147,8855364983771751915550),(1148,8892271992068801568913),(1150,133605831188693),(1152,133605831123122),(1153,581900130816564151434351984796),(1154,24181431311140196295327758),(1156,138550546104444),(1158,19949416044135956002979846),(1159,16242040887),(1160,9003105606939157643476),(1165,623996742166823858302160109778),(1166,869297544769167533),(1167,1121515066820567219),(1169,125908511481958),(1171,133055336300634),(1172,8670987639222433071242),(1189,1089977222964330551),(1191,75264598474125005106340006),(1194,133055336300574),(1202,1040428282691068039),(1207,72846451538343741617324062),(1221,9150666051479267909830),(1222,7018308004812538888719964559761467),(1228,15436726350),(1238,16242229462),(1241,623997043955390235263103795302),(1242,1121524407836917814),(1247,15436824666),(1259,67706967188404633487999009),(1262,133052987965554),(1268,125356406571175),(1272,8855419053355559501905),(1273,16108011632),(1274,136354878177310),(1275,2031846),(1287,116560246309013),(1288,8929192468273980743709),(1289,125359158403281),(1290,16644882646),(1291,2629919),(1292,19647258425742143007178777),(1293,4612122915974116999197),(1294,1292568831210160160),(1295,871584749913088801011032358944),(1296,10551947470165694996502),(1297,9335174030106943537182),(1298,19647110820264355939139598),(1299,1094503917638443206),(1300,1026940026482163865),(1301,12986944725439260139551),(1302,1080977169931051089),(1303,3383611),(1304,1418687215110324256),(1305,1139516820946149533),(1306,133055537430615),(1307,96218408665131),(1308,792347517355601883927392223264),(1309,1058439931279917086),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,9298276039463032791218),(1313,2031703),(1314,2031830),(1315,1008911880251637793),(1316,1094477525801844870),(1317,14020088509750529499165),(1318,1085495067303862445),(1319,574470071142725062103885766746),(1321,1085496714558021771),(1322,10551974489564368805902),(1323,1053944579265749130),(1324,139104596893867),(1325,114857140314784724117061689),(1326,725165861937872960),(1327,1139543212648366288),(1328,1121523864993988761),(1329,1139547611231568050),(1330,19647258394216945615552526),(1331,7084400972808057208860),(1333,3121505),(1334,963850593868234838),(1335,7969714099905478328377),(1337,3514721),(1338,11843318655411913613344),(1339,1445708812874547232),(1340,29319845686888028321480733),(1341,3121473),(1342,3383643),(1344,3579078226246335963158),(1346,2580767),(1347,3121499),(1349,1134987379708313724),(1350,1139536065151606984),(1351,1139531664957218976),(1353,16980418780),(1354,16644685902),(1355,963857192078991494),(1356,12885614656),(1357,14362869824),(1358,12765628834750780792858),(1359,14362591262),(1360,8412584591307429757067),(1361,869290946961080477),(1362,1139516820342284448),(1363,7140032177226632345236223594078240),(1364,16913186940),(1365,1139536064883155144),(1366,3416445),(1367,1121530462063755417),(1368,96768768688143),(1369,8265118744344961491001),(1370,136354475982944),(1371,14315123807345938333762),(1372,136353804664890),(1373,16980418748),(1374,136353804435486),(1375,15101272217),(1376,16644292638),(1377,1139547611231617208),(1378,869297544769192109),(1379,133606032556210),(1380,16309330098),(1381,103366643826827),(1382,29319845722916825407553568),(1383,1058448728581857446),(1385,16644571200),(1386,16644833376),(1387,1085473625686343855),(1388,1139547611231699122),(1389,1094504467595583658),(1390,3383631),(1391,2892111),(1392,29319698112943135964528654),(1393,3416411),(1394,1094503917571162290),(1395,9298280537558256320614),(1396,12765664863547799822362),(1397,1139547611231748312),(1398,10588913033502559690766),(1399,9335151511563212128460),(1400,9187528005075795230806),(1401,130302598029450),(1402,1134992872366907451),(1403,8929061886975671803965),(1404,121508115734677),(1405,9334975834338937225364),(1406,66196252509633430609363084),(1407,8265123215508995563547),(1409,842269899086766219),(1410,788225053955334286),(1411,131953476337776),(1412,8486340030308973068315),(1414,132505715417264),(1415,3481969),(1416,1135030266030686301),(1417,69823878608786598065922194),(1418,129206173802669),(1419,3383659),(1421,626472924366164552817562976456),(1422,2974017),(1423,136352328261805),(1424,37783211921949166198521888),(1425,842269349196734606),(1426,1135037413930442924),(1427,102816753819802),(1428,136349642924089),(1429,19647258443769736931311642),(1430,125356406571179),(1431,2028404384168011861222355525255174),(1432,1139547610493452469),(1433,455616342022563348727372857480),(1434,55616491349509745386061958),(1435,75264598474125008059506897),(1436,109412398870107956041179215),(1437,1139547609419391129),(1438,1445688469694529562),(1439,1085492868750647503),(1440,76473745663672971553325268),(1441,129207784136843),(1442,129207784038539),(1443,3481963),(1444,139104060407989),(1445,103915594293390),(1446,1139544860908855477),(1447,9335174031210213441708),(1448,139102985756733),(1450,1139544860908855483),(1451,14020088508102268911676),(1452,13577366650333239574576),(1453,7084252354570109820987),(1454,1026942225639637192),(1455,1080969475833340048),(1456,7084401006900703273116),(1457,1121521666642092236),(1458,12802549347244810297376),(1459,76171514204269013838266580),(1460,16644276252),(1461,874060931337305936670510252112),(1464,106115020226720),(1465,123617277192009961460531234),(1466,9150454358654194024600),(1467,1085492869623087313),(1468,9298280542513307254996),(1469,1139533863712153696),(1470,869297544030929050),(1471,106115221528736),(1472,1139541010403442861),(1473,8929021365024385925136),(1474,1040455772025503878),(1475,9187573055923462799573),(1476,15369650290),(1477,1032515441575152628765896966170),(1478,5030631863654896818342184473813024),(1479,10551929440923711389721),(1480,1139539910891774106),(1481,1139543211641364653),(1482,106114483200145),(1483,127007620407462),(1484,1099011915513651410),(1485,1292566082363932698),(1487,37783212016548400826384464),(1488,11806479192865420607517),(1490,13356005721448725102666),(1491,1121528813870252208),(1492,12986944727638752886807),(1494,1026944424662892697),(1495,104576031414278396255133725),(1497,32342381650910976496230442),(1498,104576695564619044209549341),(1499,8892375597952793968813),(1500,134702725243050),(1501,1292586425275514912),(1502,29319698112917294823981070),(1503,1914091971287842864),(1504,10551803340134145040406),(1505,62871522110311706454532236),(1506,12765709902292852490266),(1508,29319845736440270149648410),(1509,29319698112943136233275424),(1510,1139547611231781084),(1511,76473745632148873740386504),(1512,29319698112917294823981078),(1513,13577312604388730871887),(1514,846779544618852499),(1517,9003105611338009231545),(1519,12765561280206010277917),(1520,1085496717980852429),(1521,5050916748228279694518374927663136),(1522,309517654397557380915957006361),(1523,1855597951952060448),(1524,9187577559523492823249),(1525,73450914529229594131062918),(1526,8707921672962785788108),(1528,9187577560621595115701),(1530,1139544862049927341),(1531,34155991763780352463994912),(1532,1508768004824694864),(1533,136904768421977),(1536,10551929453568162258970),(1537,123616834470152191827386402),(1538,73450914556265487358607560),(1540,8560329705974331457736),(1541,65894353303314524758671559),(1542,10551929453568162258958),(1543,74962256293719262832951494),(1544,1121530463808970968),(1545,62870046267194771252543623),(1546,16913318012),(1547,12765561280205473407007),(1548,9298276039463033012434),(1550,3579082724901046706193),(1551,5050916748228279694518374927654944),(1552,869297544366383261),(1553,1139547610761617589),(1554,106115020071065),(1555,13356465095208189386826),(1556,9298140877039728304144),(1557,76171477315273469722001586),(1558,134702188167317),(1559,1441249191900184608),(1560,9298140884736309698590),(1562,24181431311140196295327761),(1564,1288108110657085466),(1565,9298239962829606625341),(1566,10551947485558790660121),(1568,1139540462862344379),(1569,9187573055923462873301),(1570,1292601820317450300),(1571,57491443542417847953778846112267059206),(1572,117657944973335),(1573,8043492070650799079567),(1574,102266662445191),(1575,34156139369251542462447686),(1576,1139544860908806301),(1577,76171292834334579537576138),(1578,911199133549191299056666550380),(1579,792729753094414482),(1580,1657421977235554384),(1581,297140974714950986839901093940),(1582,96768768655499),(1583,1288114707726852118),(1584,15975290227836303171606),(1585,1121529913046376658),(1586,75264524642109967228846280),(1587,136903694131257),(1588,34155991687204313848217632),(1589,12765709898993713274909),(1591,544757697290793403921059741836),(1592,981902372550991895),(1593,8707921672962987213006),(1594,1121529913046393045),(1595,1121521114201555097),(1596,29319845722916825407553565),(1598,827042477460455760500823244872),(1600,1139536064882999453),(1601,132506990280785),(1602,279806791223248859707182989344),(1603,11806353092076122865689),(1605,14020088509751939129436),(1606,1085494518957662409),(1608,1558361479949549659),(1609,1085473625686147217),(1610,1121523315976626377),(1612,1094504467595583690),(1614,1139544311555875029),(1615,1139544311555596466),(1616,102815948316811),(1617,7896048723000072126550),(1618,1121502422235340957),(1619,37783211944481459865616416),(1620,37783211944482009621430304),(1621,66497856833787026402918545),(1622,102266997989527),(1623,127008761258150),(1625,981871590655615111),(1626,1135043461982617789),(1627,73450951463264434129682638),(1628,1089973925906169995),(1629,29319845686869884500394006),(1630,1099011914909311157),(1632,1058470169796780186),(1633,7121271962754857803806),(1634,6899861494274374975636),(1635,58337017165497128100044831),(1636,8928926761944420720733),(1637,9298244509318174605513),(1638,10588994098295986184221),(1639,626470808782878213465190285513),(1640,534854176828936409132123234440),(1641,76171514204269013838266569),(1643,1139536062735409306),(1644,262473513392650549699564290058),(1645,34156139261164601313984526),(1646,37782916796570231252451357),(1647,127558852821166),(1648,1139544862318362829),(1649,136905573728345),(1650,103916332540050),(1651,134705476690092),(1652,869298093987979421),(1653,981886983952621703),(1654,1121521666105204940),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,1121521666105114777),(1658,1121502421899804825),(1659,76171514204269013838307544),(1660,1139539913106604205),(1661,1121523865061171353),(1662,11806479192865622130720),(1663,11806479192865622065184),(1664,1139539913106481325),(1665,1139547609687875765),(1666,3579078221848289452046),(1669,1135041812513849533),(1670,1139540462862180509),(1671,1139539913106366621),(1672,76473450479742294387597524),(1673,5050854819189338533401534304747552),(1675,1589821252104175642),(1676,66498483964537087903039633),(1677,1094477525197996179),(1678,27808651491856696255627278),(1679,1099011913835520147),(1680,34156139369260888915304480),(1681,12987052816778589241376),(1682,777488611213829415970521333810),(1683,1139547609419653304),(1686,1139547609419415733),(1687,318541518243955752096587785619990089523232),(1689,10604142622),(1690,1139544311153000629),(1691,2974031),(1692,76473745654662473696542925),(1693,9335151511563211866289),(1694,614091710584585833374241366214),(1695,68613440138143526198296711),(1696,4612122915974116933661),(1697,76472675437228434505547921),(1698,62871559003799853940744332),(1699,309514329630138468605683433504),(1700,770207355635908746),(1701,1094503917571096746),(1702,14020088505352482938909),(1703,117660697698485),(1704,309519165923712737481087778833),(1705,7896075754493575372886),(1706,114859759342597481028821024),(1707,55617266144289887205113992),(1708,139101979648157),(1709,1026944424931295389),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1712,851283146058317978),(1713,102816485294234),(1714,12081004598),(1715,842272647530389658),(1716,68917036841262571194646621),(1717,29319808829438023770046493),(1718,133605831155925),(1720,1085463728873414798),(1721,1058449279075868826),(1722,86441775126610894857117713),(1723,1094503917571219669),(1724,72846377854976078946623630),(1725,1085463729074946190),(1726,981904030141407378),(1727,1035924132972314758),(1728,139102986346675),(1729,8633913992245169733770),(1731,1589821252104241226),(1732,29319845736440270149992480),(1733,1094478076094881962),(1734,8670987648019868237962),(1735,34155733468823776722681870),(1736,869297544567718041),(1737,1121502422637977753),(1738,106114751537206),(1740,8117414157133615882380),(1741,76472675500278829288685715),(1742,1121523863249158325),(1743,106115556941878),(1744,70427603630808318149271692),(1745,139102986313901),(1747,601709892008019875145216278732),(1748,1121529913046163637),(1749,869295894964723857),(1750,106115557187638),(1751,103366643761299),(1752,16241639454),(1754,544755278406032920444406988938),(1755,869296444452053046),(1756,10551947455322220896270),(1757,1008893188419747873),(1758,5111783787408652626005325860470984),(1759,9298023808193931911324),(1760,6936818041062713122950),(1761,1094498968359354514),(1762,8633913992245169840270),(1763,9187577552375190749368),(1764,64684099083895969310842941),(1765,788210208669253766),(1766,1085495065357689003),(1767,11806208973588706598929),(1768,76473561110659443088392348),(1769,828761299496566904),(1770,76472675473257231524511897),(1771,127008760782983),(1772,8892357583554284716208),(1773,1121528813870399654),(1775,37782510941182860168790047),(1776,53198639728292136364368008),(1778,1139544861915439277),(1779,129207784546474),(1781,13577312602188029493265),(1782,7600896314770914394139),(1783,15436611648),(1784,1121528814205788361),(1785,554631293739219619095316447264),(1786,12987070831177165439005),(1787,68915892971992665942253714),(1788,102266662387770),(1789,27808651518889292021841934),(1790,1026919682899566764),(1791,279806791223253364956681854990),(1792,846779546095444138),(1793,846779546095444141),(1794,56826413414915840278773790),(1795,98967590518814),(1796,105565197271104),(1798,58034896418080613427060769),(1799,9298244509318241452204),(1800,8892118868581690892434),(1801,534850549165912247018506551430),(1802,58035339139943329654644769),(1803,102816283992218),(1804,136352328261811),(1805,8523413693231168536710),(1806,1094503917571063974),(1807,8486466149785069477952),(1808,102816753819818),(1809,9335142475223274987690),(1810,995415378779332754),(1812,1139539913509134509),(1813,1139539913509036205),(1814,842269349196808334),(1815,1080977166776803345),(1816,1134992874514653275),(1817,8892199937224012447774),(1818,9150287705671201398812),(1819,9298140900131283918875),(1820,8892375604000980631728),(1821,8265123232005697019962),(1822,1094504467595583563),(1823,846779546430816403),(1824,12322906976431257542726),(1825,12322906976431257542670),(1826,788217355763310608),(1827,579410346652172238704782163984),(1829,12986944725439192760337),(1831,1139547611231781052),(1832,14020088509751536353357),(1833,869297544769216672),(1834,9335151511563211866284),(1835,626471413208682846405227020459),(1836,6899802946929194852494),(1837,71032730812578761746538634),(1838,9335110965419515945117),(1839,123709286932626),(1840,463043982848657011876903919646),(1841,15436333086),(1842,1026944424327389329),(1843,1067481219825541326),(1844,96768768532615),(1845,132506788806686),(1846,9335115476167445512380),(1847,9187347845151808798750),(1848,1085496717980590253),(1849,134702725243019),(1850,130303873360038),(1851,10603913246),(1852,12987016787981905813536),(1853,65289410570967669760229521),(1855,8892294512816187367510),(1856,9187577559522083061790),(1857,15771877406),(1858,1139544862318485692),(1859,1121520015226929305),(1860,1139544860908757149),(1863,842269899086880907),(1864,1121522216330772632),(1865,6040436766),(1866,1085473625149415478),(1867,869293696008462390),(1868,109961297395849),(1869,65288783476248604570755208),(1870,9298167906338033598497),(1871,716156463526002742),(1872,911194294672766570551203979294),(1873,554662729721712285920464666768),(1874,1008925627905581208),(1875,9298276039463032750258),(1876,37783211921949165929889821),(1877,15637995687),(1878,125356406603948),(1879,1121530463808970936),(1880,9298086833846011830353),(1881,7600761199081552486428),(1882,8744810635517526139046),(1883,5111761502069282085085689812615227),(1884,981899631557959818),(1887,8670951612624034693258),(1888,129207985979598),(1889,16175112368),(1890,13356005721448725102634),(1891,792729752087707787),(1892,1117024664487215270),(1894,8265069165717538734161),(1895,9298240006267967209642),(1896,68915413334124900717248646),(1897,8412584591307564245134),(1898,12765628834200420999194),(1899,13355924648408021327914),(1900,8043492070650799120522),(1901,129207851728951),(1902,8412584596256037666991),(1903,1121529912375025817),(1904,851283144514707486),(1905,4624899479266078854838976766886022),(1906,15235186860),(1907,9335079428127630721203),(1908,1135041812513841332),(1910,9150566931049000927325),(1912,61057653761021002545733686),(1913,1058449279075877039),(1914,123615100178952994481725446),(1915,8855491110951476633678),(1916,52896334436872588398510110),(1917,9334903784443359772702),(1919,15680241428791619756111),(1920,136903225057464),(1921,842270998598623371),(1923,9298240006267967250602),(1924,7896057746693142323286),(1926,8080516174183870578843),(1927,1094501713648107550),(1928,1884374),(1930,1139513522210095258),(1933,98967590469656),(1934,10551929462364255281166),(1936,846779546028318867),(1937,98967590502428),(1938,9298276039463166967980),(1939,113261778665550),(1940,981870484633411611),(1941,86446239585456102966550542),(1942,1139547611231748280),(1943,1121528813870399662),(1944,8265123242997524987979),(1945,264946977058585753522872246294),(1947,8486295003659689410694),(1948,123157383315552),(1949,702645114417979425),(1950,16174817457),(1951,2031858),(1952,70729023428980979902242951),(1953,711654509138894875),(1955,7896044219949998620695),(1956,100953939941839588544659470),(1957,1008893188151312417),(1958,139100905775162),(1959,869298093987979409),(1960,1139544311555645621),(1961,11806208974138932191257),(1963,968367938397724810),(1964,9298212975316300472413),(1965,41875225666782005104206695762565955729),(1966,16242098231),(1967,16711983320),(1968,102266662445195),(1969,869298093920878737),(1970,1099011914909302969),(1971,9187406391946964574286),(1972,1085463728873529489),(1973,869297544030847121),(1975,136354073329754),(1976,1099011914909302964),(1977,76171182140358783877128334),(1978,5903674260600472584327),(1980,1121529912375124149),(1981,963876435008823382),(1982,1630397080600928330),(1983,7896017208799139078230),(1984,123315045737123898500644930),(1986,8215316761691995404733564278341698),(1988,8412670172893012959369),(1989,1058470169930997930),(1990,1121529913448792245),(1992,1139540462795317436),(1993,1058442681200550027),(1994,864778000343506977),(1995,2069018727022511956627962493747206),(1996,8043645193034236928064),(1997,1134992874514653270),(1998,70729798237268071574225031),(1999,1121530462734844057),(2000,9335174030110903369933),(2001,72846451650961772264423600),(2002,623997044324487282614945054891),(2003,104576031436796394391986205),(2004,1085495066498539680),(2005,12765628834200420605963),(2007,58035339135439730027274273),(2008,125356406612139),(2009,133056209256620),(2010,1884275),(2011,12322861933837510909966),(2012,73450656274819710834868396),(2015,8966090515553142882451),(2016,8966090515553142907027),(2017,130307430187179),(2018,16644784218),(2019,8043618171433854951451),(2020,9335151511563211907253),(2021,8966144560399012757676),(2022,1094500065857601695),(2023,133605830926517),(2024,7933050312382290796692),(2026,16913465468),(2027,606664070053707624449463402675),(2028,15938549891768062181424),(2029,1080963428250927248),(2030,10551974491763392094230),(2031,136349105971216),(2032,16644522042),(2033,869297544769151136),(2034,5801363422547628973613459480379424),(2035,136353804828750),(2036,9335147007963584495797),(2037,65893393987040002270527634),(2039,864774697848676383),(2040,711652310518341665),(2041,16644964464),(2043,119858848432218),(2044,9335079428127496503468),(2045,1116976276310319127),(2046,711654513232846881),(2048,2170445636063934492872013892542489),(2050,1139516820207952017),(2051,1139543210835968173),(2052,7895891089862395871265),(2053,98967590404112),(2054,1094503917571096749),(2055,9298275989428407902297),(2056,5801279234161443803774831741747232),(2057,9298086840441269624910),(2060,126458468679770),(2061,136353804419100),(2062,8966158076143817539642),(2064,465519862336850895076083253388),(2065,133053792706624),(2068,66498041350774506225090708),(2070,6862837363796154212368),(2071,9150593986187239162008),(2072,8929305058264664907855),(2073,8929151952371149709393),(2074,869295894763405469),(2075,623996740063539188497021026335),(2076,86446239585456102966550550),(2077,117658348314654),(2078,76169927396920719559073873),(2081,8560262142083443261511),(2083,9335147001915733975254),(2084,86441406101644783734988825),(2085,8855148809893817745441),(2086,8523422700430423392428),(2087,12987070831177367224352),(2089,8264843959342521901081),(2090,1414224295265525786),(2091,8377239354492949303023205873852442),(2092,869298094524981421),(2093,869295894897729693),(2094,106114483224733),(2097,869298094524981393),(2099,279806791223248854758038175773),(2100,279801954855811037397201969169),(2102,8412557569709665730702),(2103,435807790716356105807384920198),(2104,864778000075071521),(2106,100949475383920686996774982),(2107,1139544310817661106),(2111,856725237389638869256136818714),(2113,62871558931738411075223692),(2115,37222765357868766613652257921465188488),(2116,1085463728873414795),(2118,133605830647955),(2119,856725236946700783730016108570),(2120,1026940026213728456),(2122,1032515439619671655611617468447),(2123,534854176644378894203255701640),(2124,6862891425685662310458),(2125,4462655056206179551408873255616652),(2126,1094498968694833299),(2127,136904567431383),(2128,16175112400),(2129,8633760831917237985303),(2130,1860046026913366090),(2131,114852565058373786924490781),(2132,136904567160984),(2133,111230030769521959713120310),(2134,75264524642104469603483800),(2135,3772884750793626197420324711481376),(2136,534854175943384603354314457224),(2137,11812552846),(2138,1135043456008691771),(2139,856730678146176996341057290266),(2141,15436562490),(2142,69291121041790809157195973726378098714),(2143,72846414644858892733243558),(2146,5756032712776511356943),(2148,16644915306),(2149,12765561280206010277919),(2150,9297807599670978142223),(2152,27808651527885493341773846),(2155,16174686381),(2157,8634085138372831223839),(2158,1135030266232520905),(2159,16174686353),(2160,15436218384),(2163,15436873824),(2165,8043492070646436339745),(2170,7707909931336695836263705259753531),(2172,9187573055923462799541),(2173,138553901154359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27545888e791405 0xc442e285cb101e 0x1e94539827d1c46 0x267c096827d009e) (w 0x3ecc4a58979121e 0x279c2bc8f5d11a2 0x3ecc39d89550f13 0x279c0bd833f06b6)) (q (w 0x24942bc8f5d03f2 0x166c3c5817882f7 0x1dc401b41798686 0xe4c3a987c70fce) (w 0x21a4532876b0eca 0x3d7201bc08d05ba 0x142c36e43938ba6 0x15440b78aaf0666))) (q (q (w 0x78c03c803e8e77 0x142c1bf840b02da 0x2c8467b852d07d6 0x1b043828ee90dba) (w 0xd6c7d9833f0e2a 0x15e47ae855111a2 0xdfc779895e8ee3 0x19741e68cfd13fa)) (q (w 0x1fc45b582d10f4e 0x18ac24a8e7917ee 0x1dc4608870b1406 0x1cec19f835b0f12) (w 0x172c05789c50b16 0x243c4cf88d113ce 0x25e42bc8f5d0aa2 0x36c438a817b1296)))) (q (q (q (w 0x29d4501473b8726 0x23442bc8be3079a 0xf9a3b8c90f133e 0x162c45289c500ea) (w 0x16f21f3c5850b36 0xe1c452895f00ea 0xf9c3b8837f072a 0xcfc1ad81531f66)) (q (w 0x252c4bc857913ce 0x4e409a87d302f6 0x257a1f3cf5d0e76 0xe541c388a50cd2) (w 0x247c1ba45bd86fe 0xda1bac39f0512 0x1bc3b888590686 0x27940ee81d90b0a))) (q (q (w 0x4740bd814311fe 0x1d3450180af0b7a 0x267c1c98db111a2 0x4d43e983e7121e) (w 0x252c4bc873b0272 0x1e262bc8f5d0aa2 0xfc2d2806f03b5 0x1e2419887110c6a)) (q (w 0xdd44af8187138a 0x4d43e9811d13ce 0x2bc24a873b0272 0x36c4468874d1406) (w 0xc4c487899f0726 0xf9c0bd8e9b0226 0xdd62bc8f5d0aa2 0x69465d858b1389))))) (q (q (q (q (w 0xe4c6d8837502ee 0x4e409a87d3023a 0x1d3450184950e76 0x23447ae855107ce) (w 0xdd6487899f0af2 0x1fac33282d5177d 0x166c3b88e7902f2 0x125447f898913ca)) (q (w 0x27f20bcc90f133e 0xf3c5ab82d11f26 0xdc3d38aad10b2 0xd041a187f10fd2) (w 0x23fc4f287711cf2 0x2bc2de811d0286 0x36c4468874d1406 0xf9c487899f0726))) (q (q (w 0x1cec09c81350fa6 0x3d742a8894b12f2 0xb847d940378af2 0x2540ed815101a6) (w 0xb74532434380de 0x6941a18859011a 0xdc2c2858b138a 0x16f40bc88a506ea)) (q (w 0xf9c3a68a03015e 0x47409a81390fa6 0x267c46889e70e76 0x15e47ae8551121e) (w 0x36c40bd894b12f2 0x17144ea40378726 0xde7ae80370273 0x114c1c18a532061)))) (q (q (q (w 0x397432a895f0866 0x2bc4e2882f0502 0xd6c3908fb30b96 0xf8c389870b1b62) (w 0xfa464a86350ba6 0x25e4487899f13ce 0x17144ea88d11296 0x15e42a880371416)) (q (w 0x388a0bcc5851eba 0x3ecc096817b84fa 0x174c0578b3b1b62 0x282c4a5897913ce) (w 0x3d742bc8551006e 0xdc50581791902 0x203c397417993ce 0x1b547d983f50cf2))) (q (q (w 0x15e44f38c110dae 0xe94096434391a2 0x1ca41988fb3076a 0x25e4096c9e70e5e) (w 0xdc50581791296 0x19e43378b1a86eb 0x3ecc0bc834306ea 0x154401b8a0b1676)) (q (w 0xd0e4f385791eba 0x32541f1866f0259 0x5e44a589790686 0xdc5058b3b1f66) (w 0x15e47ae855111a2 0xde7ae895513ce 0xe4c6d8820d0271 0x3d744a58979006e)))))) (q (q (q (q (q (w 0x4b62e28f5c806f 0x11c467690ad07e9 0xf2417483190d3e 0x3d742bc89e70c62) (w 0x234405780370786 0x6ec0f088a482f3 0x3d4c0a6837f0206 0x5dc3f887a70eb2)) (q (w 0x284c5e885e908e6 0x15e44f3852f19da 0x8141a281211eba 0x52a0ddc03710fa) (w 0x300c39f8035020a 0x14ec29e87b50e9e 0x2954515808f0122 0x1e943b2875714e6))) (q (q (w 0xd14090879d0f42 0x41616d8495040a 0xd0e29d853d0f69 0x24418e80e1165d) (w 0x1d6452a814d011e 0x2f442f487f10ede 0x35647d9431d8242 0xc4c1c78a0b114a)) (q (w 0xc741a18c0316e6 0xb5416d81051ea6 0x23fc4c489e513ce 0xdc43e8205068a) (w 0x267c09689d5092a 0x16721bac459121e 0x3bd439f87150312 0x14ec29e834316ce)))) (q (q (q (w 0x7ac73c8a2b0a5e 0x1e94315876514e6 0x31a404780910f3a 0x11641ba8a2507a2) (w 0x26244f289e707de 0xd14090857911fe 0x125401b887d040a 0x243c4cf812d13aa)) (q (w 0xe0e196835e86eb 0x18ac1c7c7130e16 0x125410283c318d2 0xc4413e8fb28727) (w 0xdfc189838112be 0x4141a18f531806 0x33b41c980af11fe 0x27547ae89e706ea))) (q (q (w 0xdc43e8345025a 0x26242bc890f133e 0x198c689410593ca 0x2f4a1e4cb731f02) (w 0x2b745878c7d08be 0xf9e24a87e70fd6 0x11742328bf918f9 0x1ff431783e71cf2)) (q (w 0x257a1f3c4950f76 0x282c1c08fb302f6 0x12540578f530792 0xb6c1f38c030626) (w 0xe4c47f86f3040a 0x280c7ae89e719da 0x21f41a2812d13aa 0x1b9c487899f006e))))) (q (q (q (q (w 0x27944c486f10af2 0xd4070814a82f7 0x7ac04780910e7e 0x1e843b2875714aa) (w 0xf9c3a7817b0f3a 0x1bcc47f853d020a 0xe4c16d82050242 0x3d744f3837519da)) (q (w 0x21f41a2812d13aa 0x1b9c487899f006e 0x280c4c486f10af2 0x1fc43d38f52806b) (w 0xb6c01a85e9063a 0xdd4676839305aa 0x2ac0bc8a03092a 0x23fc4c489e513ce))) (q (q (w 0x243c4cf8f5d0af2 0xdc43e8205068a 0xd66d8812d13aa 0x41660883830e99) (w 0xb44318869f0376 0x2341128a251406 0x275401a88592066 0xf0c1a28205025a)) (q (w 0x243c4cf88d10af2 0xdc43e8db10242 0x179c2c58926806b 0x243c4cf8f5d092e) (w 0x1d943f381391416 0x3d74046820303de 0x21f4090890f133e 0x23e47b1412d806e)))) (q (q (q (w 0x203c33583e31e5e 0x33b43a58fb31f86 0x12f418c84b707ea 0x4b442c82f10bbe) (w 0x15e44f386310f1e 0x1302096c8d11eba 0x2d9c1f781398b8a 0x4e47ae414b884a)) (q (w 0xd44bc812d121e 0x259402041399b62 0x216404280af1706 0x1efc3dc808882f3) (w 0x162c29e87ad0eee 0x120473c85e90b26 0x1f1c3f3851f0906 0x7bc3b58765161e))) (q (q (w 0x33241154089840e 0x2240bc817b846a 0x116425a847313aa 0x10940a5862b0272) (w 0x26244f289e70916 0x267c3798f5d0de2 0xdc43e8121121e 0x21646d8812d1406)) (q (w 0xd44bc88d10af2 0x41bc3ff40899416 0x2bc5c183db12ca 0x21644bc89e7010a) (w 0x2f0c6d08cd28273 0x3d8c1ed87ff056e 0x21644bc89e71706 0x52e2bc8037015e))))))) (q (q (q (q (q (q (w 0x52c120817b13a9 0x4b45018a0b0112 0x21646d8803512f2 0x52e50888a48113) (w 0x90411a822b13aa 0x25e40968a031eba 0x1ffa0bccdb1006a 0x2bc5c183db154a)) (q (w 0x15e44f3808902f2 0x22642c803512f2 0x4e411a814b0455 0x17a43f8876f14aa) (w 0x15244ea8207092a 0x15e442c80890a5e 0x243c4cf88d11eba 0x4b4501803710fa))) (q (q (w 0x2266d8803512f2 0x2dc05a82d700d9 0x1ee41ff80010026 0x11743da87770ea2) (w 0x39e40dc853b0a7a 0x27944ea82430bd2 0x1264055887d1312 0x2a8c0228fb28003)) (q (w 0x473c8a11114a 0x1bc44f385c513aa 0x1d4c3798f5d0af2 0x120c24087650fce) (w 0x80c0f7876b0f8e 0x23401b887d0242 0x4b450180890932 0x267c6d8803512f2)))) (q (q (q (w 0xcf2000c925121e 0x7ac1c8876901d2 0x1e347a98cfd07a2 0xd1409087a70ede) (w 0x3d742e980008027 0xd650b8cfc8003 0x44a14089947a 0x373c50b81ec8003)) (q (w 0x14443e740b582fa 0x16242f340e989d6 0x1744214412d891a 0x52e23384c08273) (w 0x7820bccc8103c5 0x5f40f6417b8576 0x8ae36a8c108377 0xb5e3c982b5174d))) (q (q (w 0x7aa18ec66b0631 0x38608f814d01c2 0x3720a6cb0d02d9 0x3521bac16d1426) (w 0x27c6bd43818396 0xe460058ec68707 0xe4e037819b03b5 0x2b8214cc2990e81)) (q (w 0x2eb42fc43c9892a 0x14fc2f2423d847a 0x116c1588f9087cf 0x29c5a544298cde) (w 0x117e04a8b2288bb 0x28605280a104a9 0x2eca232c62d1769 0xdfc5ab44b78bf6))))) (q (q (q (q (w 0x13ae716800c897b 0x125c2f38adf1f6d 0x1fac587851e8af3 0x1c34297862b0bca) (w 0x6b42eb459d8e1e 0x19a448141a98352 0x171c2e185c91cb6 0x63c0bf8a668b7b)) (q (w 0x198e194872c8c5b 0x372332c6d70e1e 0x239a388c2b1056e 0x15c239dc01b1a06) (w 0x11a4229473f8fb6 0x340048ed088d3 0xb8c6e68d7a8e97 0xca41558b2c8e9f))) (q (q (w 0xd6c59647578e1e 0x1dde71083108ee3 0xa96152829d06d9 0x41a1a4cb290691) (w 0x2ddc34c4789874e 0x1e8613b86f88f17 0x34323a0c2d30e81 0x1cfc51e47b98cea)) (q (w 0x2fa439847bb831e 0xc6417189128e63 0x304436b8f270cea 0x19cc67781b28f9f) (w 0x3b94007800d0012 0x1f3c59f82d70f26 0x304411586130dae 0x277437487b68457)))) (q (q (q (w 0x1c2c33a86d70f9f 0x3ab234ccaeb0d32 0x1a6485086750d2a 0x1ff637489dc8fa7) (w 0x3b9441287b715b2 0x1f4c34e90d72142 0x20be555872c8fa7 0x374242cc0851b05)) (q (w 0x41c35e8c81151a 0x1c3c194882f11a2 0x18dc3e986d71676 0x2f3a31bd0a10d32) (w 0x8ac31b46999be2 0x1af65a580ae8c6f 0x25243f390572045 0x25b41d2862d0bce))) (q (q (w 0x38244b9896b111e 0xdfc5238715116a 0xfe437489d48c5b 0x26e44e7889912a6) (w 0x1e9453985e716f6 0x291c31683cd0f3a 0x2cfc5e786d506fe 0x129c255848b1ebe)) (q (w 0x8ac31b84b1095e 0x1a4c391870a87f3 0x3ce453b83cc8c5b 0x122c1fc83b51c12) (w 0x12c4523862d06fe 0x1f3a1fcc637095e 0x2f3c1be4723876a 0xedc1e782d11d86)))))) (q (q (q (q (q (w 0x291c25384ab1c12 0x1f3e1bf84b1095e 0x9843e9cd27167d 0x1fc43d387230f9e) (w 0x291c316848b0bce 0x18b656184af0962 0xcfc31689cd0fa5 0x8ac31b84af07f2)) (q (w 0x254c415889887f3 0x19d4736462d92da 0xdda391c4ab04c2 0x1f3e55d8825165a) (w 0x37e43fe838503a1 0x179c3f887a70f9e 0x38243db8f391e46 0x12bc523848b0e46))) (q (q (w 0x1a4c72741d18962 0x1b5439844b195d6 0x3d7c2558b3f1902 0x8ac31b83f903a2) (w 0xfe641e895083a3 0x12ae36b83290e1d 0x23421fcd03907f1 0x8ac0e884ab0962)) (q (w 0x184c05841d18c6e 0x21cc57f8a188163 0x3592255c96d126e 0xed4258c7b70de2) (w 0x19d45e688d08d27 0xca42c286931ad2 0x1a4c5f486988d27 0x1cc438784af094e)))) (q (q (q (w 0x7447af85850162 0x2c62ea86370456 0x26620e8c2e31c05 0x2862058c22b0162) (w 0x107c311422b840a 0x1bcc49844a79812 0x5a46ad85f8895f 0x18de03c80dd007a)) (q (w 0x32dc2d687211221 0x17fc2e285c30b8e 0x2e4403284688d27 0x3234cc45b1a02) (w 0x16f40308b4b1f9e 0x171c2ff8d4b1b1a 0x24c22dec28b0b86 0xb7c05743018602))) (q (q (w 0x1cc62c88b8a8e47 0x171c2e284af131d 0x1f3e60089308f6f 0xb323e9c2811609) (w 0x8e481a47fd9da6 0x196c56d8ef6905f 0x234628c81ea90fb 0x23e61d28f21015d)) (q (w 0x269247fc2411ed5 0xc8c35d4903946a 0xa047c5490f8662 0x217c09188689227) (w 0x175c11f8b7e923f 0x249e1cd8086924b 0x180e3de83090c05 0x252e34b861d058d))))) (q (q (q (q (w 0x255604c803901b5 0x25545368ca31c7d 0x2cb24afc2e90cd2 0x26ac700895f03a2) (w 0x22ea4afc1f905d2 0x7fc4c4c9a70b92 0x257c44a899f8432 0x257e0fc8f6312d2)) (q (w 0x25a44cf8f091129 0x26ac4af82b91dba 0x324a4afc2e90d3a 0x279617489d59dba) (w 0x6641668d4903ed 0x6747b4809b1d1e 0x86410688951176 0x12fc4d389e512d2))) (q (q (w 0x7e44d5801b12be 0x8144c4495f85d2 0x27544b44989843a 0xba40fc89ab1312) (w 0x2bc00d895f10de 0x17c6b388e692bf 0x2dc202fc06f01b2 0x3dac47381f91ef6)) (q (w 0x25a24c4c1f90036 0x2eb24cfc989133e 0x35124eac5ed1a32 0xe7c6ad85ef1efe) (w 0x27964d581d903b6 0x75c01e8dc102d9 0x44447341d79ab6 0x6c66289e503ae)))) (q (q (q (w 0x29b408689ab13aa 0x172445d820510de 0x267c44a898912d2 0x17a088c91503f2) (w 0x76c4f285ef05e6 0x814437895f03f2 0x267c44a8ca100de 0x25a42e488bb0036)) (q (w 0x44c473405f9312 0x6c0888ca100be 0x814437899f112a 0x26244b485c91176) (w 0x35404c891480bf 0x45473280390223 0x172445d820510de 0x267c44a898912d2))) (q (q (w 0x75e02f81f91356 0x75c03d81d30479 0x22544d581151cca 0x22ec102886f133e) (w 0x74e4c489690b92 0x9c010906d1229 0x27540ba816d164e 0x21bc02f803903a6)) (q (w 0x26ac2e488bb040a 0x26244b4801b03f2 0x78a02fc99f112a 0x39a483680cb073e) (w 0x5b40138021015e 0xe40fc89ab0be6 0x67445d820510de 0x225402f8ca312d2)))))))) (q (q (q (q (q (q (q (w 0x32e4c4801b133e 0x78c04c83a305e5 0x8f403d80d501ba 0x257c0fc89ab0196) (w 0x22ec102886f0072 0x17c6518969033a 0x262400d899f112a 0x5b401080d48197)) (q (w 0x32c2a585ef0396 0x814437803903f2 0x328c4b4819d1176 0x6c4cf889500be) (w 0x399408840cb9312 0xe40658115038e 0x67445d820510de 0x7e44d5805f1946))) (q (q (w 0x22544c489690036 0xe7c275405f933e 0x66409b8a6d1b82 0x2bc0ce809b03ee) (w 0x874106886f1176 0x267c44a805f134e 0x26ac4c4801b12d2 0x354c057405f83f2)) (q (w 0x25a410b88950197 0x269c8048849043e 0x32c437411180be 0x22ec0fe8203112a) (w 0x44402f88490b92 0x25a4104804c8197 0x13602f88490196 0x17e383832d06c1)))) (q (q (q (w 0x3c22065c4391839 0x1b3419a41118746 0x72e284811a838f 0x74e04a8f2114d9) (w 0x231a0ebce3b041d 0x22fc46488bd20ce 0x142644188b91166 0x152e4d786f3127d)) (q (w 0x97248ac3291b39 0x393a4afc7ab01fe 0x196c32e89b7074a 0x26243a283d09313) (w 0x1c3c473862b067e 0x6a3a2c04d0e16 0xcfc44341118222 0x1e9c3f383d10bca))) (q (q (w 0x2222443c7e114fa 0x2a742b789af0866 0x33046d488e69113 0x42943f3499f8bfe) (w 0x129c32d85e70bf6 0x39fc5d383190916 0x10e42b484cd0f56 0x2756318898f009a)) (q (w 0x5dc4d7c99f135d 0x134443888913aa 0x1e2444a4887931e 0x16142c5858d136e) (w 0x1c347eb83788f13 0xcfc1bf81770e26 0x29f41e883cf1112 0x1fc43f3862b0f4e))))) (q (q (q (q (w 0x221c4d88e7917ee 0x1754384898f0f12 0x2bc522804d0b9e 0x24cc7ae8f110036) (w 0x179c2978b6a910f 0x393c25185c11552 0x262417082b51092 0x9f4790854b18ae)) (q (w 0x10cc3d588e7201a 0x1342b6856f099a 0x3d7405785bf02ee 0x26ac7888a451266) (w 0xce40f545c18036 0x1f843d3876f07a2 0x6c2df81770b82 0x24cc7ae89ab009a))) (q (q (w 0x170644388bb015e 0x15b40f5812901d1 0x225424f849b02fe 0x29f453981110bce) (w 0x2b343ce87a50eca 0x26a42e0837f079e 0x22ec49986ed009a 0x3722088c9a7110e)) (q (w 0x2aa467881770d62 0x3cb4389870d03d6 0xf441e7833f0672 0x1fc431587a70ede) (w 0x17344c78e7917ee 0x29140268111134a 0x22ec4998f5d1e22 0x16fa088c9a7110e)))) (q (q (q (w 0x2e9a094c3cf06fe 0x14bc24590f91cfe 0x170602685e50bce 0xf44094833918bd) (w 0x1fc4444c7a70ede 0x6c08889b10b82 0x291478889ab009a 0x22ec05789331eba)) (q (w 0x3e6a088c9a7110e 0x4a419f81a71e5a 0x383a094c63107a2 0xba414587711e5a) (w 0x49c4248b231ae2 0x7b40f58833010a 0x3d744d5804d0036 0x291431888bb1266))) (q (q (w 0x2e4c39d45c19e22 0x39fc1cf85be8e77 0x1c6c70749d59356 0x1cec7cd89d50632) (w 0x1d942e08177133e 0x13431881290f3a 0x263c2c288871356 0x4443c489a50b9a)) (q (w 0x6c0578a45134e 0x4a64998f5d1e22 0xf44515833f17f5 0x205440987a714e6) (w 0x2d640d389ae8b83 0x196c5e68aa91f36 0x263c24a85850d1a 0x29143c489a50b9a)))))) (q (q (q (q (q (w 0x24cc7ae8f110036 0x22540d385be8e37 0x18ac1e781bd06fe 0x1c6c40a85c10f4e) (w 0x263c09489b1092a 0x4443c489a50b9a 0x1344d388871176 0x6c0578a451356)) (q (w 0x239a088c9331eba 0x19744c489b71846 0x205434581298cb6 0x1343158af11112) (w 0x69e3788f5d1356 0x1b04554858f0e31 0x1fdc3a28aeb0f66 0x17ec1328da919e2))) (q (q (w 0x1a343228493091e 0x1bc44c089a90252 0x171c4c784390dda 0x152c0d385c30e12) (w 0x172445d89ab0b7a 0x29140578f5d0222 0x201c00d89331e22 0x4fc6be41299062)) (q (w 0x1b3487c8915037b 0x310c71c8e7f0f56 0x4a44d842659356 0x16f42a581a704ca) (w 0x170c2e488bb1356 0x24cc7ae80af0222 0x4a600d8f11148a 0xd14389855d10dd)))) (q (q (q (w 0x2c3c0944265867e 0x9941e887a30f4e 0x16f445d854b034e 0x13405781110b92) (w 0x3d745228f111356 0x3802088c01b1266 0x4a613e839905be 0x239a0d3c3591f19)) (q (w 0xe6447342658252 0x15fc6be45c1872e 0x16fc3d58f7901fe 0x9962e089ab04ca) (w 0x24cc7ae8a45015e 0x44608889690036 0x245409f8acb04b9 0x263a2e0c6cd0612))) (q (q (w 0x1c2404e85910c32 0x2aa40bb81ad0a96 0x292444a86ff15b6 0xe8c15c83a514da) (w 0x2c8c0e9809506fe 0x25942e088e704fa 0x44416882dd1092 0x24cc7ae826512d2)) (q (w 0x6b600d8f11148a 0x37622e0c80f03a1 0x239c3d590f909f2 0xc645d384710b82) (w 0x119444a468b9356 0x22ec1cf8aa90e12 0x16fc78a84e5131e 0x257c129809d0136))))) (q (q (q (q (w 0x152c62e82c7059a 0x36a42fd8edb0c3a 0x6b44d587ab0612 0x26c416e884912ca) (w 0x3d7413289690d16 0xb4400d8a451266 0x1bfa232cf110222 0x18745368a49211a)) (q (w 0xb1c04a83a3074a 0x239c13e8b2303a6 0x6b4424896508ca 0x25a434589b105ba) (w 0x3d745228f1104ca 0x444168801b1266 0x15fc2734111815e 0xde435f890101fe))) (q (q (w 0x3bca0d6c3091f9e 0x1dda0e9c2b9056a 0x99615482b51c9e 0x15ba232c4950bd1) (w 0x9a4052468b8b1a 0x97c36b8e548dff 0x16b43198e388e37 0x3fc2734633951a)) (q (w 0x2b5a27dc4fb0af6 0x42ac496457b86ae 0x1d1651c896a8e77 0x1e2629885330f69) (w 0x1a2a3fbcfb107b1 0x84c433468b830a 0x3140bc48139116 0x17fc6c640c5807a)))) (q (q (q (w 0x25dc49380ae82f3 0x80410688571146 0x30d2443c9d30416 0x27ec4ce8a2d0872) (w 0x7fc415485790ae 0x24ce875896a91cf 0x220c44b8c171119 0x2544499874492bf)) (q (w 0x5d458f82f28e8b 0xdf41cb805285e7 0x270c0c7895c9313 0x267e7f7896c931f) (w 0x2ba48cceb51231 0xe1459e49a589de 0x22641b2896d0c5a 0x269e66681e68c5b))) (q (q (w 0x33f24d4ca850971 0x1ba400048f191e2 0x26c607b8bd4935f 0x19824dbc03b02e1) (w 0x8bc73d46618242 0xd140908a2493ab 0x27f607e8c4a93cb 0x5ac0b7842d16b9)) (q (w 0x5c405f816e885b 0x7160e28380817f 0xe064ec87f31345 0x280e16e8a1d1065) (w 0x267a019ca130065 0x41c443988bf040a 0xf3c53d87ae9413 0x284629b88349417))))))) (q (q (q (q (q (q (w 0xf3a50cc6eb0001 0x22fa50ec9771876 0x3b344e94a259862 0x109c0a54a2b945a) (w 0x7e40698a468297 0x140388040946b 0x1c614586528083 0x28e62e585d10085)) (q (w 0x23f435b85731221 0x299634e8a2c94a3 0x12545034a678916 0x29b62f38a699346) (w 0x144c2414a718e3a 0x22a40dd88ce94e7 0x1a7447b4a7592c6 0x10e44824a778916))) (q (q (w 0x162c0654a7b93a2 0x5fc4688c6a94ff 0x2372468ca7d0eca 0x2ab438f88d1050e) (w 0x164450c879d0f3e 0x196c2a9878a850f 0x1c7c6088631117e 0xe54360828717c6)) (q (w 0x22d446188c51496 0x1e7c4688aad119a 0x164437286ef0f3a 0x205c46a8774850f) (w 0xa9c27b860b0d8e 0x7045258d550e3e 0x23443ae88270386 0x1bac3798e7702fe)))) (q (q (q (w 0xf3c13985910dca 0xa1c4968ba1072a 0xa0405741c38de6 0xa9e2df80ae850f) (w 0x128c65d84f782ee 0x170405745918b16 0x9842c889410c17 0x3abc2ab835e8b23)) (q (w 0x97c25286cb170e 0x19743df80508eeb 0xc7c3d685690ada 0x126c24f85310a22) (w 0x20c42f385e51cf2 0x1b9437587e10fe2 0x162c3798939125e 0x1dbc27b81ea80a3))) (q (q (w 0x21043ba894100a2 0x22c41308a190b22 0x143c78886e5128a 0x24dc0e1888b0746) (w 0x13dc5e445918de6 0x162c2c885150a32 0xe8c1308a19126e 0x16460e186f31116)) (q (w 0x1e2e1308b3705ad 0x1edc03c81770e6d 0x16bc08a81e303ba 0x1cdc3db45af8466) (w 0x1e47328c128e6f 0x68c0cf825b0e6e 0xe8c2d7823304c2 0x9840f682a7010a))))) (q (q (q (q (w 0x2514788878b0746 0x312428d8a190dca 0x13dc28786f31162 0x28641d182610ede) (w 0x8ce24c84828347 0x10cc21c900d0a95 0x13de2878f111432 0x13dc2b881e90909)) (q (w 0x68c3e587e10f6e 0x1bcc458851b0a32 0x2bc59188408347 0x24c228cc085011a) (w 0x309a2d7c5190b8e 0x24c46eb893f09ee 0x9a42e382cf02f2 0x2bc13e87010cd2))) (q (q (w 0x16bc0f787671002 0x16443c589410346 0x25144458f110746 0x1b94379850f1162) (w 0x68e50c81c30ace 0x121227bcda91f71 0x20143b787c91e3a 0x24fc21c8b39100e)) (q (w 0x28642e389310b7a 0x1bcc49d850f1e22 0x2ab425e85be890b 0x7b45d481770fd2) (w 0x162c028876f03de 0x24ec50c8485126e 0x6f487c40518de6 0x35942ee86cd0f56)))) (q (q (q (w 0x17fc49f80511282 0x159c50c84f70bf6 0x143c78886e5128a 0x22c405786f31276) (w 0x2c7476240518de6 0xb4419f894107a2 0x9dc69f84fd21f2 0x4fc1bb84e71afa)) (q (w 0x17fc49f80af0e02 0xc246d487ab0bf6 0x2146b285dd0d9a 0x25144458f1100a2) (w 0x159c37286f30a1e 0x2c9c59640519432 0x70c0d18050837b 0x146379892b1532))) (q (q (w 0x68e12082e507b5 0x140c5868b770ac5 0x3b0c757874d174e 0x104c20b86888483) (w 0x9f43ff83d487b7 0x34ea209c2cb1dba 0x26a45e044858d92 0x2142458d04897b)) (q (w 0x2ba27bc8930d3a 0x3b9456344fd9cd2 0x220c39888ce8b23 0x1e7c3b281ed117a) (w 0x1cc43b345af8f3a 0x223c4b5897d03da 0x16be2d783cd116a 0x32ba2eec25f1c45)))))) (q (q (q (q (q (w 0x380c057473184d2 0x1eb63088fc28e6f 0x21122c8c5911659 0xa6c44788b503fa) (w 0xde37680368537 0x2c23dfc6c90d6d 0xa1432b40b18f1e 0x201651c8a508f93)) (q (w 0xe0a40bc1fb2091 0x88c1c9438384fe 0xe4e30690468447 0x2792214c4290d31) (w 0x74c0384699840a 0xce761803280e3 0x3f920e9cabb1cd9 0x82c3cc48d1a096))) (q (q (w 0x92e1258cd88f33 0x2d2080c1010271 0xac413240b583fe 0x6ae0d584ea8273) (w 0x26e2132cf5f1b79 0x98431b44eb9a5e 0x4e10280128c6f 0x1d5a112c2090449)) (q (w 0x27c0d547579ebe 0x18de11786368357 0x26ca279c58b09e5 0x217416682dd004a) (w 0x1854168826912ca 0x26ce1ab80089353 0x2c922adc6310ab5 0x279618c8ba70eea)))) (q (q (q (w 0x29461d283a11dc9 0x393a541c24702e9 0x29441fa872d08ea 0x1cb2542c6c90c6a) (w 0x44c7d84a8994a2 0x2a4611780d303c6 0x2a6603d8a2902d9 0x271c77680e713fd)) (q (w 0x39e50688a710b6 0x18444f380430e51 0xeac69a46118c26 0x402c0468e06958f) (w 0xb7c5a583d895a3 0xe7455d8ff895bf 0x3afc760800c95e3 0x1c8e39183d89603))) (q (q (w 0x43344674b058732 0x21de37788769617 0x125458cc65d19b9 0x3cc40c78c34964b) (w 0x254223ec47d1372 0x18ac28f4b2f8872 0x26e44118dea966f 0x254c4268873117e)) (q (w 0x203c2ad482393a6 0x10602e80408ab7 0x29a23ec47d1099 0x83c459480f88c6) (w 0x259c7cc80e4967b 0x1c7259fc96b12da 0x11c1c682fd18b6 0x24d4246853f0a76))))) (q (q (q (q (w 0x26ec4c88871112e 0xbf620c88e91306 0xe3445087ef1125 0x179c2f282fd0606) (w 0x2b8c55687e7216e 0x3cac3b3876509d6 0xbf67948b110d46 0x10667fe905310e5)) (q (w 0xbf620c82fd1679 0xefc41c453b9622 0x122c24b865b015e 0x3d0c21c8dfb09aa) (w 0x231c46788831166 0x14ec45c88bd117e 0xf9c46643bf9622 0x19d451143e7917e))) (q (q (w 0x39e41f388c9179a 0x1b8c79643e7917e 0x2f4c5aa862b116a 0x288c22188c91166) (w 0x41c32d82b906fe 0x220c2c686c9179a 0x1fac58787f10f4e 0x163445c83e71582)) (q (w 0xf9e45e88bf1106 0x2ab45d08c671495 0x110e3f887e90f4e 0x180426d86cb022d) (w 0x1b0474088c8822f 0xd142218b211cf2 0xbb2221c8b1072a 0x2e9c703896f022e)))) (q (q (q (w 0x179c464848b1c66 0x110c45a8f791cf2 0x233c56088b90b1a 0x17447fe8a3907ce) (w 0x22f42e288bf1106 0x45e2e988610b96 0x1c2c07486c11ca1 0x423c1088ea10302)) (q (w 0x2c3c5568e83118e 0x1f9c3f587e914fa 0x1a8c297853d022e 0x2b042c688b91182) (w 0x3ff451c83e7119e 0x171445f88830ba2 0x174c43085cb117a 0x22d4719869a81d3))) (q (q (w 0x1c64525865b11ba 0x99c092833c822f 0xbec3e886270006 0x1aec26c8523067e) (w 0x1b04276870b0e1a 0x133445987ab022e 0x84434581810306 0x2ab421c8a9d1d42)) (q (w 0x23143c68a7d161e 0x1f9c3f587e9118e 0x413c74186f10fe2 0x233c56088b101d2) (w 0x220c7fe858d07ce 0x22e443088bd117e 0x1a8c28788b71156 0x17142e985cb0ba2))))))))) (q (q (q (q (q (q (q (q (w 0x428c49f40039472 0x104a074cbaf1502 0x2bc4b5811785ca 0x24400983f91096) (w 0x4846ba8085011e 0x260c438893514aa 0x1fc43b780e9137a 0x4e2f287e714fa)) (q (w 0x4a092c1450381 0xc20c85cb0d46 0x25aa009c5d30b8a 0xdfc1fc8f5316aa) (w 0x21c449a81070242 0x172c00980e91392 0x1fc43b787a71472 0x10642f287e714fa))) (q (q (w 0x4e2e985c50006 0x295414e80911219 0x17ec4458ed70c8a 0x6240c684cd0d6e) (w 0x10e454e8c171b12 0x2244450885f112e 0x1fc43b785cb0026 0x17943f38b1714fa)) (q (w 0x174c2e280030832 0x1bd430a86008027 0x10fc266873d0d6e 0x15bc2b68015023e) (w 0xc6c0f3817f1502 0x2644470886d1126 0x143c009899b12fe 0x1bdc2e585d10d46)))) (q (q (q (w 0x1f9c53e87f10ede 0x171400184190bca 0x360441240138ba6 0x101415a8f07002b) (w 0xa345a28adb0596 0x1ae43408a2704aa 0x17fc271852709b6 0x172c7608a391732)) (q (w 0x101476740e98ba2 0x974513828d15b6 0x1b4448d84e30a4e 0x172c760825f0da6) (w 0x5162ff86810ba2 0x3a9a0c0ce711601 0x1c471581791ec2 0x60e2ff8b010502))) (q (q (w 0xb8c34e8eb90ca9 0x79e335828114a6 0x436c1008aa31141 0x23d42b6429d83f2) (w 0xe1c17f8cfe85db 0xe8c15c84f685ff 0xb8c13e8e030596 0xe1c1c58a3e8637)) (q (w 0x10163418bec87cf 0x104e5a28f070595 0x42ca21fc181015d 0xad41578d8d168a) (w 0x172c5f68c9d0d06 0x3b2221c3ef0ba2 0x24d226ac1f903ba 0xdea26cc8710242))))) (q (q (q (q (w 0x2c02276cd8d1686 0x17442218bed0cd6 0x1dea221c3ef0b96 0x31d44fb44f784de) (w 0x1bec57a90988a77 0x16ec569866b9faa 0x7e41178b110d07 0x38640b8816f007e)) (q (w 0x2bc3408dc301f2 0xbec6b683eb0ba6 0x142c2e28c751202 0x32742e584db0d6e) (w 0x41d47f946e38a76 0x1f9c56e8a952192 0x3f5237acfc5143e 0x7823bdcfc50b16))) (q (q (w 0x3aa41bf8b6900f2 0x3c945698fd51642 0x1e363bd834920e2 0x2b4c7ea8ea916d1) (w 0x1dec3c682491b6a 0x370c1a4800b211a 0x31d41f783f31472 0x1adc28586c10b8a)) (q (w 0x41c464e85cb09b6 0x42da371c5d30dc6 0x78a3c6c8cf1c6e 0x6c60db81b100ae) (w 0x1ff21dcc3b903b9 0x29c37a869f1d56 0x3b8c1fb8f4b0992 0xd8c1ea47d187e6)))) (q (q (q (w 0x224616582950556 0x17142e882fd0005 0x3c9217ec5d30b96 0x224404282fd172a) (w 0xfcc2e88ee30fa2 0x2bc2e985cb0b8a 0x172c2218c750ef6 0x14b40058007193a)) (q (w 0x24043718dc301f2 0x3f523bdcd6d09b6 0x2cf42848f2b188a 0x34940e68fc48fa3) (w 0x20c4413874915ba 0x1a743e88e9d0e3a 0xdfc15c80c1010a 0x8ec7b1816d15be))) (q (q (w 0x1b9c18a892a839b 0x1eb434d8fc5152a 0x16ec3fe82cb0c3e 0xfdc0e68dbb014e) (w 0x2a8a0e6c0af1dc6 0x2c440e642318462 0x1dec79280af0462 0x1c00580f90a5a)) (q (w 0x172c2e886e31b86 0x35b41f985c50ba6 0x240417d8c75193a 0x136c35b850b0d82) (w 0x31d456a853b0886 0x31d456a41cd8b8a 0x19045b443158b8a 0x1ebc4138a7d176a)))))) (q (q (q (q (q (w 0x174c56085d1152a 0xe5456945bba192 0x1c046fb8b690dc7 0x3f542dd837f1c02) (w 0x3f145248289061a 0x1b0463a83f30d02 0x172c22184db0d6e 0x327448081cd0a76)) (q (w 0xe6c5ba41cd862a 0xc560fc90711ffa 0x220443f86fb10d5 0x110e1a98ad287e7) (w 0x110c5068b2112f5 0x2ba221c34907e6 0xd4c07241cd839a 0xdfc073808507e6))) (q (q (w 0x74418d90891af6 0x8440c9431b8252 0xc6c50f87e714fa 0x190458880031f8a) (w 0x2e1458980e91e4a 0x292426685270c52 0x172c2e88c190dbe 0xc3430781cd0b8a)) (q (w 0x38120c9c5d3062a 0x5dc3b782cb1872 0x1cbc2df87f1056a 0x9f45c983a5143e) (w 0x2092108c315104a 0x2fac37a831b9726 0x2e141fb840307ea 0x28e42e585d10422)))) (q (q (q (w 0x174c18a860f039a 0x38a458042118326 0x14b21a9c5cb0ba2 0xfd435984031316) (w 0xfce3078a3915de 0x14ee43f86e710cd 0x24fc49a8c851281 0x16ee29f86e71262)) (q (w 0x229c37ac3a70e01 0x2bc2dd89c70b1a 0xfa460783f70a76 0x183c2e585d107e6) (w 0xc6c2e9830d0276 0x183c0e68a3906a6 0x8440c985d3062a 0x1adc381852c8327))) (q (q (w 0x1474359870e8423 0x2e14094835f0422 0x4ec30788250c46 0x2ba09dc5d3061a) (w 0xc6e30f83158c0a 0xc6c66f8129071d 0x2094524813b0a46 0x421a09dc60f0326)) (q (w 0x30b422f8193807e 0x33ec524852b0c82 0x171405785d30c46 0x183c4128551192a) (w 0x30b401f8a828637 0x2bc48e864108be 0x162c5cf4353904a 0x2a2c3eb865d092a))))) (q (q (q (q (w 0xd4c3fa88eb11c6 0x1b0418d862b0e0a 0x172c2e886b70f7e 0x154464a830d0ba6) (w 0x183c41285c100e2 0xc6e2e2813b015e 0x190422f8a0f0325 0xc6c2948a490252)) (q (w 0x174c64a8551104a 0x4ec057860f039a 0xad470141938b8a 0x306418dc3a50e5e) (w 0x283c1238e191fa2 0x174c320845f0252 0x171405781cd1472 0x183c5248353904a))) (q (q (w 0xfc209dc1930276 0x190403885c108be 0x172c057882506a6 0x174c2e889930c1e) (w 0xc342e2813b11de 0x25b41a2804e8327 0x1d943ce80af0252 0xa0c57f841903d6)) (q (w 0x183c2e588250c82 0x21cc090830d11de 0x4ec45f89370326 0x78209dc5c50ba6) (w 0x2ba0c9c0790746 0x233a09dc13b0d02 0x2c3c7508ac115b2 0x3c3c21c85710fba)))) (q (q (q (w 0xd4e45c88bd117e 0x2146148b23015d 0xe0410684410bce 0x18ac573897d092a) (w 0x122c22b847a8703 0x196c2b58acb00fe 0x25dc443837f1876 0x162c28f87af0e32)) (q (w 0x1f1c3f388270702 0x10e42b887dd14fa 0xe0670b81770c56 0xe044e4851f1385) (w 0x2d942b643818c56 0x27047ac90db13f6 0xe0670b81770702 0x162c2b68a870a8d))) (q (q (w 0x13a1f8c9911346 0x146419c80af04fa 0x41fc10681ed03d6 0x202c3d3876f14fa) (w 0x2b141f88381102a 0x2b64318870507ea 0x183c30a8a39192a 0x5dc1a986b90d82)) (q (w 0x133429386231c2e 0x172c2e985c50d7e 0x2e0439743818ba2 0xa140bc43f7874a) (w 0x3df41bb45199686 0x2c443ee83a3168e 0x274421c865f0ae2 0x264c4ec89d3105a))))))) (q (q (q (q (q (q (w 0x18c428c83811372 0x385c0bb83f70dbe 0x1b04311862913d2 0x1afc35c84cd0a4e) (w 0x17142e585d10276 0x4ee30781cd1472 0xb8415a84c708f5 0x2e1413f805718ae)) (q (w 0xe066758407036e 0x211442e8d471095 0x30d41f845199086 0x1f0c7ac452b86a6) (w 0x307471b898f011a 0x233c6a388b48a8f 0x259a2ddc8bd1166 0x151c4c8894d1a8e))) (q (q (w 0x146429585bb1c6e 0xb441708a47145a 0x10cc0308aa10596 0x26440c7894c8a57) (w 0x35444b545479172 0x3d64614858b12a2 0x1c0e71b898f173e 0x22f47878a2501bd)) (q (w 0x291c51685470e06 0x2f4c42b89c28e07 0xfc40f6876b161e 0xf54523870306a6) (w 0x131c23d865b0572 0x1a404282c3012a 0x1403b8b850a56 0x18a431189e90c56)))) (q (q (q (w 0x13343408b1304b6 0x1c141c08ad90d82 0x73464a83f50d72 0x183c31189e90c62) (w 0x1afc27185270c52 0x174c2e28a390276 0x1de05785d10b96 0x1dc143c2870f61)) (q (w 0x27a40e68c9507ea 0x1afc29386290c1e 0x2ce424983e480ef 0x1f745878b470d12) (w 0x3cc432f85710b1e 0x63c143882d13a2 0x264c4a989d913a6 0x22fc4e589851372))) (q (q (w 0x18c41fa845900ee 0x17443518c9515b2 0x7342e285d30b96 0x1b04266813b0c2a) (w 0x188c4f4862b0d72 0x1afc29386290c1e 0xa1e0c78ed480ef 0x5fc392848b0ad5)) (q (w 0x2da4397858d0402 0xb2a161c7b90cea 0x2bc5878b1318b2 0x37c2b480850fba) (w 0x62448643538872 0xa1c2b886490122 0x29f458b87f31f56 0x313c40583dd15ba))))) (q (q (q (q (w 0xed4397865b17a6 0x12541a9858d16d2 0x2a5421c82c31fe6 0x2b545608fc52192) (w 0x18ac26685cb0ba2 0x188c31489e9052e 0x6262e985c50a4e 0x60c33782910e5d)) (q (w 0x27a403b8ea70312 0x1afc27185270c52 0x183c51c85cb0ba2 0xbfc4a640778276) (w 0x1da0c4c9911326 0x1ca2148c13b0bc6 0x187c38942c397ea 0x84431143538a46))) (q (q (w 0x3ca45cd8f2a8703 0xaac158824c87bb 0xfd441286790e5e 0x183c0e68a39195e) (w 0x3b9c70c43e580ee 0x1c944078b4a88b3 0x19cc397882504d6 0x3caa295cc8d07ea)) (q (w 0x2fc59483cd142e 0x29c2848b3f03ae 0xebc5a58367010a 0x1cbc291837f08b2) (w 0xfa457d8679181e 0x20941358e2b07e6 0x174436483e50a56 0x73451c85c50b96)))) (q (q (q (w 0x1c2e986b70c1e 0x3e4079908d0016 0x1dc09d82911b86 0x21458882fc87cb) (w 0x172c5a583ad07e7 0x2e415e44598b8a 0x13aa05cc0a7058a 0x2572162c3691462)) (q (w 0x25444b1895b09e6 0xb16162894d12a6 0x2574446817f0cbd 0x25344a8896312b6) (w 0x13ac518836e86d3 0x2c4400183691e52 0xab423d81e10916 0x174c05c82cb04ee))) (q (q (w 0x174422b85c51472 0x7841f940b98b96 0x2e43d682bb0596 0xb7c22c89d707b2) (w 0x17142e985cb06be 0x2caa05cc26b1472 0xda47948eb715ea 0xfce58883670a12)) (q (w 0xee40f0822f08b9 0x2e467d83f300fe 0x28e42e285cb0ba2 0x2e619f826b0ba6) (w 0x2e20bcc28102f1 0x187c1a98179149a 0x148c2e585d104d6 0x2cf457a8b3e8173)))))) (q (q (q (q (q (w 0x13545888003058a 0x9dc15587f703b6 0x11ec163848b0186 0x29c03e82e1017e) (w 0x171473a8d83010a 0x115c2e9860f1472 0xb1605785cb0ba2 0x1c141628179015d)) (q (w 0x148c05c86250c62 0x325441283f50702 0x3cc07c83e51832 0x370c003800b211a) (w 0xbec14886b70d82 0x1744307813b00ee 0x266203bc1cd0b96 0xa0427740b98ba2))) (q (q (w 0x3ec4783413b9602 0x30b484e811a8523 0xe1c0c78a02858b 0x274c52e8953109a) (w 0x22fc4dc899313b2 0x25f21a9c22f03f2 0x162c4fc89630c2e 0x25741f389768703)) (q (w 0x4ea1f2ca071386 0x3b0403b80af0522 0x1afa148c5d10b96 0x2762080c4e30202) (w 0x2ab43f3871914da 0x7b222ec7670eca 0x363226acf2b1f8e 0xc3435f44138826)))) (q (q (q (w 0x10fc148452b89c6 0x274a148c5d10b96 0x10c4256443f87ca 0x15ae02e81b6895b) (w 0x178e6c1827f059d 0x258c50084390f75 0x183e4d188cf1392 0x27044ad83e712e9)) (q (w 0x9fc0db4617918e 0x187e5a582cb03c2 0x1e6c46f83e711b5 0x2544778a8b11d6) (w 0x31a44f94625810a 0x162c5fb89668c53 0x18a44bb896b12fa 0x1c3c19f877f145a))) (q (q (w 0x14b421886b30c56 0x174c52385cb19da 0x18a62e885c5098e 0x306431c851d0861) (w 0x131c23d83f50c52 0xb4415982b506ee 0x380c13e8b2303a2 0x28e42e285d10252)) (q (w 0x12b2324cb4b04c2 0xacc15a82e1098e 0x42f43f4465f84c2 0x3adc3168af50bce) (w 0x2c4428483691e52 0x12b424584c71522 0x9dc15782ad146a 0x2d2c130865f09de))))) (q (q (q (q (w 0x18b6389833f071e 0x29f465d828709b1 0x26641c487e71e52 0x2c4400185e706d2) (w 0x18b41ae8b9521ce 0x122c26380d303f2 0x13bc15782ad095a 0x1744389874f0cbe)) (q (w 0x174c2e58a390b8a 0x2bd485e428784c2 0xda43f48f291d6e 0x28b458880030bce) (w 0x28e408c90e70c3e 0x1c1482c85d3146a 0xab406b85c51696 0xa1c31d842709de))) (q (q (w 0x1c6e184cd0a3a 0x19247b886c10dbe 0x17440028457004e 0xa44136802b0b96) (w 0x9bc00e8023039a 0x147c3c6461f80ee 0x1f9c3f58a7d161e 0x179c4f989990712)) (q (w 0x1cec28f90fa8c5b 0x1fac58789f31332 0x260c4dd841c8ce7 0xf9430783810b2e) (w 0xfc21c0c4f1011a 0x19cc2f483810a8e 0x289461483819eb2 0xb141a98a2d0c5a)))) (q (q (q (w 0x187c0a189b702e6 0x13bc1568a3501ae 0x18ac37b85d30a1e 0x17145a5870520b2) (w 0xa1c31d84270822 0x1c6e184cd0a3a 0x19247b886c10dbe 0x17440028457004e)) (q (w 0x74011802b0b96 0x1dc148826d04de 0xe042dd40d7839a 0xd4c51685190c5a) (w 0x50c4db8173058a 0xa4403b85d10a1e 0x147426686c10b96 0x1b7c37b80071b86))) (q (q (w 0x291c20881cd1ee2 0x18b2162c5c50ba6 0x439c0f08a2d1622 0xb8452382c50232) (w 0x18ec06b82d10566 0x174c6758a390b8a 0xa1c38290590c56 0x1c6e184cd0a3a)) (q (w 0x19247b886df0d82 0xac2e8800508ae 0x172c1488027003a 0x9bc0118b4b039a) (w 0x26fa06bc07704da 0x39ac1c490e10196 0x162c4df42c59332 0x2664046860f0703)))))))) (q (q (q (q (q (w 0xb161628a251852 0x264c4e8847d12a5 0x122c16283e5917e 0xb8c2528461148e) (w 0xa1c382905901ae 0x1b0436f84cd0a3a 0x2d2c3248f711b86 0x74011802b08ae)) (q (w 0x9bc0028007004e 0x17142e985d104da 0x172c1488077039a 0x2142f180ae81af) (w 0x439c25282c484db 0x18b41c08c14850f 0x172c2e890e7050e 0x174c14880770b8a))) (q (q (w 0x18ac0e68f710dbe 0x3e42078210850f 0x133435f8dc3000e 0x1b7c03b85d1050e) (w 0x370a108c1cd1ee2 0x20a429380a70016 0x59411784c70862 0x5962e285d30ba2)) (q (w 0x115a143d08d0ad5 0x26431242c580c2 0x1fc080847b098e 0x174c2e585d107d2) (w 0x131a080ca390b8a 0x197c2188f370132 0x57c0868dc30a4e 0x4041fa81650772)))) (q (q (q (w 0x154413080771472 0xb142e982871cea 0x35c2e280af0bc6 0x1c142e885cb0522) (w 0x7347b886df06ba 0x3ca457a85ae8203 0xfcc1078b3f05f6 0xd740808b110a12)) (q (w 0x174c2e585d1067e 0x7347b886df0d82 0x171405785e3010a 0xa7a080c29101ae) (w 0x117455687e714e2 0x13520afc7670eca 0x3adc57a815f04da 0xd9c588850906d2))) (q (q (w 0x1a6c245821082cb 0x2bc73a82e3217e 0x172c2e8836702ca 0x35c2e982910b8a) (w 0xf520b2cf710d82 0xd7416f82c70556 0x1ff4057426d815e 0x59413682fd010a)) (q (w 0xa442e285cb1622 0x3dc436f80d704c2 0x1c84d4165839a 0xb1c3218287055a) (w 0xeb405785e305be 0x172c2e8826d172a 0x174c14880771472 0x7347b886df01ae))))) (w 0x2c053438182ca 0xee408c83f1800e 0x3f38492 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,1094492917421244446),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(9,41377170878458386737659304094605213784),(10,1139536064815718572),(13,14362820694),(15,1121530463943221474),(24,673463561068343382183501725703),(25,132505983983792),(26,10588994084000791724064),(27,16241598519),(32,53199119357154349924098187),(33,1094496220117393614),(34,1121502422235349149),(35,2535548817783202240660741470543901),(37,68917073743777711762178193),(38,14362001441),(39,96720965439677298989531168),(40,58034269075629479643529248),(41,1013416031648391321),(47,134704738599097),(53,7084401006900703223964),(56,1058470169796796589),(59,1094501718212403380),(64,544755279439118145865691332752),(67,869298093920854161),(68,309512515282083774287235506190),(69,6862837357200896417807),(73,5866758253904959512715),(80,62568515887658852229988495),(82,932341341542989959),(86,9003024535546848780441),(87,174),(88,1139547611097399374),(90,19647221500728248306376718),(92,15436800078),(95,65288783350142316842197135),(96,14026924169),(98,42041460221606552703925741808837075081),(101,32342344757422828875407377),(103,71334740848004539675189385),(107,76171292771273186215305383),(111,32342160285473544417697806),(112,708186330525489717430808944659),(113,1139547611096924190),(114,38883813485617791311710777597212483598),(115,41875712484228386209494762579682394143),(116,9003105611887832391855),(117,1022419930287661190),(118,864778000343957537),(128,343045006025015856751504777408909900193824),(130,9187564043225643090072),(131,1139547611231649980),(132,136125575894832257351907518491613175422997),(133,58654213782778251633642296189116481565),(136,1753174),(139,75264044855605821845938318),(146,5760432126540293277546574053056535),(147,117658348617751),(148,106115422871725),(149,8296213655892576140887563882840074),(150,12986944727088460570656),(151,16617195862012035563948715911994859530),(156,9335174000421002158253),(157,71032878386531350953197743),(158,117658348617879),(159,1099011912359174291),(162,614092315158176105130213417135),(164,716158662817660982),(165,8855486617253091852491),(166,596747853951963501626255376520),(175,47691166110285926443870051076147740704),(178,623995230382269944774786392220),(188,601709892007974833099011104906),(189,71636972226331059042861204),(192,72846451619429427644367023),(193,614091710400100371090334187695),(195,309514329630138465305336471574),(196,330791683453109545242753803530318066745375),(200,1099011914305560754),(201,66497819940297229514997905),(202,6040240158),(203,14955417426364607916704153666395979791),(204,716158662683549838),(209,1013416031379906705),(211,1121529913448865973),(212,8265105228604384698515),(213,8412557569709665673355),(214,1094498968627798197),(216,4462669911486872350414054666436754),(217,7822338331537795268742),(218,981886983818403975),(221,10551803340134145040398),(222,8412557572458243514522),(225,58034269075629479643316253),(226,66800826086393288456257672),(227,75264598235408386131116180),(229,995394484165582994),(230,1094498968695120052),(231,116010960453811),(232,1085470876840091821),(233,1139540462124204220),(234,66801121396443998319747208),(235,38884462676264130927638662805811617806),(243,8892389109301029232813),(263,38884340952089902338576044580126580750),(264,41875611069706907901116096425711239200),(273,8117283551094550700171),(274,34155069282441684479819793),(277,2398346975798534291481),(278,918831641232777354),(280,869290946961055897),(281,12322933991431280402446),(286,68917073743773313178738833),(288,75264524642103368145567896),(293,32040223802813787805122570),(294,11812552870),(295,106115489833105),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(300,14905419600110310195234),(301,95117554827398),(302,99515601338502),(306,623997044361407791259610415304),(309,11678310534),(310,1121502421698527385),(311,15436406918),(312,1121530462734917785),(316,129207449002171),(317,94911671576630320557146122),(323,73450582451797023033352335),(327,1058449279075721355),(328,9298253517066849673396),(329,8633923006042299809964),(330,1053944578930204810),(332,123616354638624696568184866),(333,864778000343892001),(334,579423644688595994701077946399),(335,9298240005718076661856),(336,73450914551752541345202310),(337,240188176272918688670088126495),(338,1414190210337841178),(339,1094500066394595482),(353,139104597278893),(354,1053962173398212751),(356,73751411801025943633633433),(363,1121528813870252205),(374,27808651527870649867649038),(377,41210936182485400402476663565349716104),(382,5111768929709407026811112925134862),(383,4928935048016985983930494062166047),(384,927804750391894067),(385,1032515439619671655611281924127),(386,11806461178465904492561),(391,102266662445202),(392,1089974476467503274),(394,102815948390539),(396,1121528814205984944),(397,1139531664554582189),(398,9187564045425672847533),(399,517249969341432039186687935647780430217282),(417,123314123386405014953541657),(419,136354878455872),(420,136352327991353),(424,37783396411922745173434400),(425,343044507239979073988913943382305486872672),(426,614054529363309102598229131288),(435,1008911880251736097),(436,343044507442803170025430625080685755842591),(442,37887480728195765903539943364824760456),(446,68916815340722098231558300),(448,623995230382269948623479799981),(449,1085463729074856075),(452,15705358442),(453,710651029405472784137509625887),(455,1121523865061163160),(456,96768768565387),(457,1139544311757283542),(476,5111711971772808855189187672096916),(477,1135012671898730652),(478,1117015867252736089),(479,2810224689523245679550863722494183791945515022),(483,7362824205291480153206371719323709),(484,34155733468823776454246414),(493,1657386792527667271),(494,539789007449265794708884676622),(497,16242262243),(498,38884462676264130927647717288361721888),(499,601676641603635984366515249166),(504,927828394523099279),(505,188589250731275616276200159503576633865611484696019087),(507,1139531664554606765),(508,86446239720617418101612566),(509,100949475365900790123339790),(510,129758143275051),(511,12027736550504451858438),(514,623994324019996184319509495980),(515,8043694749126906568850),(516,9298212923638247186507),(521,623994324019996184319509258410),(524,8264852999535111446559),(525,9187577558973267247304),(526,2434136767347830231678982132613144),(528,1094503917571219657),(530,1135044011537080521),(532,9335110960471713652909),(533,75264635291046463315312792),(534,564567458592767445992035500180),(543,41875611087037464098909102294173999118),(544,13577312602188029632529),(545,5111781296413754169622554642710560),(546,114857140170669537115316284),(550,65894353330339971014918343),(551,1058470171944280203),(552,1053963823470985419),(556,41875611072179462622039691599610749080),(557,129206173704365),(559,842269349196734603),(561,1085492868750647441),(562,12987016787981637378080),(564,995415378242396298),(565,1139547611231772903),(578,76473745663680669208248497),(594,1121528812594897041),(595,8560329705974331482318),(596,1026937277300465809),(597,4543799551109298011017162017472543),(598,321265106610177820609422879338280969666696),(599,13825138766),(600,15436513452),(603,68610488280743178509344810),(604,11585118260681968443421),(606,37781108803955435071840278),(609,52174511276858908223245567086349860904),(611,1080987069898670224),(612,1008923428546789520),(613,1080987070167130256),(616,139104060121269),(618,86446239720617418101612558),(620,981868287690530839),(624,1099011914909573335),(629,38884462676264129894603001174314934304),(630,71032730812578761813745834),(631,126455649788074),(633,571966081251154743316013768764),(634,8633913992795529773222),(635,8486349053452421783686),(637,121510397894811),(638,11812397191),(640,9335174031209475530930),(643,14428848158),(644,39881586512057762335909090680954421278),(652,41875103907943641509919635093391147024),(655,111225787599529900205940815),(656,119861331779735),(661,1094498968694907027),(666,1080981022584717456),(668,7896134288640320413774),(669,16644243480),(672,76473745663674069051441309),(675,8043708259925788049435),(677,15705227370),(685,76171514199764861837574320),(693,8043618172539877081231),(700,29319845682389374684241934),(701,8892199941622327533721),(712,1094473677444317355),(714,123314123386407213708361757),(716,856719490896305049520977657885),(718,41377170732348515110043435356102713376),(719,9335174031211086225629),(721,1139544312226996437),(722,1026942225773822109),(727,2810224685700863216557257870946810973326098446),(729,8966135553199758000274),(733,41875103907943642026428469157258592286),(734,73450914551760239201837231),(735,8966144543904526360730),(736,9187564043223696793773),(750,1139543759182471338),(751,1085495067505336465),(753,8633913992245639692430),(757,9335147006313444819122),(766,136355885326525),(768,15705358563),(769,581900431904289392926215250055),(770,842269349196906635),(771,26296350451642499535708185),(773,1121528813870080173),(775,41875428490876228158385511650449162254),(776,9335083945472898482290),(779,40380046995613966561000078056889262094),(780,309519165923766794971609792538),(786,2810224686698311590716424001201316048520994950),(788,12656163645954363644813528482622457768318974461597625193922608),(791,13282196222757367775272),(793,76473450461725696653500592),(795,557135888647129120346935074961),(796,136355549880550),(797,131957033582792),(798,94906506713487256108621874),(799,136355549880520),(800,1026923531458551947),(801,69520835479129298169888902),(803,896344759624742151614636867626),(805,15827815375333176762400),(811,1085496717980573866),(816,15975128083406243708953),(817,1139544860908789941),(818,1139547609688113333),(820,846779546028187787),(821,5111781294600513036671198693957664),(824,1139516820946280621),(827,136353804320784),(829,1135039063399416012),(830,1135039063399415980),(831,6457018031068129837110),(832,1040455773166362759),(833,343045836467910479977081869122259799916576),(835,139104664576214),(837,12765583798203610259485),(841,9335147005214604402909),(844,2398324453952106733582),(848,1008893182312103969),(853,940939013525403965817992208413),(862,12684992654),(865,34156102417216046910119953),(866,1139544311153213628),(867,13724918087124272185396),(878,1135041812513849524),(879,1135043461982617780),(881,1116998269093257245),(890,9335146978822566682758),(892,11812552719),(893,37783396411922745173442592),(894,16644759648),(895,1040445325121503367),(896,8965964399368870273158),(900,14631485530),(904,7674696810111240904840),(909,9335174029561348718773),(913,106115489964192),(915,136352327458880),(920,1040455772226838663),(921,14351864145614343323654),(922,1860046026913366058),(923,103366643810477),(924,864776900026572833),(925,111230030769548350676860982),(926,14942159955973048975366),(927,1292583126337929242),(928,1012665177679242374300435759121),(929,12550774955),(930,792347518684199853932508037176),(931,27808651527886044909617183),(932,3547451),(933,1026919682832433294),(934,1121528813870317752),(935,1085495065290580110),(936,3350797),(937,3481873),(938,76169447916704787734986908),(939,1121530462130905259),(940,3547417),(941,626471413319574997075018350763),(943,3416349),(944,11812520078),(945,3547421),(946,3383583),(948,3288653839),(950,103366643826861),(951,3547423),(952,9187505471138766872729),(953,1085464276884332678),(954,75264598474125005643161745),(955,1089974476467544234),(956,3187015),(958,29319845736439718850330655),(961,76473745663681218024734920),(962,4381530368342066326361855252037766),(963,66497856824778177679360139),(964,123314123386405015691821122),(965,9187573055923462873261),(966,7018337715373481954060030612308060),(967,139104932995265),(968,76473745663678469782593736),(969,1121528814205984976),(970,1418692713071067178),(972,3579082724898160984081),(973,711649014735487006),(976,11811512335),(979,3547457),(980,7121271973201426137208),(981,1121529911972421813),(982,15906275499),(983,14020088509750865256508),(985,14942313105852063088706),(986,15052993570294320398402),(987,1843278),(988,1139543211641249949),(990,8670811983992216232071),(992,1121529913650340019),(995,3481935),(996,1085496717980688557),(998,85767947010076),(999,86445796552860405009211418),(1001,1058442131310518414),(1002,702630267856855070),(1004,2842945),(1005,2842911),(1007,3514715),(1009,1085496717980950733),(1010,702641815480746012),(1014,34156139369260889183739936),(1015,264946977058585738679398121486),(1019,8412584595705812050080),(1020,16175112385),(1022,8412584591307429953678),(1023,75264044855604722401665196),(1024,3416427),(1025,1884247),(1026,134156727894237),(1028,3579064710499651502097),(1030,37783101309053563100954672),(1032,69823509818040105039192202),(1033,702645111263510561),(1035,10551929455767118389273),(1037,616567590220394196610598994092),(1038,129758144102539),(1039,1878034033922162714),(1040,11585118278274758623261),(1041,2676394353049671742407783032149901974633316374),(1042,125356406628524),(1045,11806208973589243494429),(1047,1013416031379890333),(1049,10551893412126692425745),(1054,86445058993852977741291542),(1055,53199119357155448965939336),(1068,8633913992245169700879),(1073,684627416971264024),(1074,842270998732841130),(1076,10551893412126692392977),(1082,16644177936),(1083,126454038454296),(1086,601711403165195288395385774158),(1092,71949394461949440629685155601567711263),(1110,71633024136651145304473632),(1111,32071438946931412739111683587729260574),(1128,708174245916458614943049252976),(1129,24181431293125797785845777),(1131,80273610948662),(1134,8855491084563197567006),(1138,15033172055),(1139,11806208973589243486237),(1143,1008886590141939808),(1144,11474437799538850201632),(1147,8855364983771751915550),(1148,139100771688595),(1150,133605831188693),(1151,1013416031581216913),(1152,133605831123122),(1153,133055538446426),(1154,24181431311140196295327758),(1156,138550546104444),(1159,133604757184693),(1160,9003105606939157643476),(1161,1058470169931014317),(1162,136904768463029),(1164,71637488897301857596391520),(1165,623996742166823858302160109778),(1167,5801155429879026014521381324292113),(1169,125908511481958),(1170,539806542260703036779963596953),(1171,869297544165040273),(1172,8670987639222433071242),(1177,8043645194137707954209),(1189,72846377854976078946623658),(1191,75264598474125005106340006),(1194,62870636662092568835793031),(1199,856720400505552597449374777372),(1202,1040428282691068039),(1220,4624946528543837732261118730272921),(1222,7018308004812538888719964559761467),(1228,15436726350),(1231,8265006119717513207839),(1234,15436480682),(1235,37782289539703984942719001),(1236,623997043955286635429243658289),(1238,16242229462),(1239,1982567),(1240,103366643605651),(1241,8412584594056007590023),(1242,1121524407836917814),(1247,15436824666),(1258,65289410557456870878118033),(1262,133052987965554),(1266,5111783787710920992413176739266705),(1268,125356406571175),(1272,8855419053355559501905),(1273,16108011632),(1274,136354878177310),(1275,2031846),(1278,8043586647342552670351),(1281,279798327561780294207553093649),(1284,1008911880251703329),(1285,309520072249192106574746091552),(1287,116560246309013),(1288,5608458770086332391440),(1289,125359158403281),(1290,16644882646),(1292,1982551),(1293,4612122915974116999197),(1294,792357796324581029851909455904),(1296,10551947470165694996502),(1298,9298167939323516395550),(1299,1094503917638443206),(1300,1026940026482163865),(1301,1080987069696835665),(1302,1080977169931051089),(1303,3383611),(1305,1139516820946149533),(1307,96218408665131),(1308,16309264599),(1309,1058439931279917086),(1310,10551947470165694996494),(1312,9298276039463032791218),(1313,2031703),(1314,2031830),(1315,1008911880251637793),(1316,1094477525801844870),(1319,574470071142725062103885766746),(1320,139103456174267),(1323,1053944579265749130),(1324,139104596893867),(1325,114857140314784724117061689),(1327,1139543212648366288),(1328,1121523864993988761),(1329,1139547611231568050),(1330,71334298130636074407174225),(1331,8707791041080834400337),(1332,9298239990318202888273),(1333,3121505),(1335,7969714099905478328377),(1337,12322825909438941618190),(1338,708177871660773688811612012558),(1339,71334224208541891988955166),(1340,29319845686888028321480733),(1341,38884462374172000813635420050201722894),(1342,3383643),(1343,37782879903088132489469969),(1344,3579078226246335963158),(1346,5132066197314277501419498837278907),(1347,3121499),(1348,1139544861378838715),(1350,1139536065151606984),(1351,1139531664957218976),(1353,16980418780),(1354,16644685902),(1355,963857192078991494),(1356,37887358994123156042020519912664047752),(1357,14362869824),(1358,12765628834750780792858),(1359,14362591262),(1360,8412584591307429757067),(1361,869290946961080477),(1362,1139516820342284448),(1363,7140032177226632345236223594078240),(1364,16913186940),(1365,1139536064883155144),(1366,3416445),(1367,1121530462063755417),(1368,96768768688143),(1369,8265118744344961491001),(1370,136354475982944),(1371,14315123807345938333762),(1372,136353804664890),(1373,16980418748),(1374,136353804435486),(1375,15101272217),(1376,16644292638),(1377,1139547611231617208),(1379,1139544311153041589),(1380,16309330098),(1381,103366643826827),(1382,29319845722916825407553568),(1383,1058448728581857446),(1384,6641602572542429224975),(1385,16644571200),(1386,16644833376),(1387,1085473625686343855),(1388,1139547611231699122),(1390,3383631),(1391,869290946961080462),(1392,29319698112943135964528654),(1393,3416411),(1394,1094503917571162290),(1395,9298280537558256320614),(1396,12765664863547799822362),(1397,1139547611231748312),(1398,10588913033502559690766),(1399,9335151511563212128460),(1400,1139516821147648172),(1401,130302598029450),(1402,1134992872366907451),(1403,8929061886975671803965),(1404,121508115734677),(1406,66196252509633430609363084),(1407,8265123215508995563547),(1408,1058465773025394860),(1409,842269899086766219),(1410,106115422855328),(1411,131953476337776),(1412,8486340030308973068315),(1413,9297870661063897899023),(1414,132505715417264),(1415,3481969),(1416,1135030266030686301),(1417,69823878608786598065922194),(1418,129206173802669),(1419,3383659),(1420,309519165923789306921090285597),(1421,626472924366164552817562976456),(1422,2974017),(1423,136352328261805),(1425,842269349196734606),(1426,309519165923789306371334471709),(1427,102816753819802),(1430,125356406571179),(1431,8043618144497229717562),(1432,1139547610493452469),(1433,455616342022563348727372857480),(1434,55616491349509745386061958),(1435,111229772150296315733745743),(1436,109412398870107956041179215),(1437,1139547609419391129),(1439,38884462676264131148999594988861120526),(1440,76473745663672971553325268),(1441,129207784136843),(1442,129207784038539),(1443,3481963),(1444,139104060407989),(1445,103915594293390),(1446,1139544860908855477),(1447,9335174031210213441708),(1448,139102985756733),(1451,14020088508102268911676),(1453,7084252354570109820987),(1455,1080969475833340048),(1456,7084401006900703273116),(1457,1121521666642092236),(1460,16644276252),(1461,874060931337305936670510252112),(1464,106115020226720),(1466,9150454358654194024600),(1467,1085492869623087313),(1468,9298280542513307254996),(1470,869297544030929050),(1474,1040455772025503878),(1476,15369650290),(1478,5030631863654896818342184473813024),(1479,10551929440923711389721),(1480,1139539910891774106),(1482,106114483200145),(1483,127007620407462),(1484,1099011915513651410),(1488,11806479192865420607517),(1490,13356005721448725102666),(1491,1121528813870252208),(1494,1026944424662892697),(1495,104576031414278396255133725),(1497,32342381650910976496230442),(1498,104576695564619044209549341),(1499,8892375597952793968813),(1500,134702725243050),(1501,1292586425275514912),(1502,29319698112917294823981070),(1504,10551803340134145040406),(1505,62871522110311706454532236),(1506,12765709902292852490266),(1509,29319698112943136233275424),(1510,1139547611231781084),(1512,29319698112917294823981078),(1517,9003105611338009231545),(1519,12765561280206010277917),(1520,1085496717980852429),(1521,5050916748228279694518374927663136),(1522,309517654397557380915957006361),(1523,1855597951952060448),(1526,8707921672962785788108),(1528,9187577560621595115701),(1531,34155991763780352463994912),(1536,10551929453568162258970),(1537,123616834470152191827386402),(1538,73450914556265487358607560),(1541,65894353303314524758671559),(1542,10551929453568162258958),(1543,74962256293719262832951494),(1544,1121530463808970968),(1546,16913318012),(1547,12765561280205473407007),(1548,9298276039463033012434),(1550,3579082724901046706193),(1551,5050916748228279694518374927654944),(1552,869297544366383261),(1554,106115020071065),(1556,9298140877039728304144),(1557,76171477315273469722001586),(1559,1441249191900184608),(1562,24181431311140196295327761),(1566,10551947485558790660121),(1568,1139540462862344379),(1569,9187573055923462873301),(1571,57491443542417847953778846112267059206),(1574,102266662445191),(1576,1139544860908806301),(1577,76171292834334579537576138),(1578,911199133549191299056666550380),(1579,792729753094414482),(1582,96768768655499),(1583,1288114707726852118),(1584,15975290227836303171606),(1585,1121529913046376658),(1586,75264524642109967228846280),(1588,34155991687204313848217632),(1589,12765709898993713274909),(1591,544757697290793403921059741836),(1592,981902372550991895),(1593,8707921672962987213006),(1595,1121521114201555097),(1596,29319845722916825407553565),(1600,1139536064882999453),(1601,132506990280785),(1603,11806353092076122865689),(1605,14020088509751939129436),(1608,1558361479949549659),(1610,1121523315976626377),(1612,1094504467595583690),(1615,1139544311555596466),(1616,102815948316811),(1618,1121502422235340957),(1619,37783211944481459865616416),(1620,37783211944482009621430304),(1621,66497856833787026402918545),(1622,102266997989527),(1623,127008761258150),(1625,981871590655615111),(1626,1135043461982617789),(1628,1089973925906169995),(1629,29319845686869884500394006),(1630,1099011914909311157),(1633,7121271962754857803806),(1634,6899861494274374975636),(1635,58337017165497128100044831),(1637,9298244509318174605513),(1639,626470808782878213465190285513),(1640,534854176828936409132123234440),(1643,1139536062735409306),(1645,34156139261164601313984526),(1647,127558852821166),(1648,1139544862318362829),(1649,136905573728345),(1650,103916332540050),(1651,134705476690092),(1652,869298093987979421),(1654,1121521666105204940),(1655,1121523315976560841),(1657,1121521666105114777),(1658,1121502421899804825),(1660,1139539913106604205),(1661,1121523865061171353),(1662,11806479192865622130720),(1663,11806479192865622065184),(1665,1139547609687875765),(1666,3579078221848289452046),(1669,1135041812513849533),(1671,1139539913106366621),(1672,76473450479742294387597524),(1675,1589821252104175642),(1677,1094477525197996179),(1678,27808651491856696255627278),(1679,1099011913835520147),(1680,34156139369260888915304480),(1681,12987052816778589241376),(1686,1139547609419415733),(1689,10604142622),(1691,2974031),(1692,76473745654662473696542925),(1693,9335151511563211866289),(1694,614091710584585833374241366214),(1695,68613440138143526198296711),(1696,4612122915974116933661),(1697,76472675437228434505547921),(1701,1094503917571096746),(1702,14020088505352482938909),(1703,117660697698485),(1704,309519165923712737481087778833),(1707,55617266144289887205113992),(1708,139101979648157),(1709,1026944424931295389),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1712,851283146058317978),(1713,102816485294234),(1714,12081004598),(1717,29319808829438023770046493),(1718,133605831155925),(1721,1058449279075868826),(1722,86441775126610894857117713),(1723,1094503917571219669),(1724,72846377854976078946623630),(1725,1085463729074946190),(1726,981904030141407378),(1727,1035924132972314758),(1728,139102986346675),(1729,8633913992245169733770),(1731,1589821252104241226),(1732,29319845736440270149992480),(1733,1094478076094881962),(1734,8670987648019868237962),(1735,34155733468823776722681870),(1736,869297544567718041),(1737,1121502422637977753),(1738,106114751537206),(1740,8117414157133615882380),(1741,76472675500278829288685715),(1743,106115556941878),(1744,70427603630808318149271692),(1745,139102986313901),(1747,601709892008019875145216278732),(1748,1121529913046163637),(1749,869295894964723857),(1750,106115557187638),(1751,103366643761299),(1752,16241639454),(1755,869296444452053046),(1756,10551947455322220896270),(1757,1008893188419747873),(1759,9298023808193931911324),(1760,6936818041062713122950),(1761,1094498968359354514),(1762,8633913992245169840270),(1763,9187577552375190749368),(1765,788210208669253766),(1767,11806208973588706598929),(1769,828761299496566904),(1770,76472675473257231524511897),(1771,127008760782983),(1773,1121528813870399654),(1775,37782510941182860168790047),(1776,53198639728292136364368008),(1778,1139544861915439277),(1779,129207784546474),(1782,7600896314770914394139),(1783,15436611648),(1785,554631293739219619095316447264),(1786,12987070831177165439005),(1788,102266662387770),(1789,27808651518889292021841934),(1790,1026919682899566764),(1791,279806791223253364956681854990),(1792,846779546095444138),(1793,846779546095444141),(1795,98967590518814),(1796,105565197271104),(1798,58034896418080613427060769),(1799,9298244509318241452204),(1800,8892118868581690892434),(1801,534850549165912247018506551430),(1802,58035339139943329654644769),(1803,102816283992218),(1805,8523413693231168536710),(1806,1094503917571063974),(1807,8486466149785069477952),(1808,102816753819818),(1810,995415378779332754),(1812,1139539913509134509),(1815,1080977166776803345),(1816,1134992874514653275),(1818,9150287705671201398812),(1819,9298140900131283918875),(1820,8892375604000980631728),(1821,8265123232005697019962),(1822,1094504467595583563),(1823,846779546430816403),(1824,12322906976431257542726),(1825,12322906976431257542670),(1826,788217355763310608),(1827,579410346652172238704782163984),(1829,12986944725439192760337),(1831,1139547611231781052),(1833,869297544769216672),(1834,9335151511563211866284),(1835,626471413208682846405227020459),(1836,6899802946929194852494),(1837,71032730812578761746538634),(1838,9335110965419515945117),(1839,123709286932626),(1840,463043982848657011876903919646),(1841,15436333086),(1842,1026944424327389329),(1843,1067481219825541326),(1844,96768768532615),(1845,132506788806686),(1847,9187347845151808798750),(1849,134702725243019),(1850,130303873360038),(1852,12987016787981905813536),(1857,15771877406),(1858,1139544862318485692),(1859,1121520015226929305),(1860,1139544860908757149),(1864,1121522216330772632),(1865,6040436766),(1866,1085473625149415478),(1867,869293696008462390),(1868,109961297395849),(1870,9298167906338033598497),(1871,716156463526002742),(1873,554662729721712285920464666768),(1874,1008925627905581208),(1875,9298276039463032750258),(1876,37783211921949165929889821),(1877,15637995687),(1879,1121530463808970936),(1880,9298086833846011830353),(1881,7600761199081552486428),(1883,5111761502069282085085689812615227),(1884,981899631557959818),(1888,129207985979598),(1890,13356005721448725102634),(1892,1117024664487215270),(1894,8265069165717538734161),(1895,9298240006267967209642),(1899,13355924648408021327914),(1900,8043492070650799120522),(1903,1121529912375025817),(1904,851283144514707486),(1906,15235186860),(1912,61057653761021002545733686),(1913,1058449279075877039),(1915,8855491110951476633678),(1916,52896334436872588398510110),(1917,9334903784443359772702),(1919,15680241428791619756111),(1920,136903225057464),(1921,842270998598623371),(1923,9298240006267967250602),(1926,8080516174183870578843),(1927,1094501713648107550),(1928,1884374),(1930,1139513522210095258),(1933,98967590469656),(1936,846779546028318867),(1937,98967590502428),(1939,113261778665550),(1940,981870484633411611),(1942,1139547611231748280),(1943,1121528813870399662),(1944,8265123242997524987979),(1945,264946977058585753522872246294),(1947,8486295003659689410694),(1948,123157383315552),(1949,702645114417979425),(1950,16174817457),(1951,2031858),(1952,70729023428980979902242951),(1953,711654509138894875),(1955,7896044219949998620695),(1956,100953939941839588544659470),(1957,1008893188151312417),(1958,139100905775162),(1959,869298093987979409),(1960,1139544311555645621),(1961,11806208974138932191257),(1963,968367938397724810),(1964,9298212975316300472413),(1965,41875225666782005104206695762565955729),(1967,16711983320),(1969,869298093920878737),(1970,1099011914909302969),(1971,9187406391946964574286),(1973,869297544030847121),(1975,136354073329754),(1976,1099011914909302964),(1977,76171182140358783877128334),(1978,5903674260600472584327),(1980,1121529912375124149),(1986,8215316761691995404733564278341698),(1988,8412670172893012959369),(1993,1058442681200550027),(1994,864778000343506977),(1995,2069018727022511956627962493747206),(1998,70729798237268071574225031),(1999,1121530462734844057),(2000,9335174030110903369933),(2001,72846451650961772264423600),(2002,623997044324487282614945054891),(2003,104576031436796394391986205),(2004,1085495066498539680),(2007,58035339135439730027274273),(2008,125356406612139),(2009,133056209256620),(2010,1884275),(2011,12322861933837510909966),(2015,8966090515553142882451),(2016,8966090515553142907027),(2018,16644784218),(2020,9335151511563211907253),(2021,8966144560399012757676),(2022,1094500065857601695),(2023,133605830926517),(2024,7933050312382290796692),(2026,16913465468),(2028,15938549891768062181424),(2029,1080963428250927248),(2030,10551974491763392094230),(2031,136349105971216),(2032,16644522042),(2033,869297544769151136),(2035,136353804828750),(2036,9335147007963584495797),(2037,65893393987040002270527634),(2040,711652310518341665),(2041,16644964464),(2043,119858848432218),(2045,1116976276310319127),(2046,711654513232846881),(2048,2170445636063934492872013892542489),(2050,1139516820207952017),(2051,1139543210835968173),(2053,98967590404112),(2054,1094503917571096749),(2055,9298275989428407902297),(2056,5801279234161443803774831741747232),(2057,9298086840441269624910),(2060,126458468679770),(2061,136353804419100),(2062,8966158076143817539642),(2064,465519862336850895076083253388),(2068,66498041350774506225090708),(2070,6862837363796154212368),(2071,9150593986187239162008),(2075,623996740063539188497021026335),(2077,117658348314654),(2078,76169927396920719559073873),(2081,8560262142083443261511),(2086,8523422700430423392428),(2087,12987070831177367224352),(2090,1414224295265525786),(2092,869298094524981421),(2093,869295894897729693),(2094,106114483224733),(2097,869298094524981393),(2099,279806791223248854758038175773),(2100,279801954855811037397201969169),(2104,864778000075071521),(2106,100949475383920686996774982),(2107,1139544310817661106),(2113,62871558931738411075223692),(2116,1085463728873414795),(2118,133605830647955),(2119,856725236946700783730016108570),(2120,1026940026213728456),(2122,1032515439619671655611617468447),(2123,534854176644378894203255701640),(2126,1094498968694833299),(2127,136904567431383),(2128,16175112400),(2131,114852565058373786924490781),(2132,136904567160984),(2135,3772884750793626197420324711481376),(2136,534854175943384603354314457224),(2137,11812552846),(2138,1135043456008691771),(2141,15436562490),(2143,72846414644858892733243558),(2146,5756032712776511356943),(2148,16644915306),(2149,12765561280206010277919),(2152,27808651527885493341773846),(2158,1135030266232520905),(2159,16174686353),(2160,15436218384),(2163,15436873824),(2170,7707909931336695836263705259753531),(2172,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c0f080f30d7d 0x26416386250556 0x28e42e282e100f2 0x103e2e585d3050e) (w 0xd4c5308a2d0421 0xac417181df0202 0x291c7b886df0566 0x172c143840f07e6)) (q (w 0xe0414880d70bc6 0x171451c81cd02ca 0xd4a080c5d10ba6 0x84424590bf145a) (w 0x77c0f0815b14c2 0x40416382ab055a 0xa1c2078a4707e6 0x174c2e585d10bc6))) (q (q (w 0x35c1488a390b8a 0x5940e68f710dbe 0x3cc84e41018702 0x40405741658232) (w 0x9240c982448203 0x64c3a18b7c8327 0x4042e98a390b8a 0x1fda0c9c1cd02ca)) (q (w 0x8461308b7d0732 0x2692143c261054d 0x8441438dbf06e2 0x1dc70b8193198a) (w 0x64e0e681650202 0x6bc34e80411459 0x122c1d182b10572 0xe5437d80e68083)))) (q (q (q (w 0xaec1598a6481cf 0x84624581e300f2 0x1041088315035d 0x174c51c85cb0ba2) (w 0x594080852b01ae 0x26fa020c193039a 0x2e448283890872 0x9f416741658b96)) (q (w 0x37ea108c085015e 0x22f44638a250872 0x17142e980b902ca 0x41c405cc2110b96) (w 0x17148738041160a 0x35c2e9829100ee 0x1060c981770202 0x43820b2c4091391))) (q (q (w 0x12544f989f7094a 0x26642e290e7092e 0x1040fc80b90ba2 0x1dc0e6819302ee) (w 0x10608080d70522 0xfd425686290c71 0xddc263847b1452 0x29c0108019004a)) (q (w 0xacc15882e105c6 0x13bc16782d105be 0x39d4302827d08ae 0x35c0808041015e) (w 0x17142e985d104c2 0xa4403b81cd1472 0x1dc4fb40418b96 0x1dc02084b08173))))) (q (q (q (q (w 0x2f3415c88248083 0xd9a03bcad9020e 0x1da06bc1f903be 0x1a8c02086111472) (w 0x10605c85d10b96 0x264a05cc4951209 0x40645f89b914f6 0x64e0d78cb309ed)) (q (w 0x46608c824903c5 0x274c4268ecd1869 0x2e920e6c8bf1326 0x162c21c84f3078e) (w 0x3f147ea8a952192 0x17ec143cad31fe6 0x10e40e642918bfe 0xa9e4dc899313a2))) (q (q (w 0x7441708a470522 0x17fc0578e030252 0x17142e585d113ee 0x1ac454485d31dca) (w 0xdec0bb8a390082 0x289461a8c288523 0xc5468b85e6862b 0x22247ec43158872)) (q (w 0x272449a89c312d6 0xd4e5238315117a 0x231c7238f590f31 0xd4e168830d06a6) (w 0x259c34688891029 0x24c44d1887d133a 0xa9c51683531172 0x291c168860d0c02)))) (q (q (q (w 0x4621a9cee505c2 0xfa41f7841b0aa2 0x116c0c9806508a6 0xb8415983530bfe) (w 0x1744701812903a2 0xc3477285c50b96 0x1043588a890ba6 0xa441bd81771472)) (q (w 0x195423684528233 0x270a02bc2bb00ae 0xc7c8274193966e 0x1d9c3b28aad0fce) (w 0x32ec0f5849f0936 0x2674436858b0242 0x265449889a310fa 0x1a8c45c897f1322))) (q (q (w 0x1d0c08c80ae8523 0x4a08cc0411dca 0x12ac143831f99c6 0x17ec2e8835f0006) (w 0x17142e983671622 0xd4e02086010b96 0xa1c45f8aff054d 0x131c23d8a290e16)) (q (w 0x8c30e825708be 0x2bc5a582c7058a 0x18342fd85d106a6 0x36fc1b8837f061a) (w 0x2a242e582b9056e 0xe8c1b38a390d62 0x3b9408c83990ba6 0xade02086010b8a)))))) (q (q (q (q (q (w 0x1a7434d894b015d 0x36fc1b88601056e 0x28e43588a890572 0x3b9408c83990746) (w 0x4ec05742b78082 0x36fc15b85ff058b 0x2a2408c83990746 0x28e42e585d10d62)) (q (w 0xb1208cc0411dca 0xa142ff83770562 0x3b9408c85cb0ba2 0x7b400142b78082) (w 0x1b04296815f0aa2 0xb1c04286bb0c42 0xdfc1588b4b09c6 0x3c0c1bb82571db2))) (q (q (w 0x5dc2e880af04fa 0xfdc58882b70c02 0x172c65985c51472 0x3b9408c8e170ba6) (w 0xe8c3b6415f8082 0x3b9408c860b02be 0x57e02082b70c02 0x2ba0c8c7070321)) (q (w 0x1fdc1bb43538252 0x26459143718732 0xdc47d78a47015e 0x1b7a1c0ce1703f2) (w 0x188435d852d0a06 0x6bc76c82c709c6 0x3c0c1bb83a30562 0x1042e985cb04fa)))) (q (q (q (w 0x2bc70b8a3907ee 0x17142e9838102be 0x180477281190c1a 0x18620afc041056e) (w 0x274c1bf83a31622 0x2bc13e85c106ee 0x180470b81770dfa 0x264c2e589b90082)) (q (w 0x28e41fb89d90ba2 0x3b940af85c513a2 0x46615b81190082 0x1f9c3238e791319) (w 0x1d9c3b28ae31002 0x14b41b4811d07f2 0x1d3c38584e30d82 0x1874310825104ee))) (q (q (w 0x1ff41658aa112ca 0x2141b181910486 0xc17e905907b2 0x18342fd85d108b2) (w 0x3b9416f81190ba6 0x172c58880410c02 0x1874389415f8b8a 0x6462a8826d06ba)) (q (w 0x214136cb8d03ad 0x416415c8b4b0d36 0x55c7df42b785be 0x183456f8aa11b96) (w 0x1a7a1b4c0411dca 0x1354136876517ce 0x9a415b8369010a 0x4642e8861d0c42))))) (q (q (q (q (w 0x6442e58b1105be 0x17140208ee50c02 0x75c85a83dc856f 0xb34163808504ee) (w 0x14742a28c2a86d3 0xda415b8a948703 0x172c16f81190ba2 0x10477286010322)) (q (w 0x6441c08ac10b8a 0x180477285d302be 0x1e8476b415f8082 0x1f9c56e8b171f6e) (w 0x20e421c84970bce 0x22e445e8f0f144a 0x21548008842856f 0x256a1c4c841106a))) (q (q (w 0xe243cc80cb031e 0x3ac471b8c348713 0x3d642c58c290872 0xb5c71743c78712) (w 0x162c0908cbb0916 0x268c2a3886d108e 0xffa1eec3c71262 0x1d443bc806d0062)) (q (w 0x164c29e8343156e 0x179c2f4843d086e 0x1f1c3f38fb70906 0x2343b587650ea6) (w 0x212c4388d75092e 0x27044c889c9126a 0xa5c1ee89831376 0x416c1b182b70c2a)))) (q (q (q (w 0x6e41d680870462 0x1744287860102be 0x4642fd85c50b96 0x10477282df0ba6) (w 0x1b62ff813a8063 0xd8c09dc48b05ad 0x8c482d81cd07ca 0x254c0c783ad010e)) (q (w 0x274479888bf1372 0x13ac0c88ad482bf 0xc44a9815f1622 0x174416f806d0c02) (w 0x174c0208ee50b8a 0xc605781190b96 0x8044238b951125 0x41720afc9930416))) (q (q (w 0x3f04128419183f2 0xb1c01180950c42 0x2bc1c08b4b09de 0xaac08c875506ba) (w 0x6446dd82eb07b2 0xc40fc85d30b8a 0xa011c0411dca 0x64401181b98832)) (q (w 0x3b942e285d30062 0x174c0dc40238082 0x37fc46440318b8a 0x22e445e88bf1e1e) (w 0x225c27988a28373 0x57c56a8201053a 0x1a6c296852f0372 0xb1c042861d0c42))))))) (q (q (q (q (q (q (w 0xd7456f806d09de 0xaac15c8031015e 0x1d5417583d906fe 0x6445888dbb1d3a) (w 0x174c2e585d103f2 0x10435a8ee50b8a 0x8c08c830f01f2 0x3ca41bf881e8063)) (q (w 0x75c11d8f630ece 0x2141f884d505fa 0x172c58885d30ba2 0x13ac4a9415f8b8a) (w 0x14bc0b383630026 0x1ff482c86210a5a 0x18040af8adf1696 0x174c2e882df00da))) (q (q (w 0x1ac417d8ee50c1a 0xc3c07c80410d6a 0x2c4401880230232 0x4e05785c50b96) (w 0x1b43cb87df211d 0x3d0c057882105be 0x22f446788b31106 0x172c2e88b110026)) (q (w 0x10477285c50ba6 0x4e01182fb0232 0xfc41e982ad2165 0x2e540ee81e12052) (w 0x3f40798013075a 0x174c2e88023061e 0x4640208ee51472 0x100c0ab852c8027)))) (q (q (q (w 0xf541fa836302ce 0xad435786cf0c02 0x1cb4083866f0cf2 0x4c1d78a8f0e5e) (w 0x104772860d1472 0x41c15c8bcc8027 0x14241368a948047 0x21430e869b0063)) (q (w 0xae45a58367058e 0x3e630083b50556 0x10c40a881e10061 0x315c04a80d7098e) (w 0x14b4042813504ae 0xb2c30e862104d2 0x1abc3678a2907ea 0x19e43d682bb1cea))) (q (q (w 0x3e4397872d0cea 0x4c2e9860d0ba2 0x4642e585c5015e 0x10477280230c02) (w 0x3b9451c8da31472 0x6244b340318082 0x2cba06bc8b91346 0x185c32e8cdb1aa2)) (q (w 0x28b428c808d087e 0xa9a07cca4701ae 0x5464dc8953031e 0x25ac4ba818f0629) (w 0x28020afca471292 0x59e4e48e37062a 0x544516815f01f2 0x16ea07cca4701ae))))) (q (q (q (q (w 0x3e445f818991ee 0xb4417182e1148e 0x6e615b88be81f3 0x35444e183191f89) (w 0x27044a8896b1096 0x253484a8966839b 0x32c816831484a3 0xa7484a895a853b)) (q (w 0x179c3f4825102be 0x268a0afc1cd0b16 0x299c0afc15f02ce 0xf94641815082cf) (w 0x300a0a8c1b902ce 0x1ed467f8cfd0682 0x1864403858f0f4e 0x274c3228493091e))) (q (q (w 0x272c245869d053e 0x274421c88ed130a 0xdb20b3c9d9070e 0x21416582770f2a) (w 0xe1c0c781670202 0x254c4e8896d0872 0x26e44c989d9126e 0x5dc1178caa8203)) (q (w 0x2ed454e843912be 0x256c84a897482cf 0x1fa453e825102ce 0x59e2c585e70fce) (w 0x1fa418c8aad21e9 0x95a0e6c5e71f8a 0x1e46cc81df0722 0x7344a8429d845e)))) (q (q (q (w 0x1f9c53e878d02ce 0xcec02341678bce 0x23ec4fd88a31e66 0x25744a0898713c2) (w 0xce467e41cd892a 0x224c3cf87671782 0x24c44a6896704a2 0x27c453481cd839a)) (q (w 0x4040b3848b0d3a 0x59e58880f902a2 0x59c28487751581 0x17ec0a88965053a) (w 0xa720b3c0f90c02 0xa7e523836712ca 0x26444c982511345 0x142426a826d0ece))) (q (q (w 0x14b42a28551176e 0x189414e84e3026a 0x39d413486210c3a 0x28e407c829f02ce) (w 0x18042e885cb0ba6 0x9b604285c5015e 0x2b8c556871f0f19 0x13540eb8af50ece)) (q (w 0x19120ebcb11167e 0x3f1454a90c90872 0x29fc1f38842853b 0x3f1454a8ad32192) (w 0x14b4266860f15aa 0x56c0a7815d0e26 0x315c0eb81e103be 0x21413681b907e2)))))) (q (q (q (q (q (w 0x39d4165861d0c42 0x59c32d87ad0576 0x18042fd8a39053e 0x4c057803101f2) (w 0x17140208ee50232 0x53e2e885cb0ba6 0xee20adc28715a9 0x4d40ab815318ae)) (q (w 0x298438586af0a5a 0x4640208a390aa2 0x1a6c0ad80af0026 0xeec163861d0c42) (w 0x3e40a782ab0572 0x172c2e886010062 0x4640208ee50bf6 0x171405780130ba6))) (q (q (w 0x53e21f88c88063 0x26fc85d906921c1 0x55e523814f1d06 0x5764268a2d0a31) (w 0x55c0ae808d1cc5 0x291c397843301ae 0xb8415a82b108b6 0x17fc03681e705a2)) (q (w 0x172c2e880af0062 0x3b9451c85c50ba6 0xc600981190082 0x55c516808d0b75) (w 0x19542ff843321ce 0x3ec415a80f902ba 0x35c772860d05c6 0x315c81040f99e96)))) (q (q (q (w 0xb2c04283f103ae 0x196c15c87ad0576 0x1b430081510372 0x3b942fd80f902a3) (w 0x174405782491e96 0xc408c80410b96 0x3e62e985c50026 0x3e41688151015d)) (q (w 0x172c2e88f4b0492 0x10477285fb0b8a 0xc400985d30232 0x2ab47c287fa81f3) (w 0x182413a84170c5e 0xf243f483df02ca 0x5462328d8f1a42 0x254c4b68ab30111))) (q (q (w 0x17142e589b913b2 0x5442a3829082af 0x159436086f702ae 0x3cc29686bb0a5e) (w 0x18542e985d101de 0x172c2e2843f09c6 0x1bdc0a8829081df 0x1b0436f852f02ae)) (q (w 0x3f407b86bb0a5a 0xfbc07781e102ee 0x1a7c33d843f07d2 0x28e40eb8d990186) (w 0xae432d86150062 0x39d4310861d0576 0x1eb4165862509c6 0x18044b281190026))))) (q (q (q (q (w 0x3b9417085d100da 0x174c2e280f90082 0xd145f240ef8b96 0x289445988b510c2) (w 0x54645f88b1119e 0x1dbc21c84d903dd 0x1a340b288150c2e 0x21ca0abc49519b6)) (q (w 0x55c49b896d0d32 0x35c061869f087e 0x5440eb80ef1b32 0x39d4165861d0c4a) (w 0x196c15c87ad0576 0x46451c85c50ba6 0x18044b280310026 0xb842e885cb00da))) (q (q (w 0x3be07c80411dca 0xaac12980c31b31 0x18744a58d7918ba 0xefc34d869d00f2) (w 0x55e170860112ca 0x54646788dd02a1 0x268c71b81650171 0x191469b84808173)) (q (w 0x7bc1a2803482bb 0x254426c887112d6 0x2ce41284035926a 0x59e3f387e9162e) (w 0x39e44a683e712cd 0x185c01a858b02ce 0x54408081b98172 0x174c0778157029e)))) (q (q (q (w 0x4642fd8a390b8a 0xb8403680310026 0x172c02080f91dca 0xe1c11540ef8ba2) (w 0x25344b3886d02af 0x1cd20ebc9310a8e 0x61c3ce89c1149e 0xe1c1a28121190e)) (q (w 0x21e4279887084a3 0x24d4279893e84a7 0x12541c3825304a2 0x162c0b38e7884a3) (w 0x61a0b3c95112b6 0x24b44b5886b0242 0x75c24a816704a2 0x484630880682cf))) (q (q (w 0x258c50088811dae 0x61e4d189c9128e 0x27ec090858b1e65 0x25744a0887b1386) (w 0x4040c381d702ce 0x9dc157874f02a2 0x21416682cb0c3a 0x17ec2e285d301de)) (q (w 0x180408c80310026 0x3e477282e100da 0x2bc02085d10b96 0x171400980311412) (w 0x8c4fb406d8ba6 0x196c14e40ef9472 0xdfc3b3872f1002 0x63c090822b1442)))))))) (q (q (q (q (q (q (q (w 0x3e67e28961128a 0x1cbc6c787ad1561 0xb843dc83b51fe6 0x20242c6884116d2) (w 0x1b9c495818f0546 0x2b4c21c80f90a7e 0x17fc29d8fc52192 0x282454a85fb01de)) (q (w 0x8c56080af0ba2 0xc403680411dca 0x171451c81190026 0x8c56a85cb0ba6) (w 0x3b9451c85c500da 0x79c05740138082 0x232416e88388063 0x1a7432684ee8083))) (q (q (w 0x3be1238b3280db 0x57207cc58b1345 0x13cc46741018872 0x22f445f8f0f1192) (w 0xe454c41199172 0x28e41cf870103c6 0x4c08980af04c6 0x1404332415d845e)) (q (w 0x59e0098a391b02 0x1ec3b78c5f03c1 0x89459c884d100e 0x18d44e889d307ea) (w 0x1bc44e785ff21f2 0x282409089a71132 0xcac1ad893710e6 0x1c3c4b6833f0652)))) (q (q (q (w 0x147426d8f790e16 0x1ae435d85fb099a 0x17444c988bf04c6 0x174c51c80130d9a) (w 0x26e437e816713b2 0x25b2112c5c50b96 0x18c4411415782ae 0x21cc090862b21ce)) (q (w 0x226411a8937117e 0xf5c16881f9097a 0x21cc09081570f52 0x24dc557870d031e) (w 0xc84191830b12a6 0x276411282fb0612 0x1bf437b86cd02ce 0x174445f89b91326))) (q (q (w 0x4c2e285d30b96 0x217411a88a882af 0x38dc09088091502 0x243c3d5888107ae) (w 0x268c297851d0aa2 0xd6446789c9128e 0x172c2e881671ef2 0x8960ab80130ba6)) (q (w 0x3f52128c2e516e1 0x4c51c8225169a 0x1b343688fd4844b 0x2ba112c013044a) (w 0xcc41ea825385ca 0x38f449f426d865a 0x1c640658c1d0cb6 0x1b9c556858b1082))))) (q (q (q (q (w 0x2a9c3f489f71f8a 0x1b34360871504da 0xcb419883d703f2 0x24fa065c6cd152a) (w 0x1b9c5b481451f4e 0x29f44fb8a951f8a 0x2c4451585e70fce 0x2bc612823b15ae)) (q (w 0x17142e585d10196 0x1b34112871502ae 0xcb419883d703f2 0x1b342e98ac10026) (w 0x23468240cb8026 0x2b5c453885b1456 0xf5c0578c250476 0x1dbc6ba42759342))) (q (q (w 0xa46553885b0fe2 0x268413a887f04da 0x32c46689c7128a 0xcb419883d703f2) (w 0x17142e585d10d9a 0x89438a81570026 0xa444d040cb8ba6 0x269a136c87f040e)) (q (w 0xc8445386bb099a 0x9d61ec83d5046a 0xea41fc838b12c1 0x94c13a837f072e) (w 0x21fc103812104da 0x1c5446689c7128a 0x24aa136c6e704a7 0x9d61bf83970606)))) (q (q (q (w 0x1c54181824f2169 0xde464886ba849f 0x9d4127892b0612 0x413c3f387e914fa) (w 0x219c2c582070a7e 0x93e129826d126a 0x28f42ff8cbd1255 0x210453f808d127e)) (q (w 0x212a136c9f70dce 0x9b449a88711aea 0x3d2c55387f10ede 0x2a541298715049e) (w 0x39ac17a424f9582 0x289400188af046a 0x69c315871504be 0x243c1eb81f907aa))) (q (q (w 0x93c1ac8f790a3a 0x17140ab82250196 0x4c2e885cb0ba6 0x3bdc348899c84a7) (w 0xc7c11a83891456 0x2c3c79e863b1732 0x14bc2c5904f0fd6 0x1eac0d3862b0a9a)) (q (w 0xf5416883d703f2 0xd647bc851d121e 0x55c11280cb049e 0x17442e585d30b8a) (w 0x3482129c2530026 0x2e644e189c10cba 0x94c4c889bf1d5e 0x7e40d3862b0a5e)))))) (q (q (q (q (q (w 0x3de428e890f07ae 0x894065824f06b2 0x172c2e985c502ae 0x3faa127c0130ba2) (w 0xc241cb8253827e 0x3f3c30e836884db 0x3fcc2bd82e70d3e 0x1f9c2f38e790916)) (q (w 0x3a48648bb514fa 0x2a547e28ac116d2 0x2c440ab85d113ee 0xd5c55782250e2a) (w 0x93c0578c2504da 0x174c00980cb0b8a 0x9446dd40cb8b96 0x2bc61280cb03f2))) (q (q (w 0x4c2e285d3049e 0x125407489f28197 0x1c545888367039a 0x55c06585d30b8a) (w 0x28a20e6c5d10b96 0x5bc0b580cf819e 0x10cc35d83250642 0x4746358bc5099a)) (q (w 0x98c51c817f1976 0x179c3f38a7d0026 0xd6c386422582ae 0x196c315822516d2) (w 0x2c3c50e868d17ee 0x179c3f887eb0f4e 0xba40ab8013039a 0x1c5406b8b11015e)))) (q (q (q (w 0x171416880cb06ce 0x7362e885cb0ba6 0x225c4a889f114f1 0x2c440c481cd12d6) (w 0x55c2e585d10e2a 0xb4406585d306ce 0x6262e280af05d2 0x27c45a483851159)) (q (w 0x272444b89511386 0xcbc7e841cd92d6 0x1cb435d82258652 0x93e0098a391b02) (w 0x258c6ae810b1cf1 0x25f458888a9140e 0x93c4d1890713da 0x172c2e88189039a))) (q (q (w 0xd9c0ab80131472 0xba416880cb0ba6 0x56a085c5c5015e 0x56e2fd89f70bfe) (w 0x1b447e881899832 0x1b34369832d0666 0x4c2e585d10216 0x171405782e90196)) (q (w 0x19f422b80ce8217 0x3d5c145816f02d6 0xccc3688e731772 0x28e42e585d1065a) (w 0xba4009826304be 0x8947f540cf815e 0xc2406786bb09c6 0x4c2e985cb0216))))) (q (q (q (q (w 0xca41978170819f 0x147429484e31fd6 0x174c2e583090d76 0x14a40b8410b8026) (w 0x1cb40ad41cd8a3a 0x174448786b7044b 0x32c0098a390b96 0x56c35c42518b8a)) (q (w 0x73419783250e5a 0x172c2e88aaf04a2 0x171406580131472 0xd6c1128f6484a3) (w 0x174408582510652 0x32c0098a390b96 0x7340c4410b8b8a 0x1b4c19683330da2))) (q (q (w 0x33c066810b0d9a 0x4c2e585d105d2 0x3362e280af0196 0x33e0b5852502e9) (w 0x1aec28e852902e5 0x4c0678333064a 0x2da407480e6819f 0x3f5456089f715a6)) (q (w 0xd9c0ab85d101ae 0x172c58880cb0ba6 0xcbc7f540d78b8a 0x1aec073c4e31fa2) (w 0x93c55780d70612 0xb4405780130b96 0x174c2e280cd048e 0x153c01f410b8196)))) (q (q (q (w 0x3fac7ab800702de 0x174c2e58e731772 0x6261988333064e 0x2b4c5b483951415) (w 0x1b343688fd51f8a 0x4c2e5810b0d82 0x1714168836702ae 0x3faa085c0cb0ba6)) (q (w 0x93c35d80d709c6 0xcb4194832106b6 0xb4406682470216 0x32c00985d30b96) (w 0x94a066c5c5015e 0x35e184832d0652 0x4c06b830901cd 0x1aea073c5cb0ba6))) (q (q (w 0x35c06780e70312 0x4c2e985cb0612 0x2da41ca8ca881af 0xa1a073cfd515a6) (w 0x39a432187730bfe 0x17ec073852f02de 0xc9c1998fd10d7e 0x4c2e886c10d9a)) (q (w 0x334057836702ae 0x91c06785cb1622 0x42e06585d30b8a 0x190c3b980e9050d) (w 0x32c0ab85cb0ba2 0x6416641898ba6 0x19f40af4019803a 0x1dcc0748a2b0a12))))))) (q (q (q (q (q (q (w 0x33c08580190c86 0x4c12f85cb0ba2 0x334057836702ae 0x174c2e2824701ae) (w 0x640c4401d8196 0x17ec28e852902da 0xcac1ad8a410d76 0x4c00e832d0642)) (q (w 0x171412380cd015e 0x93a00ec0cb0ba6 0x174c123801d0da2 0x7606580130b8a) (w 0x179c3f38b170539 0x25345d9895a81af 0x35e06b89f10e8e 0x35c71d8b8d1529))) (q (q (w 0x9dc1468ce10a12 0xe416583f504ba 0x138c0e680bf007a 0x17ec266851d0a52) (w 0xdfc1d08329065e 0x327c83b86bb0cb6 0x36045a4872d02ce 0x98c51c85cb0ba2)) (q (w 0x174c1b381570026 0x3342e280af0196 0x383c0ad40d7803a 0x259412e8c5d0c3a) (w 0x27da085c25f0c02 0x347a0adc0af01d2 0x42a0afc01309c6 0x4c2e585d102b6)))) (q (q (q (w 0x3342e280af0196 0x42e0af80d7003a 0x1ae417d83090d05 0xd9c0ab80130216) (w 0x35c58880cb0ba6 0x2aba06bc5c50b96 0x35e00980d706b6 0x229c81b83371d51)) (q (w 0x2b047ea866b128a 0x1884166410b95a6 0x4d4300852d017e 0x42c7f584e30a56) (w 0xcb4193801d019a 0x39c29783310666 0x172c05786cd1622 0x4c06b86d10d82))) (q (q (w 0x32c2e985c506ce 0x9bc166410b82ae 0x3d5c0b880bf0072 0x42c0a28f9309de) (w 0x1b4458880e70a5e 0x1b04366832d0666 0x2bc066801d01ae 0xd9c0ab80130b96)) (q (w 0x762e280cb0ba6 0x39c80786e31c69 0x1b040ad40bf8886 0x174c1b38157017e) (w 0x172c588801d0196 0x1f645da40bf8b8a 0x2b4c5b490c91742 0x2fc7e28a951faa))))) (q (q (q (q (w 0x174c1b385cb0ba2 0x32c1a480030b8a 0x2c7414e40bf803a 0x27dc56985ff079a) (w 0x196c1bf83490bf6 0x36045a4872d193e 0x172c2e880bf0da2 0x174c1b380131472)) (q (w 0x2fe00e85c50196 0x135426c81e90ad9 0x1e743b28a7d07f2 0xcfc19483cd1fd6) (w 0x1aec266851d0e1e 0xc06585d306ce 0x4c366815f003a 0x172c05f81671622))) (q (q (w 0xc0c85d40cd8b8a 0x2e643f48c15137e 0xc7c297851d0bca 0x33418483210e1e) (w 0x32c2e9836702ae 0x4c366801d0006 0x172c05f81671622 0xe544b140cd8b8a)) (q (w 0x3faa06bcaf5111a 0x3341bf80d70612 0x57c0b385d30b96 0x33600980bf0d9a) (w 0x2a04266852f17e1 0x223c4be8121134e 0x1b34496896b10d6 0xc05f8167019a)))) (q (q (q (w 0x55c00985cb003a 0x1b4474440038196 0x1adc26680de803b 0x17ec01a86170b16) (w 0x2e60dc80b9092a 0x3f5456983e712c1 0xd44e440bf8dce 0x2b4c1f3892a806b)) (q (w 0x3abc01a80bf1faa 0x24aa05cc0b9029e 0x258205fc92d05fe 0x1b9c4ad895d0b3a) (w 0x25d2066c58b05fe 0x33443589492002 0x2832066c58b017e 0x3344a386e71b8e))) (q (q (w 0xba4068867d08f6 0x7841c8840705a2 0x17441e3806f03c6 0x55c131825f0b96) (w 0xc2451c8003003a 0xc2c1918321064a 0x32c0578013064e 0x23c419e40cd8ba6)) (q (w 0x13644e48951068a 0x34649a896b10e2 0x33412e82691b05 0x174405c808501a2) (w 0x740ab85c50b96 0xc2417d8a390006 0x2bc074830b0642 0x4c19385d30196)))))) (q (q (q (q (q (w 0x2fc53f8fde81a3 0xb4405fcfd50c2e 0x360c163808501bf 0x9740ee8269045e) (w 0xc2412f8295036e 0x39e1858323064a 0x42e02a856b03c1 0x8bc02c80df0595)) (q (w 0x2fa02cc1dd03c2 0xe440d882d1045e 0x21d202cc10b00b2 0xd4205fc1b1045e) (w 0x210c42d885d1852 0x2fc0ee822f108a 0xc240738059011a 0x1661858323064a))) (q (q (w 0x3a40688aaf1f8a 0xc00e81570b96 0x4c19083271472 0x2fe2e980cb015e) (w 0x1fa2068c5cb137d 0x37bc82790bb212a 0x27dc387852f182a 0x55c05f80d101bf)) (q (w 0x28e4001801d0196 0x4c1908309064e 0x32c06f8156817f 0xc9c51c8003003a) (w 0x34600983210612 0x174405c80cd10b1 0x740ab85c50b96 0xc841848a390006)))) (q (q (q (w 0x34407480bf04ce 0xc9c2e980cb015e 0x2abc02c40b98026 0x172c06880e90172) (w 0x28e4001801d02ae 0x2bc0098321064e 0x31a202cc5d30196 0x26fa05cc9c313e2)) (q (w 0xd143b480b9129e 0x1c3443880350c56 0x24d44b58fc5155e 0x174405f826700b2) (w 0x7406581570b96 0xc241938a390006 0x2a5201ac0130642 0x17444d181d7155e))) (q (q (w 0x7406585d30b96 0xc241938a390006 0x77202cc0130642 0xd402c40b98362) (w 0xc8c18580b903f2 0xc0098309064a 0xd62e585d31472 0x1c347358e8302a1)) (q (w 0xc8401a8ac1155e 0x17142e583270612 0xc00e85d30196 0x46201aca390026) (w 0xe1c37888c5183e 0x233c45888b31582 0x3a0c4634059944a 0x1eac2fd84cd1766))))) (q (q (q (q (w 0xddc13b8ac11b52 0x22d45128059073e 0x264202cc8b9117a 0x2b9486440bf81f2) (w 0x27dc2b68a9d099a 0x133425b90c8819b 0x2bc296828b0d02 0x7ac827811d0a5e)) (q (w 0x1f8453e876f0fce 0x3f54205858b019a 0x97454a8fc513ee 0x32c51c801d00b2) (w 0x172c2e985c502ae 0x67c0bb8acb0ba2 0xe7c1bb827706f2 0x34601a80030026))) (q (q (w 0x25d449f82d11111 0x1f84057828b1a7e 0xbb42b68bb3010a 0x27c206fc5fb04ee) (w 0x13644df8cbb21f2 0x24c4330886c81cf 0x39c2b680df0fc2 0x1eac2668da904c6)) (q (w 0x12544d48c6881bf 0x1bc42ff8ae70526 0x18ac4a3897d182a 0x1c5c77f89c281cf) (w 0x7ac11590f90ed6 0x25ac26c8871137e 0x2fc073858b126a 0x5dc1bb825f01be)))) (q (q (q (w 0xd6c19f8da906f2 0x1b34385862b0e1e 0x36a43d580eb0a3a 0x1641cf837901a2) (w 0xc51c801d006a 0x171400981570196 0x3462e885cb0ba6 0xcfc3668aaf10e1)) (q (w 0xe1c67e8fc51ea6 0x24d44b589c912a2 0x28e400e803500b2 0x4c0ab80cb0006) (w 0x17442e585d30b8a 0xba403640df81a2 0x42ec21c901c80db 0x2582073d0cb0ad2))) (q (q (w 0x42ec4ae86e721f2 0x51c1aa40e99256 0xbfc37d82730672 0x2b4c152838719fa) (w 0x3e60c7829d1faa 0x26d41ad812110f5 0x3e4387870b21f2 0x17ec18986150bfe)) (q (w 0x438403689f281f3 0x288405780f90c02 0x39e4245849701d2 0x2d1c3f385e50bce) (w 0x1f7453e876f0e92 0x1c3a036c0e70fc2 0x268c54a81d71ece 0x39c3ec806c81d3))))))))) (q (q (q (q (q (q (q (w 0x1aec266851d01d2 0xd402c825f0d72 0x32c0018a39003a 0x174c2e2801302ae) (w 0x1b606885d10b96 0xe1c0668a870f5d 0x3f545698fe1031e 0x1b436086cd152a)) (q (w 0x28e400e803500b2 0x4c0ab80cb0006 0x17442e585d30b8a 0x192c4e1406d81a2) (w 0x26fc06f8c1f0f4a 0x25ac4e489511f8a 0x172c2e8806d1322 0xc00e80cb02ae))) (q (q (w 0x1b60688a390026 0x3d6438590f90325 0x1aec58785ff0a3a 0x37c36687a30d72) (w 0xd44e48fc5137e 0xc00e806d017e 0x172c0ab8a390026 0x28dc0c340bf8ba2)) (q (w 0x2141ad861d015e 0x1474307870f0e16 0x1aec2fd85ff099a 0x30547ea86cd0d72) (w 0x34403680bf0b16 0x17142e585d100b2 0x742e980cb02ae 0xd451c80130006)))) (q (q (q (w 0x1ec7c480ce80b3 0x1aec0f186d3065a 0x7e401a8263121e 0x1645048113148e) (w 0xc2e985c50196 0x2e201aca390026 0x138c7e8815d0652 0x282408980350a52)) (q (w 0xc02c81f9148e 0x17142e985cb0196 0xfe2001c0131472 0x28416740138ede) (w 0x3d2c6128dba806b 0x19443d6865880b3 0x28663985f880db 0x2d3a05fccf319f5))) (q (q (w 0x32e1f6855f1676 0x22644b682151099 0x17fc03640cd8e72 0x346366801e819f) (w 0x424435d40df80da 0x6ca073c6d11b02 0x24772800f1202 0x39e073800d104a)) (q (w 0x3a644183850c79 0x2a7a07cc2e11c0d 0x1bd46d8410b8b8a 0x1c046d84119800e) (w 0x1c0fc8f6301da 0x28241cd8ffc8243 0x26ba09ac10b117e 0x18044628e611b52))))) (q (q (q (q (w 0x51609a812113ea 0x259458181210f35 0x36c2090c135028a 0x42c50441458612) (w 0xdda090c12105ca 0x28ec77980f9028a 0x48609a83650242 0xf641cb83991c0d)) (q (w 0x42c1b3413585ca 0x3c1a09ac1f9026a 0x3e41bb879b0c06 0x3bcc1478daf05d2) (w 0x71a0a3c3651476 0xddc6d88ac10ee2 0x97c77088c3028a 0x51609081350226))) (q (q (w 0x3c840e88ef91ee5 0x381c13e8079057a 0x7e4334814501f2 0x51609a8ee1028e) (w 0x51e19a86d11b61 0x53e770871b1581 0x1e6c0b580270f79 0xd9451d8daf1c42)) (q (w 0x230c17480c5029e 0x3160898ee10cd2 0x44c193832d028d 0x51e779825f1caa) (w 0x255408c8f570281 0x3204019846313aa 0xce08988c30b6e 0x1b6c3cd846312a9)))) (q (q (q (w 0x38040198c511b36 0x230c08980c5028e 0x20fa019cee10cd2 0x1e6c062c0990072) (w 0xcc07c8e071e42 0x4d477081450cd2 0x2a7a019c1f90242 0x4666d880f98006)) (q (w 0x14a09ac7db1879 0x1bb449a40538756 0x1b0c49f4145938a 0x51e4a0888b1082) (w 0xdc498414f806e 0xde0a28db1029e 0x28620a2ca190221 0x44415882b51c9e))) (q (q (w 0x379430041518b8a 0x1b245a080cb0c6a 0xdda065c90315d6 0xe841848fe90eb6) (w 0x18ac017904282af 0x1f1c22080b70466 0xb7424c8b0f0ea6 0x25440658f6e805f)) (q (w 0x2de04682dd016a 0x22f4065cc7103dd 0x56e2e185c50b92 0x5d4507810f1fd5) (w 0x1c4c7b7415d99a2 0xcfc1bf815d085e 0x2d41e883cf12a2 0x25ac499808d05a2)))))) (q (q (q (q (q (w 0x57e45e8991112e 0x1e740af86332031 0x2dc4e1815b0eca 0x17c42d685c5011a) (w 0x171c4c888bd0bda 0x16d4499896b112e 0x170c4de8a8d0b92 0xe140ae8950816f)) (q (w 0xf441e7833f06fe 0x56e499896b112e 0x3c84668833f0e89 0x20c12d825f0e22) (w 0x37448b805512aa 0x1e740ad82d101b6 0x16b42e280cb0eca 0x17b42f885ef0b62))) (q (q (w 0x17242da8933117a 0x2a3405b884b007a 0x3dba065c5c3137a 0x36c1598ff71676) (w 0xf4065808501aa 0x26f454680b71096 0x17c42f785c30b8a 0xcac0b640b78bda)) (q (w 0x17ac32a40cb82e6 0xbec21988cb04ee 0x1334269908f06da 0x6141c280e90ade) (w 0x220c45988b517be 0x3a653e8a2f0b0a 0x10d4208812f03e1 0x2a348658f430876)))) (q (q (q (w 0x2274449888d12be 0x171c2e4889b110a 0x1d942da85850b86 0x4be2e2801b14fa) (w 0x25a434986ef12e5 0x2ba44bc415b8b8a 0x5fc5d7897502b6 0x171c447896912ce)) (q (w 0x2dc2da85850b8a 0x57e379888a82b7 0xacc00741678b6a 0x35406d80cb2162) (w 0x36e40f58085023a 0x59c0b8c17f03fe 0x16d42e28a190726 0x17b42f885ef0b5a))) (q (q (w 0x29f40ad8765016e 0x26ac0b88894830f 0x16d42e2815b030e 0x17b42f885ef0b5a) (w 0x56e53e8765016e 0x22ec50c85c901f1 0x3e62e485c502b6 0x97c0a88b1f19a1)) (q (w 0x5c64d88fea82b7 0x24820c3c5c90215 0x239c3f7820f1c06 0x393c393418983fe) (w 0x64e4b486eb12f2 0x1bac4528e4f2035 0x6260c98189112a 0x5fc7a1837b1119))))) (q (q (q (q (w 0x1edc32a818902ee 0x20c5798711055a 0x172402a80bb08d2 0x16142e185c50b8e) (w 0x17c42f785b10b6a 0x3ec41bd4055810a 0x3d0c4468b2719ae 0xdda05dc17702fe)) (q (w 0x425a0c4c37b13fa 0x1aec45241b1995a 0x15b439084cd09a6 0x1d9c4508ae30caa) (w 0x34740f884330872 0xb8405441b38b0a 0x42c479180070016 0x10cc4af40a98196))) (q (q (w 0x3ec4791818908b6 0x223416081b28313 0x2a5c333837905e6 0x62459d84d10642) (w 0x1d9c5718a9d1142 0x4740a9802103e2 0x223c1e5837f0152 0xcfc2c288951126)) (q (w 0x2a605d82d1010a 0x17b42e28b3b1489 0x54e0ff83d08177 0x382415a82b10325) (w 0xb4405480bb02a6 0x17142e3805501ba 0x17bc2d685b50b86 0x2dc2e485ed0be2)))) (q (q (q (w 0xfb40c380f90f3a 0x5048584055867e 0x8b4002800b0153 0x172402a80d501b6) (w 0x16c42d685b50b8a 0x1562f685f10bde 0x35404180050281 0x254057408384be)) (q (w 0x43c041802104ba 0x1540ba817319a2 0x16c42d685b50b8a 0x17242f685f10bde) (w 0x279c37589aa80ab 0x15454680838726 0x428417c40558b8a 0xbc421409584c2))) (q (q (w 0xdfc1c2815d12ba 0x1e740a983cf067e 0x2ee6dc876b0eca 0x36e42486f31081) (w 0x16b42e280bb011a 0x2a3416885ed0be2 0x172405b85b50536 0x17bc02a80950b86)) (q (w 0x1a4c70f40bb8f6e 0x39437588d312f2 0x21144bb808d0932 0x17143db80bb12d2) (w 0x1542da829b02fe 0x2ee2c285c9016e 0x333c349859f068d 0x21144b3808d01ca))))))) (q (q (q (q (q (q (w 0x17bc2c285c30b8e 0x2a342da85c90536 0xccc742820e81cb 0xe140ba8cd102ba) (w 0x54c1e7833f06fe 0x3e66dc87650f3a 0xe140ae808b1299 0x54c1e7833f06fe)) (q (w 0x4740f587650f3a 0x2bc171874b0196 0x5fc05d80e501f2 0x16b42c285c30b8e) (w 0xa6c05b85ed0be2 0x25416885b50b92 0x2282045c5ef00aa 0x4744468e851e66))) (q (q (w 0x5cc668815d0666 0xf3c19f837f02ea 0x47406540bb87a2 0x4bc434815b06fa) (w 0x17c42d685c30eca 0x172414d80b70bda 0x20dc04685ef012a 0x16d42e3889300aa)) (q (w 0x4743b583f881cb 0x228c0b9815d005e 0xf3c05d833f06fe 0x234072879d07a2) (w 0x224c4478837151a 0x16142e185c70116 0x2dc2f685f10b5a 0xb442da85c90536)))) (q (q (q (w 0x22e2f78055012a 0x22cc074879d1b9d 0x57205dc8b51106 0x3960ba8cd1065e) (w 0xc84703813906c1 0x36ba07ccefb02e2 0x3e406590b11f62 0x20e405d80e51df6)) (q (w 0xb4404a808b1176 0x170c2e285c70b92 0x17c42f785ad0b6a 0x22e02a80b70bda) (w 0x32c5078af906f1 0x13f40a0409582da 0x39477d80951362 0xf340818a6e81f3))) (q (q (w 0xe143ce875d0382 0x3e445980e9030a 0x171c45d8883116a 0x16b42c285c30b8a) (w 0xa6c05b85ed0be2 0x22c2da85c900aa 0x3e635d8a1881d3 0xccc507810f09ce)) (q (w 0x16b42e1817519a2 0x6c2da85ed0be2 0x298c1b041038b8a 0xa0434e87b7029e) (w 0xb3416589e9055e 0x46c07a80b70bde 0x2aec2d6832b0b6a 0xcac05782cb00d6))))) (q (q (q (q (w 0x20ac495406b8b6a 0xcfc379888b125a 0x47441e87650f3a 0x40c0d8806b02da) (w 0x17c42d685c50036 0x15414d80b70bda 0x3a404585b50b92 0x17140b3889480d7)) (q (w 0x2b4479340f58b6a 0x36e40f5811d0196 0x171c3b280f502fe 0x2bc165827d0536) (w 0x17242da85f10bda 0x15404580e900d6 0x3b640de40cb816e 0x2560728abb012a))) (q (q (w 0xdfc19483cd1c11 0xa24065879d012a 0xcfc05782cb04fa 0x170c045806b01ca) (w 0xa6c2f685f10b5a 0x1ae2da85c900aa 0x42c4045c0210281 0x171c02a806b07e2)) (q (w 0x17c42d685b50b8a 0x257202ac5c90bda 0x1dac107802f1a22 0xd82035c833011a) (w 0x223204ac2631ebe 0x2912065c17f1e86 0x254546842f15d6 0x6c50c85c50bda)))) (q (q (q (w 0x2a3204ac0550b8a 0x227454640e592e2 0xe4c54640e98b6a 0x2a3207ac5c51432) (w 0x3d400d410392ae 0x1ac42140f58b8a 0x40c0bf842f007a 0x22344a688b31292)) (q (w 0x16142e185c712ae 0x17b42f785ad0b6a 0x1ae02a80b70b92 0x1ed4182834d0e81) (w 0x23ec502882b016a 0x2282081c8a313c2 0x1a7c52f82d1016a 0x133c60b84350206))) (q (q (w 0x2b8c017879d07c2 0x1dac3b287ef05da 0x1044419808d0ece 0x17bc2c285c501b6) (w 0x172405b8f430bda 0x15401e842f0b6a 0x1dcc020402f8f6e 0xbc41c80bb05a2)) (q (w 0x10bc01e803b0e26 0x17b42da85c70b92 0x171400d8055016e 0xbe07a806b012a) (w 0x39421787130e4d 0x6c02a85ed005e 0x3a2017c0950b8a 0xf408c80e503fe)))))) (q (q (q (q (q (w 0x20a020c5b50536 0x20e546806b8b8a 0x25612e825b06f9 0xec04a88f906f9) (w 0x104017808307da 0x17242e185b500aa 0xcb427d80f8816b 0x26c4088816f06f2)) (q (w 0x2d41d0810f060e 0x16d42e185c5012a 0x10401785ed0be2 0x20c01d83ed0b92) (w 0x504216409580aa 0x3fac5078321016b 0x72c05a40b78742 0x17c401d800b016e))) (q (q (w 0x170c2e285ad0b62 0xbc04183ed0b6a 0x2d62e480550082 0x2d42ee8aeb06c1) (w 0x2c05b837d0506 0x16d42e185c5012a 0x17b42f885b10b5a 0xfb42e48041005e)) (q (w 0x154041803b085e 0xee55280ae805f 0x2a2020c5c51489 0x75401d800f1366) (w 0x16c405f80408077 0x10bc01d4055805e 0x16d42e285c900aa 0xbc02985ed0b5a)))) (q (q (q (w 0x2542017ca8d0be2 0xba01dcf290196 0x5445ba402f80d6 0x15612f83af07b2) (w 0xf5a035c1fb21a1 0x17142f883ab1a9e 0x20c1c98fca8107 0x170c2f8802f00aa)) (q (w 0x134c03540958b8a 0x3c6c79189dd1bf2 0x20c384809515e2 0x4440938055153e) (w 0x16142e185c50b92 0x15601785f10b6a 0x1ae2e28a190035 0xaf2041c5c50289))) (q (q (w 0x2e44142842900ae 0xe942e185c70cde 0x20c5a08a4480af 0x2562e285c30b5a) (w 0x1804522863515d5 0x15c54685ed012a 0x20c1c985c31f96 0x3ccc4ff40578b8a)) (q (w 0x1b947b78ffb1572 0x18d454640958036 0x2545758b410c02 0x17b42d685850f6e) (w 0xe4c017805501da 0x61c02b85c50106 0xbe2e485c30b6a 0x2c545b0881d08d1))))) (q (q (q (q (w 0x19bc2da805700aa 0x170c2e283931f96 0x15601780830b8e 0x17fc02a8e4f1429) (w 0x171c017866f0142 0x3f2c2f685f10bde 0x170c2e280830726 0x3fa42cf8a44805f)) (q (w 0x291202ac5c5005e 0x17b402a83291586 0x3c42017c02f0b8a 0x20c2e2802f0d26) (w 0xb446d0873a805f 0x18ac1e78d3908f2 0xe142f985f516c6 0x24ac5e68ac31e5a))) (q (q (w 0x2a4c2e389431116 0x2c3c2e480ed005e 0xd243b2879d0ed6 0x6c5c7833f068a) (w 0x3b42e1803b0b8a 0x239c4b040558b92 0x2bdc08386e5114e 0xbc02a83cd06fe)) (q (w 0x6c5c787650f3a 0x3b42e1803b0b8a 0x171400d86eb0b92 0x219a01dc5c51536) (w 0xec00d80558de6 0x8c522403b8b8a 0x1ac01785c5076e 0x15c36880ac80af)))) (q (q (w 0xee035803b0b8a 0xbc01d81070081 0x17242e28a9f00d6 0x15e2e286868077) (w 0x170c02b82c31f95 0xec5638a930b8a 0x171c257403b805e 0x286202bc5c50036)) (q (w 0xee2e2801b0076 0x2562e1818f1269 0x7436283b51f95 0xbc549806b0076) (w 0x1dc5c50b86 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1982578),(1,1990871),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(9,130874263591455040272064534),(10,1139536064815718572),(12,96768768417927),(13,14362820694),(14,1139544311152943261),(15,1121530463943221474),(17,1139547611231649965),(23,16980386013),(24,1085496717443973293),(25,6899870500373311791134),(26,7637758287067730985106),(27,4908937406032765380827525602812048),(29,16980385978),(32,2031841),(33,1094496220117393614),(34,1121502422235349149),(35,2535548817783202240660741470543901),(37,68917073743777711762178193),(38,14362001441),(39,96720965439677298989531168),(40,58034269075629479643529248),(41,1139534413736353945),(42,10201260056),(43,15101018190),(44,8265010639266368323617),(47,134704738599097),(54,129207784521908),(56,1058470169796796589),(59,76473745663674071601873076),(64,544755279439118145865691332752),(65,1982689),(67,869298093920854161),(68,309512515282083774287235506190),(69,963857191810515087),(73,5866758253904959512715),(74,1013342355375513627),(82,932341341542989959),(87,174),(88,1139547611097399374),(92,4462669911486872350414054800654482),(96,14026924169),(98,435807790716356108556700885127),(102,1008911880117420065),(103,1094503917571096756),(104,1121529913650462901),(107,1135009371148263485),(111,1121529913650462922),(112,708186330525489717430808944659),(113,1139547611096924190),(115,626471110534650216661600764076),(117,1022419930287661190),(119,304924905965468774488509382595634906923144),(124,134154512908375),(128,32644945174229558191841294),(130,9187564043225643090072),(131,1139547611231649980),(132,136125575894832257351907518491613175422997),(133,15100788766),(136,1753174),(139,75264044855605821845938318),(140,1294366),(144,56523739139062025999884318),(146,5760432126540293277546574053056535),(147,117658348617751),(148,106115422871725),(149,8296213655892576140887563882840074),(150,12986944727088460570656),(154,12802450262551355957273),(157,1121528813869965393),(158,117658348617879),(159,1099011912359174291),(162,1982678),(163,594281946773462707135102500895),(164,716158662817660982),(165,8855486617253091852491),(166,596747853951963501626255376520),(171,626471413319597515073155195061),(175,10469695516),(178,9298212975317508284491),(188,601709892007974833099011104906),(189,71636972226331059042861204),(192,72846451619429427644367023),(193,614091710400100371090334187695),(200,106114483200033),(202,6040240158),(203,14955417426364607916704153666395979791),(204,716158662683549838),(209,1013416031379906705),(211,1121529913448865973),(212,8265105228604384698515),(213,8412557569709665673355),(214,1094498968627798197),(218,981886983818403975),(221,10551803340134145040398),(225,58034269075629479643316253),(226,66800826086393288456257672),(231,116010960453811),(233,1139540462124204220),(243,8892389109301029232813),(264,102815948390415),(273,8117283551094550700171),(280,869290946961055897),(286,68917073743773313178738833),(288,75264524642103368145567896),(293,32040223802813787805122570),(294,11812552870),(298,98416089710726),(299,124804368777350),(300,14905419600110310195234),(301,95117554827398),(302,99515601338502),(306,623997044361407791259610415304),(309,11678310534),(310,604188189458456876555068227740),(312,1121530462734917785),(316,129207449002171),(317,94911671576630320557146122),(332,123616354638624696568184866),(336,73450914551752541345202310),(353,139104597278893),(354,8671005662418377801904),(356,73751411801025943633633433),(363,1121528813870252205),(374,27808651527870649867649038),(384,927804750391894067),(391,102266662445202),(392,1089974476467503274),(396,1121528814205984944),(397,1139531664554582189),(398,9187564045425672847533),(425,12953542829),(435,1008911880251736097),(440,68915893003518413156753568),(442,37887480728195765903539943364824760456),(446,68916815340722098231558300),(449,1085463729074856075),(455,1121523865061163160),(478,1117015867252736089),(493,1657386792527667271),(497,16242262243),(504,927828394523099279),(509,100949475365900790123339790),(510,129758143275051),(514,623994324019996184319509495980),(521,623994324019996184319509258410),(524,8264852999535111446559),(525,9187577558973267247304),(526,2434136767347830231678982132613144),(528,1094503917571219657),(530,1135044011537080521),(533,75264635291046463315312792),(546,114857140170669537115316284),(550,65894353330339971014918343),(551,1058470171944280203),(552,1053963823470985419),(557,129206173704365),(559,842269349196734603),(561,1085492868750647441),(562,12987016787981637378080),(565,1139547611231772903),(578,76473745663680669208248497),(595,8560329705974331482318),(596,1026937277300465809),(599,13825138766),(604,11585118260681968443421),(609,52174511276858908223245567086349860904),(612,1008923428546789520),(613,1080987070167130256),(624,1099011914909573335),(630,71032730812578761813745834),(631,126455649788074),(633,571966081251154743316013768764),(634,8633913992795529773222),(637,121510397894811),(638,11812397191),(643,14428848158),(655,111225787599529900205940815),(656,119861331779735),(666,1080981022584717456),(668,7896134288640320413774),(672,76473745663674069051441309),(677,15705227370),(685,76171514199764861837574320),(693,8043618172539877081231),(700,29319845682389374684241934),(712,1094473677444317355),(714,123314123386407213708361757),(716,856719490896305049520977657885),(721,1139544312226996437),(722,1026942225773822109),(727,2810224685700863216557257870946810973326098446),(729,8966135553199758000274),(734,73450914551760239201837231),(735,8966144543904526360730),(736,9187564043223696793773),(750,1139543759182471338),(751,1085495067505336465),(753,8633913992245639692430),(766,136355885326525),(768,15705358563),(770,842269349196906635),(771,26296350451642499535708185),(795,557135888647129120346935074961),(797,131957033582792),(799,136355549880520),(800,1026923531458551947),(801,69520835479129298169888902),(811,1085496717980573866),(817,1139544860908789941),(818,1139547609688113333),(820,846779546028187787),(824,1139516820946280621),(827,136353804320784),(831,6457018031068129837110),(837,12765583798203610259485),(848,1008893182312103969),(853,940939013525403965817992208413),(862,12684992654),(867,13724918087124272185396),(878,1135041812513849524),(892,11812552719),(895,1040445325121503367),(896,8965964399368870273158),(900,14631485530),(909,9335174029561348718773),(913,106115489964192),(920,1040455772226838663),(921,14351864145614343323654),(923,103366643810477),(926,14942159955973048975366),(927,1292583126337929242),(932,3547451),(933,1026919682832433294),(934,1121528813870317752),(935,1085495065290580110),(938,76169447916704787734986908),(939,1121530462130905259),(940,3547417),(943,3416349),(944,11812520078),(945,3547421),(946,3383583),(951,3547423),(955,1089974476467544234),(958,29319845736439718850330655),(961,76473745663681218024734920),(962,4381530368342066326361855252037766),(963,66497856824778177679360139),(964,123314123386405015691821122),(965,9187573055923462873261),(967,139104932995265),(968,76473745663678469782593736),(969,1121528814205984976),(973,711649014735487006),(979,3547457),(981,1121529911972421813),(982,15906275499),(985,14942313105852063088706),(987,1843278),(988,1139543211641249949),(990,8670811983992216232071),(992,1121529913650340019),(995,3481935),(996,1085496717980688557),(998,85767947010076),(999,86445796552860405009211418),(1001,1058442131310518414),(1002,702630267856855070),(1009,1085496717980950733),(1010,702641815480746012),(1014,34156139369260889183739936),(1020,16175112385),(1022,8412584591307429953678),(1023,75264044855604722401665196),(1025,1884247),(1026,134156727894237),(1028,3579064710499651502097),(1030,37783101309053563100954672),(1032,69823509818040105039192202),(1033,702645111263510561),(1035,10551929455767118389273),(1037,616567590220394196610598994092),(1038,129758144102539),(1047,1013416031379890333),(1055,53199119357155448965939336),(1073,684627416971264024),(1074,842270998732841130),(1076,10551893412126692392977),(1083,126454038454296),(1128,708174245916458614943049252976),(1129,24181431293125797785845777),(1131,80273610948662),(1134,8855491084563197567006),(1138,15033172055),(1139,11806208973589243486237),(1143,1008886590141939808),(1147,8855364983771751915550),(1150,133605831188693),(1151,1013416031581216913),(1152,133605831123122),(1156,138550546104444),(1159,133604757184693),(1160,9003105606939157643476),(1161,1058470169931014317),(1162,136904768463029),(1164,71637488897301857596391520),(1165,623996742166823858302160109778),(1167,5801155429879026014521381324292113),(1169,125908511481958),(1170,539806542260703036779963596953),(1171,869297544165040273),(1172,8670987639222433071242),(1202,1040428282691068039),(1220,4624946528543837732261118730272921),(1231,8265006119717513207839),(1238,16242229462),(1242,1121524407836917814),(1258,65289410557456870878118033),(1266,5111783787710920992413176739266705),(1268,125356406571175),(1281,279798327561780294207553093649),(1284,1008911880251703329),(1288,5608458770086332391440),(1289,125359158403281),(1292,1982551),(1293,4612122915974116999197),(1296,10551947470165694996502),(1299,1094503917638443206),(1301,1080987069696835665),(1302,1080977169931051089),(1305,1139516820946149533),(1310,10551947470165694996494),(1313,2031703),(1314,2031830),(1315,1008911880251637793),(1316,1094477525801844870),(1320,139103456174267),(1323,1053944579265749130),(1324,139104596893867),(1325,114857140314784724117061689),(1333,3121505),(1337,12322825909438941618190),(1338,708177871660773688811612012558),(1339,71334224208541891988955166),(1342,3383643),(1343,37782879903088132489469969),(1344,3579078226246335963158),(1346,5132066197314277501419498837278907),(1351,1139531664957218976),(1353,16980418780),(1357,14362869824),(1358,12765628834750780792858),(1359,14362591262),(1361,869290946961080477),(1362,1139516820342284448),(1364,16913186940),(1365,1139536064883155144),(1366,3416445),(1370,136354475982944),(1371,14315123807345938333762),(1373,16980418748),(1374,136353804435486),(1375,15101272217),(1377,1139547611231617208),(1380,16309330098),(1382,29319845722916825407553568),(1383,1058448728581857446),(1387,1085473625686343855),(1390,3383631),(1391,869290946961080462),(1392,29319698112943135964528654),(1393,3416411),(1395,9298280537558256320614),(1397,1139547611231748312),(1398,10588913033502559690766),(1399,9335151511563212128460),(1400,1139516821147648172),(1406,66196252509633430609363084),(1408,1058465773025394860),(1411,131953476337776),(1412,8486340030308973068315),(1413,9297870661063897899023),(1414,132505715417264),(1415,3481969),(1416,1135030266030686301),(1417,69823878608786598065922194),(1418,129206173802669),(1419,3383659),(1420,309519165923789306921090285597),(1421,626472924366164552817562976456),(1425,842269349196734606),(1426,309519165923789306371334471709),(1427,102816753819802),(1430,125356406571179),(1432,1139547610493452469),(1434,55616491349509745386061958),(1436,109412398870107956041179215),(1437,1139547609419391129),(1440,76473745663672971553325268),(1441,129207784136843),(1442,129207784038539),(1445,103915594293390),(1447,9335174031210213441708),(1448,139102985756733),(1451,14020088508102268911676),(1453,7084252354570109820987),(1455,1080969475833340048),(1457,1121521666642092236),(1461,874060931337305936670510252112),(1464,106115020226720),(1467,1085492869623087313),(1468,9298280542513307254996),(1474,1040455772025503878),(1476,15369650290),(1479,10551929440923711389721),(1482,106114483200145),(1483,127007620407462),(1491,1121528813870252208),(1494,1026944424662892697),(1498,104576695564619044209549341),(1501,1292586425275514912),(1502,29319698112917294823981070),(1504,10551803340134145040406),(1505,62871522110311706454532236),(1509,29319698112943136233275424),(1512,29319698112917294823981078),(1517,9003105611338009231545),(1520,1085496717980852429),(1521,5050916748228279694518374927663136),(1526,8707921672962785788108),(1531,34155991763780352463994912),(1536,10551929453568162258970),(1538,73450914556265487358607560),(1541,65894353303314524758671559),(1542,10551929453568162258958),(1543,74962256293719262832951494),(1544,1121530463808970968),(1552,869297544366383261),(1554,106115020071065),(1559,1441249191900184608),(1568,1139540462862344379),(1569,9187573055923462873301),(1571,57491443542417847953778846112267059206),(1574,102266662445191),(1577,76171292834334579537576138),(1578,911199133549191299056666550380),(1579,792729753094414482),(1585,1121529913046376658),(1586,75264524642109967228846280),(1589,12765709898993713274909),(1591,544757697290793403921059741836),(1595,1121521114201555097),(1596,29319845722916825407553565),(1600,1139536064882999453),(1605,14020088509751939129436),(1610,1121523315976626377),(1612,1094504467595583690),(1616,102815948316811),(1618,1121502422235340957),(1619,37783211944481459865616416),(1620,37783211944482009621430304),(1623,127008761258150),(1626,1135043461982617789),(1628,1089973925906169995),(1633,7121271962754857803806),(1635,58337017165497128100044831),(1637,9298244509318174605513),(1647,127558852821166),(1648,1139544862318362829),(1650,103916332540050),(1651,134705476690092),(1652,869298093987979421),(1654,1121521666105204940),(1655,1121523315976560841),(1657,1121521666105114777),(1658,1121502421899804825),(1660,1139539913106604205),(1661,1121523865061171353),(1662,11806479192865622130720),(1663,11806479192865622065184),(1665,1139547609687875765),(1666,3579078221848289452046),(1669,1135041812513849533),(1671,1139539913106366621),(1677,1094477525197996179),(1680,34156139369260888915304480),(1681,12987052816778589241376),(1686,1139547609419415733),(1689,10604142622),(1692,76473745654662473696542925),(1693,9335151511563211866289),(1694,614091710584585833374241366214),(1696,4612122915974116933661),(1697,76472675437228434505547921),(1701,1094503917571096746),(1702,14020088505352482938909),(1707,55617266144289887205113992),(1708,139101979648157),(1709,1026944424931295389),(1711,11806208973589042167833),(1712,851283146058317978),(1713,102816485294234),(1714,12081004598),(1717,29319808829438023770046493),(1718,133605831155925),(1721,1058449279075868826),(1723,1094503917571219669),(1725,1085463729074946190),(1726,981904030141407378),(1727,1035924132972314758),(1729,8633913992245169733770),(1731,1589821252104241226),(1732,29319845736440270149992480),(1733,1094478076094881962),(1734,8670987648019868237962),(1736,869297544567718041),(1737,1121502422637977753),(1738,106114751537206),(1740,8117414157133615882380),(1743,106115556941878),(1747,601709892008019875145216278732),(1749,869295894964723857),(1750,106115557187638),(1755,869296444452053046),(1757,1008893188419747873),(1760,6936818041062713122950),(1761,1094498968359354514),(1762,8633913992245169840270),(1767,11806208973588706598929),(1769,828761299496566904),(1770,76472675473257231524511897),(1771,127008760782983),(1773,1121528813870399654),(1775,37782510941182860168790047),(1776,53198639728292136364368008),(1779,129207784546474),(1782,7600896314770914394139),(1785,554631293739219619095316447264),(1786,12987070831177165439005),(1790,1026919682899566764),(1793,846779546095444141),(1796,105565197271104),(1798,58034896418080613427060769),(1800,8892118868581690892434),(1801,534850549165912247018506551430),(1802,58035339139943329654644769),(1803,102816283992218),(1805,8523413693231168536710),(1806,1094503917571063974),(1810,995415378779332754),(1812,1139539913509134509),(1816,1134992874514653275),(1820,8892375604000980631728),(1823,846779546430816403),(1824,12322906976431257542726),(1825,12322906976431257542670),(1826,788217355763310608),(1829,12986944725439192760337),(1831,1139547611231781052),(1833,869297544769216672),(1835,626471413208682846405227020459),(1836,6899802946929194852494),(1837,71032730812578761746538634),(1838,9335110965419515945117),(1839,123709286932626),(1842,1026944424327389329),(1843,1067481219825541326),(1844,96768768532615),(1847,9187347845151808798750),(1850,130303873360038),(1852,12987016787981905813536),(1859,1121520015226929305),(1864,1121522216330772632),(1865,6040436766),(1866,1085473625149415478),(1867,869293696008462390),(1868,109961297395849),(1871,716156463526002742),(1873,554662729721712285920464666768),(1874,1008925627905581208),(1875,9298276039463032750258),(1877,15637995687),(1879,1121530463808970936),(1880,9298086833846011830353),(1881,7600761199081552486428),(1883,5111761502069282085085689812615227),(1884,981899631557959818),(1888,129207985979598),(1890,13356005721448725102634),(1892,1117024664487215270),(1895,9298240006267967209642),(1900,8043492070650799120522),(1903,1121529912375025817),(1906,15235186860),(1912,61057653761021002545733686),(1913,1058449279075877039),(1920,136903225057464),(1921,842270998598623371),(1926,8080516174183870578843),(1928,1884374),(1930,1139513522210095258),(1933,98967590469656),(1939,113261778665550),(1942,1139547611231748280),(1943,1121528813870399662),(1947,8486295003659689410694),(1948,123157383315552),(1949,702645114417979425),(1951,2031858),(1952,70729023428980979902242951),(1955,7896044219949998620695),(1956,100953939941839588544659470),(1957,1008893188151312417),(1958,139100905775162),(1959,869298093987979409),(1960,1139544311555645621),(1965,41875225666782005104206695762565955729),(1967,16711983320),(1973,869297544030847121),(1976,1099011914909302964),(1978,5903674260600472584327),(1980,1121529912375124149),(1994,864778000343506977),(1995,2069018727022511956627962493747206),(1998,70729798237268071574225031),(1999,1121530462734844057),(2000,9335174030110903369933),(2001,72846451650961772264423600),(2002,623997044324487282614945054891),(2003,104576031436796394391986205),(2004,1085495066498539680),(2008,125356406612139),(2009,133056209256620),(2010,1884275),(2011,12322861933837510909966),(2020,9335151511563211907253),(2021,8966144560399012757676),(2022,1094500065857601695),(2029,1080963428250927248),(2030,10551974491763392094230),(2033,869297544769151136),(2035,136353804828750),(2036,9335147007963584495797),(2040,711652310518341665),(2046,711654513232846881),(2050,1139516820207952017),(2051,1139543210835968173),(2053,98967590404112),(2054,1094503917571096749),(2056,5801279234161443803774831741747232),(2057,9298086840441269624910),(2071,9150593986187239162008),(2077,117658348314654),(2078,76169927396920719559073873),(2086,8523422700430423392428),(2087,12987070831177367224352),(2090,1414224295265525786),(2097,869298094524981393),(2099,279806791223248854758038175773),(2106,100949475383920686996774982),(2113,62871558931738411075223692),(2116,1085463728873414795),(2118,133605830647955),(2127,136904567431383),(2131,114852565058373786924490781),(2132,136904567160984),(2135,3772884750793626197420324711481376),(2136,534854175943384603354314457224),(2146,5756032712776511356943),(2149,12765561280206010277919),(2158,1135030266232520905),(2159,16174686353),(2172,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae00d86f31255 0x2102050c2091405 0xdda054c92d0412 0xdf400a8b2d1e9a) (w 0x1c2200ac3651526 0x2b654f86f3028e 0x52012c0250ec1 0xbc2e185c91a06)) (q (w 0x562e28a450076 0x13b205acc0d1115 0xea05bc3770d62 0x2bc00a802f0636) (w 0xbe1968662802b 0x300400d80031e7d 0x229c4b0817d128a 0x2ee1ac8e528077))) (q (q (w 0x2fe18c8471174d 0x2b0c7af8329169d 0x4ac3c440cb820e 0x32e01180ca81b7) (w 0x3e5a072c3971b15 0x5c02484d309ae 0x390c23f8a9d0ad2 0x5e21c8add14fa)) (q (w 0xfd2024c0a91161 0x5b2054cd770842 0x200c00d40e989f2 0x3a627f80e881db) (w 0x1aea038c0711d9d 0x44207acce50bfa 0x1bb400086f30006 0x6ac1448d608207)))) (q (q (q (w 0x3b946ed411b9b82 0xc000411d93d2 0x4dc0da81f68257 0xa2c038412f8146) (w 0xb5c31884a680e3 0x53e3188fa48273 0x1ef20a8c08d0111 0x1b2c732415384d2)) (q (w 0x576101886882b7 0x33f20b3c6ed10cd 0x369a0b8c38714b6 0x21ba0bfc5ff0fc6) (w 0x3fc42e9805580aa 0x9a4788418790e6 0x64e70e80008313 0x6c62c38589156d))) (q (q (w 0x1f1457185110ad1 0x2e540228f1a8367 0x4a43ff8a44808b 0xc1ce83d51576) (w 0x21040468930836b 0x216c04689a08373 0x3943688e56837b 0x6d417382df15e2)) (q (w 0x2bc0888a19073a 0x6d63098ce681cb 0x20e0c6bf0001 0xeac38d41c7890a) (w 0x7362ff863a8397 0x15240e8c6eb0221 0x75e68d800083ab 0x1320f4c5c51535))))) (q (q (q (q (w 0x42c0ff85c502be 0x43e408e410b86ce 0x42c0f441eb85ae 0xc54d410b86ce) (w 0x2aa40e1811083d3 0x170c38480150006 0x22520e1c10b0006 0x70e00181c302be)) (q (w 0x303c5f686950595 0xfac1f7828d168a 0xc9c185891104ba 0x3aac2ff8ec10306) (w 0x104a0c1c0030542 0x34f420241f18502 0x3f2a104c5ff1d82 0x17fc00181ad0f92))) (q (q (w 0x20145498076841f 0xad439b40778d92 0x8567728a510e56 0x89637b835d1ba5) (w 0xc2478d83091c12 0x267c55184188457 0x2922116c1e503f2 0x3e5422f82e1018a)) (q (w 0x8ac1168129148e 0x8340f285d903f2 0x21aa115c0af040e 0x2c8c7e64187830e) (w 0x383410e821b108a 0x8b62ec8a09030e 0x8ce3fe8adf13d1 0x218a090c1211e95)))) (q (q (q (w 0x6ac72280a30436 0x3a4411682330242 0x4862ec81f90006 0x28c04f8d930fc9) (w 0x4a411240a39c1a 0x6747ba8a48844b 0x28c4b880cd0356 0x1764055821f042e)) (q (w 0xc341158121044a 0xb3a051c1f90612 0x4dc0fb83730312 0xf046e040ab83f2) (w 0x6262ec80cd1646 0x277c6bf84f313c5 0xdfc4f789bd132e 0x1c040d582892112))) (q (q (w 0x173c2ea83091492 0x21440d58010845b 0x38540fb8189045a 0xc0518e0d0156) (w 0xc341158121044a 0x28e0fc8309015e 0x8940518033148d 0xc2411580af0242)) (q (w 0x2a6a051c5d9061a 0xc5238033041a 0x385c2c840338bb2 0x175400181a91a36) (w 0xb347d882ce8157 0x3834300825704d2 0x173c0d580ab0b66 0x2b242ec80030066)))))) (q (q (q (q (q (w 0xe7c06640338146 0x35f472c813f0136 0x2ae0fc80030b9e 0x2ac7ca839f0591) (w 0xd6c36687ab1dbe 0xce05185d90066 0x364c7e682e51b75 0xcc6c8837119ea)) (q (w 0x28c56485d903f2 0x3ff44938f4a8067 0x26c08b40ab8bb2 0x2ae0558c211e76) (w 0x45e0c3821d1535 0x176400180330156 0x45a019c0a31592 0xcc05740a38006))) (q (q (w 0x81c7378cc28067 0x3ff47a58191008a 0x28a022c5d903f2 0x2a8c7e640a38bb2) (w 0x176474881f9194a 0x204a022c0450006 0x13405180450de6 0x2032022c0af0006)) (q (w 0x367c25181951c62 0x2504663884106fe 0xb7c17382e507ae 0xd742a58aa905a2) (w 0x13437981f919ea 0x250417489e48147 0xe1c2ea893109e6 0x24ac35081951082)))) (q (q (q (w 0xcc2a588031552 0x87c106804d0de6 0x2bc02280a31536 0x33d2001c0030bb2) (w 0x2742eb404585ca 0x1af405c40a3815e 0x3f2c0e18ca1022a 0x17143658edf04e2)) (q (w 0x17dc2f985ef0b92 0x3e7a055c00b0b86 0x1d2a05cc35b0db2 0xab40f1411785c2) (w 0x5b2090c2cb1696 0x22e1f880c10116 0x22c05781211bf9 0x31944d64121822a))) (q (q (w 0x14d41f585c507c6 0x4840e141878b8e 0x17bc2e485c5030e 0x17cc2e380b91ebe) (w 0x2c02090c5f719ea 0x2e42e181210062 0x1d2a090c5c70a6a 0x142c04580af1af6)) (q (w 0x48434b8fb10e16 0x171c2e480b90a6a 0x17cc7af85f70b8a 0x17cc7af8b768117) (w 0x171c2538f108173 0x54449541218b8a 0x2aa438488410092 0xddc3798a9b153e))))) (q (q (q (q (w 0x170c2e481210d62 0x171408887b7002a 0xcfc7d88fcb0562 0x33ec389870b1dbe) (w 0x171400a85c316f2 0x48604585f31ebe 0x25044a38ef10201 0x8443798935127e)) (q (w 0x1aec2fd861d061e 0x171408887b71222 0x40672f80150b86 0x5462e281111432) (w 0x1c07b80f11c25 0x17dc2f9848b02a2 0x11c423386550c76 0x3de2e38427098a))) (q (q (w 0x3dc0ef81c3006d 0xbdc17c86550562 0xd6c1ae87051f62 0x17dc2f785c30b92) (w 0x119c23885f31ebe 0x48421384c508e6 0xde2e3808b0172 0x15ac6e1861d0bc5)) (q (w 0xb3a07bc5c30b92 0x1c0435882691bae 0x77c72f80f706ee 0xac422d81c31b32) (w 0x2d7c17c8fb10dba 0x17bc00a85c905ee 0x11cc233863b0bee 0x3de2e38427098a)))) (q (q (q (w 0x249468583311f95 0x17247cf80f71d0e 0x171400a85c30b8e 0x22c05c85f31ebe) (w 0x2ba01bc0370242 0xdc27e81730032 0x1e1200cc5f30bee 0x17240e18019007e)) (q (w 0x17142fb803719ea 0x5d200cc5f31e02 0x1b74199816f1d32 0x547cf8f010032) (w 0x6604585f70be6 0x2bc08083f10599 0x244423385ff0c3a 0x171c2138705098a))) (q (q (w 0x122c2e485c50b86 0x22449540f78f16 0x24d449689470092 0x29c32086f31162) (w 0x542e185c7010a 0x17240e185c50222 0x4066cc8b128113 0x189c04482cb1696)) (q (w 0x17bc1f48473081a 0x3f2c2e481c30bee 0x4862e185c50b8e 0xb2c5a582ad0201) (w 0x4841fa8b970112 0x17240e185f70bde 0x2262e185c51f96 0x9ac3138b970819))))))) (q (q (q (q (q (q (w 0x2262e285c70112 0x2ba012c0250c4d 0x224012810184d2 0x170c0418fcb01ee) (w 0x33d404585f31ebe 0xcfc2e285f7006e 0x370a012c01906b6 0x13bc003827d1cbe)) (q (w 0x172430080af0c86 0x170c2e382c50b8e 0x17cc7af85c31f96 0x2e413240898b8a) (w 0xd6c0128089084a 0x5404580370032 0x3adc4a440198be6 0x3d7c0ad8f9e804b))) (q (q (w 0xde2f980830032 0xe8c2b580ab036d 0x14340ed81e309be 0x1e473286cb022a) (w 0xdc1ae8fcb0386 0x172400c80831dbe 0x17dc2f785c50b86 0x93201bc5f31ebe)) (q (w 0xf647b887570c3a 0x17dc1af82eb1ed6 0x12ec20d870b006e 0x170c2e28fcb097e) (w 0x399436585f31ebe 0x14d2044c5f31ebe 0x3f2c04485c70062 0x17cc7af85c30b8a)))) (q (q (q (w 0x24445bb81cc8063 0x170c38584270062 0xc62f98f5f0b8a 0x17dc2e487230385) (w 0x19403a81de8117 0xaec32a40659d72 0x22c0328c6f055a 0x17dc2f785c30b8e)) (q (w 0xae440e8eb880cb 0x170c03282b1162a 0xe640e140658b8e 0x2dc045c5c90746) (w 0x2ae2e185c7050a 0x3f2c365803700c9 0x3d7c2e285c30062 0x17147e540318be6))) (q (q (w 0x1962e185f31ebe 0x22c391803706bd 0x31ba032c5f700ca 0x22e1d683d90566) (w 0x1bcc45881471269 0x17bc5bb87b70116 0x170c2f98f5f0bee 0x172401b85c50036)) (q (w 0x1b2c6218bda8117 0x2242e3808b0a6a 0x2bb2018c0650062 0x282032c15d011a) (w 0xd7a044c387031e 0x170c7e580370062 0xc62f98f5f0b8a 0x22e2e285c72099))))) (q (q (q (q (w 0x95a018c0310105 0x2f406380ff005a 0x77430e861b00de 0x70c35c86bb03c6) (w 0x28642fb85ef0b92 0xc841ac84bf0836 0x4f408883290656 0x109c2e480370b8a)) (q (w 0x17cc018832d0e16 0x78c0e18a18805b 0x17bc2e384c508e6 0xca419583590bee) (w 0x109c2e485c50222 0x17cc018832d0e16 0x190c0574083805a 0x14340e184e9000e))) (q (q (w 0x304405c86970102 0x1c2c01680830966 0xd64196832b0652 0x170c2e3803104be) (w 0x17cc2f785c90b8a 0x1b2c4d6402d8bee 0x1c3c2e2874d0172 0x2102018c5f3005a)) (q (w 0x81473280510112 0x2a6c37988671282 0x44454f8aa90e12 0xdc2e48015105e) (w 0x17147e580310f6e 0x1b2c3668f5f0b86 0xc62f9802d0e1e 0xc40e18fe30ea9)))) (q (q (q (w 0x170c2e486cd1f96 0x3d7c2fb85c5002a 0x5142f9802d0e1e 0xac4637402d8b8a) (w 0xb402040318566 0xde1008b18805b 0x2040c5ff01a1 0xc2c00040838612)) (q (w 0x2de36680008113 0x205cc6d10001 0x1adc00040bd8d72 0x3de35d8000818f) (w 0x2090c5ff0001 0x1a8c1f141459492 0x5463588000828f 0x20adc6af0001))) (q (q (w 0x136c000415d8d92 0x5ce26e800082df 0x20bac6a309d1 0x138c000418789ca) (w 0x64636580008313 0x20d4c6a316f1 0x310c00041ab9236 0x7365138000836f)) (q (w 0x2106c8fd0001 0x168c00042119202 0x8ae64c8000844b 0x2116c9110001) (w 0x7c000424d9ada 0x93e6298000803f 0x2128c6a31971 0x3a9c000413f827e)))))) (q (q (q (q (q (w 0x95e602800084a7 0x2132c4e10001 0x3cb400042679c9e 0x9be3d5800084d7) (w 0x2138cdc30001 0x3d4400042758f22 0x41e08380008507 0x2143cac30001)) (q (w 0x16cc00042898a82 0xa3623580008517 0x3eca147cd4b0001 0x403400042918d46) (w 0xa567e680008527 0x214dcfe90001 0x1a8c79f429da11a 0x10e0218000853f))) (q (q (w 0x2150c7010001 0x1f0400042a38b7e 0xa9e7e58000854b 0xc42156c6a30eed) (w 0x2d0400042b38d46 0xade40d8000856b 0x215ccaeb0001 0x3de400042bb8f06)) (q (w 0x6b60d68000857b 0x2160c5bd0001 0x243c00041a7834e 0xb264f28000858b) (w 0x2167c8050001 0x16bc00042dd950a 0xbd6564800085e7 0x217bc6a30bb9)))) (q (q (q (w 0x8c00042f998c6 0x55e0ab80008047 0x20bcc1790001 0x7400040cf819e) (w 0x3460688000803b 0x2136c26d0001 0x37c00040e781ce 0x2a6054800081bf)) (q (w 0x207ac0f50001 0x5fc00040cb8196 0x7ae0f5800082ff 0x217dcedf0001) (w 0x70c00041e983d2 0x60e0c180008387 0x2104c2090001 0x1dc000420f841e))) (q (q (w 0xce019800080ef 0x2001c0030001 0x20400040ab8156 0x20601685f88003) (w 0x2b5a17ec22f15f9 0xbfe3c782e70ab6 0x2b7400b84171c81 0x179c32e87e70fda)) (q (w 0x24d44a0893f128e 0x24bc46a89371262 0x276200bc6e90dda 0x268c0b2885d1f6e) (w 0x18e031878682cb 0xc0e4988df31369 0x24da182c4951795 0x41d449843078dda))))) (q (q (q (q (w 0xd82184c93f1282 0xab2185cd65154a 0x1a9462a8ec504ee 0x322c1bf892d0d82) (w 0x24fc32e8b57214e 0x3ed43c9894104f2 0x33b423a8a13128e 0x2c3c3f38b171276)) (q (w 0x17943f48aad0fd6 0x222c2a888670426 0x152449b852f0b0a 0x29f42cc893e855b) (w 0x24c429785e50fce 0x169c49a85d104f2 0x219c49b8213055a 0x16142a88ced0a92))) (q (q (w 0x9e614f888b1276 0x340c6b2827d05ed 0xbde2e58934855b 0x1f9c3538a7d18d6) (w 0xe542cd8df51952 0x222c29782ad128e 0x22c42a8841904f2 0xa7c2a489370ba6)) (q (w 0x340c3d682b284f3 0x90a186c39d1882 0x90e05d835920c6 0x36b412181291ac9) (w 0x174c2a88279125a 0x90e057829f0a92 0x9e6445858d05ed 0x141c0be81251fb9)))) (q (q (q (w 0x1e9c3b78763079a 0x219c13c85e50fe2 0x14bc10c829f0aa2 0x90c495888b070a) (w 0x9e62a4829e824b 0x40ba092c125126e 0xb9c797430f87d2 0x174449842e7817e)) (q (w 0x172c49a90670623 0x24fc0a382e71282 0x24dc10982431256 0x24ec676888b04f2) (w 0x3ed4092892d053e 0xdbc1fe868a824b 0x1fc43f3874914fa 0x35ac2c686ad0bca))) (q (q (w 0x14bc33682f7030a 0x24dc10982431256 0xa7c676888b04f2 0x652092c1251276) (w 0x2ab435486ab0972 0x1fa4654874914fa 0x37d42cd87f10fce 0x84c0928947071a)) (q (w 0x90c495888b0a5e 0xa7a092c279126e 0x49443381858aa2 0x75414f412583a2) (w 0x6160c281d0832b 0x1cbc681847918dd 0xe9c67685430b72 0x10cc77880ae83ab)))))))) (q (q (q (q (q (q (q (w 0x1a9c5f18d891282 0xe6c653871f125a 0xa7c7da858b06fe 0x90e82787e9155a) (w 0x22c44968d9f1e9d 0x33d213cc207043a 0x14dc5dd42e783f2 0x21e043890a8627)) (q (w 0x210444583158762 0x87410d8213125a 0xc7e2e488b08637 0x24dc2da888b03f6) (w 0x3a5a18dc8670636 0x36dc6d583d70756 0x2a944854323a00a 0x85c49b80531aca))) (q (q (w 0xc6c0fc83231082 0xc9600a893680a7 0x80419243278432 0xccc02988b08667) (w 0x242a029c327125a 0x28cc612835d0616 0x82c10f88b1125a 0x16d449b831b03f2)) (q (w 0x3a7a185c0531116 0x71406a81f700de 0x1b9459d894481ab 0x3a7c03780d3022e) (w 0x34e04d893b03ee 0x34c0e481f513a9 0x2bc04d80d51426 0x320401e85d30222)))) (q (q (q (w 0x2e546db40d39276 0x1a8449683b107ae 0x16d4185884101a6 0x7e418d80531116) (w 0x1a8418a892c80a7 0x37546b240d3802a 0x35601c81491a86 0x7dc08b8de11d3d)) (q (w 0x35920e2c09b1baa 0x72649d8117107e 0x7d40e4802f1aad 0x354057809b038a) (w 0x24ec02981f901a6 0x24b419188b081a7 0x34c44583270666 0x84c19240d383f2))) (q (q (w 0x35606988671116 0x3d3c74b832d0e59 0xc920e2c3b11466 0x14c0e2892d043a) (w 0x35606a80d310ce 0x35445882070649 0xc92069c0d310ce 0x34c42088b10416)) (q (w 0x219c5478db681ab 0x71410d8324838b 0x34c420805303f2 0x24da029c0d51466) (w 0x24b410f81c58b92 0x34c42080d500a6 0x3560e288b080a7 0x14c44581fd042e))))) (q (q (q (q (w 0x17e2029c0d31082 0x219c42084b5157e 0x172445881fb03fa 0x8ca069c88b03f2) (w 0x2bc172809b16e2 0x7d62e98a448393 0x22c40fbcd9505ce 0x219c10b88410402)) (q (w 0x8ce49b888b0426 0x84c0e240d381a6 0x7de44581f710ce 0x7dc42082170389) (w 0xb411e41c59116 0x7f443389371082 0x71445881fb0402 0x34e445893b01a6))) (q (q (w 0x33d415e82eb0115 0x4443758a451e22 0x7f4420893b0b8a 0x7e411981fb10ce) (w 0x22e0e288b11116 0x7f442081a31215 0x8cc44581c51162 0x5a474b83748347)) (q (w 0x68c1ab815902c6 0x21040458bad08ee 0x22c40fd81fd10ce 0x24ec0698233038a) (w 0x352045c88b03f2 0x22c496821903fe 0x3f407b408b9116 0x4540b0804a81a7)))) (q (q (q (w 0x362025c03d1ab6 0x35941fa82b108de 0x3dc07a83310322 0x359206acce51276) (w 0x22c0fc8c251546 0x76437580d481eb 0x1bc08d90dd1c4a 0x52446b80930446)) (q (w 0x4442e781f91276 0x26c0cc80530ba6 0x1a8449b821f1082 0x44c05780f5125a) (w 0x35f407c406f8116 0x5ac0b6805f0642 0x44c0378039026e 0x174c08885cf03f2))) (q (q (w 0x87c420809b0332 0x3d449686a1126e 0x3cda02fc08b015e 0x31416682cb1626) (w 0x24ec02f874b022e 0x210404d819903f2 0x24b43508937043e 0x17e04580af01ea)) (q (w 0x172402480f51215 0x1bac17d404980be 0x1be0888abf148a 0x3592062c0ff1cbd) (w 0x171448582e100de 0x1ba06ac04900be 0x34a07ac05f0b8a 0x157465a88d7018a)))))) (q (q (q (q (q (w 0x78c02e81950aaa 0x12c6ad81db0bf2 0x37406c803d0072 0x35407a8d6500f2) (w 0x24ec02f802d0092 0xe6045805303f2 0x8144968b951ac9 0x219c04585c91162)) (q (w 0x80c18f403d8072 0xf401c88671082 0x12609082ce807b 0x86c4208e9704f1) (w 0xf449b821d125a 0xf6045803910ce 0x24b445883a919d1 0x219c045821d040e))) (q (q (w 0x2102025c03d0072 0x874496821b1b2a 0x24dc025803910ce 0xea4043404b8b92) (w 0x814101892d1082 0x219c01e804b1162 0x359201cc08b0072 0x2a8c1c7403d8c6e)) (q (w 0xb411b803d1aca 0x10438580b70e26 0x12e31a8f10807b 0x356c02085c5007a) (w 0x24ec01682370bf2 0xbec025838e807b 0xf417282e11aca 0x8dc49d85f91ab6)))) (q (q (q (w 0xf602085c5005a 0x201c3d38cff00a1 0x42fd893f1672 0x24b46b282b71282) (w 0xb4417282e105d2 0x24d408880391276 0x1ec377893d1786 0x15742ac8b630aa6)) (q (w 0x172411b893b007a 0x4442e38931005a 0x544a385c30b8a 0x444375890b0082) (w 0xa7c021403d8b8a 0x1714088404b948a 0x28202ec6eb00a7 0x17244588387012a))) (q (q (w 0x17c00a894680bf 0x31ba02fc03d1082 0xf5c1ac8d6500fe 0x15745b185531b3e) (w 0x24b411c893b0102 0x234a02fc93100be 0x63c08882ed0a2e 0x16142d089350086)) (q (w 0x24c40dc849900be 0x22c401c89410b8e 0x2104495805d0b92 0x1e74617405f807a) (w 0x3c443b28387017e 0x356c15d8869128e 0x15645b18553024e 0x210401c893b0aba))))) (q (q (q (q (w 0x17449888b1007a 0x414788407f8b92 0x640f580ec810f 0x24ec496807f010e) (w 0xf402f805d1256 0x38e40d38e948033 0x6407681b70c62 0x6602f805d1276)) (q (w 0x62021c5a10085 0x14c52185c70b8a 0x14e55f80808033 0x171c02180510221) (w 0x1742e480391b26 0x16d44a3801906ca 0x17c2e3804a80bf 0x12e2e1893500a6))) (q (q (w 0x484029c07119bd 0x19449e893f0c6a 0x126408881270dde 0x356c2e387b70086) (w 0x1724458893b0b6a 0x250443388410032 0x48406f404380ba 0xfec240893d0866)) (q (w 0x1dac03287c7127e 0x1edc434808d0932 0x2042a48111024e 0xe44a080410086) (w 0xf442085c91162 0x219c02e85c3126a 0x2ec74a403d8096 0x251c7888051174e)))) (q (q (q (w 0xd9401c8015005a 0x24d42e485c50222 0x10401e80190b86 0x540288946807b) (w 0xd9401c85c3126a 0x171408882390032 0x1c200cc03d0b92 0x1bcc088403d8242)) (q (w 0x10e02c8a468083 0x46477820b0021 0x442025c6350571 0x24ec375829f19da) (w 0x1762dc830c80b3 0x17e0bb8d73127d 0x24c449a880914fe 0x1744a385d10b96))) (q (q (w 0x24dc11a839b1082 0x35cc0a980ea80bb 0x147c4da40659cb6 0x24fc0a386230c56) (w 0x1fac3348b0f00ca 0x413c3748fb50486 0x19649a89310072 0x1944a385b90559)) (q (w 0x14bc2e885cb0a46 0x1640ca8937024a 0xba405f40659216 0x174032824880e3) (w 0x494297830f0ac6 0x1641f783e9032a 0x1760c288b11216 0x202453f824300bd))))))) (q (q (q (q (q (q (w 0x251c49889351082 0x7542e885cb00ca 0xe429781d10aa2 0x65449b81251276) (w 0x17602e88b11216 0x1640ca8185061d 0x69446b405d80ba 0x2d441b5405f8342)) (q (w 0x15c418286ad07b6 0x1f9c53e87f10e92 0x19623287eb161e 0x1cbc32a837f20a9) (w 0x10cc21c893f0cda 0x162c0d8894700ca 0x24ac49789390b0a 0xe423287f10e92))) (q (q (w 0x2a74356827a80cb 0x1cf43c080652196 0x47c3a48a7d0e66 0x11945e887f10fce) (w 0x23c0388941092a 0x174449881b90122 0x63c01c892f11aa 0x7442a888671f6a)) (q (w 0x164458805d1256 0x242c2978195126e 0x250424a831080cb 0x1f9c82789471f42) (w 0x28f45de87650916 0x14bc0c78fb500ca 0x1640ca89370072 0x74402e892b1162)))) (q (q (q (w 0x147c32e844480b3 0x1fa455687eb161e 0x74402c82f680bb 0x174c0e84059853e) (w 0x2e9a02cc05900cb 0x3484583407f85d2 0x14bc32d8f271e72 0x1c3c39482c30c56)) (q (w 0x179a040c42b0e1a 0x276442e8eb1042e 0x241348e10810f 0x2fc1fa408b800e) (w 0x284442640958ac2 0x122c5d38a2a8143 0x2e9c26480948177 0xcb408e4095961a))) (q (q (w 0x316171874d1822 0x25f2069c2ef0481 0x2e2206ac0d716b6 0x37613182f5039e) (w 0x27ac7af85512151 0x24ec37986e71356 0x2bc437680dc81bf 0x37c49d826104c6)) (q (w 0x10e46c385e081bb 0x277c24a858b0a5e 0x7c4cb89bd1ebe 0x27ac49184cd04ca) (w 0x1b9c3788b891356 0x184c30686ed0de6 0x98406e89091276 0x37c3fc89e304c6))))) (q (q (q (q (w 0x26ac84f89ea81bb 0x273449d86f30dce 0x12a424440dd81ba 0x63c39f40df812e) (w 0x37406f40eb9442 0x35406b894881bf 0x12242e384ca81ab 0x3d60c98f1081af)) (q (w 0x9c00280d708aa 0x5d40a080210052 0x3ec2e684e707de 0x5d401380f481af) (w 0x3ec0a080290b9a 0x189c30081ac81eb 0x2947ce86971f62 0x115424480af1cd2))) (q (q (w 0x840148027000a 0x50406b80f501ba 0x173427383ef02ea 0xbec522402781f6) (w 0x9c0578e69022e 0x842e68d7d02ea 0x37407d8141027a 0x46008879a8043)) (q (w 0x24aa013c6ed0071 0xfd2014c93501d6 0x37c224805b2106 0x16e06e84a9012e) (w 0x862ea85d10041 0xfd204bc0410071 0x37455540a581ba 0x37e06e81aa81af)))) (q (q (q (w 0x32007c0dd001d 0x374004400d81ba 0x3ae06e8cec8013 0x284a07ac0dd1635) (w 0x3742d240f981ba 0x3f606e8cf281f7 0x38e207fc0dd1901 0x3746fe410581ba)) (q (w 0x46e06e8274822b 0xa42092c0dd0511 0x37414a413781ba 0x52606e82a2827b) (w 0xa9a0a9c0dd08c5 0x374160415981ba 0x58e06e898882c3 0xb720b4c0dd13d1))) (q (q (w 0x374073416b81ba 0x2a606e80a881cf 0x83a08ec0dd0239 0x37408b416d81ba) (w 0x5d606e81ea822f 0x7220bfc0dd02fd 0x374045418581ba 0x25606e80948117)) (q (w 0x24da062c0dd0189 0x10449b40dd8206 0x5ae0b586008083 0x57438580eb0081) (w 0x3ae083826708ea 0x294106861d1231 0x3ac3188635038e 0x3ae083826708ea)))))) (q (q (q (q (q (w 0x1bb4379812b1301 0x6562458174820f 0x6860908be10151 0xa0c71481691d91) (w 0xf6090803d051a 0x8b20bfc1a102fd 0x41c49741a1849a 0x4060808192820f)) (q (w 0x9c414582a50305 0x3e8c10441838242 0xafc04480010422 0x2c0bc8d8d1602) (w 0x171c00a81610306 0x4845c2812b005a 0x4060808193039a 0x5406f817500a5))) (q (q (w 0x114c00584e704e2 0x100420f84230806 0x379c054828f014a 0xbe20b0c1010242) (w 0x4840b08211054a 0x5bc2e38c0a82f3 0xfac0808de7051e 0x6d20b7c12102c2)) (q (w 0x31c0b082110cae 0x9c20c1c16f0242 0xfac0c1863f00a6 0x5bc0bc812102c2) (w 0x2c2e3845280a7 0x4846f3828f00a6 0x111c0524053802a 0x31340e041618802)))) (q (q (q (w 0x8b4226840d0156 0x48406885c502b2 0x62412e40ab8202 0x204422682530816) (w 0x2fb41f480ab01be 0x54080812102c2 0x19e029822b00ce 0x19c1f785c717d9)) (q (w 0xb3449440678242 0x375c015869502da 0x4ac2068257000a 0x93c2e383eb0202) (w 0x19c327801507de 0x1132002c12100a6 0x40405580df0256 0x337a015c005002a))) (q (q (w 0x108c1278105057e 0x40409083e9195e 0x14c033864f002a 0x171c0154005800a) (w 0x286c4454005800a 0xae3798aa9126e 0x24ac44585151781 0x1d943798a9f0056)) (q (w 0x7a408583cd0f3a 0x2502015c01b01aa 0x2f44245849505ae 0x359409388670a6e) (w 0x24c41ac835d02fa 0x2a7c49589371116 0x6c3798a431006 0x172c2e185cd0b9e))))) (q (q (q (q (w 0x24b437681e880a7 0x23c0c681ec80cf 0x1be46b18116811f 0xe7c71f40ab810a) (w 0x37e0a9869c81a3 0xe2080c12b0bad 0xc47241058de6 0x62026c12b009a)) (q (w 0x17240e181110de6 0x93415a41538256 0x4ac0d041618256 0x2aa4827893682db) (w 0x1c620b7c1110de6 0x32c4a3417994d6 0x10e40d985850b16 0x44429786f30a96))) (q (q (w 0xc240ca8e408307 0x14bc379854b0a26 0x174c2ea81830222 0x174c788806503ea) (w 0x6040f8813c8307 0x175414681210002 0x60c78881818b9e 0x60e2e9806503ea)) (q (w 0x174c08885c911c9 0x17240c188e48313 0x60e05785d30222 0x174c08885d5095d) (w 0x174c38441838306 0xaa0c1c1830b9e 0xcfc079865302f6 0x51412d82811226)))) (q (q (q (w 0x18d439881b50e26 0x16040c880a50382 0x113c22585750afa 0xa3409080cf003e) (w 0x11440ef401f8256 0x8840cd8b4b00d2 0x9fc03a8101013e 0x239400d402b815e)) (q (w 0x1d62e185cb00d3 0x1dbc3f38d230075 0x202453987cb15ba 0x216c0de817d092e) (w 0x17344b088cd114e 0x173c6dd85cb0036 0x6c37280750b86 0x172c2e68fe70b96))) (q (q (w 0x27e3b787ce8077 0x179c29780b12025 0xc0436340cf8bd2 0xe3438e8047062e) (w 0x2c43d980871032 0x1bdc29785310bb6 0x128424e88e1132a 0x3f2079c107108e)) (q (w 0x268c2c280b11a72 0x122c0798df50bca 0x32a058c893019e 0x161480980cf8dd6) (w 0x28ac2f485e70a5e 0x27c3f888310162 0x159c749894d1bda 0x36ec2e5801b0b9a))))))))) (q (q (q (q (q (q (q (q (w 0xec03a85c30b9e 0x166c86287d4813f 0x144c24180b19616 0x179c2978585019e) (w 0x36ec2e68a2b0bd2 0x3ce3e585c30b9e 0x5ee3e58a730bd1 0x3f20c6c0b1207a)) (q (w 0x1bac0ae80cb19c2 0x36ec2e68585031a 0x27c07985c30b9e 0x172c00d80750076) (w 0x402c1719006831b 0x1bac36341919676 0xe34023871d062e 0x1ecc40c8191010e))) (q (q (w 0x210c41c883b109e 0x122c7598497091a 0x179c29785330a62 0x20c4079818d0bca) (w 0x36ec2e5801b0b9a 0x1d42e180af0b9e 0x41c04f803b0dee 0x6ec60081b8808f)) (q (w 0x210c41c808782fa 0x17a2079ceb3092e 0x22140f6818b01b6 0x1f542cb889b111a) (w 0x179c0588a750b36 0x172c00d85cd01e6 0x1d42e185cf1b76 0x41c023876f013e)))) (q (q (q (w 0x14bc2c280ce808f 0x172c00d85e90bce 0x1d42e185cf1b76 0x34e2058c0470076) (w 0x6442af80fd01ae 0x2c42458a2d092e 0x1d405785cd008e 0x20da01dc09f0076)) (q (w 0x11e4218839010e 0x23460681bb1255 0x21e2e78a9e80eb 0x11c04f80750b96) (w 0x36ec01d87f10ede 0x173c2e5801b0b86 0x23405a40758b9a 0x1dbc02380750f9a))) (q (q (w 0x159c04f803b0fe2 0x36ec2e5801b0b9a 0x1f3201dc5c30b9e 0x6ec7a34047923e) (w 0x2a7c03ac08d10d2 0x17342b39011008e 0xec6dd85cb0036 0x17a204fc5cf0b86)) (q (w 0x218424b80b18a6e 0x239205ac8bf1d26 0x6fa067c01b0162 0x2cc16982d90212) (w 0x1d7c1c28dcf1abe 0x41c3b2879d0ece 0x33c24b88e48167 0x33e3b287e70036))))) (q (q (q (q (w 0x33c439849702f5 0x1f9c05a876f011a 0x36ec01d809f0eca 0x173c2e185cb0036) (w 0x1e3c4b340b58ace 0x127425089a30166 0x37b40588a2d1bea 0x21b44ca88e1129a)) (q (w 0x173405a89930a72 0x173c6dd85cb0036 0x1d943f3803b0b86 0x2c442f40b3813e) (w 0x1f9c05988991d66 0x6c2e6809f0eca 0x170c2e78dbb0b96 0x2c455a409f8076))) (q (q (w 0x173c2e18dbb013e 0x3f9a059c5cb0036 0x17340598ab5092e 0x2ce2e585c3013e) (w 0x404402380751579 0x17342b387f10ede 0x27c2e78dbb0036 0x11e2e585c30076)) (q (w 0x2cc4398e4b10d9 0x173404f83bd008e 0x170c2e78dbb0b96 0x30bc05d40478076) (w 0x1bbc4228853070a 0x179481e86770f1e 0x1d94515879d0fce 0x5f4091881717a2)))) (q (q (q (w 0x20d44218839106e 0xec023884d0142 0x170c2e785cd1b76 0x472023c5cb0036) (w 0x1d616b86311662 0x181c1e7834f0531 0x16541c288e71abe 0x1d447989db12e6)) (q (w 0x27e08385850f1e 0xb4406a83cf12f9 0x27e45738ba70bbe 0x11c3778941013e) (w 0x1e7424884950916 0x1d943f38df50bca 0x27e2e5801b0de6 0x173447b80e3119d))) (q (q (w 0x1d44b140a18b9e 0x27c377895912ba 0x17946fa85850142 0x172c00d87650fce) (w 0x2ba03ac4950916 0x1bbc584807f80fe 0x27e00d88b3171e 0xb441788c791169)) (q (w 0x2ab46a6865b14ee 0x166c6fa838d0fd2 0x234404f88170142 0x6c2e785cd00ea) (w 0x125424580470b96 0x1bbc03f889e80eb 0x172c00d80751146 0x1d624a848b008e)))))) (q (q (q (q (q (w 0x21ec86f8ba710ed 0x6c245849500ea 0x2a7a03ac0470b96 0x1bcc445892b102e) (w 0x1dbc2e785cb0036 0x1bcc43385e90fe2 0x1d62e5801b00ea 0x942022c23b0089)) (q (w 0xaca03fce5b1686 0x130a04fc3a3050a 0x1d241e783cd04e6 0x40c4a040a18f4e) (w 0x2d6083873c8167 0x107205dc107032d 0x4ac0d640cf820e 0x38e2e481c281b7))) (q (q (w 0xc2079c78f0395 0x1940c0403184be 0x27e12f809e820f 0x55a084cf4109e9) (w 0x42bc4a0411d8172 0x1bcc54d854b1552 0xdc49b412b8222 0x24fc495888b128e)) (q (w 0x55e2e58aa8806f 0x5f65a5808505e5 0x4cc086814d0149 0x51c64a80f48267) (w 0x1744699810081eb 0x5362e985c50b96 0x1fe03f861d159d 0x60615482b106f5)))) (q (q (q (w 0x172c08086ed1261 0x6362e885c50ba6 0x4046878d5901e9 0x17142e985cb0ba2) (w 0x7b40488c4681eb 0x64e4da838e8323 0x33f400b8ef31255 0xf4416886ed0e2a)) (q (w 0x4da0cac3cd06fe 0xa7c7018ef30e36 0x24408f80b4832f 0x357c51e8a2104b2) (w 0x6544a381971256 0xb4416d82d506fe 0xcfc1e883cd015e 0x23c34286ed11aa))) (q (q (w 0x33e437c8f48811f 0x34b40e98d650556 0xf140ca40919e02 0x2bc04889470e3a) (w 0x1304347846f05a2 0x1b04315814b1cce 0x23c38787131e02 0x1dbc56e8b0f155a)) (q (w 0x1f9c3f587e90f4e 0x16414f85e70fe2 0x24624a86850dda 0x222c33280f5026d) (w 0x16142c5858d128e 0x1a140c6814d0122 0xa7c02c83c30326 0x40437486ed1f6a))))) (q (q (q (q (w 0x17142e985cb0ba2 0x19941af40918286 0xa7c02c83c30b0a 0x172c2e881010dda) (w 0x2d60a185c50ba6 0x1fc43d3876f011d 0x251a047c4950bce 0x534047858b016a)) (q (w 0x1641e18193031a 0x40437486ed053e 0x17142e985cb0ba2 0x1fc495408f8286) (w 0x1e9c55680af02e2 0x5c3f887e905a2 0x251c2c585e717ee 0x1bb402c829f1f6a))) (q (q (w 0x1fe31584950d0a 0x6e4168807d01b1 0x16346828bf7010a 0x2946ac888b048a) (w 0x1fc69686d51aca 0x1c3c389862b0c6a 0x64c24a8091011e 0x50c0c6814d0786)) (q (w 0x16414f8fb50dd2 0x172c2e881010dda 0x2ba03ec5c50ba6 0x23e6968d650ce2) (w 0x2ab41ea837f0e39 0x179c5fb87e905a2 0x125404789470b16 0x1c4c4a086c10c56)))) (q (q (q (w 0x23e02c874d0e1e 0x28f4445809f1255 0x1f4c05740919a0a 0x1dbc04880850372) (w 0x39e400b80918fe2 0x251c2c58685092a 0xb2c66f40178dda 0x132415781470186)) (q (w 0x3ea40d48319063a 0x25044da8e9505ae 0xd646b286e9002e 0xa7c0a6818d011e) (w 0x4043768fb500b2 0x17142e985cb0ba2 0x222c07f80f4813f 0x2bc094892b20ce))) (q (q (w 0x35940a3893f192a 0x1744080808f06b2 0x25042e285d30b96 0x39e205ac18d0f1e) (w 0x19bc39785850122 0xebc4a08495016a 0xd646b2809f0f1e 0xa7c03e8067011e)) (q (w 0x1bb40c6814d1f6a 0x174c2e585d10202 0x40437689350b8a 0x17142e985cb0ba2) (w 0x174408086ed1272 0x1f62e285d30b96 0x39046b28d0f127d 0x251c44584151676))))))) (q (q (q (q (q (q (w 0x13c42c5858d019e 0x179c2f4812d0b0a 0x1dac3b287c70fce 0x1ee407a40919272) (w 0x222c59d8d65013f 0x16142c5858d128e 0x1bb402c8fb5126a 0x172c2e88101053e)) (q (w 0x24fa05ac5c50ba6 0x3e9c04281b90fa6 0x397449540c39a0a 0x32540c88147031e) (w 0x222c04f80ff0822 0x2bc59d8d650186 0x3ed4048893911aa 0x1b8414f893500b2))) (q (q (w 0x179c3f48ae30dda 0x63403e8167016a 0x17142e98101029a 0x24628785d10b96) (w 0x1d3c0f380851e91 0x1ba400b8941136a 0x5e3768935053e 0x23c4da807f1259)) (q (w 0x5c09b835b0e26 0x179c3f38add0122 0xa7c49a8059016a 0x2bc37486ed1f6a) (w 0x5340c6807d02ce 0x17442e585d30202 0x2e9c7da40178b8a 0x174c2e585d10202)))) (q (q (q (w 0xba414f89410b8a 0x172c2e98101015e 0x125c42085c50ba2 0x5c24a89410916) (w 0x174408086ed031a 0xc1c2e285d30b96 0x174c2e585d10202 0x172c08080270b8a)) (q (w 0x5e2e885d30b8a 0x3da013c1030071 0x3da02cc089016e 0x4203ec32d0642) (w 0x152a006c009001a 0x13ec1374011802e 0xb3c00b8215164e 0x15fc593870e80ff))) (q (q (w 0x152044c26f016e 0x14dc0884055802e 0x1fa047c01700aa 0x246065828702ba) (w 0x10600b808f0081 0x32c15c863501ad 0x27e00b81d0811f 0x290c05ac0170221)) (q (w 0x152c21c80288187 0x5c00286f30a22 0x5c07685c3016a 0x5c09180570e12) (w 0x10404f85c3016a 0x1042e48017153e 0x2b447f81588053 0x640ba8005057a))))) (q (q (q (q (w 0x200c55480511262 0x5401680170de6 0x170c05a85c70b92 0x170c00b870906ca) (w 0x10429780c30052 0x5c04b8055013e 0x15dc593842a8053 0x30c00b8d030dae)) (q (w 0x3e4018402d8b86 0x1d3402382490992 0x5c06982d70482 0xc62e185cd0186) (w 0x3844a688d90175 0x1dbc3ac8cfd03de 0x2c45e887f10f4e 0x24aa020ca1b0246))) (q (q (w 0x161403f80478efa 0x24d41d9801d024a 0x377c0284057816e 0x10ac011405183ca) (w 0x15c0ac807f86be 0x222c0288aa902ba 0xa400b89371502 0x14606186f3126a)) (q (w 0x359202bc01901c5 0xa403a85ab003a 0x25e06185cd1262 0x24dc04b802d1ac9) (w 0x1bcc02b812300a2 0x1fa016c09f016a 0x5c0ae802d04be 0x2d437980570186)))) (q (q (q (w 0x174232402d813e 0x30c0148eaf1282 0x3245d3894080ff 0x77424584950492) (w 0x1042bf857303c2 0xcfc03e83290656 0x24ac03a838700fe 0x24dc54d81e50052)) (q (w 0x55c2e689310ace 0x1bcc02b8051005a 0x152c05b80b50246 0x3c44061809f0002) (w 0x18d448a407f802e 0x15fc0b980a506f2 0x22413780831d4a 0x5c78880c300fe))) (q (q (w 0x48c379805700a2 0x92a03fc09f016a 0x2840c5834f0696 0x1fc402e8bd10082) (w 0xe1c4a08465092a 0x30c014892b0062 0x24dc49c8f1103ca 0x359414b835f0ace)) (q (w 0x1734498802d02ae 0x2a6c02b812300a2 0x1bcc03f809f002e 0x3c04751402d816a) (w 0x5c16b80d30e9a 0x60437c40318186 0x1dbc0bb827d03de 0x12543f88bd1015e)))))) (q (q (q (q (q (w 0xb4018894108ca 0x24c403f835f1aca 0x15c49b80510b9a 0xa400b86f31e22) (w 0xb605a8123013e 0x2192020c5850045 0x9f430282c7028a 0x112c054801e80a3)) (q (w 0x7e2e1812100da 0xb400b80652075 0x1b6016811880bb 0xbc26685851b11) (w 0x3a94073402f80fa 0x9ac143842b0c6a 0x97c0148017005e 0xc22017c0c3016e))) (q (q (w 0x133428b807d1d5e 0x162c3f38d8915ba 0x10e40178aa902de 0x1bcc2a589371262) (w 0x405b8029002e 0x172405a802f8186 0x5c384805d00da 0x5c0ae808080fb)) (q (w 0x41c057407f8186 0x145c6c440898186 0x152c1848439012f 0x1fc554858b0112) (w 0x250423287e715ba 0xd7c49b89310062 0x2d401480170de6 0x17403e813d0b92)))) (q (q (q (w 0x21c00b870900da 0x3c42018c02d002e 0xc6018805d802e 0xb401885d50231) (w 0x4c54f402d804e 0x4e58885e50fe2 0x3f6c01a806314ad 0xf5c06e8013046a)) (q (w 0xb1402c80f707aa 0x158c27c850504de 0x18c430e842b01e6 0xd64000816d0c6a) (w 0x30c15e80b7034e 0x44409385d70dd6 0x11a009c029002e 0x3ac54f87090de6))) (q (q (w 0xa3401183af0b0a 0x242a018c11101ca 0x2aa46ef892b0252 0x5c0888a9f0de6) (w 0x4c0ac80310e12 0x30c01681110dd6 0x5c08888e5002e 0x2bbc2d580528027)) (q (w 0x3f2404780811d4a 0x1e3c0ae80e5051a 0x173400b802d0186 0x4432e83028063) (w 0x69c000862b136a 0xd4c03a40358c2a 0xb449880c30052 0xc4c43440478b9a))))) (q (q (q (q (w 0x2e540234053892e 0xd402988411aca 0xa454f86f31262 0x5c09381110186) (w 0xc40ab85cd005a 0x4444728013013e 0x4e00b8f11002e 0x34ec21c86f90af1)) (q (w 0xebc00888410b0a 0xa34802802314b2 0x24c4032878f02ba 0x25c18240318baa) (w 0xa4c09c84331282 0x24c406180290242 0xd600b81110de6 0x145c184813b1c81))) (q (q (w 0xd400884391b12 0x5bc2c587e715ba 0x24c46b280311552 0x1c24379802f126e) (w 0x175400b81110052 0xb406185cf00ca 0x4600b8f110026 0x24c444581351769)) (q (w 0x1bcc554854b0032 0x140888a9f0e12 0x5c2e485c7002a 0x3c4400885c3013e) (w 0x5c0888105002e 0x129c5d3400580aa 0x4600b8631018a 0x1d34008831d18ed)))) (q (q (q (w 0x342008c005018a 0x5a470d4013833e 0x3c00640098012 0x140218dbb0462) (w 0x2600b8008801b 0x24ac445858d0ef9 0x6c3798709126e 0x2dc757400f802e)) (q (w 0xa604f800506b6 0xb5c31884870e9d 0x2e4024829a805b 0x7604f801d0766) (w 0xbe00b8a430035 0x562018c01700d5 0x27c00b8029005a 0x28c02d8d82805b))) (q (q (w 0x187427a8b5f045e 0x155c0b6870d0c36 0xbec05b835b0002 0x404016801704be) (w 0xd600280af013e 0x377c3be8041128d 0x3fc07e804a8083 0x27c00280231ab2)) (q (w 0x27c37980408087 0xd40ac88e50e12 0xbc01880170036 0x5c788809f001e) (w 0x5c082801a8063 0x452018c1190062 0xb940518b7115be 0x2bc00b81f9001a)))))))) (q (q (q (q (q (w 0x30941188158801b 0xd604f8005002e 0xc401a800d001d 0x3600b8a9f015e) (w 0x96a007c1e71601 0x4f40cc89650056 0x2bc04f809b022e 0x92015c5d5000a)) (q (w 0x2c4406a88e5159a 0xb1438d8f5b009a 0x2c04984e702aa 0x89c04d8d831b8a) (w 0x187427a82d116be 0x60c2ab870d02da 0x2dc1ad80010052 0x2bc04f825f05f6))) (q (q (w 0x175400b801b000a 0x592012c02f001a 0x179465487e715ba 0x33458880d50312) (w 0x132460881330d82 0x7cc04d867501fa 0x96c06080bf010a 0xb8c3a7869b0306)) (q (w 0x3c1c1808b05ae 0x175400280af0c62 0xbc0068025027a 0x419c4a0400f813e) (w 0xe4498892b1116 0x10c37987090a96 0x5c00d80770242 0x34012813d0baa)))) (q (q (q (w 0xc6007809f005e 0x2aa449884f31281 0x35437987090a96 0x2bc08380170036) (w 0x342ea800f005e 0x28ac09540398062 0xc01c802b0083 0x27c01280170062)) (q (w 0x3c01780af020e 0x6c472800d0baa 0xba406f400f802e 0x3e007805c804b) (w 0xb1419785211669 0xf5c16f815905f6 0xd7401a8cf5025e 0xbc0078229030a))) (q (q (w 0x2bc04f8017001a 0x91c59a400d800a 0xae37f82a0801f 0xb34007c09d001d) (w 0x18741bf8acd05a2 0x2c44003813f021e 0x842978d7d0e1a 0xbec05b835b023a)) (q (w 0x3400b826f01b6 0x40401681e90216 0x1405780c3013e 0x57410a8160800f) (w 0x5f2010c09f0122 0x385c1bb817706fe 0x1c4c385833f02a2 0xb613e809f0216))))) (q (q (q (q (w 0x6bc078800f1695 0x385c78183771db2 0x13c19f870d02a2 0x14bc2f287f10f4e) (w 0x42c028861d005a 0x56413e86ff03d2 0x2c4404f8101002e 0x1405780070042)) (q (w 0xbe2007c00d0186 0x5c0a090b101d2 0x75a016c09f000a 0x5b2018c09f053a) (w 0xfc01680ef0e0e 0x9f40188141048e 0x14057809f02b2 0x2c8a016c017001a))) (q (q (w 0x3c677802d0146 0x1c0ac827d0dfe 0x3405780170202 0xc0a003c09f0186) (w 0x1bcc55484571de2 0xcc00580b30c56 0xa408e8d7d0e1a 0x9bc17d80b706b6)) (q (w 0x5c0888615013e 0x2bc00681070baa 0x2ab4853400b800a 0x2aa43f4888b1282) (w 0x179437980670a96 0x842e08b110066 0x60c083800b02b2 0x30c088809f000e)))) (q (q (q (w 0x1e00b800d015e 0x9bc0098d7d05f5 0x2e04f8005002e 0xe8c13e802b0201) (w 0x1c0058159015e 0x27c0618017001a 0x5641d18149033a 0x5c06180070016)) (q (w 0x17400680af013e 0x2dc061400781ba 0x1c006809f04da 0x27c057812902b2) (w 0xd400b800d000e 0x562005c0af000e 0x4a400582291b22 0x27c00b800d000e))) (q (q (w 0xc0a003c005015e 0x57a005c62b0de6 0xdc4a0400d9a82 0x1cc23d848b0de6) (w 0xb3c2be818704aa 0x42430e80c7017a 0x237400682d109ea 0x2c32d811b02ae)) (q (w 0x14bc2af80fd0e1a 0xbec05b802906b6 0x2bc12f802f0002 0x185400b801b0b9a) (w 0x7a408580050076 0x2e00385cf013e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1121525515335147634),(1,9298280538107340922913),(2,152),(3,1835226),(4,1040455772562423980),(5,69823731088883251902906465),(8,75264524660127114651615407),(10,2072801),(11,215),(12,15100780598),(13,14362820694),(14,1139542662623699101),(15,5050901892951276685731284028473458),(17,1139547609687761010),(18,1085497266796880017),(19,33),(20,136905372786869),(23,2031802),(26,119859720872093),(29,986390583445758096),(30,8855495628299160641650),(32,41875550224953372524962368262239289376),(33,1139547610425958557),(34,1121502421832638609),(43,123707943960630),(46,230),(47,986374640459890742),(52,123159665131616),(55,123709420904601),(56,9187564043224904753297),(65,102816485367922),(71,9335174024612539990130),(74,5050916748231932690344004375937168),(79,115),(85,6899870506970986455055),(87,174),(91,136905640812658),(97,248),(109,124257364779122),(110,1835104),(125,121510733349021),(126,136903761952921),(130,712737),(133,105563720744993),(136,1753174),(140,1294366),(148,106115422871725),(156,75264524642109967228846253),(162,842271545871089778),(167,76171514199766513923522731),(169,15101067378),(171,16913227900),(173,134705409843314),(177,557138911256875601145437061273),(181,626472924144799119783128162418),(188,1589839395724034140),(189,1069686582993754852333218693134),(191,72846451641947976275509362),(220,927820691699654671),(274,1139540462795399282),(354,115461405974642),(356,5111783787106199814656589785342066),(381,1121515066619011186),(382,542279700448223087761007190156),(383,9187564043224099520687),(504,927828394523099279),(559,842269349196734603),(562,12987016787981637378080),(599,13825138766),(655,111225787599529900205940815),(677,15705227370),(831,6457018031068129837110),(935,1085495065290580110),(938,76169447916704787734986908),(946,3383583),(951,3547423),(1076,10551893412126692392977),(1138,15033172055),(1202,1040428282691068039),(1301,1080987069696835665),(1314,2031830),(1359,14362591262),(1392,29319698112943135964528654),(1415,3481969),(1419,3383659),(1425,842269349196734606),(1426,309519165923789306371334471709),(1445,103915594293390),(1461,874060931337305936670510252112),(1512,29319698112917294823981078),(1544,1121530463808970968),(1579,792729753094414482),(1637,9298244509318174605513),(1714,12081004598),(1803,102816283992218),(1850,130303873360038),(1890,13356005721448725102634),(1906,15235186860),(1926,8080516174183870578843),(1928,1884374),(1930,1139513522210095258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2084367 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x27c33a82250049 0x22006c007015e 0x3416440099dca 0x3605782e1013e) (w 0x23c01185a701f9 0x2502007c09f000a 0x24ac445893f164a 0x3c0ab86f31262)) (q (w 0x24017801f001a 0x6c2e680af0016 0x42c002803b002e 0x2e00385cf013e) (w 0x2e005801700d1 0xbf40f1857f0589 0xc020822f00f6 0x157c07e801d01f6))) (q (q (w 0xbc00082fb0052 0x44c00385cd002e 0x239404f80050016 0x332a000c0170036) (w 0x161407d85e70916 0x1842c1858502f2 0x9a4360815b014e 0x196c73a8c1118ae)) (q (w 0x1a6c04a814f07e2 0x4e431882e30e9e 0x173c2e680af002e 0x27c001800702ae) (w 0xc00b80410086 0x10c2e780af003e 0x4004800b013e 0x3e01780070b9a)))) (q (q (q (w 0x16a42f380fd16d5 0x19fa009c0050b0a 0x77c0ed8b4b021a 0x17c32e84950026) (w 0x1bcc2a589311282 0x1411780af002e 0x3400385cd00f2 0xc00782e112ca)) (q (w 0x2bc00f80170036 0x27c02181570b9e 0x173400080090016 0x6c4728007005e) (w 0x1f9c0bd4001802e 0x21a404687650ede 0x402e4003892e 0xf40bf80108003))) (q (q (w 0x1734057809f002e 0xc4204009800e 0x5c08880038de6 0x3c340a28e168017) (w 0x117c59182e10132 0x1c057809f04fa 0x1417d8d64801b 0x3b140ab400f813e)) (q (w 0x36c0418f150bf6 0x2ac13b8d65013e 0x5dc3b78b1703de 0x11945e887f10fce) (w 0x3f40388941092a 0x152c006800f0a5e 0x1c00280af0de6 0x2c00480170222))))) (q (q (q (q (w 0x2b82005c0c30002 0x125c008c5150a36 0x4e09888410372 0x18ac0b5851f02ad) (w 0x36c05b835b0e1a 0x2c3c6b2809f000a 0x1c44a084650fd6 0x3c297855701fa)) (q (w 0x4c449f8013001a 0x173400280af0016 0x2400b8111000e 0x173425780c30002) (w 0x2a7c00b8111000e 0x239400b80070b9e 0x5c78880170222 0x440014001804e))) (q (q (w 0x37437989310372 0x11417f8a2b0232 0x1405780c306ba 0x44400385cf0b9a) (w 0x5c78880170002 0x600b8111020a 0x5c00d86f300ad 0x1d52001c001013e)) (q (w 0x2914037801906ba 0x5c00d80150de6 0xc0008005047e 0x27c0a980008007) (w 0xd40948162800f 0x400285c90b86 0x18007015e 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h23 h59 h84 h91 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z781,Z4161,Z781,Z781⟩,Z1778,(R Z2537 u97 97)⟩,⟨⟨(R Z296 u66 66),Z3939,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1053,(R (R Z1982 u47 47) u55 55),Z2804⟩,⟨⟨(R u65 Z452 65),Z4012,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R u98 Z2154 98),Z3085⟩,⟨⟨Z625,Z4081,Z625,Z625⟩,Z1501,(R u111 Z2317 111),Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,Z804,(R u98 Z1827 98),Z2636⟩,⟨⟨Z342,Z3956,Z342,Z342⟩,(R u18 Z1088 18),Z2029,(R Z2911 u128 128)⟩,⟨⟨Z518,(R Z4029 u23 23),Z518,Z518⟩,(R u82 Z1316 82),Z2200,Z3220⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1533,Z2359,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z3901 u91 91),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z823,Z1874,Z2700⟩,⟨⟨Z386,Z3973,Z386,Z386⟩,Z1158,Z2058,Z2965⟩,⟨⟨(R Z564 u91 91),(R Z4046 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1395,Z2247,Z3328⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,Z1552,Z2379,Z3670⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3919,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z912 82),(R u34 Z1917 34),Z2762⟩,⟨⟨(R u1 Z411 1),Z3993,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1211,Z2102,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z606,Z4063,Z606,Z606⟩,(R (R Z1442 u84 84) u91 91),Z2270,Z3456⟩,⟨⟨Z722,Z4145,Z722,Z722⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2456 u47 47) u64 64),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z4165,Z785,Z785⟩,Z1791,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z305,(R Z3943 u23 23),Z305,Z305⟩,Z1063,(R Z2007 u119 119),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,Z1268,(R u98 Z2161 98),Z3117⟩,⟨⟨Z631,Z4097,Z631,Z631⟩,Z1507,Z2331,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,Z809,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z352,Z3960,Z352,Z352⟩,(R u82 Z1103 82),Z2041,(R u59 Z2916 59)⟩,⟨⟨Z524,(R Z4033 u23 23),Z524,Z524⟩,(R u82 Z1325 82),(R u111 Z2209 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,Z1538,Z2364,Z3620⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3907,(R u1 Z205 1),(R u1 Z205 1)⟩,Z828,Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z393,Z3977,Z393,Z393⟩,(R Z1178 u119 119),Z2062,Z2992⟩,⟨⟨Z581,Z4050,Z581,Z581⟩,Z1404,Z2255,Z3339⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,Z1623,(R u127 (R u111 Z2418 111) 127),Z3686⟩⟩,⟨⟨⟨Z244,Z3924,Z244,Z244⟩,Z962,(R u98 Z1936 98),Z2782⟩,⟨⟨(R u1 Z423 1),Z3997,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R Z2116 u97 97),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z611,Z4068,Z611,Z611⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,(R u98 Z1735 98),(R (R Z2460 u47 47) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3830,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z789,Z1799,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z318,Z3947,Z318,Z318⟩,Z1070,Z2016,(R Z2885 u64 64)⟩,⟨⟨Z491,(R Z4020 u23 23),Z491,Z491⟩,(R Z1285 u91 91),(R u59 Z2173 59),(R Z3121 u123 123)⟩,⟨⟨Z637,Z4104,Z637,Z637⟩,Z1513,Z2339,Z3589⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,Z815,Z1850,Z2678⟩,⟨⟨Z362,(R Z3964 u91 91),Z362,Z362⟩,(R u82 Z1113 82),Z2047,Z2947⟩,⟨⟨Z531,(R Z4038 u91 91),Z531,Z531⟩,(R u82 Z1332 82),Z2224,(R Z3229 u128 128)⟩,⟨⟨Z667,Z4120,Z667,Z667⟩,Z1542,Z2369,Z3637⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3911,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1899 u97 97),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z399,(R Z3981 u23 23),Z399,Z399⟩,Z1182,Z2070,Z2998⟩,⟨⟨Z593,Z4055,Z593,Z593⟩,Z1412,Z2259,Z3380⟩,⟨⟨Z713,Z4136,Z713,Z713⟩,(R (R Z1631 u31 31) u64 64),(R u127 (R u111 Z2425 111) 127),Z3703⟩⟩,⟨⟨⟨Z276,Z3930,Z276,Z276⟩,(R u18 Z971 18),(R u98 Z1943 98),Z2789⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R u34 Z2128 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z615,Z4072,Z615,Z615⟩,Z1478,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4153,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u98 Z1740 98),(R u111 Z2465 111),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,Z793,(R u34 Z1810 34),(R u59 Z2608 59)⟩,⟨⟨Z332,Z3952,Z332,Z332⟩,(R u18 Z1077 18),Z2021,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4025 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1302 18),(R u59 Z2186 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1528,Z2344,Z3596⟩⟩,⟨⟨⟨Z172,Z3897,Z172,Z172⟩,Z819,Z1866,(R Z2695 u84 84)⟩,⟨⟨Z381,Z3969,Z381,Z381⟩,(R u82 Z1120 82),Z2054,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z547,(R Z4042 u91 91),Z547,Z547⟩,(R u59 Z1351 59),Z2233,Z3321⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1548,Z2375,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3915,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R Z900 u2 2) 18),Z1905,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z403,Z3985,Z403,Z403⟩,Z1199,Z2088,Z3007⟩,⟨⟨Z601,Z4059,Z601,Z601⟩,Z1433,Z2266,Z3439⟩,⟨⟨Z718,Z4140,Z718,Z718⟩,(R (R Z1656 u95 95) u128 128),Z2435,Z3733⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,(R Z1044 u23 23),(R u98 Z1950 98),Z2799⟩,⟨⟨(R u65 Z446 65),Z4008,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u84 84),(R u98 Z2145 98),(R u59 Z3074 59)⟩,⟨⟨Z619,Z4076,Z619,Z619⟩,(R (R Z1496 u95 95) u125 125),Z2307,Z3495⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1752,(R Z2487 u128 128),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3806,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z782,Z4162,Z782,Z782⟩,Z1780,(R Z2538 u97 97)⟩,⟨⟨(R Z298 u66 66),Z3940,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1057,(R (R Z1983 u47 47) u55 55),Z2805⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,Z1259,(R u98 Z2157 98),Z3111⟩,⟨⟨Z627,Z4083,Z627,Z627⟩,Z1502,(R Z2327 u125 125),Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z805,(R u98 Z1828 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z343,Z3957,Z343,Z343⟩,(R u18 Z1089 18),Z2031,Z2912⟩,⟨⟨Z519,(R Z4030 u23 23),Z519,Z519⟩,(R u82 Z1319 82),(R u111 Z2201 111),Z3221⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,Z1534,Z2361,Z3617⟩⟩,⟨⟨⟨Z194,Z3902,Z194,Z194⟩,Z825,Z1875,Z2710⟩,⟨⟨Z388,Z3974,Z388,Z388⟩,Z1161,Z2059,Z2966⟩,⟨⟨Z565,(R Z4047 u91 91),Z565,Z565⟩,Z1399,Z2252,Z3333⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,Z1606,(R u127 (R u111 Z2411 111) 127),Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3921,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z914 82),(R u34 Z1918 34),Z2767⟩,⟨⟨(R u1 Z415 1),Z3994,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,Z2106,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z607,Z4064,Z607,Z607⟩,(R (R Z1444 u84 84) u91 91),Z2271,Z3458⟩,⟨⟨Z723,Z4146,Z723,Z723⟩,(R u34 (R u1 Z1669 1) 34),(R Z2457 u47 47),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z786,Z4166,Z786,Z786⟩,Z1792,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z307,(R Z3944 u91 91),Z307,Z307⟩,Z1064,Z2011,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z483 u2 2),(R (R Z4017 u23 23) u91 91),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1271,(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1509,Z2332,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,Z811,(R u98 Z1839 98),Z2647⟩,⟨⟨Z353,Z3961,Z353,Z353⟩,(R u82 Z1107 82),Z2043,Z2922⟩,⟨⟨Z525,(R Z4034 u91 91),Z525,Z525⟩,(R u82 Z1328 82),(R u111 Z2214 111),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z658,Z4117,Z658,Z658⟩,Z1539,Z2365,Z3632⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3908,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R u1 Z836 1) 18),Z1886,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z395,Z3978,Z395,Z395⟩,(R (R Z1179 u95 95) u119 119),Z2063,Z2994⟩,⟨⟨Z586,Z4051,Z586,Z586⟩,Z1406,Z2256,Z3341⟩,⟨⟨Z706,Z4133,Z706,Z706⟩,(R (R Z1628 u31 31) u64 64),(R u127 (R u111 Z2420 111) 127),Z3688⟩⟩,⟨⟨⟨Z262,Z3925,Z262,Z262⟩,(R (R Z964 u84 84) u91 91),(R u98 Z1937 98),Z2783⟩,⟨⟨(R u1 Z424 1),Z3998,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,(R u34 Z2119 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R (R Z1470 u31 31) u61 61),(R Z2298 u47 47),Z3464⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4150,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u98 Z1736 98),(R Z2461 u64 64),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,Z790,(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z328,Z3949,Z328,Z328⟩,Z1072,Z2017,Z2897⟩,⟨⟨Z497,(R Z4022 u23 23),Z497,Z497⟩,Z1288,(R u59 Z2178 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z638,Z4105,Z638,Z638⟩,Z1515,Z2341,Z3591⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z816,Z1852,Z2679⟩,⟨⟨Z369,Z3965,Z369,Z369⟩,(R u82 Z1114 82),Z2051,Z2948⟩,⟨⟨Z539,(R Z4039 u91 91),Z539,Z539⟩,(R u82 Z1334 82),Z2228,Z3317⟩,⟨⟨Z668,Z4121,Z668,Z668⟩,Z1545,Z2370,Z3639⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3912,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z400,(R Z3982 u23 23),Z400,Z400⟩,Z1196,Z2076,Z3001⟩,⟨⟨Z594,Z4056,Z594,Z594⟩,Z1413,Z2261,Z3395⟩,⟨⟨Z715,Z4137,Z715,Z715⟩,Z1649,(R u127 (R u111 Z2427 111) 127),Z3704⟩⟩,⟨⟨⟨Z277,Z3931,Z277,Z277⟩,(R u18 Z981 18),(R u98 Z1944 98),Z2793⟩,⟨⟨(R u65 Z440 65),Z4005,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1230 u84 84),(R u34 Z2131 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z616,Z4073,Z616,Z616⟩,Z1490,(R u111 Z2303 111),Z3489⟩,⟨⟨(R u111 Z759 111),Z4154,(R u111 Z759 111),(R u111 Z759 111)⟩,(R u98 Z1742 98),(R u111 Z2466 111),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,Z795,(R u34 Z1813 34),Z2623⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,(R u18 Z1081 18),Z2025,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4026 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R u59 Z2190 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z646,Z4109,Z646,Z646⟩,Z1529,Z2345,Z3613⟩⟩,⟨⟨⟨Z176,Z3898,Z176,Z176⟩,Z820,Z1867,(R Z2696 u84 84)⟩,⟨⟨Z382,Z3970,Z382,Z382⟩,(R u82 Z1121 82),Z2055,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z559 u91 91),(R Z4043 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u59 Z1357 59),Z2236,Z3323⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,Z1549,Z2376,Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3916,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z902 82),(R u34 Z1906 34),Z2753⟩,⟨⟨Z404,Z3986,Z404,Z404⟩,Z1200,Z2093,Z3010⟩,⟨⟨Z603,Z4060,Z603,Z603⟩,Z1436,Z2267,Z3445⟩,⟨⟨Z719,Z4141,Z719,Z719⟩,(R (R Z1657 u95 95) u128 128),Z2446,Z3735⟩⟩,⟨⟨⟨Z288,Z3936,Z288,Z288⟩,(R Z1046 u23 23),Z1955,Z2800⟩,⟨⟨(R u65 Z447 65),Z4009,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R u98 Z2148 98),(R u59 Z3075 59)⟩,⟨⟨Z620,Z4077,Z620,Z620⟩,(R (R Z1497 u95 95) u125 125),Z2309,Z3496⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1763,Z2488,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z783,Z4163,Z783,Z783⟩,Z1782,(R Z2539 u97 97)⟩,⟨⟨Z300,Z3941,Z300,Z300⟩,Z1058,(R (R Z1984 u47 47) u55 55),Z2859⟩,⟨⟨Z462,Z4014,Z462,Z462⟩,Z1260,(R u98 Z2158 98),Z3112⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1503,Z2329,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z806,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z345,Z3958,Z345,Z345⟩,(R u18 Z1094 18),Z2034,(R u59 Z2914 59)⟩,⟨⟨Z520,(R Z4031 u23 23),Z520,Z520⟩,(R u82 Z1322 82),(R u111 Z2203 111),Z3222⟩,⟨⟨Z653,Z4114,Z653,Z653⟩,Z1535,Z2362,Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3903,(R u1 Z195 1),(R u1 Z195 1)⟩,Z826,Z1877,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z391,Z3975,Z391,Z391⟩,Z1167,Z2060,Z2978⟩,⟨⟨Z568,(R Z4048 u91 91),Z568,Z568⟩,Z1400,Z2253,Z3335⟩,⟨⟨Z701,Z4130,Z701,Z701⟩,Z1617,(R u127 (R u111 Z2414 111) 127),Z3682⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3922 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z1922 34),Z2768⟩,⟨⟨(R u1 Z420 1),Z3995,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,Z2109,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z608,Z4065,Z608,Z608⟩,Z1447,Z2275,Z3460⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,(R u34 Z1720 34),(R (R Z2458 u47 47) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z787,Z4167,Z787,Z787⟩,(R Z1794 u97 97),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z309,Z3945,Z309,Z309⟩,Z1065,Z2013,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z486,(R Z4018 u23 23),Z486,Z486⟩,Z1280,Z2166,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z633,Z4101,Z633,Z633⟩,Z1510,Z2333,Z3579⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,Z813,(R u98 Z1840 98),Z2665⟩,⟨⟨Z357,Z3962,Z357,Z357⟩,(R u82 Z1108 82),Z2044,(R u59 Z2928 59)⟩,⟨⟨Z529,(R Z4035 u91 91),Z529,Z529⟩,(R u82 Z1329 82),(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,Z1540,Z2367,Z3633⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3909,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z838 1) 18),Z1894,Z2733⟩,⟨⟨Z396,Z3979,Z396,Z396⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z2995⟩,⟨⟨Z588,Z4053,Z588,Z588⟩,Z1407,Z2257,Z3352⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,(R (R Z1629 u31 31) u64 64),(R u127 (R u111 Z2422 111) 127),Z3690⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3928,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z965 u84 84) u91 91),(R u98 Z1938 98),Z2787⟩,⟨⟨(R u1 Z426 1),Z3999,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1223,(R u34 Z2125 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z613,Z4070,Z613,Z613⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3465⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4151,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u98 Z1737 98),(R u111 Z2462 111),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,Z791,(R u34 Z1801 34),Z2594⟩,⟨⟨Z329,Z3950,Z329,Z329⟩,Z1074,Z2019,Z2898⟩,⟨⟨Z498,(R Z4023 u23 23),Z498,Z498⟩,(R u18 Z1290 18),(R u59 Z2180 59),Z3177⟩,⟨⟨Z639,Z4106,Z639,Z639⟩,Z1516,Z2342,Z3594⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3895,(R Z164 u2 2),(R Z164 u2 2)⟩,Z817,Z1854,Z2681⟩,⟨⟨Z375,Z3966,Z375,Z375⟩,(R u82 Z1115 82),Z2052,Z2958⟩,⟨⟨Z542,(R Z4040 u91 91),Z542,Z542⟩,Z1337,Z2229,Z3318⟩,⟨⟨Z669,Z4122,Z669,Z669⟩,Z1546,Z2371,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3913,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z401,(R Z3983 u91 91),Z401,Z401⟩,Z1197,Z2077,Z3003⟩,⟨⟨Z595,Z4057,Z595,Z595⟩,Z1418,Z2262,Z3417⟩,⟨⟨Z716,Z4138,Z716,Z716⟩,(R (R Z1654 u95 95) u128 128),(R u127 (R u111 Z2428 111) 127),Z3726⟩⟩,⟨⟨⟨Z281,Z3933,Z281,Z281⟩,(R u18 Z983 18),(R u98 Z1948 98),Z2794⟩,⟨⟨(R u65 Z441 65),Z4006,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1231 u84 84),(R u34 Z2132 34),(R u59 Z3042 59)⟩,⟨⟨Z617,Z4074,Z617,Z617⟩,(R Z1494 u95 95),(R u111 Z2304 111),Z3491⟩,⟨⟨(R u111 Z763 111),Z4155,(R u111 Z763 111),(R u111 Z763 111)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u111 Z2468 111),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z796,(R u34 Z1814 34),Z2624⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,(R u18 Z1083 18),Z2026,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z512,(R Z4027 u23 23),Z512,Z512⟩,(R u18 Z1305 18),(R u111 Z2197 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,Z1530,Z2354,Z3614⟩⟩,⟨⟨⟨Z185,Z3899,Z185,Z185⟩,Z821,Z1868,(R Z2697 u84 84)⟩,⟨⟨Z383,Z3971,Z383,Z383⟩,Z1126,Z2056,(R Z2962 u123 123)⟩,⟨⟨(R Z561 u91 91),(R Z4044 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,(R Z1362 u31 31),Z2241,Z3325⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,Z1550,Z2377,Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3917,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z903 82),(R u34 Z1910 34),Z2755⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,Z1202,Z2096,Z3016⟩,⟨⟨Z604,Z4061,Z604,Z604⟩,Z1439,Z2268,Z3451⟩,⟨⟨Z720,Z4142,Z720,Z720⟩,(R u34 (R u1 Z1663 1) 34),Z2450,Z3738⟩⟩,⟨⟨⟨Z289,Z3937,Z289,Z289⟩,Z1051,Z1958,Z2801⟩,⟨⟨(R u65 Z449 65),Z4010,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,(R u98 Z2151 98),(R u59 Z3079 59)⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,(R (R Z1499 u95 95) u125 125),(R u111 Z2313 111),Z3517⟩,⟨⟨Z779,Z4159,Z779,Z779⟩,Z1765,Z2512,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,Z4164,Z784,Z784⟩,Z1789,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z302,Z3942,Z302,Z302⟩,Z1059,(R u111 Z1993 111),Z2875⟩,⟨⟨Z471,Z4015,Z471,Z471⟩,Z1267,(R u98 Z2160 98),Z3113⟩,⟨⟨Z630,Z4095,Z630,Z630⟩,Z1504,Z2330,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z348,Z3959,Z348,Z348⟩,(R u18 Z1095 18),Z2040,(R u59 Z2915 59)⟩,⟨⟨Z522,(R Z4032 u23 23),Z522,Z522⟩,(R u82 Z1323 82),(R u111 Z2207 111),Z3223⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,Z1536,Z2363,Z3619⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3906,(R u1 Z201 1),(R u1 Z201 1)⟩,Z827,Z1881,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z392,Z3976,Z392,Z392⟩,(R (R Z1177 u95 95) u119 119),Z2061,Z2989⟩,⟨⟨Z575,(R Z4049 u91 91),Z575,Z575⟩,Z1401,Z2254,Z3337⟩,⟨⟨Z702,Z4131,Z702,Z702⟩,Z1620,(R u127 (R u111 Z2416 111) 127),Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3923 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,(R u98 Z1932 98),Z2781⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1217,(R Z2112 u97 97),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z610,Z4067,Z610,Z610⟩,Z1455,Z2276,Z3462⟩,⟨⟨Z726,Z4148,Z726,Z726⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2459 u47 47) u64 64),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,(R Z1795 u97 97),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z315,Z3946,Z315,Z315⟩,Z1069,Z2014,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z488,(R Z4019 u23 23),Z488,Z488⟩,(R Z1282 u91 91),Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z634,Z4103,Z634,Z634⟩,Z1512,Z2335,Z3582⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z814,(R u98 Z1841 98),Z2671⟩,⟨⟨Z361,(R Z3963 u23 23),Z361,Z361⟩,(R u82 Z1109 82),Z2045,Z2946⟩,⟨⟨Z530,(R Z4036 u91 91),Z530,Z530⟩,(R u82 Z1331 82),Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z666,Z4119,Z666,Z666⟩,Z1541,Z2368,Z3635⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3910,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z840 1) 18),Z1898,Z2736⟩,⟨⟨Z398,Z3980,Z398,Z398⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z2997⟩,⟨⟨Z592,Z4054,Z592,Z592⟩,Z1411,Z2258,Z3359⟩,⟨⟨Z710,Z4135,Z710,Z710⟩,(R (R Z1630 u31 31) u64 64),(R u127 (R u111 Z2424 111) 127),Z3697⟩⟩,⟨⟨⟨Z275,Z3929,Z275,Z275⟩,(R (R Z967 u84 84) u91 91),(R u98 Z1942 98),Z2788⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,(R u34 Z2126 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z614,Z4071,Z614,Z614⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4152,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u98 Z1739 98),(R u111 Z2463 111),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,Z792,(R u34 Z1802 34),(R u59 Z2602 59)⟩,⟨⟨Z330,Z3951,Z330,Z330⟩,Z1076,Z2020,Z2904⟩,⟨⟨(R Z506 u66 66),(R Z4024 u23 23),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1297 18),(R u59 Z2184 59),Z3197⟩,⟨⟨Z643,Z4107,Z643,Z643⟩,Z1527,Z2343,Z3595⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3896,(R Z165 u2 2),(R Z165 u2 2)⟩,Z818,Z1855,Z2690⟩,⟨⟨Z378,Z3967,Z378,Z378⟩,(R u82 Z1119 82),Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z543,(R Z4041 u91 91),Z543,Z543⟩,(R u59 Z1345 59),Z2230,Z3319⟩,⟨⟨Z670,Z4123,Z670,Z670⟩,Z1547,Z2374,Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3914,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1904 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z402,(R Z3984 u91 91),Z402,Z402⟩,Z1198,Z2083,Z3004⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,Z1432,Z2265,Z3434⟩,⟨⟨Z717,Z4139,Z717,Z717⟩,(R (R Z1655 u95 95) u128 128),(R u111 Z2430 111),Z3730⟩⟩,⟨⟨⟨Z283,Z3934,Z283,Z283⟩,Z1023,(R u98 Z1949 98),Z2795⟩,⟨⟨(R u65 Z443 65),Z4007,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u84 84),(R u34 Z2137 34),Z3071⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R (R Z1495 u95 95) u125 125),(R u111 Z2306 111),Z3493⟩,⟨⟨(R Z771 u95 95),Z4156,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1746,(R u111 Z2470 111),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,Z797,(R u98 Z1826 98),Z2630⟩,⟨⟨Z340,Z3955,Z340,Z340⟩,(R u18 Z1087 18),Z2028,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z513,(R Z4028 u23 23),Z513,Z513⟩,(R u18 Z1306 18),Z2198,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1532,Z2358,Z3615⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z3900 u23 23),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z822,Z1872,(R Z2699 u84 84)⟩,⟨⟨Z384,Z3972,Z384,Z384⟩,Z1156,Z2057,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z563 u91 91),(R Z4045 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1394,Z2242,Z3327⟩,⟨⟨Z692,Z4127,Z692,Z692⟩,Z1551,Z2378,Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3918,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z910 82),(R u34 Z1911 34),Z2761⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1210,Z2100,Z3017⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,(R (R Z1441 u84 84) u91 91),Z2269,Z3452⟩,⟨⟨Z721,Z4144,Z721,Z721⟩,(R u34 (R u1 Z1666 1) 34),Z2453,Z3739⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,Z1052,(R (R Z1979 u47 47) u55 55),Z2802⟩,⟨⟨(R u65 Z450 65),Z4011,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u98 Z2152 98),(R u59 Z3081 59)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1500,(R u111 Z2315 111),Z3521⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,Z1770,Z2525,Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
