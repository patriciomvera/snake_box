import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 819750800968704162) (lf 6241755211) (lf 1684408939645157430)) (node (node (lf 13758603405) (lf 14630559834) (lf 13758603405) (lf 13758603405)) (lf 1360112928808026126) (lf 1761367) (lf 3506479)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 68725987057693) (lf 3391851)) (node (lf 103914386137229) (lf 864795044384964764) (lf 68726792478765) (lf 133051376877596))) (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 8707854109071898132620) (lf 3195139)) (node (node (lf 14027202703) (lf 15705350250) (lf 14027202703) (lf 14027202703)) (lf 62126769446957) (lf 999917878962176150) (lf 3375425)) (node (lf 84628054252200188107194376) (lf 12282282134) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 131957436268718) (lf 15704342558))) (node (node (node (lf 13490004103) (lf 131954281152576) (lf 13490004103) (lf 13490004103)) (lf 129205167055019) (lf 63228026200147) (lf 3211543)) (node (node (lf 5570224147) (lf 16241361010) (lf 5570224147) (lf 5570224147)) (lf 16174686377) (lf 14564368537) (lf 3359055)) (node (lf 50029859676187) (lf 103916399583387) (lf 13208337187768711561254) (lf 10200834072)) (node (lf 352291) (lf 1646665) (lf 1085498367650955440) (lf 14630469667))) (node (node (node (lf 13624254603) (lf 1876046) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 1744981) (lf 3178789)) (node (lf 117108257235091) (lf 133602945163411) (lf 8191345281055680184474) (lf 3473755)) (node (lf 981870491076804746) (lf 68723839311925) (lf 1630361895557480490) (lf 10201563160)) (node (lf 1482921) (lf 50033081294923) (lf 1099011914909499570) (lf 105564793733166)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7315628109) (lf 1999064)) (node (node (lf 1171471) (lf 131956025983066) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 5839151127) (lf 3309875)) (node (lf 118207768879239) (lf 16443154581) (lf 121510666338460) (lf 3178861)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 110016824868412175078228012) (lf 11677319198))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 1504245711217672206) (lf 3326211)) (node (node (lf 14027071625) (lf 16242221170) (lf 14027071625) (lf 14027071625)) (lf 132503030849709) (lf 1777753) (lf 3522881)) (node (lf 119307280507017) (lf 35737953558553) (lf 860261) (lf 3449251)) (node (lf 53328528793625) (lf 1876173) (lf 1657386792527921200) (lf 11678277678))) (node (node (node (lf 13490266249) (lf 14362001475) (lf 13490266249) (lf 13490266249)) (lf 8633859947400709554314) (lf 120410953392339) (lf 3162395)) (node (lf 10403094675) (lf 32439284441139) (lf 51133398212635) (lf 3539279)) (node (lf 32437673615371) (lf 103366643826842) (lf 13282128667113555558440) (lf 102264782405656)) (node (lf 1400995) (lf 7047159881) (lf 7852679251) (lf 835619))) (node (node (node (lf 11476885643) (lf 16241279054) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 5973385237) (lf 3309861)) (node (lf 954862087250813074) (lf 8929061900174174208146) (lf 999919527894007962) (lf 3375457)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 131407411962059) (lf 100066027552796)) (node (lf 1876149) (lf 58829979607051) (lf 68727329415221) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 15906480331) (lf 1711436585663037532)) (node (node (lf 43432789794823) (lf 1876064) (lf 43432789794823) (lf 43432789794823)) (lf 1071953480082866342) (lf 119311441748167) (lf 3359035)) (node (lf 819738705199775878) (lf 3825655847) (lf 14967062742) (lf 3375473)) (node (lf 8117414157133615890572) (lf 12953551024) (lf 132507057627309) (lf 548894))) (node (node (node (lf 13355835527) (lf 12885540928) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 62128917192783) (lf 3547567)) (node (node (lf 936845489046913160) (lf 16107044966) (lf 936845489046913160) (lf 936845489046913160)) (lf 12953460911) (lf 53332287332377) (lf 3227973)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1908965) (lf 3391869)) (node (lf 53330676293661) (lf 47834058006599) (lf 132507192074449) (lf 12483584058))) (node (node (node (lf 2885787659) (lf 15704342595) (lf 2885787659) (lf 2885787659)) (lf 4094009387) (lf 133605361377491) (lf 3490077)) (node (lf 14161207443) (lf 102816619602099) (lf 1558295504352788506) (lf 3342675)) (node (lf 102814874558611) (lf 35738222026805) (lf 15638012073) (lf 117657945423896)) (node (lf 434211) (lf 13490512009) (lf 7718199347) (lf 16107044899))) (node (node (node (lf 1207006484530044938) (lf 14362124374) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 15906218125) (lf 16443416787) (lf 3309863)) (node (lf 17044108140551) (lf 3557187605) (lf 68725987057755) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 103916399665309) (lf 1071986469458690218) (lf 10469621788)) (node (lf 56628540203047) (lf 120410282221707) (lf 16443416757) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 12482887738) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 14027432077) (lf 1958111)) (node (node (lf 95667109314694) (lf 16241279072) (lf 95667109314694) (lf 95667109314694)) (lf 1450033) (lf 122609976631495) (lf 3522875)) (node (lf 48932092846103) (lf 100617327796375) (lf 1585320401323032608) (lf 3506545)) (node (lf 1288047087694594062) (lf 581699) (lf 1080994217999302828) (lf 786462))) (node (node (node (lf 7305658333200028598407) (lf 12885729344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 16174948557) (lf 3244301)) (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 119311441764505) (lf 3162439)) (node (lf 972865490711117960) (lf 1414163272302936090) (lf 7047274567) (lf 3539325)) (node (lf 12953329821) (lf 56630151012359) (lf 132506789224625) (lf 639011))) (node (node (node (lf 2885902347) (lf 14362001486) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 1089990970954121427) (lf 3440927)) (node (lf 7748434236364146507923) (lf 133603213615283) (lf 122610245066955) (lf 3211609)) (node (lf 120409073885339) (lf 68723570860085) (lf 58830516477995) (lf 15369175064)) (node (lf 1384611) (lf 15638143177) (lf 133605898215603) (lf 1015843))) (node (node (node (lf 95118293049483) (lf 131955757547606) (lf 95118293049483) (lf 95118293049483)) (lf 11142049619144025096206) (lf 16443482325) (lf 3309867)) (node (lf 47830836371475) (lf 7852204085) (lf 68725987057749) (lf 3178857)) (node (lf 103914386186389) (lf 864795044787683500) (lf 1941613) (lf 15369207836)) (node (lf 100617059377319) (lf 128656552321162) (lf 942135) (lf 102266795671606))))) (node (node (node (node (node (lf 286727) (lf 119858981978166) (lf 286727) (lf 286727)) (lf 783718705347707014) (lf 6241787981) (lf 16443580633)) (node (node (lf 13758734477) (lf 15369715802) (lf 13758734477) (lf 13758734477)) (lf 97318524510375) (lf 5973401683) (lf 3522863)) (node (lf 100615582834835) (lf 16443154611) (lf 121510733455517) (lf 3457387)) (node (lf 121506572181645) (lf 1581121) (lf 68727060930605) (lf 10469998620))) (node (node (node (lf 4764917767) (lf 15369453626) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 1504246261309063238) (lf 3227907)) (node (node (lf 14027071629) (lf 16107044965) (lf 14027071629) (lf 14027071629)) (lf 62126769446953) (lf 972895731106496662) (lf 3408193)) (node (lf 119307280507029) (lf 100617260679318) (lf 128658163130530) (lf 3252619)) (node (lf 35736342749213) (lf 1679561) (lf 1974385) (lf 16107044894))) (node (node (node (lf 92919001325703) (lf 133053792796736) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 63228026216531) (lf 3277079)) (node (lf 3422773267) (lf 16174817457) (lf 14564270233) (lf 3408207)) (node (lf 50031738724379) (lf 102816351084699) (lf 1908841) (lf 10939990040)) (node (lf 417827) (lf 4899528713) (lf 1085497268139327664) (lf 14631067738))) (node (node (node (lf 10403045515) (lf 835662) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 5973385299) (lf 3195173)) (node (lf 99516339658901) (lf 133603213598867) (lf 999920078253867162) (lf 3490139)) (node (lf 981886983818403986) (lf 35738221912093) (lf 131407546245347) (lf 10469228572)) (node (lf 1876137) (lf 58829174317131) (lf 133605831098546) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 12214648886) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 7315496973) (lf 16376463576)) (node (node (lf 25840603750411) (lf 133055537627226) (lf 25840603750411) (lf 25840603750411)) (lf 131403384971431) (lf 5839052823) (lf 3326259)) (node (lf 118209782161559) (lf 1098981675319574676) (lf 121510666272924) (lf 3244397)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 132507057873101) (lf 12214255646))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 1712209) (lf 3350935)) (node (node (lf 14027202721) (lf 1015909) (lf 14027202721) (lf 14027202721)) (lf 106114751783081) (lf 53332287348821) (lf 3547567)) (node (lf 119307817394325) (lf 35737953542169) (lf 893029) (lf 3187075)) (node (lf 53330676293663) (lf 1876181) (lf 1657386792527724592) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 14630469699) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 133605092925651) (lf 3244315)) (node (lf 12013707411) (lf 63225475784723) (lf 1558296054712647754) (lf 3211601)) (node (lf 50029859659787) (lf 103366643761306) (lf 16175145161) (lf 105563317338136)) (node (lf 1466531) (lf 14027399367) (lf 7852679219) (lf 1335398))) (node (node (node (lf 13624369291) (lf 1015886) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 7852433429) (lf 3326245)) (node (lf 954862087519248530) (lf 1482805) (lf 1810525) (lf 3408225)) (node (lf 51131384569883) (lf 106115557187765) (lf 131407411962027) (lf 102265050841116)) (node (lf 1026919682631073954) (lf 99739700883462732043010058) (lf 13724904574675183108148) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 12214829110) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 13758980237) (lf 1711436585663037500)) (node (node (lf 43433863667727) (lf 835680) (lf 43433863667727) (lf 43433863667727)) (lf 1071953480082866318) (lf 119311441748119) (lf 3391803)) (node (lf 963853893275631750) (lf 3825655831) (lf 53332555800657) (lf 3408241)) (node (lf 18144022454287) (lf 12953551008) (lf 1080994218402152652) (lf 639006))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 62128917192781) (lf 3383707)) (node (node (lf 936845490254889100) (lf 16241279078) (lf 936845490254889100) (lf 936845490254889100)) (lf 132504104607919) (lf 53332287234073) (lf 3260741)) (node (lf 972865490711134356) (lf 33539064422427) (lf 1941733) (lf 3416479)) (node (lf 53330676293657) (lf 56630151028807) (lf 132507192074417) (lf 12885426211))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 120410953375891) (lf 3522845)) (node (lf 12013756563) (lf 100617462112403) (lf 122610379350171) (lf 3359063)) (node (lf 120407060603027) (lf 35738222026797) (lf 1080992018976014504) (lf 119856968712216)) (node (lf 368681) (lf 14564335817) (lf 134706483716307) (lf 16107462768))) (node (node (node (lf 10537246859) (lf 15369683030) (lf 10537246859) (lf 10537246859)) (lf 8707709976289488486540) (lf 14832836821) (lf 3326247)) (node (lf 30238650343447) (lf 7852171315) (lf 53332555816989) (lf 3539297)) (node (lf 103914654638235) (lf 103916399599773) (lf 1071986469458493610) (lf 117658213859356)) (node (lf 56628003266567) (lf 129206375243915) (lf 1103514964915290292) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 15906611405) (lf 1949918)) (node (node (lf 11879440525) (lf 1015904) (lf 11879440525) (lf 11879440525)) (lf 35737416622125) (lf 122609976631447) (lf 3277117)) (node (lf 48932092846101) (lf 100617260679318) (lf 1585320401054597152) (lf 3539313)) (node (lf 1288047087694561294) (lf 614467) (lf 16175194347) (lf 827422))) (node (node (node (lf 1188989886728839174) (lf 15369502784) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 129205167038635) (lf 16174948553) (lf 3293453)) (node (node (lf 1812111379) (lf 15704490090) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 14564384969) (lf 3342663)) (node (lf 1269787) (lf 1414162721943142426) (lf 7047274535) (lf 3383707)) (node (lf 12953329817) (lf 98531217821732469624815622) (lf 1085498367919587536) (lf 1335374))) (node (node (node (lf 5033385995) (lf 14630469710) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 981902380739747986) (lf 3473695)) (node (lf 1220629) (lf 133602810945683) (lf 122610245066907) (lf 3277145)) (node (lf 120409073868947) (lf 68723570860077) (lf 1630362445917470794) (lf 10201382936)) (node (lf 1417379) (lf 14564270217) (lf 134156727894226) (lf 1335420))) (node (node (node (lf 112710479093899) (lf 133055269191766) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 14832803989) (lf 3359023)) (node (lf 30238650327047) (lf 4094074901) (lf 53332555767837) (lf 3211625)) (node (lf 121508719730843) (lf 864795044787683484) (lf 68727060930667) (lf 10469818396)) (node (lf 96218610196615) (lf 128657491845258) (lf 843863) (lf 105565330604086))))) (node (node (node (node (node (lf 548871) (lf 12214599734) (lf 548871) (lf 548871)) (lf 819747502366670982) (lf 7315529805) (lf 16376463576)) (node (node (lf 112711552966797) (lf 14630568026) (lf 112711552966797) (lf 112711552966797)) (lf 97318524477583) (lf 5973401671) (lf 3162419)) (node (lf 118207768879251) (lf 12685058197) (lf 121510733389981) (lf 3506539)) (node (lf 121508719730837) (lf 35738222010417) (lf 68726792233005) (lf 286750))) (node (node (node (lf 9597689991) (lf 12483084346) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 1504246261309063182) (lf 3260675)) (node (node (lf 14027202701) (lf 16108003440) (lf 14027202701) (lf 14027202701)) (lf 106114751783085) (lf 999917878962077846) (lf 3473729)) (node (lf 88520954929289) (lf 35737953558581) (lf 133056209641634) (lf 3277175)) (node (lf 53328528793629) (lf 1745097) (lf 62129722499121) (lf 16241279006))) (node (node (node (lf 11342651529) (lf 12885917760) (lf 11342651529) (lf 11342651529)) (lf 129205167022219) (lf 63228026183699) (lf 3424537)) (node (lf 5570453523) (lf 8855301943827497320616) (lf 977398781112287384) (lf 3457359)) (node (lf 32437673615379) (lf 846779546229620890) (lf 62129454243913) (lf 95667712540696)) (node (lf 811043) (lf 5973352521) (lf 1990771) (lf 786467))) (node (node (node (lf 11476787339) (lf 15704342606) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 7852433491) (lf 3227941)) (node (lf 117108525703317) (lf 6863008549520194945170) (lf 999920078253801626) (lf 3539291)) (node (lf 981886983818403978) (lf 68723839311917) (lf 131407546245291) (lf 10940022812)) (node (lf 1482925) (lf 58829979639883) (lf 2007157) (lf 11677581358)))) (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 14027432139) (lf 1900760)) (node (node (lf 43432789794827) (lf 14630748250) (lf 43432789794827) (lf 43432789794827)) (lf 131403384938639) (lf 12617969311018801217558) (lf 3178809)) (node (lf 118209782145171) (lf 1499191) (lf 121510263619740) (lf 3309933)) (node (lf 8117414157133615939724) (lf 1441187618644951072) (lf 132507057873069) (lf 12482723870))) (node (node (node (lf 10134610055) (lf 12483264570) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 53331750412365) (lf 3482023)) (node (node (lf 792721504878035080) (lf 1876092) (lf 792721504878035080) (lf 792721504878035080)) (lf 11879702697) (lf 53332287348809) (lf 3178821)) (node (lf 119307280490633) (lf 35737953443865) (lf 958565) (lf 3219847)) (node (lf 35736342732825) (lf 125358554317000) (lf 1657386792259289136) (lf 12215148598))) (node (node (node (lf 1138699) (lf 786499) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 118211795902611) (lf 3375389)) (node (lf 10403111059) (lf 63225878470707) (lf 1558296054712647706) (lf 3162451)) (node (lf 50031738740763) (lf 102816283967642) (lf 16175145129) (lf 10201096216)) (node (lf 1859747) (lf 14564270279) (lf 64329148424243) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 14564368595) (lf 3162407)) (node (lf 1237015) (lf 3825639475) (lf 53332555817045) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 131407411765419) (lf 105563585773596)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 16443662549) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 14832771277) (lf 1711436585662906428)) (node (node (lf 11745222795) (lf 15704342624) (lf 11745222795) (lf 11745222795)) (lf 1071953480082833550) (lf 122610110881991) (lf 3473723)) (node (lf 963870385950048390) (lf 3691405335) (lf 1585320401323098192) (lf 3457393)) (node (lf 17044242358287) (lf 106115489988768) (lf 1080994218402152620) (lf 14362001438))) (node (node (node (lf 13355901063) (lf 119859653066816) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 62128917192777) (lf 3178761)) (node (node (lf 936845490254889096) (lf 1015910) (lf 936845490254889096) (lf 936845490254889096)) (lf 16174686383) (lf 12691760790363645214744) (lf 3293509)) (node (lf 972861642219094152) (lf 1414163272303001642) (lf 2007269) (lf 3473789)) (node (lf 10805813401) (lf 56630687948871) (lf 132507057856721) (lf 12886237248))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 133605092909203) (lf 3359007)) (node (lf 14161240211) (lf 133602945179827) (lf 121510733439179) (lf 3539287)) (node (lf 102814874558603) (lf 35738222026781) (lf 1925227) (lf 10201333784)) (node (lf 434221) (lf 15638077641) (lf 134706483716275) (lf 16241279011))) (node (node (node (lf 11610988683) (lf 14362132566) (lf 11610988683) (lf 11610988683)) (lf 1433647) (lf 16443449557) (lf 3162411)) (node (lf 47830836387863) (lf 4094107701) (lf 68725718605909) (lf 3342691)) (node (lf 121506840682651) (lf 106115557138589) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 88858040197222780681601030) (lf 129207314768011) (lf 942183) (lf 133052584837166)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 14832738445) (lf 3162371)) (node (node (lf 14026924169) (lf 835685) (lf 14026924169) (lf 14026924169)) (lf 35737416622121) (lf 118211661586583) (lf 3326269)) (node (lf 84628054144109948558278664) (lf 12282380454) (lf 12986944727638820388896) (lf 3178869)) (node (lf 1288046537603203086) (lf 680003) (lf 16175194287) (lf 1875998))) (node (node (node (lf 10268778631) (lf 12885737536) (lf 10268778631) (lf 10268778631)) (lf 129204227498123) (lf 131955422757064) (lf 3424531)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 12953460905) (lf 119311441666201) (lf 3162443)) (node (lf 17044376608779) (lf 103916399648939) (lf 6913024071) (lf 85772107743256)) (node (lf 105563922071704) (lf 118210990497927) (lf 1085498367919587504) (lf 14362001443))) (node (node (node (lf 10403029131) (lf 786510) (lf 10403029131) (lf 10403029131)) (lf 7315234829) (lf 1089988771796639890) (lf 3490079)) (node (lf 29138736029715) (lf 102816619585683) (lf 122610245001371) (lf 3359067)) (node (lf 120409073868939) (lf 68723570860061) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 1482915) (lf 15638012041) (lf 134156727894194) (lf 100067235512366))) (node (node (node (lf 112711552835723) (lf 14362312790) (lf 112711552835723) (lf 112711552835723)) (lf 1360113478899417102) (lf 16443416725) (lf 3408175)) (node (lf 47830836371463) (lf 7852236853) (lf 68725987057741) (lf 3342697)) (node (lf 103914654638221) (lf 864795044787617948) (lf 62129722712141) (lf 128653330300956)) (node (lf 100616656707719) (lf 1679437) (lf 843831) (lf 12214362166))))) (node (node (node (node (node (lf 155659) (lf 12214640694) (lf 155659) (lf 155659)) (lf 1384489) (lf 5436448781) (lf 1999080)) (node (node (lf 918828892453707914) (lf 128657491050586) (lf 918828892453707914) (lf 918828892453707914)) (lf 131403519221927) (lf 5973401623) (lf 3277107)) (node (lf 100615582834823) (lf 16443220149) (lf 121510666338508) (lf 3539307)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 110016382146554406048989228) (lf 1335326))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 58827831877675) (lf 1504246261309030414) (lf 3293443)) (node (node (lf 11879587977) (lf 16241279077) (lf 11879587977) (lf 11879587977)) (lf 11879702701) (lf 999917328870719638) (lf 3506497)) (node (lf 119307817394327) (lf 35737953558569) (lf 827491) (lf 3342711)) (node (lf 35736342749209) (lf 1745101) (lf 1657386792527921232) (lf 1015838))) (node (node (node (lf 13490135177) (lf 639043) (lf 13490135177) (lf 13490135177)) (lf 6862972516324592599178) (lf 102158438002440724053245970) (lf 3522841)) (node (lf 82814444134824463330082835) (lf 1466419) (lf 1794139) (lf 3490127)) (node (lf 50029859659795) (lf 103366643826858) (lf 62129454243881) (lf 100065759117336)) (node (lf 1368227) (lf 7047094345) (lf 7852679267) (lf 1335392))) (node (node (node (lf 13624270987) (lf 16107044942) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 7852466261) (lf 3260709)) (node (lf 810733705035423890) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3318163)) (node (lf 981886983751221386) (lf 68723839311901) (lf 130307900334283) (lf 95667980976156)) (node (lf 1876141) (lf 50033081278475) (lf 68727329415253) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 14832738507) (lf 68726792364093)) (node (node (lf 25840603750407) (lf 827488) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 122610110882003) (lf 3211577)) (node (lf 118209782145159) (lf 3825655859) (lf 14967070935) (lf 3285391)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 130307900154029) (lf 12885426206))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 53331750412361) (lf 3514795)) (node (node (lf 936836692953890952) (lf 15704342630) (lf 936836692953890952) (lf 936836692953890952)) (lf 132503030849705) (lf 53332287348761) (lf 3195205)) (node (lf 720660063086346376) (lf 11511025036863824265240) (lf 1876195) (lf 3375485)) (node (lf 53328528777241) (lf 1630279) (lf 132507192107241) (lf 12482723875))) (node (node (node (lf 1006739467) (lf 835651) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 133605361361107) (lf 3391773)) (node (lf 12013723795) (lf 92487031301390908245950482) (lf 1558296054712582170) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 132506789159081) (lf 10201186328)) (node (lf 368675) (lf 15638012103) (lf 7718330451) (lf 15704809578))) (node (node (node (lf 7453250302387237781643) (lf 14362083414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 14832804051) (lf 3211559)) (node (lf 17044108140563) (lf 4094074931) (lf 53332555817037) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 1071986469458690250) (lf 10469531676)) (node (lf 56628003282983) (lf 129207314784459) (lf 16443662517) (lf 11677777966)))) (node (node (node (node (lf 89070240874630) (lf 12482797626) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 15906513101) (lf 1711436585126035516)) (node (node (lf 11745222791) (lf 16107044960) (lf 11745222791) (lf 11745222791)) (lf 1071952929991475342) (lf 122610110881943) (lf 3506491)) (node (lf 1253401) (lf 3691307031) (lf 1585320401323098144) (lf 3482023)) (node (lf 1288047087694594070) (lf 12953452704) (lf 1067481769849749676) (lf 14630469662))) (node (node (node (lf 13356032135) (lf 12885688384) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 12396716465226540220488) (lf 3293449)) (node (node (lf 936845490254872712) (lf 131957099724906) (lf 936845490254872712) (lf 936845490254872712)) (lf 12953460909) (lf 14564384981) (lf 3342661)) (node (lf 972865490711134344) (lf 1414163272303001626) (lf 7047274595) (lf 3506557)) (node (lf 106113677893785) (lf 47834057990151) (lf 132507057856689) (lf 1335363))) (node (node (node (lf 5033287691) (lf 1015875) (lf 5033287691) (lf 5033287691)) (lf 3288702989) (lf 133605361344659) (lf 3408159)) (node (lf 14161436819) (lf 102816485367955) (lf 121510733373595) (lf 3178841)) (node (lf 120407060603019) (lf 68723839311931) (lf 59930564976683) (lf 10201374744)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 134706483585203) (lf 16241680498))) (node (node (node (lf 13758472331) (lf 128657222615126) (lf 13758472331) (lf 13758472331)) (lf 26941189349391) (lf 14564368533) (lf 3244331)) (node (lf 30238650327059) (lf 3825639445) (lf 68725718605853) (lf 3359079)) (node (lf 86322065875085) (lf 106115557073053) (lf 1071985919098699946) (lf 10469769244)) (node (lf 88859811120682653817520134) (lf 119860459298954) (lf 942167) (lf 11677958190)))) (node (node (node (node (lf 4764852231) (lf 12483035194) (lf 4764852231) (lf 4764852231)) (lf 1044931881915957384) (lf 15906480269) (lf 3187075)) (node (node (lf 14027071631) (lf 1876070) (lf 14027071631) (lf 14027071631)) (lf 62126769446959) (lf 999917878962176198) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 12282380438) (lf 1859683) (lf 3309941)) (node (lf 1318945) (lf 811075) (lf 16040943791) (lf 835614))) (node (node (node (lf 11342520455) (lf 128655746220096) (lf 11342520455) (lf 11342520455)) (lf 102816082649227) (lf 1728595) (lf 3162391)) (node (node (lf 3422740499) (lf 16107143280) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 14564384921) (lf 3342667)) (node (lf 32437673631771) (lf 103916399648923) (lf 6912794663) (lf 10200793112)) (node (lf 319523) (lf 13423403142) (lf 1085498367919390896) (lf 14362632278))) (node (node (node (lf 11476770955) (lf 827470) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 1089990970819895442) (lf 3522847)) (node (lf 86321931657363) (lf 133603213631667) (lf 999920078253867210) (lf 3391835)) (node (lf 837755303000948874) (lf 35738221977629) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 1417385) (lf 1663051) (lf 134156727763122) (lf 102266258800686))) (node (node (node (lf 11611119757) (lf 14630518874) (lf 11611119757) (lf 11611119757)) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3457327)) (node (lf 47832447049751) (lf 12685058227) (lf 53332555702301) (lf 3359083)) (node (lf 121508719763613) (lf 851282596235411612) (lf 68726792478797) (lf 131951865233436)) (node (lf 100617059360903) (lf 5436448843) (lf 712759) (lf 12214452278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb2461c4310845 0x1cec37b48c587a6 0x231e39d86548def 0x232e0cb88c98d42) (w 0x65a466c73b0d41 0x18c435448cf829a 0xe3431786a68d53 0x4ec1a448d18cba)) (q (w 0x23560a6881e91a7 0x19ea25ec4bd0759 0x6ac28d48d78e76 0x236e46386e891b3) (w 0x1cec34848dd8336 0x19ea470c6e911bf 0x103446248cd919a 0x239639d871091c7))) (q (q (w 0x197a473c4210759 0x1c8c38548e98c62 0x16261d085890d62 0xd2a358c241052d) (w 0x66413e813b0442 0x23ae31986550cf6 0x41c476c1ff0641 0x23c646b871091df)) (q (w 0x196a479c29f0719 0xc7a47ac67f0e2e 0x7b419148f781da 0x23ee08484a491f3) (w 0x6ac47ec14d0331 0x2406114827c91ff 0x240e0e582e3002d 0xb3c330872b0d09)))) (q (q (q (w 0xa4025468583ae 0x241e0338572920b 0x23d40cc49098526 0x24361a788d29217) (w 0x243e0d480f30335 0xcd4488c8df0d41 0x244e0d583570712 0x66a48ac4bf0c19)) (q (w 0x1baa48bc38b1192 0x146448cc7310e66 0x24763df80169237 0x1a9c48fc6f10ddd) (w 0x1b12491c5191243 0x1bc436346c58e2e 0x109c492c6810d8f 0x24a646d8518924f))) (q (q (w 0x24ae39887330d45 0x1ba4496c73b0db9 0x24c63178696925f 0x195c499c7330d25) (w 0x24c649886e2926b 0x1cba3e1c7c3002d 0x1f6c00b4937925a 0x1ed63da80169273)) (q (w 0x5a3e3c7c7002d 0x99c1bf47b18f62 0x1ada49dc393072e 0x24f633583a10c56) (w 0x127a25ec4b90979 0x18b433f493f88a2 0x2506352827f0cff 0x19ee319867b04fd))))) (q (q (q (q (w 0x58e0b2801102c5 0x1b4a0b2c2c7066d 0x239432a46d38e76 0x250e06681148cab) (w 0x5a4a2c5ff0ff5 0x18c434147ad8f5a 0x251e11a82928d07 0x204a4a4c2a50729)) (q (w 0x1b4c374494b8bfe 0x253639987308da7 0x1822317c62f0cb9 0x85c0f5465d897e) (w 0x1a3c3968662929f 0xa940f5495183ae 0x21cc3df81ea92a7 0x255635683a08f7f))) (q (q (w 0x1f6e45687db03d5 0x18ae0eb862b0cd5 0x19ae1d082f70d6e 0x254a4abc063052d) (w 0x97c1a349538556 0x253a4acc36d0722 0x182430685350bde 0x1a41a3494f838e)) (q (w 0x235c374495b8692 0x257e490838a92bb 0x210a4b0c2410ae5 0xe424b1c8330bee) (w 0x25041c549658566 0x25a639d86c092cf 0x25b6213896b8dd2 0x196a4b7c7330dbd)))) (q (q (q (w 0x25ce21389718d8a 0xc724bac2b90729 0x3aa4bbc1c70396 0x616182847b030a) (w 0xc7223dc9730335 0x254c143897385fe 0x58c037495392ee 0xd5c1aa878292ef)) (q (w 0x1e041aa882a92f3 0x2346468819a92f7 0xd2a4a8c951065d 0x255e30c823f12ae) (w 0x5a4bec7a9002d 0xc0407547bb8f76 0x2606282818892ff 0x260e3bb814110fd))) (q (q (w 0x261629785350bb5 0x261e13f88f50335 0x12e44c4c44d0941 0x80e0e382028973) (w 0x262e0fc82ab0529 0x26362fd85f510f5 0x20943cf813f0ef5 0xdac1688346931f)) (q (w 0x14c429a86069323 0x40c16e831e9327 0xf4c1ec85c0932b 0x26663168714932f) (w 0x1ddc44d84f710fd 0x98413785729337 0x14cc20b8598933b 0x268639d86fe933f)))))) (q (q (q (q (q (w 0x268e1ae82290671 0x2b24d2c8f10b51 0xe224d3c05f00ca 0x7c444249a99256) (w 0x16fc45e49ab9006 0x14cc2cb49ad8856 0x26be48883368b2f 0x19844d8c72b0c39)) (q (w 0x8ac4d9c1d70012 0x8a41404225844a 0x9f4466838a936b 0xc6e163831a936f) (w 0x187630f861d0011 0x1c4a30fc6ff0abd 0x18cc30f46ff929a 0x26e62f286128c3f))) (q (q (w 0x19f24ddc25f0495 0xce2349c6930e66 0x71c10049119222 0x26f61bf83908403) (w 0x1492318c6310d31 0x1cba292c1cd0a5e 0x1ac2bb469991be 0x19c2bb49bf80d2)) (q (w 0x239436049c180ca 0x1c5431686a48d83 0x1c56044827c8c5b 0x1c0a472c9a504f9) (w 0x99c14949a58e2e 0xb3419b49c384c2 0x1c063998700859b 0x1b32478c8f104f9)))) (q (q (q (w 0x1af2366c6ad0e56 0xfac35686bd8e56 0x15ec30b43eb8742 0x271e22884e8938b) (w 0x129a4e4c57b0b55 0xeb24e5c033006e 0x179430249cd88e6 0x150c30649cf8a86)) (q (w 0x274e10d860c93a3 0x185a3a1c743002d 0x1ab2319c6330e5e 0x1ab61d080091362) (w 0x5a4d8c59f0a45 0xb7c19141d983b2 0x275e16f834c93ab 0x75a4ecc36d0695))) (q (q (w 0x99c1c9493d927a 0x14bc29149db872e 0x78c02483ac8a47 0x257e4af85168093) (w 0x142628483a70a15 0xc7a285c6f10e31 0x114425049dd85be 0x23ee25e88fa93bf)) (q (w 0x138c4f0c4790bb5 0x26bc1c549e3889e 0x129c1e684a0935f 0x105420e80b093cb) (w 0x27a6158829293cf 0x27ae086810f002d 0x65c4f6c8db0a2d 0x137c09d84eb13df))))) (q (q (q (q (w 0x27c6228850f138e 0x27ce274840f09c5 0x178a4fac0f5032d 0xb4c18f49f785be) (w 0x27ee399865693f3 0x27f61f083e70d59 0xfe24ffc9350671 0x280627184df00d6)) (q (w 0x1b72501c3670711 0x156a319c4cb0c66 0xf440254a058af6 0x6dc1c94a078056) (w 0x282e1ab88129413 0x233c4fdc9fb0dbd 0x133a506c14d099e 0x1b82507c3e50282))) (q (q (w 0xeb2381c7030e2e 0xc1c1a347178b22 0x236c28d4a118606 0x65a50ac1991427) (w 0x940254a17827e 0x133a012c0b70166 0x24bc28b4a1989e2 0x1bba50ec4cd1437)) (q (w 0x10d42d3450b8a16 0x25ac21146ef8a8a 0x1f82510c51b143f 0x284c0cb4a238586) (w 0x17b425b8608944b 0x28a621885a6944f 0x1f72515c1a90f11 0x9144eb4a2d8bfa)))) (q (q (q (w 0x28c62fd87e6945f 0x28c2519c2130405 0x1fba51ac7ef144e 0x1bac28b4a379462) (w 0x28ee1df84a29473 0xc8251ec5ed0bb5 0xdbc5044a3f83fa 0x1ade35b83a09483)) (q (w 0xe24521c92b0c2d 0x1462522c3570366 0x9144814a478856 0x292e1df849e9493) (w 0x280a46dc8db032d 0xe5a526c6f30d52 0xd42504a4f8376 0x293428b4a51893e))) (q (q (w 0x294e1ae8336949b 0x29562d3850b0a29 0x295e39987310c2d 0x150c52cc4a90c19) (w 0x10c42d3851514b7 0x29445254a5d8fca 0x297e51687ee9497 0x1e240d4814d1449)) (q (w 0x12a425f80ed0e8a 0x29863ef849f094e 0xefc01b80350641 0x298e21885aa806b) (w 0x1ccc375871314b9 0x29762f286110e62 0x2952532c7f70bb6 0x182430384a90a86))))))) (q (q (q (q (q (q (w 0x17543f2843114cf 0x162c3f9857914ca 0x28d41d687f709e2 0x29742ef4a658fda) (w 0x1fcc2bc84f114ca 0x28d41d687f70b16 0xcc1014a5d8fda 0x1faa532c31d063e)) (q (w 0x143c5184a5d94ba 0x29743f484df14d3 0xeb43f7841b0822 0x299a51ac7ed146a) (w 0x12a428a4a5d8bae 0x1ccc18e894f0dd6 0x17742f286110e62 0x158c3f2843114ba))) (q (q (w 0x158e3f98a350af2 0x1334398c92f0a31 0x1e2252ec14d0356 0x158c30d4a678356) (w 0x163c3fb84f114be 0xeb42258a308ac7 0x28d43f6856314bf 0x297a2b1c7eb0fde)) (q (w 0x28d43f685630b16 0x114451845638fde 0x1fbc51a85630fd2 0x18242eb831e8ac7) (w 0x1f9c3ee849b091e 0x1fbc51a85fb0bfa 0xe543f045638ac6 0xc7a51ac19f0356)))) (q (q (q (w 0xb542ee4a5f81a2 0xd45304a6b8bde 0x178c3f78a2d05be 0x28b63f987e50862) (w 0x1e22536c14d0f11 0x3b409d8a2b144a 0x5c53084a7145e 0x1d1425487a9077e)) (q (w 0x17f43ee8a4b097e 0x43c1904a2b8fde 0x28ac537c9cb14c3 0x10c43f785fd0fba) (w 0x1f7a515c7f30fca 0xd340d48a25029a 0x3b406780cd0f12 0x28ac00683bf094e))) (q (q (w 0x10c425484bf0e8a 0x1fcc2b587e51496 0x27c2515c61b145a 0xefc253878901da) (w 0x1f745378a4b0952 0x1d140d787ef0bfa 0x14143b38a4b097e 0x28ac3f483ef09be)) (q (w 0x27c63f587ed075a 0xc7a515c14d0675 0x53419d8a2d858e 0x1fa43c489dd0fbe) (w 0x1fbc2fe87dd0a1e 0xdc1904a718442 0x145425484a3077e 0x29c4348873b0dd2))))) (q (q (q (q (w 0x13c43f785fd0fba 0x1a4628787e90fd6 0x1754538c94f0639 0x125c4f58609047a) (w 0x1ea42b785730d22 0x1f9421886190ac6 0x17f43ee87f30fd6 0xebc25146918fde)) (q (w 0x1b0c28a88c30952 0x1b7c39d87330dd2 0x1f7c0a684cf0dba 0xf7c1f989eb13ba) (w 0x1e243d484f10d22 0x1f94218850f0fd2 0x17f43ee87f30fd6 0xeb44f887f70fde))) (q (q (w 0x15ac2f146918fda 0x1a463488a368dbb 0x185236fc2170aa5 0xb542ef473b8bca) (w 0x1b7c19049f18bde 0x29d60a684ce94e7 0x137a35ac6b50741 0x10e42df4a7787de)) (q (w 0x29ee2cd861a94f3 0x16fc2a682bb03d5 0x29f63f687a90b76 0x1aac076865f0335) (w 0x27c421c8a7c8cbf 0x166c3f785fd0fba 0x1fb42b183ad0d22 0x29f612f85be8d23)))) (q (q (q (w 0x146a366c6cd0741 0x12dc525496d92da 0x288e0d58a2294ff 0x28da371c6f10dc5) (w 0x13a2540c69114fe 0x289c3484a8382ba 0x131c2888a808d23 0x29a43f446918d22)) (q (w 0x1a463f78a810d22 0x15c42b7806d07ed 0x27ac11e8a7094d3 0x1ea42fe87dd063e) (w 0xca41c647a98fde 0xc7c019831c93d7 0x23e607688f894e3 0x25fa482c2151209))) (q (q (w 0x734291497f8196 0xba60e582e88a47 0xb9a2f9c5350be5 0x72412342e78396) (w 0x92e0e4824a848f 0x812124c1c90491 0x72c1724205838e 0x154e298855285cb)) (q (w 0x164a2ccc5330b31 0x14cc2ca45938a66 0x271e28789c68b2b 0x26c24ddc1c91375) (w 0x70411749b1839a 0xeee1cc83ba845f 0x8c21f6c39b07d9 0x14a42a442318382)))))) (q (q (q (q (q (w 0x17ae29685ea8a93 0x7d2167c1c3059d 0x14ac2c341f5837e 0x111e1ce84468b0f) (w 0x7da116c1c10459 0x71429041f7837e 0x12e608284b8838b 0x1a12290c107147d)) (q (w 0x70411246858386 0x27f61cd89fc844b 0x22313c6270011 0x188400446298c52) (w 0x188e31180088c43 0x31a004c6250011 0x19840eb40c78c7a 0x18f633181d68c4b))) (q (q (w 0x75a330c66503ad 0x19a40eb46638cce 0x199635783a083af 0x18021d0c6b30741) (w 0x1c9c30046678e4a 0x193e399864e8c03 0x31a322c7290c89 0x1bc432840c78e52)) (q (w 0x191e35586468ca3 0x1ae2329c6ab0ca5 0x1cac31f46698e56 0x192639586488c7f) (w 0x19d2336c72b0cd9 0x1cb431046758e56 0x18f6396863c8c43 0x188a332c72d0cc9)))) (q (q (q (w 0x1c8c33046238e46 0x2638780088cc3 0xe82331c70f0cc5 0x1b9c31b43a18e1e) (w 0x18ee373863a8c6f 0x1ad2313c6e70c4d 0x1a7c33946ab8dce 0x1a2e34f868a8ce7)) (q (w 0x18a234ec69f0d39 0x71c00b46298d3e 0x7760ee8016838f 0x5a0e6c1cd002d) (w 0x72c00b41c98392 0x76e0ed80168397 0x5a34fc7b7002d 0x1f2c00b46af8f0e))) (q (q (w 0x1ad63eb80168d67 0x5a35cc7d3002d 0x1f3c00b46e78eca 0x3e00781ea802f) (w 0x7aa009c01303d5 0xe7c0e24015802a 0x14bc4d841c58a4e 0x1bc64b786c283d7)) (q (w 0x294a387c933066d 0x1a6430947238286 0x1c9e01482028e4b 0x1ca6009800f0395) (w 0x922395c41b0b7d 0x984124472d80d2 0x3541a687338692 0x243426647658022))))) (q (q (q (q (w 0xccc2af47878c2a 0x1f2e31685aa8f6f 0xc823e7c9fb0331 0x11bc4f047d383da) (w 0x177423885e28faf 0x26c64b88198921b 0xd9431549e18852 0x185c49b84ce947f)) (q (w 0x294e1ae84f70286 0xec61db83b10d59 0x2a061ab862d0715 0x116a542c4f7141d) (w 0x35c22d4a8781a2 0x2a2e28f85e29513 0x184a3e5c7cb0715 0x3c4be4a8d8dfe))) (q (q (w 0x177a547c013002a 0x2a4e1638a91887e 0x2a2e163843f1515 0x2a56086810f12f9) (w 0x275a54bc2130639 0x1852399c2df0e66 0x11144fe4a99929a 0x2a7635483889537)) (q (w 0x18ca54cca990cad 0x1332319c57b07ca 0x1b142144a9f93f6 0x169c36084229543) (w 0x2a8e2bc856e8d83 0x1292552c2650b31 0xbc0e34aa781da 0x2aae16388f69553)))) (q (q (q (w 0x1c362c386ab0e19 0x25343094aad84b6 0xae41b68394955f 0x2ace2bd85a69563) (w 0x137a55ac13b032d 0x10fc2504ab787be 0x2aee2f286089573 0x2af60a084f70999)) (q (w 0x129a55fc0d714bd 0x1fb45474ac18062 0x1b363668446951f 0x10fc561c3e50995) (w 0x2b1e48f8514958b 0x186a564c1930f11 0x25343084acb891e 0x2b3e2bd8610959b))) (q (q (w 0x129424f80d108bd 0x1c2e385858695a3 0x1332569c3030691 0xf542de4ad5887e) (w 0x29b43ef4ad78b7e 0x2b6e08584a495b3 0x2b7620184010845 0x15ba51aca350f11)) (q (w 0x4a56fc58b07de 0x15c1f64ae186ea 0x156a02bc4270846 0x1bf2571c4090802) (w 0x246428b46fd8c56 0x145a573c61515cb 0x2a743794ae99242 0x55c4e34a9d86ae)))))))) (q (q (q (q (q (q (q (w 0x5741fa84e495d7 0x2bbe4bf813495db 0x2bc604483df0849 0x65a579c5e50bb9) (w 0x5541a54af59252 0x1d9257cc24515ef 0x8ec1a5476581ae 0xb7c18e4afb86da)) (q (w 0x147e28f8af295fb 0x1c8254fca9f032d 0x140c1d64af38c56 0xb0c1cb4aff8a0a) (w 0x15dc20d8aa49603 0x17943034aa58ade 0x198433b822e9607 0x15c35e8954960b))) (q (q (w 0x2c261de84a4960f 0xd7428c89190c2d 0x12a43044b0b8a02 0x2c3e2a583ac961b) (w 0x2c4625d84b70759 0x2c4e26184c10759 0x231258ac5f50fdd 0x1832462c473082a)) (q (w 0x2aec30a4b178a96 0x17cc3044b1986ae 0x2c760dc83929637 0xe2a58fc3570711) (w 0x2adc5104b2186ae 0x143c25483af0922 0x2a8e1ef8aa2956f 0x2c8e24f83af1185)))) (q (q (q (w 0x266430889cf0b4d 0x273e375894d0dda 0xd22592c5f10c11 0x17ca593c37105a2) (w 0x11409b4b29860e 0x2a0654085ac9657 0x2cb62a981e10be5 0x2812597c551151d)) (q (w 0x110454d4b319342 0x2a6e1ab895e8883 0x1fd2599c92f099d 0x166c5394b15962a) (w 0x1f9c3ee84931596 0x1fb43f785fb0bfa 0x181a539c3d90d22 0x1a44249831f0bae))) (q (q (w 0x1f9c2fe87dd0976 0x2c5453987ef0bf6 0x27c411e8b2e94e7 0x2cbe24d8a950d22) (w 0x2cd634883cf0945 0x2cbc59a85d9063d 0x10ac2df45d98c36 0x1f7c5178a94965f)) (q (w 0x10fc09d814d166a 0x1f8259ac4cb099e 0x67c0d587e1872e 0x1bac2d685190532) (w 0x2cd4370896f1332 0x127a59ac5430f12 0x2cd259bc691079e 0x288c53c4b358862))))) (q (q (q (q (w 0x17bc3044a238a32 0x15bc2ec85729673 0x2cd659a85d987be 0x10ac59dc2bb0b7d) (w 0x25bc3758a22967b 0x176459fc4cb1447 0x112c1d68b3d0f12 0x152c5478691087e)) (q (w 0x1fb459a87f30a9a 0x28d428c45d99672 0x9ac1378431139e 0xe8c2a585990fe6) (w 0x13c42ec85790ac6 0x1fbc2fe87dd0fee 0x67c53387e08bb3 0x1bac2d685190532))) (q (q (w 0x1a46370896f1332 0x1f7416f87a913ad 0x4ec56c87ef0bfa 0x2cdc21f8691099a) (w 0x18642cd87f30862 0x1fdc2788a730bb2 0x1fbc5188b150a86 0x1a464d486148bb3)) (q (w 0x176653985d90c19 0x28dc228850f166d 0x1f8622b85e28f53 0x17643f487a90c19) (w 0x176658a87eb14e6 0x1ea6218857b14a9 0x26a64968a6d099d 0x176a518c493063d)))) (q (q (q (w 0x2140124a359596 0x1c8c28b8767033e 0x1b944b786310dd6 0xb5426587df151e) (w 0x177421f82c705be 0x28d42d985b10bb6 0x1fbc2fe85230fba 0x2c543f68b11097e)) (q (w 0x153430183d907ca 0x13c42a187a90fe6 0x28d651b87f10952 0x1ba252ac5ef0c0d) (w 0x1ea428a85371662 0xccc2b047a98862 0x108c26786150a7a 0x25a449689a1129a))) (q (q (w 0xf9428a86e90dd6 0xaec2e14a6789e2 0x1cba539c59114db 0x170c2bc86111352) (w 0x10ac5398a8f0582 0x13c43d487f314ce 0xb7c51847a987ca 0x17bc3d487df13ee)) (q (w 0x2c4458a86070bca 0x1fbc2fe87dd0fda 0x28d43f885230952 0x1fac2ec87f7146e) (w 0x109456484ce8f53 0x14643888969125a 0x10c42bd89cf0b4e 0x28624d4c4f107ca)))))) (q (q (q (q (q (w 0x1f7c3c4814d1446 0x1e22511c4f113ee 0x2cf4511843f167e 0x1fbc2fe87dd09e2) (w 0x43c1014a238b22 0x292c2eb831f063a 0x17b41d68a230c32 0x1f7459c8a8f0c12)) (q (w 0x152c3f785230bfa 0x1fb44d487f30a9a 0x150c3f883e5162a 0x1ea451b87f70c1a) (w 0x176a3d4c5d90fd6 0x288e30189a98a46 0x253430885e51351 0x10c42bd85150dd6))) (q (q (w 0x129c0ab8a94946b 0x108c1ae83af0ece 0x1ba43188969066e 0x2c5422885150de6) (w 0x137a3b3c13b0a1e 0x2a3a533c41b0822 0x10ac2e182c114e6 0xcec2ab8610951f)) (q (w 0x1bcc3758631129a 0x1f7c54785150ece 0x178c3ee82c705be 0x17bc3f785230bfa) (w 0x28d43f989a90bca 0x4ec25487f11446 0x1fb45888a6713e6 0x1fdc58a84510a1e)))) (q (q (q (w 0x17643d487e9146e 0x3b425347678fd6 0x12a455b8a250fbf 0x1fbe28784e30276) (w 0x1fcc4d485ef151d 0x6a451187ef0862 0x12fc53387450f12 0x1fb4228850f1622)) (q (w 0x1e2648f87048e8b 0x1fac58a8745146d 0x13ac3d487e90bb2 0x247c28d45d98ece) (w 0x127c1e78a4a8e8b 0x1fae20a83ac8ecf 0x114428787670c19 0x1fbe16f83488fdb))) (q (q (w 0x176458a87ed146d 0x2aca2ecc7a90fd2 0xb642ef47a98862 0x1fc05647ed8bde) (w 0x176c54485dc8fe3 0x1fde1b683908fe7 0x4424d4c2df14c9 0x162c1d64a358016)) (q (w 0x299e1328246946f 0x80a544c4710759 0x163459d4a8f8a9a 0xc0c1838348952b) (w 0x2ade57f84e49567 0x18aa070c0e101b1 0x66a564c2a10546 0xbb43424acb81fe))))) (q (q (q (q (w 0x1aac38f85ea95b3 0x2c5620789cc8e3f 0x1c7a579caf30bd5 0x28ba17ec2fd08ce) (w 0x4342504b3182ba 0x112c51e4b3588aa 0x185c17e8610966f 0x115c0ad84e885fb)) (q (w 0x2cfe17f82e49677 0x177a5a0c2e30699 0xb1c2ee4b4385b6 0x169c285851a968b) (w 0x2d26236845e968f 0xd225a5c50b0b59 0x24c419c4b4d9206 0x2d46163831c969f))) (q (q (w 0x28322ecc5d90fc9 0x1f3c54247e581e6 0x2d563e78a0e96a7 0xe425abc4791651) (w 0x11d42f94b598532 0xe525aec60716b7 0x50c2664b5f856e 0xcc06881c696c3)) (q (w 0x2a6e2788a9a96c7 0x95c20384690cd5 0x95e0b7816d041e 0x2932335c1ab0f15) (w 0x14044af4a4d8a02 0x9041a64b6586ce 0x2da603481c896cf 0x2dae27889231641)))) (q (q (q (w 0xa4a5b6c35d0c2d 0x290c5904b6f8442 0x2dc604987fe9487 0x18a25b9c2590c2d) (w 0xe225bac1450292 0xbe430a4b7786c2 0x18925bcc3610712 0x2c825bdc29b053a)) (q (w 0x189a488c3571222 0xe225bec1470296 0x75a5bfc3510656 0x18325c0c29b053a) (w 0x1eb25c1ca07043a 0x3c40480150026 0x2e1e15a85be970b 0x2e2623a846d0bb5))) (q (q (w 0xa4a5c5c0970529 0x2ccc28a4b8d856a 0xaa41494b33829a 0x2e46236845a971f) (w 0xa5a5c9c0c50d09 0x137a4ddc2951376 0x184a5cac4e501aa 0x2a1a5cbc51b1232)) (q (w 0x24bc2654a8788da 0xfda5cdc5171733 0x2e762bb85710822 0x2e125cfc96b0849) (w 0x6a44024b859012 0xaf41cb4ba18f16 0x2e961ba83929747 0x2bc0598219140d))))))) (q (q (q (q (q (q (w 0xddc1ba8b84940f 0x6340648190974f 0x8741ee80249753 0x85c1024bab816e) (w 0x2ebe21887fe975b 0x1f825d8c3d90759 0x17725d9c7ad1206 0x2e125dac2d90bde)) (q (w 0xd1a5dbc36d06d6 0x145a5dcc34b01a6 0x5040cc4bbb8dd2 0xca425f8754977b) (w 0x268c34c89c4977f 0x2cb43044bc186ba 0x2d8c2524b2d8c1a 0x8a44784bc3893e))) (q (q (w 0xbfc1c048f19392 0xc641a64bc584ce 0x2f265a484a4978f 0x1faa5e5c0cf0395) (w 0x1fae27484e508de 0x178c2ed830305c9 0x2f3e1e683be979b 0x114c5e8c4a70942)) (q (w 0x2f5622885e297a7 0x11442ed83030bc5 0x2f6612889b297af 0x11445eb82e50bc5) (w 0x2f762ce829297b7 0x2f7e0e481c7052d 0x20125f0c1b30ea5 0x106c2cc4bbf977e)))) (q (q (q (w 0x2f96349833497c7 0x299e2bb8a670add 0xc7a5f3c5530c0d 0xc8410181e105d2) (w 0x7cc0f789b297d3 0x2724285851c83df 0x179454685a88a3b 0x26ce30686090a86)) (q (w 0x181233ac6750c49 0xa7c4f54a8d8952 0x2336466827a93d7 0x12925f5c2b90fed) (w 0x1c25f6c3d9079e 0x2f3a31cc6230c72 0x2fbe25384a10062 0xfbc272841b0ae9))) (q (q (w 0x2fce137859897e3 0x2fd65f4802f0641 0x26da5f2cbe50501 0x7b45a84bf7853e) (w 0x18c413d833516a3 0x15cc4434bf98d06 0x28de4cb8a3697f7 0x181a5fec54b0b75)) (q (w 0x2ec617281e91762 0x10462b884110aed 0xfbc30d848f0fe5 0x15b65c485db0ada) (w 0x20f2472c29f11c9 0x30064198bff8bf6 0x17ec45848e591ca 0x2394602c8791807))))) (q (q (q (q (w 0x107c2b180b10112 0x186c2b7848f0af2 0x176c5c483ad0a86 0x154c10d821d0a62) (w 0x12fc0de4c0787b2 0x2d427280810fe6 0x2245c489e70162 0x30262fe87fa93cf)) (q (w 0x2af43cc4c0b907a 0x10c444d887f0eee 0x235c4b787110b5a 0x302c14f827d0cfa) (w 0x1ffc2fe8862981b 0x1fea606cc0d181f 0xa7c3c7874b121e 0x1bcc34188e904fa))) (q (q (w 0x17f44494c118a2e 0x13ac6088c13900a 0x2040c38421033e 0x12fc4e380e9181a) (w 0xd9c5fb4c118952 0x2fde44d8777106e 0x20f460ac3b5084d 0xa7c2d288331062)) (q (w 0x1ba4341896904fa 0x67c5fb85170de6 0x141420e88e5016e 0x30443f984e509d6) (w 0x12a42ee80d7087e 0x86c4f381e10a86 0xf641d68553043a 0x176429885db1712)))) (q (q (q (w 0x203c2fe88b08b4b 0x18642b285a511cb 0xcf41c8856d180e 0xeb411082410686) (w 0xb9410d85311712 0x35c1ec855303c2 0x2d1a2b2c5dd0bb6 0x2394609856d8862)) (q (w 0xe5c1c045a5981e 0x67c2d249e78312 0x15e420d841f13ce 0x2e7e5cf851a968f) (w 0x23946098bf78862 0x67c01c8089181e 0x104c1f989e70396 0x2d1c2ba83df081e))) (q (q (w 0x12fc249849101d2 0x12a45f8834b0fe6 0x8740ef86df0a86 0x154c0f082e50436) (w 0x104430c85dd01ae 0x176c5c483d9075a 0xa7c4684b478a62 0x1d5441b8bbf01e6)) (q (w 0xf7c5fb8799100a 0x23942d285790aea 0x12a404485d9181e 0x76457c81bc97e3) (w 0x124c2488bf10072 0xcfc5c487f3097e 0x176c06b81e105ca 0x3fc48b4bf18bba)))))) (q (q (q (q (q (w 0x20dc4378367053e 0x1e64402889b0eee 0x3fc4c34c07912e 0x20c442c81f1053e) (w 0x15b43c987ff10c6 0x2c40448c0711ca 0x15d42bc841f0ac6 0x2fc41f7845102b2)) (q (w 0x35c0f082e50952 0x10442cf85dd0bb6 0x15d420f80b68ac7 0x158c3f9856d87de) (w 0x784172833f0722 0x15945a385dd01ae 0x154c36f821d0436 0x14c42ed8b89075a))) (q (q (w 0x5825f8c54307b2 0x103c20983f30322 0x16962d285790aea 0x1692603c3670eed) (w 0x2fc425f845101d2 0x1b7c2a184a90ac6 0x2d1c19f8391043a 0x177406b81e105ca)) (q (w 0xeb42b285530436 0x14c42ed8b8907b2 0x58404080b68ac7 0x35c05a819f00c6) (w 0x15b40cf85dd0bb6 0x2d1c10e8563033e 0xeb42b285530436 0x158e2988b8907b2)))) (q (q (q (w 0x15962fd85fd1001 0x159443a85ff1015 0x1d4c0d487968acb 0x1d840d487a68adb) (w 0x145428d856d09e2 0x158c303456d8862 0x1e4c09f87708ac7 0x4fc3bf45a59032)) (q (w 0x21ba5a3c8290f46 0x140428b4bf18bfe 0x15bc20b843c9823 0x186424787f309b2) (w 0x305e1e98b890bb6 0x15d40f0834305c9 0xfbc20b85530fd6 0x35c21e86071326))) (q (q (w 0x305c2ee85db07a6 0x3cc4684c198ac6 0x22460688e49837 0x1b7c10d80390722) (w 0x63c01f86070a86 0xd0c11d872901d2 0x10fc5da8a49067a 0x124c25f85dd01ae)) (q (w 0x10541d485db0922 0x10342ba82210832 0x30643f9843d082e 0x12462b183d31712) (w 0x2f9e17281e117cd 0x167c5f384910bb1 0x158c1e98c170c36 0x12462ee85db01ae))))) (q (q (q (q (w 0x1ca41d685510c0d 0x15dc5da823b0a66 0x2b7c26c8bb10ade 0x29ec2cd848f0fe6) (w 0x176c06b8b890922 0x16342b844918bba 0x17fc43645638b36 0x124430447f39006)) (q (w 0x2ec621884248923 0x20c25f3c5fb10c5 0x169c2d48431053e 0x305e2fd886e981b) (w 0xd2a60cc0890161 0x2fce208857117e6 0x307641880930f1d 0x8b611686270cf1))) (q (q (w 0x1ad260fc2b11085 0x30864548013001e 0x308e15582a5001d 0x309615582a51841) (w 0x309e15582a50e51 0x1ec2614c2610495 0x30ae4118013001e 0xa42616c6f10849)) (q (w 0x4c00781c9038e 0x30c63ce8012985f 0x1aba619c79d001d 0x2aa2618cc331862) (w 0x2aa6149829100c6 0x2aa2615c0151855 0x546174c339772 0x30ce619834a985f)))) (q (q (q (w 0x30c63ce80151861 0x3c00980150f69 0x41c191483b9076 0x16741484c3583fe) (w 0x170420b8596986f 0x9841a44c398b7a 0x8dc4dd4c3b869a 0x13cc3c14c3d852e)) (q (w 0x7ac2ee4c3f89e2 0x207c279876a9883 0x31161f284229887 0x2f42623c3e50849) (w 0x27cc1fc4c4988aa 0x2a843704c4b89d2 0xc8a550c4cb075e 0x167c5ce4c4d83fe))) (q (q (w 0x1dd4280888c989f 0x166c2914c51987e 0x2d420c808698a7 0x19c4e34c55815a) (w 0x31661b5839298af 0x316e11f80950525 0x1ac2627c241189d 0x179454846b18b3e)) (q (w 0x266e628899a9523 0x2e2a62ec57b0f41 0x7246188b8b83f6 0x71a62fc233047e) (w 0xa4c1488097012a 0x25c1474c5f98be 0x7ee15681fb18c3 0x105c1ea85b50879))))))))) (q (q (q (q (q (q (q (q (w 0xb4019829498c7 0xc8418e8bcb0c32 0x319e2cf8b8e98cb 0x1b7a2b1c2370ac5) (w 0x31a6303860907b2 0x11d41d286df0c19 0x1392635cc690be6 0x1a41a44c6d82ae)) (q (w 0x31be18183071422 0x92a638c4310a31 0x30c2639c29500ca 0x149263ac2bb0582) (w 0x11c0984c778baa 0x31ee035815e98f3 0x1e5a63ec4970641 0xf942674c7f87ca))) (q (q (w 0x320e21d83ac9903 0xefa642c15909c5 0x321e22f8ad1001a 0xce25c8cb111721) (w 0x235c46f827d00a6 0x8a42ae4c898452 0x322e2fd87948abb 0x2c2646c4f10f2d)) (q (w 0xdf2647c21b043a 0x18521bdc37b03ca 0x246e280837d9236 0x324615b821b1861) (w 0xe5a4a9c953072d 0x35c1744c938556 0x2f7264ac3030bae 0x16e61ea85530b72)))) (q (q (q (w 0x21625eec3e51175 0xc7264bc74f095e 0xf740584c998606 0x327608686ae9937) (w 0xa4264fc2b10721 0x33c1744ca180ca 0xe5a651c321063a 0x246c3d34ca58562)) (q (w 0x30c248dc5e5069e 0x4da653c37706ea 0x10e0218ca98212 0xa52484c2431211) (w 0xae46184ca19942 0x17f43cf4cab857e 0x11d451b4cad8f16 0x28de3068c390c0e))) (q (q (w 0x32be10d82170529 0x1832658c54d1871 0x2f2a659c49f079e 0x32d61a4834b047e) (w 0x19b4332800503ed 0x8342a486f90df6 0xdbc1c940058a52 0x2ebe5d7880e996f)) (q (w 0x21a65cc5fb1015 0x17c41d64cbb80c2 0xadc15e8b84997b 0x33060718138997f) (w 0x36c16385e50615 0x25340b683370c2a 0x36e1ae864f1266 0x2fda185c4310a35))))) (q (q (q (q (w 0x2c4c6604cc38126 0xe8c1d384c49983 0x2a1e2498a86998b 0x24fa36fc5310dbd) (w 0x166c56f493f8a1e 0x25862cf896095bf 0x1ca2539c43914e5 0x8dc6334729802a)) (q (w 0x31360878c4c98cf 0x32ca484c59f1211 0xe743664cb38976 0x1c7e296871e8d9b) (w 0x31a2116c1c10459 0x6c45b24c699326 0x32c60ef8cb096cb 0x7ba0f4c1e91981))) (q (q (w 0x6943c141ef837e 0x208c6154cc19136 0x2b060168ac09047 0x30ae005800d02bd) (w 0xa3a663c3670d21 0x247c28b4c299852 0x9941254cc98a02 0x294a665c2911942)) (q (w 0x10341fb4ccd87ca 0xea42998a68999f 0x21f2669c52f19a3 0x33563b9886f1616) (w 0x80a66bc43f17a1 0x16f266cc2e9001a 0xc7a66dc5310a66 0x27c2df4cdd85fe)))) (q (q (q (w 0x33861df84a499bf 0x338e375894d1389 0x2aa2672cc690641 0x25c0e44ce780d2) (w 0x1b41234ce985c2 0x1522675c5710ade 0x7fc0e346fd8dfa 0x33be183860699db)) (q (w 0x33c63038303063d 0xb542f78c690639 0x15c4208859899e7 0x2f7e00a8bde99eb) (w 0xa941558c230026 0x22642fb886e99ef 0x33ee1f284d099f3 0x58267ec3e50ac1))) (q (q (w 0x8dc61b4cff819a 0x340e1ee804a9a03 0xd22682c0cd0691 0x7944c8872d8e5a) (w 0xb0c1c84d0786d6 0x342e085831e9a13 0x186a381c7030ac1 0x84c57e4d0d8a1e)) (q (w 0x540e64d0f9352 0x3446297800f0026 0x71a689c2d10e51 0x345e0098d15802a) (w 0x17ca68cc2a50fed 0x198c34d4d1b88e2 0x347615583908d37 0x2ee41a5806b02c1)))))) (q (q (q (q (q (w 0x9042cf8c329a3f 0x348e22885da9a43 0x31c2692c45114a1 0x349e2808ce399c6) (w 0x30c2694c0f10c51 0xe5c1b6836b057a 0x26642d64d2b8726 0x34be0dd83929a5b)) (q (w 0x2722698c3f51505 0x2e3237fc9c50dfe 0xdcc6894b8d8b3a 0xd12699c34d0696) (w 0xa5a1a2c37105a2 0x14942ba4d35812e 0xadc15e8d129a6f 0x34ee0dc83949a73))) (q (q (w 0xc7a69ec2df068d 0x34fe16f8afd0066 0x7f46a0cd13063d 0xaf41c84d438066) (w 0x351e56486b69a8b 0x128425383cd1399 0x27361a78346879b 0x32726a4c2a70525)) (q (w 0x41c09a4c9d989a 0xbc01683209a97 0xf541e9860c9a9b 0xb7c16885f29a9f) (w 0x354e04a828e9aa3 0x32821a2c1550689 0x42c39f4d5584ce 0x33d413585709aaf)))) (q (q (q (w 0x356e15a82949ab3 0x322a6aec10d063d 0x1b741244d5f892e 0x124c4fb46dd96c6) (w 0x4412281130a46 0x2d6c6af861b0dba 0x7f43068607024e 0xc7c3cf821703f2)) (q (w 0xdac6188213072e 0x2a4430a46dd86da 0x2b9c3cc4a91899a 0x181c0cf84a90bca) (w 0x1e5c27b83970c1a 0xd3406686af02ba 0x1d8c1a7831f0dba 0x84c0fe87a706de))) (q (q (w 0xdb41b58c31042e 0x2d7430646dd863a 0x1e7a6b0c54d1abf 0x35963d28d638bea) (w 0x1b7665686dd05be 0x2d6c2f9847114a1 0x1a403689c69acf 0x4c00a874280db)) (q (w 0x1d663ac800f0eb2 0x5a6b4c48b0335 0x228400a8013001e 0x35ae0fc83209143) (w 0x35b600a800f0391 0x1eea6b7c50f10b5 0x218400a8013001e 0x218c0f887fe9ae3))))) (q (q (q (q (w 0x35d6169831c9ae7 0x23f46bbc13f0ee9 0x150c5814d798332 0x21741f2887e9607) (w 0x35de0a68d769af7 0x22ca6bec3e51419 0x3c3e34d7f8bfa 0x1d8a6c0c013002a)) (q (w 0x1daa6c1c143029a 0x3d440d4d858282 0x1ffa6c3c7490f1a 0x23f26c4c80d188e) (w 0x36026c5c27d11ea 0x3c35948919122 0x227c6c0c013002a 0x308600a8c209b1b))) (q (q (w 0x249613e89250849 0x11444f983cd09c5 0xf6449f4d8f8a1e 0xf4c49f4d91879e) (w 0x2c543b34d938796 0x143c27189c71b22 0x24c46e4d9188a2 0x24c2144d9598e2)) (q (w 0x21721dac3b51b2f 0xe2a6ccc7990126 0x69c1c44d9b853e 0x350c1904d9d8652) (w 0x2014087886e9b3f 0x8ba6d0c5fd0bf6 0x8be19a833700b2 0x15226d1c41f0b31)))) (q (q (q (w 0x722106c53b041a 0x71a6d2c1050212 0xcc1838c6f1a0a 0x369e181831d063e) (w 0x29926d4c5ef1131 0x36b61818dab83c2 0x36a26d7c093130d 0x36a66d688050bf2)) (q (w 0xb3c2f5868b0e41 0x1794586468b85e6 0x18126d6c6150a2e 0xb926d8c5350a62) (w 0x8641624db38022 0xe52162c0b3015e 0xb7c2ef4db58562 0x7ac2b582489b6f))) (q (q (w 0x36e65a784ce8493 0x36ee138826b0165 0x1e526dec5830c49 0x36fe419886f0356) (w 0x240a51fc361147d 0x37066508295012e 0x8c26e1cac90e41 0xbe438f405580aa)) (q (w 0x184c1c484fd09f2 0x1ada118c57b138a 0x17aa6e2c4fd09f2 0x184c27c82f91b86) (w 0x1c4c48f894d0a32 0x2d126e1c5a70e32 0xfd42bb4b458bca 0x9ec02a827e9b8f))))))) (q (q (q (q (q (q (w 0x372616a87be80ab 0x247222ec0e508b9 0x740fb4dcb82ba 0xd2200ec27b04fa) (w 0x146a6e6c15105ae 0x373e21a85a70792 0x1efa6e8cbb110b1 0xf7c6e84dd383f2)) (q (w 0xfaa6eac0891ba3 0x13c427e84f90862 0x247c4e289c91b9e 0x1a94353894d1332) (w 0xfae2bd838b0d46 0x61a6ebc5fd10e9 0x19b400e4dd980e6 0x3b40cb401d8c4a))) (q (q (w 0x162620485889bb7 0x178a6eec2430525 0xeea6efc2e114be 0x2ec235dc6290d76) (w 0x1dca551ca291546 0x24c0cc4de18a02 0x37960da80b49bc7 0x18726ebcdd71001)) (q (w 0x19843854de78292 0x37a609f87728e17 0x37ae2c583ef0ae5 0x37b63308677045d) (w 0x116e2f1890d08b5 0x27a2486c3c50d99 0xf1438f49e98442 0x145c16483ff08c6)))) (q (q (q (w 0x286426686150a32 0x25bc4a686e9066e 0x13c432b88c71266 0x25344b78a9087ff) (w 0x37be1bb87be9523 0x66419c808916dd 0x37c61ba8a0896df 0x31c26f9c1b7072d)) (q (w 0x34ea6fac8c70dd2 0x18c45b74d3b8562 0xdd46f74df791d2 0x37e649a819c9bdf) (w 0x3ec30e4dfb8672 0x1ab61e286ac9bfb 0x13c23580b90036 0x145c28c8615080e))) (q (q (w 0x5bc0b68199032e 0x1944317891f0e5e 0x140419b869711be 0xe5a00dc35d027e) (w 0x13c457a404f8372 0xbfc4b24dff829a 0x380e4fd8a0e9c03 0x21b2702c8c70331)) (q (w 0x381e09d814d09ca 0x382646f8315066d 0xcda5b0c4f316c1 0x16fa705c389061e) (w 0x24c4db4e0d948e 0x26e62bc89b89c1f 0x16fc4cb841b0759 0x157428f8612932f))))) (q (q (q (q (w 0x379e0a28de68a3f 0x18526fec0f71bf9 0x22c3134e1189e2 0x35c1724e13811e) (w 0x265e23989969c2b 0x2a4270bc8f504f9 0x2dd270cc4f1029a 0x386e0cb819b0122)) (q (w 0x38760a681651c31 0x387e35086a311be 0x2a32710c3e514e9 0x28a428d85e50a86) (w 0x25344cc891f0c26 0x10c435186a50d4e 0x12a43a28736951b 0x150c2a2860d0462))) (q (q (w 0x2a341c48b211b86 0x21e443b84310af6 0x186c2ce859f10ea 0xd5c3de88711092) (w 0x6ac2e2881b10fa 0x2e1a118c85910de 0x185c43c842b0af2 0x1a8c4a68c710a32)) (q (w 0x2bc23a2c6a7123e 0x16fc14985730856 0x2bc6154858d046e 0x184c3df82eb0e3d) (w 0x16fc2e085790a9a 0x388e424842b085e 0x2ce4306854d0f7d 0xad4711851b0952)))) (q (q (q (w 0x1a844b485c515e2 0x1a9c48f86a3129a 0x2bc63a284f909fa 0x2c1e2a28539160d) (w 0x37561498dd50ae5 0x375411b894f18c9 0x199a712c6191212 0x16b41e48b070742)) (q (w 0x15e42548e250532 0x21e42188a8d0a36 0x21c4424855515e2 0x25a426385c5061a) (w 0x247c35289990d42 0x1d1427c84fd0d4e 0x6d43a846678c32 0x386c5ba818d01e2))) (q (q (w 0x16fc6e2807f04de 0x2124215842f1c46 0x13f427587bd10e2 0x4ec280877309f2) (w 0x386c0788b7495e3 0x29e2583c4b31b8a 0x152c30983ad0af2 0x182430685e50bda)) (q (w 0x2dbc578851b0952 0x231c2e28873056a 0x1a8c4a686a111be 0x206c3a286a7123e) (w 0x21e42bd8a8c8e8b 0x199e33388770e8a 0x206c43e83570712 0x216443781ab1bae)))))) (q (q (q (q (q (w 0x375a3a2c2310c32 0x27c2333c6190cce 0x152c1d687bf089e 0x17042c6858b0a9a) (w 0x15ca578c8730b7e 0x1efc1f78b6f846e 0x17b42a685b5075a 0x21cc59c86090c1a)) (q (w 0x1a146f645b59a9e 0xd5c30b8b7904b2 0x1af402b4ded9642 0x1c3438483b300af) (w 0x1c722c3c2590b0e 0x1c7c2f583b300ae 0x13e42c3861305f2 0x25340a28ded09fa))) (q (q (w 0x1bac3188df712d2 0x12a428d86f30dd2 0x1554578842b0b6a 0xc343de88711092) (w 0x18646eb82750b8a 0x168c43a820f098e 0x199c59082990e8a 0x21f41ab88590462)) (q (w 0x15e40d886f0356 0x18244a785ed0e2d 0x17742c88dc88b0f 0x161c5c48603075a) (w 0x16fc2e08ccb0a96 0x18222c3cdd710e6 0xeb42dac5ed1712 0x148c2c38d4f0872)))) (q (q (q (w 0x186443980571962 0x8c43338b210532 0x6ac43e835710b2 0x12d202bc81b10de) (w 0x2c1c2c3c6650db2 0x1b7c4748df70782 0x24247128c650d92 0x18342a18dc30af2)) (q (w 0x146c27e84f90952 0x1ef443888490a32 0x1d1430c8dd70b8a 0x8c43338b210532) (w 0x206c0d5887d06ae 0x21bc02b88790862 0x8dc6e946bd90b2 0x18644848dd518ca))) (q (q (w 0x1c2658186128db3 0x253436c85791452 0x1bb437589691332 0x2c8414c86bd0dd2) (w 0xd5c42c82310cce 0x206c43781ab10fa 0x375c02b8cf310f2 0x12a42f28b968d7b)) (q (w 0x370c2a1860d0c0e 0x10c435e88770af6 0x199c590805710f2 0x216411885110e8a) (w 0x21f41ab87bd10e2 0x1e540d585c51036 0xa7413d405790de 0x5240a2868503de))))) (q (q (q (q (w 0x237c19a833905da 0x8c6114835711ae 0x199e12f826b0ae5 0x15ec64483eb0abd) (w 0xe2c35089a10452 0x1a2a1f5c357053e 0x133430a8465018a 0x24cc4b7894d066e)) (q (w 0x13c40a688fd0cae 0x17042c88b0e8d7b 0x10e464146d98b7e 0x16d438ec6d90e2f) (w 0x16d62918a6b0f7e 0x235c0cd88f90501 0x244c35082c7118e 0x1d160d583570712))) (q (q (w 0x242630389b90b85 0x13146a6803d1bc9 0x32541f88609123a 0x2bfc17089f309ca) (w 0x15342a58a65075a 0x1c5c6eb88731212 0x4ec09f89e30ee6 0x662484c81b10e6)) (q (w 0x1cbc48489b993fe 0x314c43a87450462 0x26dc14c829b0c36 0x212453d88770452) (w 0x24c35e886d10e2 0x6ac02b87e710b2 0x21f41ab85c50f2a 0x206c6eb830d10de)))) (q (q (q (w 0x31c42758e068463 0x25a448f81991ba2 0xe2c35086a7118e 0x24c1188879053e) (w 0x6ac02b87e710b2 0x21bc43e83570f2a 0x1f4c13f42319036 0x1a8407688d70e8b)) (q (w 0xa64484c38b122e 0x15c3f388590126 0x21f41ab87950356 0x2c0e40d8dd710de) (w 0x5240a280f10c4d 0x2dfc0cc819b03ae 0x1d4437986a911d2 0x182425484c10a36))) (q (q (w 0xa6c21c83ad0bda 0x10ac6a78909053a 0x21cc438884915e2 0x24c35e886d0f7a) (w 0x6ac02b87e710b2 0x21f41ab85c50f2a 0x206c6eb830d10de 0x1af658182310c32)) (q (w 0x21cc35e8cb10b69 0x2c0c11886191bae 0x15e46e885728b6b 0x2a34110887712d2) (w 0xe2c4db88f10d42 0x16d443c829f0862 0x216404982310c32 0x1e540d580570fce)))))))) (q (q (q (q (q (q (q (w 0x206c43e835710de 0x8c62bc8e0c80af 0x1c342dac2290669 0x119c38f81d505e6) (w 0x253430b8615080a 0x1a8435183c511be 0xd5c1c58b6b1536 0x8c430b46bd89e2)) (q (w 0x1a8c353894d123e 0xb0415d87be8463 0xcd40618ad88fcf 0x10bc21148738672) (w 0x1afc35b83ed0766 0x2bc64c68874951b 0x1fc059405780ae 0x15e02b88329607))) (q (q (w 0x2c1e634830318d5 0x237c4678aab066d 0x5341c586a1118e 0x2c3e6508c649557) (w 0x23f25cbc4310b59 0xbb45c94c658126 0x320e0fc8ca29727 0x66c0f680ed0641)) (q (w 0x240434983389913 0x38c1bc46938452 0x28de51b85bc9997 0x102c028825d0c71) (w 0xce430b80ef01e2 0x18c44a68a1702de 0x1bcc37588e90ca6 0x37ba028c13f06ba)))) (q (q (q (w 0x15c1c98397057a 0x18e601481348817 0x75a46ec8dd0a35 0x7b413c4dc396fa) (w 0x3b41a583210442 0x6640cd834f0276 0x1aa434188e90716 0x37260ff8b0e84f3)) (q (w 0x34ca57bc23f15ed 0x9841c04dd182aa 0x24f26e9c349069a 0x192c0a74dd5880e) (w 0x101430b46238c46 0x192e1928b810d56 0x23d60cd88f50501 0xd340f680ed0442))) (q (q (w 0x2e026f2c31d063e 0x9941a54ded8c4e 0x24c4354def84de 0x2e142a6880e9bef) (w 0x195c4a68dac9c0f 0x17626d6c8c70dd2 0x15342e04e1b852a 0x38962548bba9c47)) (q (w 0x287428b848911b5 0x120c2438a9e9c4f 0x35a421344839c4e 0x1bcc37488e912d2) (w 0x121c242847a953f 0xda223dca9f0a36 0x17dc459469b8d36 0x25fa713c5fb153f))))) (q (q (q (q (w 0x38a630481350bda 0x2e02715c58f0ae5 0x381c51b4e2d864a 0x38be14c829f101e) (w 0xb04718c54d146d 0xbdc1078dd49c67 0xe2c1c4816f049a 0xbde1a7838102da)) (q (w 0x1c742ec829f117d 0xe041c582671552 0xeb26eac347069e 0x2443114e3587fa) (w 0x90469a4e37811a 0x32e62ff8cb89a6b 0x389a71cc5010ec5 0x26543738e3b9a7e))) (q (q (w 0x38fe16f8e269c7b 0x36b40cb80ed063e 0x38f41b385010276 0x38f6240851102ba) (w 0x14440ae8e3b0d5d 0x26540cf84811c7a 0xc7c0938b389c77 0x352a71ec2df1ba6)) (q (w 0x354423e81cb007a 0x18226a5c9950c12 0xd2418f8307024e 0x38f47134e419ba6) (w 0x17dc4604e3b9c76 0x24e2722c2df1c87 0xc7c1a3810700d2 0xaec38e4e47932a)))) (q (q (q (w 0x118425682f69c93 0x37544cd85190a2e 0x57432786a10dd2 0x24e432b88c71422) (w 0x41c1a081970c12 0xc7c72380ed024e 0x215c4ca8993033e 0x4ec3c187d91156)) (q (w 0x38ec7228e3b0f4e 0xbdc71e8e4285ef 0xbde0da8cb91c76 0x25121a0c23b1c55) (w 0xb7c4b1494585ee 0x27346d649638902 0x4ec3da819700d2 0xc7c72080ed020e))) (q (q (w 0x1e3c4ca819f12c6 0x21140da876d0a02 0x201217bc2f7128a 0x22624a2c2f70bfe) (w 0x18524b1c2df0bee 0x17940ae894d1336 0x65c30487c70cae 0x3b409381070276)) (q (w 0x67c4b1831f1c82 0x1ddc1b38799132a 0xbdc44d8837036a 0xc0c30442f7928a) (w 0x258e15f8e30928b 0x27363fb825f13b1 0xc824eccc6f0025 0x5044f74a11842e)))))) (q (q (q (q (q (w 0xbde0dd82f693df 0xd22637c08f16f9 0x35426eac17f02ea 0x8cc6a44e3b88f2) (w 0x326e6a78c9a9c83 0x66a5b8cb710f15 0x391607a8e438126 0xa5271fce3f1971)) (q (w 0x35b2723c2ad03f2 0x4c0b04d6d8026 0xa7c4074e4b802a 0x40431086409c9b) (w 0xaec16087289c9f 0x394e5be8b809ca3 0xd1a4f7c4f313dd 0xb042de472d8e5a))) (q (q (w 0x308272ac6190a9a 0x35b42b84c219152 0x203a72bc6191a22 0x153c2e04e598862) (w 0x298e14f8a629cb7 0x146a72ec3f50ae5 0x266448f85ad14b6 0x10c41c586a50d4e)) (q (w 0x71c18e4a5b853e 0x398600780131cbf 0x367e4c981071b3d 0x224a6f2c0931bc9) (w 0x399644c8e638bea 0x154a733c61905ed 0x17b402380a70e3a 0xd1c5dc82e71c52)))) (q (q (q (w 0x79c0ef81e50c32 0xefa714c609036a 0x1d9404c84a31936 0x97c1318161001a) (w 0x12fc0da8e2900d2 0xa7c4d94765922a 0x20c43b8886706ce 0x142c63849b390d6)) (q (w 0x142c5144e2994c6 0xa7c60e450b98e2 0x4d406480ea9cd3 0x3aa735c3a5008e) (w 0x26ca064c0c908fa 0x21ac43288670af6 0x39b62df85529367 0x9bc73581350152))) (q (q (w 0x77c30c876504ce 0x12fc30480c9122a 0x31c23b2c1e5036a 0x245a737c4311696) (w 0x1dfc049884106ce 0xa6473788bf0f46 0x150c2a989b31936 0x186417385ed1c92)) (q (w 0x79c0ef81e50bb2 0xf9450c49b38c12 0x1e5c3d0892d1c93 0x2bd437487a70f26) (w 0x99c058842b0a32 0x1d403189b312b6 0x3b4082812502c2 0x6d409d819f0eca))))) (q (q (q (q (w 0x65a092c915097e 0xd9c3488dad0626 0x1e4c3ff88310ee2 0x17542bb476590d6) (w 0xd1c5dc8d1f05ce 0x29c73642e78c32 0x186473581350152 0x4140da81df03ca)) (q (w 0x2674137806b02c2 0x32430c823b05ce 0x2d52053c1e5036a 0x21743bb88950126) (w 0x29c092879910fe 0x266c25f89150c12 0x6d409d819f0a22 0x36b40cc40a78bb2))) (q (q (w 0x1dcc1b385010126 0x20cc42c887d0f2a 0x6d4053850f10de 0x1764733819f0276) (w 0x1dc40a08764814f 0x39ba064cd6f0f26 0xd9c6d64125853e 0x24c5de88bf05cf)) (q (w 0x49444487a30efe 0x2d5623e897e8ecb 0x4d432fc65f0de5 0x67c21580a90a32) (w 0x21046fa8bbc9773 0x1e3c41a8c1d0eda 0x4144d947658eca 0x10e409a8a6901da)))) (q (q (q (w 0x31dc05480a3013e 0x3243b282bb0b7e 0x150c2ec819f0c32 0x18245aa85e5122a) (w 0x2ef2051c1b5097e 0x1ddc04983671532 0x1e6441b887f10ba 0x18242f280a31136)) (q (w 0x67c288899b097e 0x16fa051c1b50bb2 0x2ee443c80a98fce 0x18242a18b55024a) (w 0x6d40cf86190c1a 0x21e23f3c7950126 0x2d9414c829f0e3a 0x14043f384a90982))) (q (q (w 0x20cc42c887d0ee6 0x37bc051850f10de 0x186405381b51ba6 0x79c0f285d91cce) (w 0x29e64687a68147 0x10ac43c8def0151 0x66428c8c710276 0x1a8435388c7123e)) (q (w 0x1dcc28080931406 0x20cc42c887d0f2a 0x2222054c1e50c32 0x23ca260c77f0282) (w 0x2b4a3f3cc711242 0x35b41a6492186e2 0x179406449b38e52 0x28ea064c4bf0c12))))))) (q (q (q (q (q (q (w 0x584006810501aa 0x2acc3948dd29533 0x15342a589d91532 0x245430485430eca) (w 0x266c06484bf1b62 0x143c6eb40c98a22 0x6d460980c98192 0x1764733819f0146)) (q (w 0x1d9647586a08147 0xd32475ce031779 0xe324eccd6d1c96 0x13ec35b47658eca) (w 0x155c5fd44fb89fe 0x31c41ef84c90af2 0x247c0cc8bb114c6 0x88446389691332))) (q (q (w 0x26dc35086a50d4e 0x24c30c829f0716 0x155e31c820289ff 0xc8410b84bf01ca) (w 0x372a31cc9150216 0x21d44c68e3d1a7e 0x399c28881b5132a 0x2d542ab4a998146)) (q (w 0x24543048321042e 0x2a6468584bf0216 0x2ef2051c0a3036a 0x4ec702455791d2) (w 0x5342414a998d42 0x28c65c80568907 0xd8c10589509567 0xe2c1c6827f06be)))) (q (q (q (w 0x20921afc6810d4e 0x28c02b83638bf6 0xb1c47b8a1695a7 0x36b445a48f79b5a) (w 0x2fee28088b49773 0x32364bc8bb90ef6 0x17ec646898f0331 0x6d4646cbe70126)) (q (w 0x28c02b85d9033e 0x17ec3cf4ad395a6 0x216c0a187709b97 0x15c5698dca9beb) (w 0xbb44a84ad38146 0x24cc35083370712 0x4fc0cc8657118e 0xa6c14e81b50eee))) (q (q (w 0x67c08b83571212 0x226c3e2888f061a 0x2acc2ec885d0126 0x1e640518ad3103e) (w 0x2ffc02b4ab395a6 0x2ace0518ab315a7 0x20b21ffc35707fd 0x24c6218bbd05ce)) (q (w 0xb9e40c881d0ed6 0x1a5c1c582770671 0x101c3564bff8d4e 0x146428b84690172) (w 0x247c0b6816f119e 0x13cc5ff86510c5e 0x35bc6fa877106aa 0x22c42387b910be))))) (q (q (q (q (w 0x2e6287808f0126 0x31420385d11219 0xcdc28c851708c6 0xd542798b6102de) (w 0x217c6b78df50ee2 0x4d2328c50f0902 0x1ab65aa8a8f007a 0x200c0858d0b0642)) (q (w 0x245430488850bfa 0x1dd41aa84ff1112 0x231c37484bf0ca2 0x195c327893312de) (w 0x13fe28780b91af2 0x1da42fc83ff0f05 0x201c34243ff8ede 0xa7417885d1061e))) (q (q (w 0xcdc0b680c50536 0x13cc5b0838b0712 0x24cc32783ff06aa 0x231c350865712de) (w 0x11c01e83be85e3 0x2d5464a81350946 0xbc40858d0b0c12 0x35e425f84ff029a)) (q (w 0xb9c28785d90172 0x143c05185d9033e 0x201205cc1b51566 0xb1c1c4830f1a16) (w 0x231c49986a1066e 0x260c63283550cae 0x207c42e887f0eee 0x17640cf81b50172)))) (q (q (q (w 0x2e6559850f0146 0xb9e32d867f0e89 0x342c19086ad0f45 0x42c52d89150c12) (w 0xd543c984bf195a 0x1e643c681b50ec6 0x28c2ec819f0172 0x118c2c340b99566)) (q (w 0x20e428c8517085e 0x29d41f084f3105e 0x6d43b684f316c2 0x195c463896f0dd2) (w 0x20c460e883511fa 0x2e441b88150f1e 0x176455984810a1e 0x28e08b819f0146))) (q (q (w 0x242205cc80712a1 0x88414042f18356 0xd7c3178bbc87ff 0x6ac40387ab0ed2) (w 0x18542028aac86bf 0xaec58144058c22 0x182420e8b1289ff 0xdc4490818b030e)) (q (w 0x20405745d181c6 0x1ab62ff87fe8ca3 0x84c056474590b2 0x8e41a54909808a) (w 0x24866898a64921b 0x5824a8c07f0319 0x15c2556c00b001a 0x2ace30c8def0476)))))) (q (q (q (q (q (w 0x4dc097847712fd 0x25fe01e810714e2 0x2b24ecc72913b1 0x367c699807f04be) (w 0x2c0e01e85211a9a 0xdcc6b680651211 0xb7c57e8349069a 0x35c2484c073164e)) (q (w 0x2c9c4308d330472 0x367e2fb886896c3 0x216458187bb1212 0x24264ca815910c2) (w 0x37d60ae815b0f75 0x21646e982df1b3d 0x367c1688daa9b3f 0x1444484897f1bea))) (q (q (w 0x61a3a2c0a30e8a 0x24261b9834b04c6 0x2da6cfc3731219 0x63412f8aff1a9e) (w 0x3c1b9807f0696 0x36ae4c98159007a 0x367c06f85ff0f59 0x5646d589b31212)) (q (w 0x264c2e849b39326 0x87c2a688b09c07 0x38ba10fc1ed03e2 0x2e2702c9930c32) (w 0x1d944db82f506ca 0x1eac0d5834b0442 0x66402c86229c5f 0x3e4311c6a1118e)))) (q (q (q (w 0x204c7028e2e81f3 0xe2c07e80f89c5f 0x38140d589b7122e 0x1eac3fe8e2f069e) (w 0x26cc0ef82070bfe 0x24c19881171c06 0x3e60ac8169098e 0x24246cf80df03b5)) (q (w 0x5642e887bf1b56 0xc4c0cd45d19326 0x1d9413e86810c5e 0x21e24d9c0930356) (w 0x186414c829f1c62 0x26ca6d5c1df1326 0x26ce2ec834b0442 0x245c1c580f70c45))) (q (q (w 0x644d9834f136e 0x176404983310356 0x13406f891c9367 0x66c0768dfd025e) (w 0xd9434086250c5e 0x88419289b704fa 0x21240d5834b0eca 0x188a701c7bd10e2)) (q (w 0x245c1c580f701f6 0x26cc701834f136e 0x174410380451b56 0x21243de880110fa) (w 0x24c19881ab01f2 0x5640b484c70bb2 0x3e63a285110146 0x352c04c812d0159))))) (q (q (q (q (w 0x1fc4848d9f04be 0x264c5818d331a26 0x16c1da86b28ba3 0x192405e814f009a) (w 0x18bc34681990336 0x1b2434082f5065e 0x9e44db827d0eca 0xc3404983310356)) (q (w 0x352c2a68b5c829f 0xa6414f89a70d72 0x45c1a58221029e 0x6ac6f282df132a) (w 0xbc20a7c045040e 0x117427342798126 0x19c6a78aff13ce 0x76403980ad016e))) (q (q (w 0x2c9c1a782790532 0x6ac6f282df132a 0x77c4c981591606 0x353c57f4279808a) (w 0x1cc032818d015e 0x9e41a5814f123a 0x379458185d1008a 0x17640d58993132a)) (q (w 0x5645938169098e 0x1d1428880a301f2 0x11a4217864a81f3 0x5b41c585170a32) (w 0x193c4a686a10dd2 0x6ac0cc8657118e 0x53e28083670126 0x4f46fe8dad0335)))) (q (q (q (w 0xc9c1928625029e 0x93405483670a02 0x20043b980c910fa 0x32e442488710f7a) (w 0x17643a280930356 0x27dc71340a981f2 0x265426d815d039a 0x53e10d8d5e8193)) (q (w 0x8e40098045134e 0x17dc4d641699326 0x296c137826708f6 0x5a41a5834f0702) (w 0xb7c4ca86190396 0x25fc0648de505a2 0x28c0d580930a22 0x2a407c87450bb2))) (q (q (w 0x379416f8af08193 0x26544bf891d02ba 0x12a409b41698356 0x2a4064816884f3) (w 0x28c3a2851101f2 0x340b340a98bb2 0x19440f440c98016 0x182207cc1dd007a)) (q (w 0x2c4c0238169997a 0x5343fc41e983d2 0x61c04081e885e3 0x1ab402b432581c6) (w 0x3278152 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,31738066279019207557824551),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(13,20771215915279992755492794126762762269),(14,411078048925814595148352666896638757109794),(18,62871522110316105037971596),(26,13423403191),(33,7969961806681882173575),(36,116561924137097),(39,12953452701),(40,58654720843010786032086032583426809881),(42,747805852612901954708832616486),(43,117660630597718),(54,1094495120404078731),(81,1004408281698148505),(83,119853277749278),(84,4523507237986475854794115932233759),(92,450627403485290499862216065048),(99,127242468005662085500534803),(100,119859250946183),(109,8458230324886023307713366859161626),(112,64383048328715367900954771),(124,515037766139721009179183399050),(146,279805884528888647386187292704),(167,133052988006569),(177,119859250954395),(178,1414228693312036890),(180,1026939475988119733),(194,121508719665298),(226,194621209362531),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(244,8412634131452080136345),(245,16040878255),(247,2089335797133173826439968242941962),(250,10846928735012546469894),(251,10847144912192706764806),(253,96218677321863),(256,100067236446375),(257,95668787273862),(258,100066833784966),(262,197919140020263),(271,53198971675091723180433447),(274,2170465435547780508135207559380998),(278,163425616307353245215308726278),(279,777516413555760094553181634604),(280,6511250241808701843367236607639584),(291,837765199746654346),(292,1076485117055426698),(293,1053944578930204810),(299,212523165492200682788326650029407069528578917757329434),(316,720660063086248025),(354,594274090083935937877033205900),(358,11585073225236054728730),(359,11289920813158069854226),(370,837769598330101906),(371,10589255339507685122062),(372,1089973376486105234),(376,6863008500583537827867),(379,8781654584617793167447),(382,63140865383266934065693321275441217602),(389,12987016787981637378080),(397,100616455241779),(402,68915708509045081771294873),(403,37056571293583699045198879431263264799),(416,8781708637711678005421),(418,6899906541816393212043),(431,247751485031980063549257342077225178169358),(433,12482961466),(445,105565801365660),(446,37783211944482009084559392),(464,14794739153262386675778),(472,16617114724944771795730637837180223498),(477,12027736550504451858438),(486,68916963067816319242567830),(501,20771479611373918284407259527203119136),(502,12175328519691929477130),(511,1360181098864492558),(514,517249969260297448407461202620828797698114),(517,963872585577373782),(520,1071985919098724522),(544,2332724719933924086383570313297926),(547,12470512451469814947858),(557,8966135553199758000274),(573,29319661219454985995280398),(577,29319845736439718850330655),(584,1099011915513610422),(604,999917329071677587),(606,1026940026482163865),(608,8855419025868774957083),(637,123314123386407213708361757),(639,8892267487368991449230),(644,14832844956),(645,34156139369260889183739936),(654,2535581007247682056356713288040480),(655,63145672633752686771464434882573721647),(656,100616656593031),(657,1917155),(658,1982691),(676,1621353597059530792),(681,131957033337000),(683,15975290212992829071374),(686,13355929156955920621615),(689,1085496717980590253),(690,1753270),(694,106393515591112777016213583),(707,247614909629780805311978291224),(708,2515288693821595332952751874785324),(713,131957302051020),(714,131957302050988),(715,130307833036972),(716,131957301805228),(722,102265051004955),(730,11585037196439035723823),(732,8597124086889448800398),(748,1425454),(757,1675403390463148084),(761,134706416484532),(768,1837531326975754294),(782,14351864145614343323654),(783,1860046026913169450),(784,14499438098204019736582),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3023169),(791,3514655),(792,3547451),(793,309519165923766794971811274812),(795,3318025),(796,7933059319032729280665),(797,3318029),(798,14499591230488700059682),(799,3186967),(802,3449113),(803,3547417),(807,3416349),(809,3547421),(810,3023135),(814,16376324249),(815,1589853683737419790),(816,14647165183078376472610),(817,14794739135668052885538),(818,14499591248083033849922),(819,1071985917487882413),(820,3187015),(821,819708462857895969),(822,3186983),(825,3350823),(826,11031603344631304355874),(829,1860013037537509390),(831,3481903),(833,3547439),(834,282280554095039643588122443794),(837,4317051569788667977746),(840,37783211921949166198521888),(841,32340979549718945017839630),(844,3121467),(845,2515266397298923014271456770277404),(846,3350845),(847,80273610948675),(852,3547457),(853,14942313105852063088706),(855,80273610948638),(856,1058448728514674830),(857,80273610948710),(858,1089951383434608754),(859,15052993570294320398402),(860,1080944184179867760),(861,2069018727022511956627962493747206),(862,1393951762278700316422382197580195337890816032),(864,34156139369251542462447686),(866,3481935),(867,3514703),(870,282280555275775397087943393298),(873,2892119),(876,72846562308897770755719341),(878,106115557187614),(879,131957033336999),(881,3514715),(883,702641815480746012),(887,13577312604388663763017),(888,2842959),(891,3383655),(894,259998239548003133278107533346),(895,37783101309053563100954672),(896,3416427),(897,1562807901146923050),(900,1711436585126142012),(901,2271899778577775211286597128749090),(902,2271899778577775247328590166507564),(903,1878034033922162714),(906,1360165705768886314),(907,132506453704913),(910,8892402625597872144557),(911,35365286459720864111280180),(913,11585118278274758623261),(914,1418702609883955260),(915,95668787273865),(916,1026919683100868776),(917,8892402621749313249456),(918,8633923006042299809964),(920,1562802403186180128),(921,73450877460088965743984778),(925,1711502556964552764),(929,684627416971264024),(940,810742502202212376),(946,3813556014708317592197497857761294),(947,1049460773465284818),(963,7708172360418669915138071471022162),(964,2974049),(980,111225787599529900205940815),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(987,109411771653769707727052827),(989,80273610948686),(991,963869287847886934),(993,981864992377716826),(995,80273610948704),(997,34156139261156903793066016),(999,1562766664964194318),(1001,12282150951),(1003,133605831188693),(1005,98967590600828),(1007,999917328870719511),(1008,1094498968963268755),(1010,227808473021290068920909422617),(1011,279803768724178326555694850080),(1013,68916963058805820916039834),(1014,133604757168309),(1015,1094478076094898330),(1016,6494033124652764741768),(1017,119861130215514),(1019,106115422879917),(1041,837768498281513018),(1053,864790096045736000),(1081,52174511276858908223245567086349860904),(1096,98967590600800),(1104,1053941280395296874),(1121,12322934001327489499206),(1122,125359158403281),(1123,3383583),(1124,2629919),(1125,1445673074652561430),(1126,1445681871819456550),(1127,10551947470165694996502),(1128,19647110820264355939139598),(1129,103366643826715),(1130,837722313356206107),(1131,3383599),(1132,12986944725439260139551),(1133,1589788262728417302),(1134,29319698112917294823948302),(1135,3383611),(1136,2892091),(1137,1026940026280878283),(1138,16107618416),(1139,584376615431939793531317059724),(1140,3547423),(1141,264946977058585738679398146062),(1142,100617059221639),(1143,100617059246215),(1144,309519165923712734181814820878),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,30408625944968582180567518974627274781),(1148,100617259638807),(1149,68916963040788673358667911),(1150,10551947470165694996494),(1151,86441775180659589822799886),(1152,11142315338119512449038),(1153,1094477525801844870),(1154,109962371203209),(1155,8781713157801831948427),(1156,6899861494274374975636),(1157,1364608281359892494),(1158,846779545893945483),(1159,10551974489564368805902),(1160,37781330205425513064038426),(1161,309514328670813196232205615135),(1162,15571017881),(1163,19647258394216945615552526),(1164,3121505),(1165,74053679757549045629042717),(1166,963850593868234838),(1167,3514721),(1168,8412557571358866112680),(1169,1445708812874547232),(1170,24181431311148993462222862),(1171,1364634672860545038),(1172,1292586425543950368),(1173,3121473),(1174,3383643),(1175,2892123),(1176,2842939),(1177,3416379),(1178,2580767),(1179,3121499),(1180,80273610948732),(1181,869296994744795292),(1182,2028448957264014187371642338213922),(1183,1094495120471548102),(1184,1445681871819423758),(1185,963870386218524806),(1186,14496997555),(1187,8781442908839042203787),(1188,869298093920985248),(1189,12214829143),(1190,3416445),(1191,133605159698599),(1192,8117414164280642871450),(1193,72241730306570348957917344),(1194,14315123807345938333762),(1195,8228094636420488282251),(1196,106115422896301),(1197,103366643826827),(1198,2892079),(1199,29319845722916825407553568),(1200,1062978718233223343),(1201,8892402625596597043369),(1202,132504104698031),(1203,19647258394225192422604814),(1204,3383631),(1205,2892111),(1206,29319698112943135964528654),(1207,3416411),(1208,2744607),(1209,103916131229862),(1210,1085473625686253728),(1211,539802914745270831757384581259),(1212,85766269542459),(1213,8929061886975671803965),(1214,783706608773414958),(1216,66196252509633430609363084),(1217,981870487116439579),(1218,16309330130),(1219,14508844000472858901004302),(1220,8191327264458348347539),(1221,8781519474430888452238),(1222,16242098279),(1223,102265051201563),(1224,869297544702107818),(1225,229),(1226,102816619372691),(1227,72846562308902719162286256),(1228,3481969),(1229,14631010397),(1230,1071985917487980717),(1231,131957301846188),(1232,3383659),(1233,94905289007684416478355482),(1234,3481963),(1235,792727553399939208),(1236,1094477526070575272),(1237,981884780365078567),(1239,19647258443766438262210586),(1240,1508723469435748366),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1244,18136064199188913963876366),(1245,71939720181062681064751242),(1246,7121280980950436905116),(1247,1071985919098314891),(1248,1071985919098216587),(1249,1071960626908471438),(1250,14020088508102268911676),(1251,1094495120404332698),(1252,13577366650333239574576),(1253,999917328870465671),(1254,106115422855322),(1255,106695673137442950270910544),(1256,1769577),(1257,14496964777),(1258,1094477526070509718),(1259,1094477526070542490),(1260,68916815340722098231640220),(1261,12953428128),(1262,133603213631638),(1263,8966117539351138853014),(1264,23879015370781403396653070),(1265,8966135555399117086874),(1266,999917328870744214),(1268,1071962825931472939),(1269,96718234826095207838384153),(1270,1292586425544015904),(1271,29319808829410534100279318),(1272,133604757135541),(1273,999919527894032538),(1274,10551929440923711389721),(1275,1094498968359362743),(1276,100617461874835),(1277,2842911),(1278,2028466290842674116885172300431366),(1279,1292566082363932698),(1280,8634076146574324023500),(1281,11806479192865420607517),(1282,13356005721448725102666),(1283,7674741838960152133772),(1284,106115489833113),(1285,819690870403457078),(1286,27808651491856696322809878),(1287,104576031414278396255133725),(1288,128105386942614),(1289,1292586425275514912),(1290,29319698112917294823981070),(1291,10551803340134145040406),(1292,12765709902292852490266),(1293,1562802403186245664),(1294,29319845736440270149648410),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,1094503367949623506),(1298,29319698112917294823981078),(1299,16309215445),(1300,13577312604388730871887),(1301,11584965138294637936671),(1302,12282150963),(1303,8966176068551893532811),(1304,977399330800853170),(1305,97318457368710),(1306,819738705199775883),(1307,8892402627797969141932),(1308,1873550777474809888),(1309,7969961829224554872966),(1310,133605831123154),(1311,123617277192009961460531234),(1312,106115422724249),(1313,309517654212968340240143351840),(1314,309517654397557380915957006361),(1315,1585381974309830688),(1316,8966176068551625236614),(1317,999917878962176200),(1318,37782510927659966457446429),(1319,12953452697),(1320,999917878962176135),(1321,4612172457219889520669),(1322,16309354677),(1323,1878069771338743868),(1324,1900633),(1325,34155733428283682555551776),(1326,240188176272891670370858786847),(1327,116010759110803),(1328,118209782268039),(1329,111225344855148633803726895),(1330,100617260744872),(1331,71939757254709658328088714),(1332,8781713157805590659276),(1333,133605830877365),(1334,1085497268139327661),(1335,999917328870596743),(1336,12282380423),(1337,132506722082989),(1338,12765561280205473407007),(1339,8670969634721743126733),(1340,1085498367919366320),(1341,16175161566),(1342,8892402629995650195627),(1343,999917329072144584),(1344,309519165813032273038830600224),(1345,8191340772507713495179),(1346,104576695564619044209549341),(1347,119861331779735),(1348,1103507267192979656),(1349,133597307232307),(1350,4549806655356813774617112663118893514687528970),(1351,1085495614979235974),(1352,1032515441575152628765896966170),(1353,134156726722611),(1354,1085498367852282029),(1355,100617260769449),(1356,1445740694684819470),(1357,309514329630174497402702397472),(1358,13023964301730452537376),(1359,16241180759),(1360,60147454136610015368790030),(1361,61151262720244241241677378726547546126),(1362,8855509141299683631306),(1363,999917878962077719),(1364,8781442908838840983698),(1365,453113559839192391425502478367),(1366,119857237680263),(1367,1878069771875745852),(1368,1085473625619144864),(1369,8670987650767372263578),(1370,1288114707726852118),(1371,68916963058801972490772634),(1372,999917878961684563),(1373,1769589),(1374,12765709898993713274909),(1375,14161469587),(1376,999917328870269063),(1377,12765628834750780817487),(1378,12766097217358431739983),(1379,1932097572630626384),(1380,123616834470152191827386402),(1381,10551929453568162258958),(1382,1878069771875745884),(1383,14020088509751939129436),(1384,73148203422957272563351750),(1385,117660630597696),(1386,1558361475721682970),(1387,1085498367919333552),(1388,282280554205729115229634494482),(1389,8191327264457341984921),(1390,1504253408134668358),(1391,1085496717980950733),(1392,68915893012521213693763723),(1393,1630361895557636173),(1394,1715924790516842528),(1395,37783211944482009621430304),(1396,1445708812874612768),(1397,8966104026352293486731),(1398,8670969634721742938251),(1399,65289816484907333759189128),(1401,289712427268365146958739079202),(1402,29319845686869884500394006),(1403,846779546028187787),(1404,1058449279075721355),(1405,1058452027854921882),(1406,133603213631654),(1407,1026942225773822109),(1408,16174817440),(1410,2150183021712667094620374800023562),(1411,1090003066521280679),(1412,8191327264457543041159),(1413,37782916796570231252451357),(1414,1998937),(1415,8781654582419776725158),(1416,125358889951436),(1417,125358889861273),(1418,1026942225639629000),(1419,16175005897),(1420,14020498342264422539323),(1421,133055404212404),(1422,12953551005),(1423,11806479192865622130720),(1424,11806479192865622065184),(1425,6774874518287027935400158346993738),(1426,14497259701),(1427,842273747780214938),(1428,134706416484541),(1429,972870438983245974),(1430,1090003065716244680),(1431,1085498367919128657),(1432,8966176086144348250251),(1433,240188176272918691969226989599),(1434,8966117537701804040339),(1435,133605831139541),(1436,16309223605),(1437,8966117539350199099539),(1438,1085498367919104081),(1439,851282596369686674),(1440,1094477525197996179),(1441,1099011913835520147),(1442,133605830336563),(1443,1080966175620202523),(1444,1089990971155439762),(1445,1589832797848731696),(1446,8965964399367460831366),(1447,1562782060006162458),(1448,12281339943),(1449,2535566147130843000300927109513230),(1450,134702188167317),(1451,134706416558269),(1452,12953550897),(1453,134706416525492),(1454,133056477995188),(1455,106115489964192),(1456,56524034332005951010332750),(1457,116009685147786),(1458,4612122915974116933661),(1459,1058448728716075162),(1460,94018647244934),(1461,309514329630138468605683433504),(1462,14020088505352482938909),(1463,8781713157803979694253),(1464,100059182391311),(1465,14020088496554242351149),(1466,123615100291544634567647238),(1467,11806479192865420779552),(1468,114859759342597481028821024),(1469,117269494144196338226946082),(1470,122407096840658888262115334),(1471,11806208973589042167833),(1472,122105197422654854925770786),(1473,118760611709065),(1474,819754099772031030),(1475,1085498367919390895),(1476,133605831155925),(1477,1071953480082858119),(1478,132502896590990),(1479,8892402596458196713614),(1480,8412697201641495560338),(1481,282280555164973319511150526504),(1482,999920078253801619),(1483,13577312602189237706800),(1484,1589821252104241226),(1485,29319845736440270149992480),(1486,8781708649257623699594),(1487,29319698112943136232964110),(1488,100059182276633),(1489,12953395360),(1490,106115020095645),(1491,7121294492848293650486),(1492,8117414157133615882380),(1493,8597119583838906024076),(1494,128105319817350),(1495,1080963972637270070),(1496,12322934001327489499150),(1497,601707171482019217629267410998),(1498,133605830910133),(1499,7121294495598012334134),(1500,10588890518803762872352),(1501,1855536378965327904),(1502,10551947455322220896270),(1503,8006855301971831169081),(1504,309519165923766777377276010522),(1505,8191327264457341853834),(1506,864795044317896860),(1507,6899906535768877908119),(1508,599230082440861471039386992786),(1509,98416425255046),(1510,8966135548799832473746),(1511,14564253830),(1512,999917328870326406),(1513,8191340775253002576006),(1514,1094498968963571890),(1515,1094498968963571893),(1516,16616688737389691836617105506075492358),(1517,73450582456316567458594962),(1518,1053910488633172043),(1519,4827778040735130712100415426609286),(1520,8043465016613079097377),(1521,131957301944492),(1522,18136064235225958058344462),(1523,712782),(1524,73146875099734884410867846),(1525,132504104689837),(1526,1049460773398061206),(1527,999917328870326415),(1528,14362083383),(1529,72544330885527006025695386),(1530,73146875099734884410867855),(1531,34155733468823776722681870),(1532,130872971751863002314694698),(1533,56081603338269),(1534,1085498367919390921),(1535,1059696320886729280101571313679),(1536,14362869824),(1537,16107044951),(1538,16107880560),(1539,702630267789516861),(1540,105565330923584),(1541,12886392896),(1542,111228259463236327041671215),(1543,1491022),(1544,12987070831177165439005),(1545,1491040),(1546,12322888959833724805134),(1547,14362140768),(1548,936845488912662543),(1549,160949132097932079029763121166),(1550,105557411618831),(1551,1089968428347703360),(1552,1089970077414260850),(1553,8412584591307564245127),(1554,73147133340642768407642226),(1555,68915892971992665942253714),(1556,579413066993516285054074077322),(1557,102265051635847),(1558,1562793056464879630),(1559,71939498793112749145948328),(1560,98967590600734),(1561,8781496958631842013354),(1562,824256600088977543),(1563,1085464278964977830),(1564,8892402628897749205164),(1565,102816283992218),(1566,71937949244090909535092874),(1567,85768417288283),(1568,1099011915781652655),(1569,837755298839748666),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,8966117537147685855366),(1573,8634076146023963771018),(1574,968374537145409671),(1575,8670987648018593210506),(1576,119857237205085),(1577,16175194339),(1578,53199082463666751589662856),(1579,8966104026349072146571),(1580,106115422920864),(1581,1071959527463968907),(1582,1053911039865626654),(1583,71937986160098704962502686),(1584,792729753094504583),(1585,15906709713),(1586,86441553765684210439553055),(1587,1085496714558021774),(1588,16376529063),(1589,1090003066521288871),(1590,8191345281055142944907),(1591,1002758937318736161087940681743),(1592,12987016787981905813536),(1593,589330187723269991831885406374),(1594,132503232192542),(1595,16443531443),(1596,7969898751338826875028),(1597,914332989407846546),(1598,1004422028345139366),(1599,981843547941068830),(1600,12765628834750780792858),(1601,8929061901823508865193),(1602,8191345281055680061597),(1603,599230082440865976838977642696),(1604,10552361790336296804366),(1605,14362140702),(1606,3772914452891128889389954741043231),(1607,1049453073729175692),(1608,1049444828130451486),(1609,106114617516192),(1610,134704335896755),(1611,963853889651286094),(1612,134702456807590),(1613,1049449225908240524),(1614,64986515114354246910296094),(1615,12953551023),(1616,1071953480082833547),(1617,1089973376687440038),(1618,12953444512),(1619,869298643206905886),(1620,7969961801733609947271),(1621,1085473625149415454),(1622,1490974),(1623,1071984816164249742),(1624,1085498367784911017),(1625,122060220809417),(1626,6936818041062713122950),(1627,106115422748829),(1628,1491031),(1629,918845935957803149),(1631,869294795721678902),(1632,85770228736031),(1633,279803768576604378913216659487),(1634,119311374590104),(1635,37783211921949165929889821),(1636,15827869418528436387869),(1637,58035413048526161824653461),(1638,37782916841612276182507549),(1639,119860794843274),(1640,1071985919300223194),(1641,130857656164570),(1642,64683287219969702352085024),(1643,999917324843663443),(1644,73146875086226835918618791),(1645,132507124932784),(1646,103916131229846),(1647,8892402629993502613647),(1648,8191327264457475932294),(1649,309519165923789313519502458912),(1650,134156526215318),(1651,8781442908837834277003),(1652,73448995856160252102828170),(1653,71939794188743396533059756),(1654,824254950284607626),(1655,15570804917),(1656,127555631227030),(1657,133606770401461),(1658,8855509141299683229866),(1659,71939498851661743459262606),(1660,16242098272),(1661,12765628834200420999194),(1662,13355924648408021327914),(1663,981870491076845706),(1664,8892389086209204658342),(1665,1049431082355728518),(1666,846779546229465235),(1667,70729281732942006387622062),(1668,16174817468),(1669,118209782366361),(1670,15973703895),(1671,1094477526070599854),(1672,124806650757288),(1673,8412557571359201657000),(1674,68915413320611904489603206),(1675,8412526040113757872262),(1676,106115422871725),(1677,134706416476340),(1678,106115489980585),(1679,8043694750228364476572),(1680,1058449279075877039),(1681,1099011914909573335),(1682,8966117539351138852999),(1683,309519165923789306371401580573),(1684,1012654900665982928595003260938),(1685,106115422748702),(1686,1914091971019407408),(1687,12953551001),(1688,8670969634171383144587),(1689,68915671624569631903293594),(1690,8781708627814261244039),(1691,1090000867967975594),(1692,8412584595156257628337),(1693,106115489980573),(1694,1094478076094898346),(1695,133603213631623),(1696,8412557571358731862166),(1697,8412557571358731853959),(1698,12953551017),(1699,18777373889419200718953653516160606242),(1700,1071952930192834702),(1702,12282093703),(1703,1712329),(1704,1103498469489172659),(1705,792729753094504587),(1706,8781501455634198216843),(1707,968374535332282392),(1708,8855509141299683270826),(1709,1085498363825406094),(1710,118209782366355),(1711,16242245812),(1712,133057081671849),(1713,942110),(1714,1982494),(1715,9039994589287724515463),(1716,10551929462364255281166),(1717,100617059377302),(1718,1026919682631098536),(1719,122609975640142),(1720,98967590600782),(1721,100060793004071),(1722,100617462005907),(1723,981870484633411611),(1724,86446239585456102966550542),(1725,119853948862539),(1726,264946977058585753522872246294),(1727,16241279031),(1728,1026919682631073894),(1729,85768014356507),(1730,6862891406993494630427),(1731,963872585039691799),(1732,100953939833753197487767566),(1733,225322920576877649162462814222),(1734,98967590600806),(1735,8966144560948835467414),(1736,8966167083895043580058),(1737,1094495120404390089),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1740,6442835983),(1741,11806425149670160719904),(1742,11806208974138932191257),(1743,842268248611438731),(1744,83022188437600),(1745,131957301543053),(1746,968367938397724810),(1747,134702725259445),(1748,134702322532448),(1750,10588994101595192393760),(1751,23878056036510077672480790),(1752,1876184),(1753,837769598330101899),(1754,106115489980576),(1755,1099011913835569335),(1756,27808651491857247890653210),(1757,1067467472507240590),(1758,960679253586773158480243392546),(1759,117660629778465),(1760,73451025034039356531531942),(1761,16617195810009183558124995084640542726),(1762,123315045737123898500644930),(1763,8781708649257690808459),(1764,8781654582419776725127),(1765,712734),(1766,846779546430840979),(1767,111234162421339913628229664),(1768,68915671624569631903293579),(1769,7084391996402779259034),(1770,995398333932773533),(1771,14362787926),(1772,6936696433977169445003),(1773,1288112508703596570),(1774,8781708621766947094667),(1775,133605830877331),(1776,7895909093815544946774),(1777,10551893420373096783898),(1779,117570471193471488694116358),(1780,7895909072372517560347),(1781,8892402629446632841386),(1782,16616688747293212372292601787174699014),(1783,130304678666394),(1784,106115020071065),(1785,106114684526745),(1786,986391133134307406),(1787,68172875292687),(1788,1418650926796947470),(1789,18136064199188363872485390),(1790,117570471175457090184601610),(1791,309514329630138465305336471574),(1792,1085473625216540847),(1795,8597002492448422625334),(1796,15237280853301016084503),(1797,792376528217830102324822147098),(1798,871582634219252620298099064864),(1799,195614173465484308626752667679),(1800,14020088509750865256508),(1801,122406174417886809864421391),(1802,950361788171845811),(1803,1292559484488859662),(1804,8458366497383650357368226083987487),(1805,1071953479478657070),(1806,8458542304514273450104985848602655),(1807,794830952076878642830650073119),(1808,104576031414278396255363103),(1809,1085498366040080553),(1810,1855602349998571552),(1811,1982551),(1812,279807093454708262015361998880),(1813,8781708637711677890730),(1814,1000285777286411092848720338978),(1817,1085498367382225065),(1818,125358554284109),(1819,14955417426364607916704153666395979791),(1820,702630267856855070),(1821,1103503417291497651),(1823,12550824023),(1824,1071959527396843662),(1825,10551893420373096783894),(1826,86441406191725022686732313),(1827,1071957328373555342),(1828,104576695564622343550132250),(1830,8855256846250518388783),(1831,1744450650320982378149293051691014),(1832,1085492866602918065),(1833,136128068075627420567365118791552516448262),(1834,132506990665897),(1835,71335294353921087464898728),(1836,8855256863844516618294),(1837,8892402614602017669289),(1838,8781713157805120503947),(1839,824256598142697606),(1840,68915524037110641659805842),(1841,942176),(1842,1982560),(1844,864753254150823951),(1847,34155991763780352463994912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc057802d0229 0x4dc2108b12876b 0x2bc05b802d04d6 0x10ac23d445d807a) (w 0x76c04981ab08ba 0x9c4a1445d80fe 0x5dc58981330272 0x396423d40278102)) (q (w 0x148c2f141778bfe 0x15a172c2e50be6 0x6ac2ec809302ee 0xeb2234c3270152) (w 0x1822273cb13162e 0x3c04c42e585ca 0x4b405b80af0582 0x139c210858b05ca))) (q (q (w 0x4b61bc819101ca 0x77401e802d025d 0x3e609680e301f2 0x3604096c54d0c19) (w 0x10e460a81e91626 0x9c23480f90856 0x196c22e86c509b6 0x1374049813b0332)) (q (w 0x14440ab815309a6 0x2a402b83270356 0x2022013c0a30bb2 0x2b2c72640f98bfe) (w 0x6ac35488e90716 0xb413c88d885cb 0xf405b80ad0856 0x11c03388e684f3)))) (q (q (q (w 0x4da22ec0b70166 0x1034254806f013a 0x10ac6a7843d11b2 0x9e408a81db08ba) (w 0x98407282e50de6 0x6241a7826f04ce 0xed2037c07f031a 0x2bfc58980471a9e)) (q (w 0x39438e409d8a0a 0x6340c4806f04ce 0x1fc2888619013a 0x2bfc64d860c80df) (w 0x61c0c48b1304ce 0x4406f80991302 0x1fc288806f001a 0x2760d5817680df))) (q (q (w 0x176407c809300dd 0x634665818880df 0x276273809c82ef 0x7a41bc818b01ca) (w 0x9e604981770102 0x9e428285030139 0x3e4013806f0126 0xc9c28885d90146)) (q (w 0x2992013c0a900ae 0x1be4c985510e52 0xeb407284790315 0xde4306860900de) (w 0x1be4c981e91626 0x27628180e50311 0xf400780e3025d 0x15a07cc1070a42))))) (q (q (q (q (w 0x39820f4c0a917ce 0x41c17342798e52 0x55c0a9819903b6 0x2b2172c1ab0276) (w 0x76c14c803d1a9a 0x1fc0ab815305ca 0x20a448088b685cb 0x13ac32d81250cfe)) (q (w 0x3b42b9818d0336 0x99c6a6809900ce 0x4dc14c826b04be 0x11c6a780b7015e) (w 0x18342a184e7075a 0x264c0d586191626 0xb9e03f85d90126 0x99c52d871d1805))) (q (q (w 0xb9c282818d069e 0x6ac30c82e5013a 0x1fc2ec80931326 0xb9e0e58e5e85cb) (w 0x5da193c15702a6 0xc9c03780810a0a 0x14444c982e501f2 0x15c051802703d2)) (q (w 0x32341b140278152 0x15c01381ab0bb2 0x13c424140278152 0x2a61ab886a80df) (w 0x2d543dd815516c1 0x245430482170052 0xc7c09b8133132a 0x28c607810b0642)))) (q (q (q (w 0x36ba07cc027097e 0x19ea0bbc3110626 0x7a646886a1062e 0x6ac172c177071a) (w 0x29f41a543178126 0x2e142bc813b0856 0x38c30881990a32 0x4cc4a6862f123e)) (q (w 0x3b433e8681101e 0x36bc13f85e5024a 0x82c30482070422 0xd841b287650172) (w 0x6ac08b8619069e 0xc9e04983170f56 0x119c21789fd0851 0x146429f81f3028e))) (q (q (w 0x202c0cc827f0c2a 0x235c4b4894d123e 0x1a8435186a7118e 0x13c4193838b12be) (w 0x201c3d5880306be 0x24c0d58117062e 0xc5c40943278bb2 0x176425f850f064e)) (q (w 0x200c2fe8884862f 0x9c1afc50f064f 0x22744278dec876b 0x118c561870a88bb) (w 0x10b421786b705fa 0x253437485170a32 0x13c432b88c712de 0x6640a58dfc88d3)))))) (q (q (q (q (q (w 0x28fc5bd84690336 0x6ac45187d110a6 0xa7414d829f0126 0x213c17e448386c2) (w 0x10bc2df8579113a 0x145c28c842b085a 0x195c463894d0dd2 0x1f2422e44d38c32)) (q (w 0x66407b80fb0296 0x17e424184d30336 0x13c414c81ab0bfa 0x202a07dc3610126) (w 0x201c234845d8bea 0x381a234c7fd0f56 0x10ac40685c10476 0x1b1c214842707ca))) (q (q (w 0x8c11082810d02 0x2df41a583250042 0x11a40cd81990276 0x1da44078a3f1702) (w 0x3ec40387ab0ffa 0x18641a7836706c2 0xa6c14f82990356 0x1a4207dc093053a)) (q (w 0x2ee40cd83131576 0xc4e04981ab0bfa 0x204470385ed0e39 0x17d448a860905d6) (w 0x8c41c4880b0172 0x3ec18987ab101e 0x6ac08b861909e2 0xa7c14c84bf1b62)))) (q (q (q (w 0x22d207dc29d0536 0x3ec118c8130bfa 0x9c07c8317076a 0x1c9a07cc5d90146) (w 0xc8448a8137042e 0x3e4189c10b01f7 0x3e601380a3097e 0x21aa18bc0211c9d)) (q (w 0x1904080432589e2 0x52c0a38316876b 0x231c46b819904fe 0xc5e1c589170d42) (w 0xc4e25f831306bd 0x384c1c58e2d0711 0x233c70480f70d42 0x5340d58bff0c5e))) (q (q (w 0x24cc3508e0a81ef 0x23fc234c657118e 0x1ffc0a680a901ee 0x206442387b910be) (w 0x22d2054c1ab0bb2 0x3de2fe882506ae 0x3e407b8a0b0ff1 0x5342348c6481ef)) (q (w 0x6ac2ec85fd104a 0xe2417680b88907 0x231c49986a1066e 0x319414d829d0cae) (w 0x1ff43fc8317029a 0x3dc24180930f56 0x2a424081ab022e 0x28c01380f90626))))) (q (q (q (q (w 0x12fc07d40a98bb2 0x28c05480b98216 0xe6c4f04027804e 0x29c40e440a98732) (w 0x2a5207bc34712b6 0x1cc05740f98c32 0x21bc2fd889281f7 0x2d441404313804e)) (q (w 0x9c6094317866a 0x120e6a88608804f 0x18e43048d511a15 0x2e401344d3897e) (w 0x2e72013c3130146 0x40c35743138c32 0x110426644e7820e 0x2d546854441899e))) (q (q (w 0x12fc26986090266 0x162c53c44d38216 0x13c445a45218c32 0x21942bd88668ba3) (w 0x18964a5887c8c47 0x4c00780150dcd 0x19060138cac8c73 0x21d2324cdcb0f29)) (q (w 0x1922325c98d153e 0x190401380a309a6 0x38ca269c0270f1a 0x1ae2320c9930c32) (w 0x1946009800f002a 0x221a33dc2150e4d 0x622346c8bb09e2 0x33aa356c37904da)))) (q (q (q (w 0x1c9e30c857104c2 0x1d162ed8e150bb9 0x15c2fd80270f3d 0x2b2269c4d30662) (w 0x1d960948b1300ee 0x28c26980b91959 0x9bc2b84027804e 0x20062fe883c89a7)) (q (w 0x2cf2473c0271815 0x2e441949438c32 0x20f42fa88428173 0x28c2fd80b89297) (w 0x9c41e88e7004e 0x28e0d2876c804f 0x1db205cc2291455 0x13cc50748e789e6))) (q (q (w 0x8a43818a7492ff 0x260617081ca8e07 0x35b24c6c9370c21 0x26ce10d89ad84be) (w 0x204222ec5f908b9 0x21ba4f3c45d1afe 0xdb46b64a0b8a1e 0x3242507c349069a)) (q (w 0x4fc0cc4a2b8126 0x208a53cc1a514b7 0x28241cb8267057a 0x1b9253ec1b71be2) (w 0x25fc0d285578aae 0x29e254fc093152b 0x21943d0877d0126 0x6946bc4a79904e))))))) (q (q (q (q (q (q (w 0x216c3cb87750126 0x24a45de4acb903a 0xc1c2ee4af189e6 0x126c24781329607) (w 0x2d465808026967b 0x2d425b0cbbd1595 0x32fa5a8c0270376 0x37c46eb83970bfe)) (q (w 0x386433e4b9d804e 0x30c451589010f86 0x5400787290026 0x208c6b888a10fb6) (w 0x2e7428789150436 0x264c4f385d91be2 0xd3c1cb82670532 0x1592515c0270726))) (q (q (w 0x28ac1bf85ef0cba 0xe4c1cb826713ce 0x33043d34a2b804e 0x20a411488b6973b) (w 0x20b447e87a69773 0x9c0dd8a2a97cf 0x178c26d834c9457 0xaf46888d6d0e52)) (q (w 0x264c1cb8c590a22 0x276226dc39306da 0x136c28789150436 0x264c520839306da) (w 0x279c515839718b2 0x1c6c4e444db804e 0x9c0dd84da9457 0x177c59e8bf089b7)))) (q (q (q (w 0x36a41c982ff060a 0xadc4484305804e 0x6ec1cb83051746 0x136c40289e7004e) (w 0x136e1b68b5e860b 0x9e22abc5571509 0x2bbc6854279802a 0x6ec5804aef8216)) (q (w 0x2fe42188a2a967b 0x22843ed8229114a 0x37c453e82791ae2 0xe4c133834f1746) (w 0x28ae0dd83970532 0x1e843be81a51b5d 0x24c3c64a7d90ca 0x27243d34bf19032))) (q (q (w 0x16945a381930862 0x1c6c33e89330672 0x2fc41148bf904f6 0x2d1c21889c88327) (w 0x6743c64c038b4a 0x1c445ce8c030d26 0x9fc34088d70c5e 0x24c3d341938326)) (q (w 0x24cc19c85a51806 0x2fe413d871b0cfa 0x1a4a60acbf10452 0x1e343d387111806) (w 0x305413f898711ae 0x33740768a7d0326 0x28ac1bf897303da 0xe5c1a782670532))))) (q (q (q (q (w 0xc142ec81bb0726 0xc5a0c9cb51004e 0x19fc32b89330452 0x8a45f243178cb6) (w 0x140421886fe8d27 0x22846b88779114a 0xdb414c82790fb6 0x31641c98397069e)) (q (w 0x28ae52081bb1746 0x1dcc42c85011b29 0x3b4085887910fa 0x2f962fa88ae94fb) (w 0x29f60858a7d0f29 0xc140c98b511455 0x2d644804193804e 0x196c18b867f069e))) (q (q (w 0x184c2e38898862f 0x1c1c39c855d0a3e 0xbfc44d8bf90af6 0xadc1c98891069e) (w 0xa6411481bb1746 0x9c44a881f149e 0x17641828b51112e 0x293c01343058326)) (q (w 0xadc62c88908a3f 0xc1428f81bb1746 0x35b20c9c0270326 0x34443938cf50a66) (w 0x6946ca43058c32 0xc1228fc0ff0a02 0xc1c32e45c79746 0x15942e383930e0f)))) (q (q (q (w 0xe5c1c982670326 0x285a2e3cb51004e 0x2d843b54727834a 0x9c0dd85c69457) (w 0x15dc26e8a0e8b8f 0xdbc6b6872913b2 0x2ac41ca8cdb1a22 0x6ec1618ba318b2)) (q (w 0x33444ec4a0f8c32 0x35b2558cd110c32 0x344430c831319a2 0x9c507819296b3) (w 0x147c3bc4a0f8b8e 0x143c6b687bf114a 0x22443ed8ab119ea 0x1b745db8d711a22))) (q (q (w 0x34bc30c836b06da 0x9c2ec81931482 0x2e8a28fca0f0b8e 0x140463845c78376) (w 0x9c2e3851e941f 0x2d862808dac8a3f 0xc145dbc2ff14c9 0x99c5a881930a3e)) (q (w 0x29c408181c6860b 0x293a5a8c31f063a 0x206a182c027060a 0xc146974bf99bd2) (w 0xcf45324305804e 0x9e468885330ae2 0x300e30c836b06da 0x2ac411d8d1f0ccd)))))) (q (q (q (q (q (w 0x18642888d0b05a2 0x25f46d786ae9563 0x256c07681ed1bea 0xc7c18e8a710692) (w 0x186417b87be92fb 0x137433342f785a2 0x34344be82f715f6 0xe440cf82991562)) (q (w 0x26545208c030726 0x147c0c98619060a 0xfd40ec4193804e 0x9c2e3819285ef) (w 0xd244ad8160804f 0xc1665383928327 0x147e00d835d11ed 0x228c429877f1052))) (q (q (w 0x147a47bc8bf0fa2 0x223444087c11096 0x1d2a28fc81d0eea 0x1fe2558c1ab0352) (w 0x300e3ff880318ca 0x30560d581b30e7d 0x1d4c3a48c650e7d 0x17f43ad4c8d8e9e)) (q (w 0x3c3e14c918e8e 0xc7a64dc0150026 0x34e41a4895b19fe 0x69439e4cbd8722) (w 0x6bc3b14cc18352 0x19420d7ccc10e7e 0x10c45094651914a 0x4fc50a4a139c8a)))) (q (q (q (w 0x1d3c3a480930862 0x378a665c73d0eba 0x34144be4cd197f2 0xe4414c8d39063e) (w 0x220e4418c9a92fb 0x1a0c4748c8904fd 0x20d447e88149913 0x20cc09d850f164e)) (q (w 0x28aa64dce450332 0x142515c78d17e2 0x2162028c86b0f72 0x39143d34cdd9ade) (w 0x33443ca4d1f8ec2 0x334666e8acb0a1e 0x266c2878de110f9 0x1bcc4748cd09a5f))) (q (q (w 0x27d26a5cd2f0a2e 0x1cf24fac74f0b4a 0x347c2808e391c8a 0x22fa6b7c275004e) (w 0x21aa6bfc8bb01f2 0x29926c0c7710a02 0x143c3cb4dab85aa 0x14043bf4de18f2a)) (q (w 0x36045098de3917e 0x1d7a665c5171996 0x12a42578b390bee 0x379613a80271996) (w 0x1e4c3d18e3918e1 0x37943ac4de98f4e 0x9d40138ccb095e 0x194406d877e9bcb))))) (q (q (q (q (w 0x195c45f8b471052 0x34bc6688cdd18e2 0x27d26f2cde91bca 0x372c4748c890126) (w 0x37b614c8275004e 0x334228fc99b0a3d 0x379437988e91bda 0xd746d688ce9bcb)) (q (w 0x36bc5f8877110d6 0x3b461f8de9130e 0xc0c18e831f03da 0x12a46d8860904f2) (w 0x1dc26f6cc3f0a2e 0x1bcc4748c6500a2 0x1d8c06d8c3080a3 0x13341ce80510f4e))) (q (q (w 0x30fc6468a2b1b06 0x1bcc47486eb098e 0x37946f686e9125a 0xa6458e8d09056e) (w 0x9c1c98391033e 0x2292028cd4504ea 0x266c6c0897d0862 0xe4c0dc851b0a2e)) (q (w 0x32f2646c3910586 0x12a46d8897d92fa 0x14413a81b9191a 0x12bc43e4c8d8726) (w 0x6e44be4cbd8ec2 0x24c644497d8726 0x9d44be879d10c2 0x3372430c3910532)))) (q (q (q (w 0x65c049874f01ea 0x2184379497d8332 0xe4a028c051191a 0x1460288861833e) (w 0x323664b8d810a2d 0x352c28d8b2f1995 0x337613a80270c32 0x283e39e8a0f0eb9)) (q (w 0x12bc43c8d2f18e1 0x34ba507ccbd141e 0x10ac28c8427090a 0x32340498a0f0b7e) (w 0x9d401386190a1e 0x33446b78a46890b 0x1b2450788e90b7e 0x147c2878485191a))) (q (q (w 0x9d4013861919ba 0x37a471c8e0c890b 0x121630c84850f4e 0x391439e813f0e91) (w 0x33446e5897d13ea 0x9c24286f311d2 0x9bc133837704ea 0x2fc314448580a2)) (q (w 0x1c9c35b808b011e 0x36b425888fd0036 0x1ee442388190ee2 0x10cc435885f0e9e) (w 0x16fc6f488f718e2 0x145c28c842b078a 0x30fc13a80270c32 0xf7c4ce8a788117)))))))) (q (q (q (q (q (q (q (w 0x360c19c84cf0452 0x23a4318892d1456 0x30fc04586f30dd2 0x99c1378485098e) (w 0x264c5db827906ee 0x1441a782750c32 0x12164c982788117 0x144045836b06da)) (q (w 0xddc0d487588117 0x22c0d78375194e 0x22e0288275004e 0x147e30c82bf1c45) (w 0x28423dcc2bd009d 0x23de3048607092e 0x357a4bec7b90115 0x784109821b15fa))) (q (q (w 0x10ac28f8de29423 0x323428b851b0862 0x34bc6b78d80948f 0x31a457e864a94f3) (w 0x21f468f886a997b 0x18542f28cbc99a3 0x33765838320997b 0x258c53c8cbd19a1)) (q (w 0x1bcc37588e9129a 0x9d40138619148e 0x25f41bf81e3069e 0x14404581df03c2) (w 0x197c1904a478a1e 0x85c2a68a0f0126 0x143c5238a59192e 0xdfc36e8275004e)))) (q (q (q (w 0x22c0ef81e112fa 0xb7c583465f80a2 0x36540768321063e 0x216c4cd89631112) (w 0x1b740f186190cbe 0x77c0f0897d06fe 0x22ea32fc0510116 0x25bc3c1886b12fe)) (q (w 0x258e61f86571b5a 0x65c04981410ee1 0x31dc5f989630336 0xc74076833d067e) (w 0x183428f82170642 0x145c28c84a90856 0xdfc36e834f0c32 0x30fc02881df03c2))) (q (q (w 0x131c28888f712fa 0x2ef228fc08b0cbe 0x1e0c43589638126 0x1bac474894d0c2a) (w 0x23dc2f2851f0de6 0x197c2638c3f0a22 0x25f41bf86dd069e 0x14404581df03c2)) (q (w 0x47601d811c80a3 0x14428fc7b9035d 0x14613a80270116 0x22e43685fb1109) (w 0x21f432fc5fb1169 0x25f6257875a91ef 0x328a4bfc62310d5 0x188c30b4a0f92e6))))) (q (q (q (q (w 0x143c5694a4790d6 0x145c278883514b3 0x307464d88c70dd2 0x2ac4422874b1062) (w 0x9d401380510f1e 0x18241818a6494f3 0x29e613a8a790952 0x36c18f86571bb5)) (q (w 0x140400d82c7027e 0x1ecc4228a790eda 0x2ac440a8839105e 0x9d401380510f1e) (w 0x30fe632883095a7 0x13c428b86f311d2 0x20544228a59106a 0x9d4013878f1562))) (q (q (w 0x10ac07c884094b3 0x320428c8c71107e 0x195c463896f0dd2 0x20c40a684f118ca) (w 0x12bc419850f106a 0x211440a874b14b2 0x9d4013878f1562 0x29e41bd8ad294b3)) (q (w 0x29660288a591076 0x20d43b68159164d 0x391253cc4f10a02 0x20cc41884af13da) (w 0x1e3c558874b0a1e 0x1db24f6c275004e 0x145a569cc9b177a 0x2b4c46386e9161a)))) (q (q (q (w 0x27b441a8831183a 0x1d2c4228da714f2 0x9c028878f1562 0x38fc1a44a7984ea) (w 0x143c1b981591066 0x13c428088350eda 0x8240fb4ad3908a 0x210c13e82810bea)) (q (w 0xd2c33782df0442 0x52c31083730692 0x2f4078876d0276 0x23a40cd8bbd0332) (w 0xc3428b86f30d06 0x2b4c41a882f0f66 0x9d4013874b1562 0x27ec6404c9b80a2))) (q (q (w 0x20fc09d8cbd8332 0x21044a180f91bde 0x250e28c8c710856 0x27f435b842d0849) (w 0x2f4078814b0c52 0x23a44b4819b0332 0x12cc4a186f30dd2 0x20c460e8c9b0962)) (q (w 0x20ec56989ed106a 0x1d2c3c78ab114f2 0x20bc3d98275004e 0x250e52c80511072) (w 0x284c320c6411081 0x2ac44a181df1062 0x1443a5878f095e 0x19024f6c275004e)))))) (q (q (q (q (q (w 0x319446386e918e2 0x143c41a883109e2 0x1e3c55889ed1066 0x250c0ef8027108a) (w 0x1906028881504ea 0x3b418f82df1295 0x145c37988e90336 0x252e422883509e2)) (q (w 0xc8442080ed1b29 0x12a430682170a9a 0x20c460e84f11296 0x27b4419850f106a) (w 0x144422878f1562 0x19044a18275004e 0x276c1ba8d7080a3 0x3234320c1b90726))) (q (q (w 0x299453587289287 0x6e45d2494b98a6 0x252c3d18ccb0ca2 0x27b613a89930c36) (w 0xae43bd83770721 0x1e8c0dc8cca9427 0x10c44f689db1426 0x146c24085fb1286)) (q (w 0x140408b84810c96 0x1e4c32089f49287 0x329c58e4641822e 0x23a43208e450ec6) (w 0x250e28089430de6 0x2d7a4f6c9930e51 0x6e458049f58372 0xc160d483049427)))) (q (q (q (w 0x250c52cc19f035e 0x39143204943822e 0x145c37988e91b96 0x197c08b8a591286) (w 0xddc1ba88828c83 0xe44509837e8cbf 0x26f63dc89bc9287 0x29660ef81e1057a)) (q (w 0xe0c02884af0c82 0x27dc2b587328c83 0x4455f80cd1682 0x34fc30d831f0226) (w 0x1904325873385be 0x45c1c1805104ea 0xb44ea46418902 0x2afc06684e894f3))) (q (q (w 0xc7418f81fd0226 0x7f422b811295a7 0x115e18e831f0bc6 0x6c1c883770ee5) (w 0x2124438881b0572 0x32363df887d0f7a 0x292c1d6860314e5 0x326e29a8cb3166e)) (q (w 0x348c22885350e52 0x299416382d5191a 0x1dca646ca7b0a46 0x276c665c01b0372) (w 0x1ef442488711036 0xb1c0d487bf10fa 0x2c4659804a99a3 0x2f440768af50856))))) (q (q (q (q (w 0x30ac15b807500c6 0x4ec275817502be 0x76a68fc4e909be 0x276c68f83f514de) (w 0x334422889850e52 0x190453282d505c2 0xe0c02881170352 0xdc5e84cd184ea)) (q (w 0x186a68fc321094e 0x352e13a8d458b42 0x3234668838300a2 0xe0c02881a90c82) (w 0x1fc0c84c8d84ea 0x78415f894299a3 0x15a4569494383be 0x1ee43b9445788ae))) (q (q (w 0x6a422b82c70036 0x21c442487bd10fa 0x186c08b8c8d1036 0x115e1c180510c82) (w 0x33542b4c299009d 0x115c43b857b11e2 0x216443c80930862 0x250c0d4887d1036)) (q (w 0x24fa22bc641191a 0x65c1df88c71c4a 0x137c09d84eb1966 0x43c08682f7138e) (w 0xbde2288d1f01da 0x115c1c180511a96 0x115e0d48c8d1286 0x21e2205c1b90815)))) (q (q (q (w 0x3204638887714f6 0x195c463896f0dd2 0x21640a684f118ca 0x23c6436887d1036) (w 0x181c4a1c4bb0aa5 0x233c5654ad38c12 0x145c37988e91456 0x183425481b91336)) (q (w 0x32cc68f855301da 0x1ca44ed8ad3192a 0x9d44c98a6505aa 0x28ae1c180510b36) (w 0x15d4137826b0721 0x13c46ca4acb847a 0xe44134818e991b 0x28ac478426986ee))) (q (q (w 0x186c0d4864108ae 0xfea515c38300a2 0xc8421082030016 0x124c5c885b10a12) (w 0x181c1bb826d04de 0xae464a83910c12 0x264c30d894b14ca 0x2e4630d85a108aa)) (q (w 0x314c4a58c9b0bb5 0x2e442d089930c36 0x2f9c446494b8c36 0x9d4515894a9723) (w 0x6a4320845711e2 0x27d222bc38300a2 0x296422b48f186ee 0x20b40a6888c88af))))))) (q (q (q (q (q (q (w 0x23a455a89d69297 0x145c4fb86f30ad6 0x186c07684a90926 0x85c1b7899b0c1a) (w 0x343c39982f70722 0xb7c18f8afd1352 0x43408781cc85ef 0x1ccc2288a8693eb)) (q (w 0xc7c291860d13ee 0xbdc4d4831d042e 0x9d422b82f785be 0x6a408b838300a2) (w 0x1cce13a8a6488af 0x206a515c09311e9 0x1ef442488711996 0xb0c56947bd90fa))) (q (q (w 0xc0c1c883930f7a 0xb1c06782e905fe 0x115c32081a90e66 0x206e1bb8ae08f7b) (w 0x3422438ccf11abd 0x2a3c00682e905fe 0xc844388b0704ea 0x3602438c993063e)) (q (w 0x2ad628b851b0862 0x2f9e41682291175 0x1ef622b87bd10e1 0x2afc190803717d1) (w 0x1ef2438c4a1094a 0x2fac49047bd94b2 0x9d43de89219326 0x24c21888dc9937)))) (q (q (q (w 0x332e43c885911bb 0x1fda66ac2d11a0d 0x264c18e8d131a72 0x3b4665810f0406) (w 0x326c3de86410352 0x33745324ccb84ea 0x9d464d84571326 0xf6458d4ccb9996)) (q (w 0xb446af8553074a 0x7846b04b1b94ca 0x341e2fa88b099bb 0x17d44344d09917a) (w 0x23a47218d4b90c6 0x3b46848ab50de6 0x31ac1c8832106de 0x33740f181e11422))) (q (q (w 0x115c0d487bd1996 0x21b46468878956b 0x2c6a436c87d192e 0x1ef422b82751936) (w 0x323422b8cdc991b 0x12a43b3886c992f 0x326e5f288b890db 0x11c407684e310d9)) (q (w 0xc8418e8b57067e 0x182463583910be6 0xe0c0288a110c1a 0x325c0f181e10952) (w 0x115c3de8ab5191a 0x115e32081a9022e 0x1a4a2f9c729063d 0x3c68a46418126))))) (q (q (q (q (w 0x53442d47bd8026 0x66c0cb809317e2 0x2994109839090db 0x310c40e4ab5863a) (w 0x1d8c66486969887 0xe441a78ca70b6a 0x299416382d51956 0x14453d87a104ea)) (q (w 0x1e9c3c68a590706 0x323622b8d6508ae 0x2c2c14c804f0ec5 0x13e3d1857b1392) (w 0x2f2c1d683f31595 0x30c468f8cb3021e 0x17bc2f68c9518ee 0x1e5452c8ad314ca))) (q (q (w 0x1e7413a879f0bf6 0x14402787a11aca 0x10c43d3878d0706 0x266422b87930f46) (w 0x10c428d804f8dda 0x115c3c98c8d0f46 0xe4c3dc8ca69597 0x32360cf81af15a7)) (q (w 0x2b2e22b81171596 0x152c5328c951495 0x13c6384c978a9a 0x18343048c970f46) (w 0x2b2c25484af0f2a 0x1e4c13a838300a2 0x6e4569404f88ae 0x13c28087631597)))) (q (q (q (w 0x45c64684570f4e 0x3345b4404f88ae 0x1b741a48347063e 0x2482569c2df1a7e) (w 0x2b4c6b24b6999ba 0x9e2027c457009e 0x6ba22bcdf106ee 0x99c52c875906ea)) (q (w 0x2b4e0cf8393072e 0x32363b581411039 0x6e43accba50eb1 0x27e264bc73d11e2) (w 0x31ac65149f98206 0x6c64b4cab9326 0x2b4c52c8a65058e 0x1d043a687490ec2))) (q (q (w 0x2edc1bf47418eae 0xe4c15e82b708ae 0x264c3a081bb072e 0x347a22bc04f04ea) (w 0xdc10147418216 0x112c10a8aee8eaf 0x296608584a10642 0x2b4e5328cd91945)) (q (w 0x27b25dbc5f50ebd 0x32543044c9785aa 0x1d0653284bf0e82 0x1d02565c4571595) (w 0x1e7c64584bf14b2 0xe0c02882751596 0x1d0622b804f0e7e 0x1e7c3a085f50f49)))))) (q (q (q (q (q (w 0x233c3ba445788ae 0xdbc58e4741942e 0x1d6c17b8bb694b3 0x13c1c1805104ea) (w 0x49c30642f788ae 0x343c18f8217072e 0x9d416f8afd1352 0x293a565c45705ee)) (q (w 0x9d45b48b1b1422 0xbde17b8acb08ae 0x293e0cf8cb71981 0xdac1b68a110c71) (w 0x29044c98393072e 0xbdc0cf81a5149e 0x242c13e42f788ae 0x18e63bc86389217))) (q (q (w 0x29923bcc24505cd 0x1b741c782bd1a72 0xbdc39f879d0376 0x13e13a804f08ae) (w 0xbde45785fb10ed 0x1dca22bc9c51111 0x36ea3cec77b0bf6 0x164e2ca8593082e)) (q (w 0x2b405983d70095 0x16561bb897487af 0x368a43bc21d1a05 0x143c692497584e2) (w 0x14c62988d90949f 0x367a565c3711b99 0x102c02b4bb782aa 0x322e30c8dc88817)))) (q (q (q (w 0x2c3a651c0cf1a09 0x14a437e4b0f8c32 0x1c36295870c8dfb 0x1622385c52b0e15) (w 0x69400d45898a56 0x1b660f386d88037 0x31aa38ec1e70e39 0x264c5834c6b9326)) (q (w 0x28de66d8a36960f 0x265a65bc59f1a69 0xaec38e499799b6 0x27be0d289ee8e3b) (w 0x2bc2526c1b11499 0x49c3b24af1834a 0x2b040188bc88ecb 0x33061328d6c9793))) (q (q (w 0x1dda664c57b1129 0xdac6104ccb8372 0x5641a54cd986da 0xdd44484cdb86de) (w 0xdac50882789a07 0x53a508c2671326 0x9bc67a414f83c2 0x34560dc837e9a0b)) (q (w 0xe5a692c2dd0395 0x186a69ac5d90566 0x13c428b4d658b3e 0xa941ba86509adf) (w 0x36061cb83930556 0x1dda4a4c3771291 0x3545544d918342 0x2a9e1d78aa69b3f))))) (q (q (q (q (w 0x24f62a385451279 0xa4a6d1c45109c5 0x7846414da7846e 0x36ee15283909907) (w 0x36c32b4dc986ee 0x372e22884de81b7 0xd746e6c13f066d 0x19bc00081f69bb7)) (q (w 0x60e1863d0d0a 0x4293852b0ab9 0xa0412a82ef0412 0x8a448080b90672) (w 0x196c49987010cfe 0x186a000c14d0cae 0x2a5c53240b98b3a 0x82663982908387))) (q (q (w 0x13cc638892f1901 0x285c3bd42ef8286 0x463245278f3e 0xb746ae40018126) (w 0x19be1708d5c8abb 0x1b41498aa918ad 0x315e04a8ddc952f 0x1e3a639c1c919e9)) (q (w 0x6f26eecab1182a 0x379605a80b100e6 0x5f605a817d0161 0x37a613d8e690501) (w 0x37b640a81b30e91 0x38426fec91f0615 0x26da572c4f115ca 0xd341a48221069e)))) (q (q (q (w 0x2336466838a9c07 0x381606f81b5025d 0x371a051c0a30f1d 0x6d40c34dc78486) (w 0x239e47388349c13 0x28c0d881ab0ec5 0x20c40d587928147 0x20f40d5879e8363)) (q (w 0x1ed40d586ae9c17 0xd4c1a8893c9c1b 0x2f421a8c38b0b5a 0x1ba4076892d15aa) (w 0x24f62188c7115ea 0x1a8432d899906a1 0xb843f04351918e 0x2b562cf8c568fc3))) (q (q (w 0x63a378c6f11889 0xaa4441447d88fa 0xe942368ce098af 0x6d40594ce188be) (w 0x335e0768cd69c2b 0x8fc70cc0951719 0x33866708bd09c47 0xa42712c14d0f4d)) (q (w 0x38b62ce82af03f2 0x22125f4cabf17d1 0x3542f14e2f8ba2 0x31943d34e3181a6) (w 0x38e62398a4a9c67 0x38f63d08c810f25 0x31d441dc1ab1075 0x392e3eb85069c7f))))))))) (q (q (q (q (q (q (q (q (w 0x3872726c0ed1c85 0x363a727c93306ae 0x28b419b4e59821a 0xb1c2da4e618d2e) (w 0x8ec2c78d369ccf 0x2f260068bc88b1f 0x4a734c23f0699 0x178a735ccf7128e)) (q (w 0x39c61708e6d88aa 0x2f4a739c3f109bd 0x5742724bd3821a 0xf3c1df4e7587e2) (w 0x39e631883389cef 0x2506479829f1281 0x16a2739ce731401 0x376c40c4e7b853e))) (q (q (w 0x187a73ec7930ee2 0x15ec566461f8442 0xe9c2278a00959b 0x7340ed8c729cff) (w 0x3a061e5849e98e7 0x3202741c2450391 0x2f0440746f18de2 0x2f06409880d0ed2)) (q (w 0x22ec4358c811119 0x115e22b88869d0b 0x25344b78e85099a 0x1b3c10786629d0f) (w 0x2c845bc824f0a5a 0xe2430a8465088e 0xc401684a48cc7 0x21142bd8ccc8063)))) (q (q (q (w 0x1db441a883f1062 0x31433146cf9082 0x3a260a684cc999b 0x1d546bd87e50f31) (w 0x22ba3f2c805112a 0x2172745c80d0bfa 0x6ac41f41b18362 0x6ac41a4e8d912a)) (q (w 0x1bc60a686f09d1f 0x2712748c0bf0d09 0x1e641ab8a75126e 0x225c43f88951af6) (w 0x1b8c7304e93906e 0x3a3c3cb4e9581da 0x3a5e74687a09d1f 0x157c04489e90bb1))) (q (q (w 0x23a44d288fd18ca 0x15ec53a86e50dc2 0x21fc44a8d7b0f32 0x17f441249e9912e) (w 0xf946c18db89d33 0x1d2c0d0878e9d37 0x69c39e41a18eda 0x50c1ae8db89d3b)) (q (w 0x302a74fc3e50287 0x20d2750cc910366 0x10c428e4be197c2 0x2bca751ca9b1082) (w 0x1f4445184650b02 0x27147088617041e 0x3a961ab8b79163e 0x21044e2857b0f6d))))) (q (q (q (q (w 0xf942658ea31d4a 0x24b437986a91902 0x1bac4a686e91342 0xd5c22b4ea38a2e) (w 0x2b1c39b4ea5906a 0x22247528431158f 0x20fc710878e9d4f 0x1aa44968b21106a)) (q (w 0x3aa628b86f30dd2 0xd5c19c80c10cc5 0x20fc0a688cf1d12 0x253475187a10f9a) (w 0x1aa44748631125a 0x145c37986e90dd6 0x10c456389c48cc7 0x2b1e1ab81ab0f46))) (q (q (w 0x21043c784311665 0x198c74b83e5158e 0xd3c1c946639d4e 0x1bac4a68a47158f) (w 0x12a427581b90a2e 0xaf405b4b338a12 0x23c46f88d71008a 0x2ccc0cf81a90e9e)) (q (w 0x107420a85090f26 0x1e8a599c4730a0e 0x3202710c8891c42 0x268449683e50f6e) (w 0xac40dc80b28f6f 0x319447e85d90112 0x3a6e1148e9a9d4f 0x3aae6ce80f31195)))) (q (q (q (w 0x141a756c1651521 0x132a757c3a3074a 0x8a42da85611516 0x268449688df07ca) (w 0x225442886bc9517 0x253430a852d1516 0x171459086a10d46 0x2ce42ec8d7106ae)) (q (w 0xa6416082b50576 0x141c20a841b0b7e 0x168c27585230fae 0x23a45ff88fc9d63) (w 0x53474486e50dc6 0x2c7c31888729d67 0x132c35086e51d6b 0x2a2c2fe829d0536))) (q (q (w 0x1e7c35e83e50452 0x1e6c3c887930f42 0x176421f8eb30f32 0x3ac430c859d1496) (w 0x3abc2d185c509d6 0x8a47074eb186ae 0x383e14c82b50bb2 0x1c7c17c82f31225)) (q (w 0x145c30a842f08ce 0xd5c37987390a32 0xbcc3548eb485e7 0x26dc14e829b0bfa) (w 0x16742ec82290126 0x105420d8e0f0b7e 0x22143eb850707fa 0x1e5c443885b0a46)))))) (q (q (q (q (q (w 0x3ac443f884b1102 0xbce2e284eb06ae 0xad42df857905f9 0x10ac216842f0b3a) (w 0x319428c85170bb2 0x24b447486e90e5e 0x20fc0a68c810dca 0x20c441788370f1e)) (q (w 0x13ac1798839106a 0x9c30d42f38b8a 0x105423785069c1f 0x17942bc85bf0bbe) (w 0x185430b82b5058e 0x18c439785d9066e 0x36e4372892d0452 0x3a340a683e51902))) (q (q (w 0xad47074eb189d6 0x141c20a841b0b7e 0x1e646ee85230fae 0xd5c17981b11d62) (w 0x4dc01583be9d63 0x37740858eb3894a 0x3ad60cf8799195a 0x5341f282291b71)) (q (w 0x16742ec8eb51d1a 0x13ac1ab8eb10c32 0x3a3617981b11d5e 0x2cac59c8e3f0b7d) (w 0x105420d871d0216 0x1f5c2fe85070ff6 0x37740cf8523107a 0x14f42144e3f906e)))) (q (q (q (w 0x20f42ec8c1d0e06 0x1b843628e3f0b3a 0x20fc0a683e51902 0x6c42758e8d0f1e) (w 0x3a3c43f470385e6 0xbce17987031c7f 0x11e431881650bbd 0x185c283873908de)) (q (w 0x59627585790836 0x1a8435188df1d59 0x3a3623c86088e07 0x2e42908ead8a0e) (w 0x16346184eb1856a 0x166c2e085bf0a9a 0x3ade20a8eac9d6b 0x31d659c8c751d6a))) (q (q (w 0x176435088c718c9 0x3ad614c82b51642 0x217442f88470d79 0xa6415a8eb50bb2) (w 0x3adc2df46bd8b46 0x31d40a681650d7a 0xd5c179859b0b8a 0x37747588e0e82cb)) (q (w 0x594179859b0f32 0x42c0138eb28d7b 0x17f44028c759d62 0x6ac0d388930eaa) (w 0x3abc0b2819f0d7a 0x25bc744416585e6 0x31945258657087e 0x1fec75885d900a2))))) (q (q (q (q (w 0x20c475784eb0bfa 0x1e3c179883d106e 0x31d43fd46bd82ca 0x1af40cf8ddd0bfa) (w 0x3abc0b28837107a 0xaec441416585e6 0x105439546bd8582 0x2ce435e8ead0e57)) (q (w 0x596179859b02ca 0x3a22179c0930bb1 0x34d25a7c14d169e 0x17f46c64c75809e) (w 0x103c333872a9a6b 0x3ace50985089c1f 0x2ce4688416582ca 0x1cac2b782bf0572))) (q (q (w 0x28ea15cc59b0836 0x200a75ac00d019e 0x148c7254eb78bfa 0x392e2ce82b50e56) (w 0x1b944748c650bb2 0x53442281ab1d0a 0x226c43587a7111a 0x4b43ed4eb989d6)) (q (w 0x10fc2158a4b1afe 0x25bc3748e890a32 0x17646328657118e 0x3ae42aa8b391d62) (w 0x168c27588450356 0x1e9c435889b1d5e 0x5967598165111a 0x2d1619b8b450c29)))) (q (q (q (w 0xcda758c6eb18e1 0x18c47438339199a 0x246463886f30dd6 0x10bc3664ccd98e2) (w 0x247c26585190d9b 0x3ae635086a7125a 0x2c845bc820f15e5 0x3a8c2338eb9163e)) (q (w 0x18542bf858107ca 0x10b4366457f8c2e 0x132c28c846388c6 0x1cbc39b892d123e) (w 0x15fe1f28ea30afe 0x15fc31880bf066d 0x6ac3728657119e 0x1e8c710814d1c9e))) (q (q (w 0x15fe2e287d11146 0x5340d587031999 0x1f3445b883f0f42 0x263464045818b8a) (w 0x60c05946cd8af6 0x10ac3a781b50266 0xa6404480ed0232 0x23fc46785170a32)) (q (w 0x195c3758b1f1642 0xd5c0a68e4f0e06 0x217441887930362 0x14f470540b389d6) (w 0x26846388c450ab6 0x10c439789cf12d2 0xf942bf89c50af6 0x60e2408e930b02))))))) (q (q (q (q (q (q (w 0x37a414f853b0b59 0x167c11084310bb2 0x15d43cf87a30f32 0x10fc2e98e89154a) (w 0x342c6ee455b89d6 0x1e8c3cc8c710aff 0x175419c814d195a 0x18642b98aa50442)) (q (w 0x266448f855b1496 0x103c3418631125a 0x1cbc39a87370836 0x11e430a85070e72) (w 0x2cc0c18eaf0bca 0x182427581650a12 0x271449b8c808307 0x31c4163857e8ab7))) (q (q (w 0x1cdc318891f066e 0x13ac2f286150e72 0x5342fe87fb0c12 0x21043c7883d106e) (w 0x59428480b30306 0xecc1fe871e8307 0x1bc436684670a0e 0x148c41f86630fae)) (q (w 0x20f441785c509d6 0x53441b88410862 0x2ac463844678f1e 0x3a2449686e91a16) (w 0xcc4275843f192a 0xefc4fa84a28aff 0x17642ea8c4d0486 0x186402885730ade)))) (q (q (q (w 0x106c207857f1496 0x210475784790a0e 0x119c304883702ca 0x1e3c41e85fd0ff6) (w 0x2cc0c1835706b2 0x2ce0b284810a12 0x38720c1ce790e71 0x15fe32b84679266)) (q (w 0x16060d480f31b29 0xe5a39acc5d0f45 0x154c30647cd93a6 0x142475781b90f9a) (w 0x2ce0598165131b 0x182474785e506f9 0x20d41ab887f0862 0x2cc444885b09d6))) (q (q (w 0x167c2ec40b382ca 0x5944c680b286fb 0x6ac3988a748167 0x10fc52e87a68e63) (w 0x3abc44d8a4b0862 0x2114435888d09d6 0x26360b280b3117e 0x176421f8c4d1475)) (q (w 0x319474486090baa 0x23a44968813154a 0x1ba42fe80ed1176 0x2bd41ef83e50de6) (w 0x5340d587310a32 0x3abc44d87a70862 0x211445a898d0c32 0x59445f888d09d6))))) (q (q (q (q (w 0x1f6a0b2c0b310d6 0x1f6a4c6c5c71be2 0x6e447887cd1672 0x2636478898c939f) (w 0x2cc0b289cf0a11 0x5960d18e9c8167 0x225a331c6631d25 0x393c51c49cf9992)) (q (w 0x274e41887930362 0x17642ee86311ccd 0x132c49885b49473 0x176c2ee843f058e) (w 0x2a2c39786150bca 0x20dc44a835707ca 0x21744e9885a9263 0x297605c85d893a7))) (q (q (w 0x2b0c3d049319262 0x17642ed8c65087e 0x265c2e1859d0c06 0x1ba414c88e9125a) (w 0x377428b8ea90de6 0x13ac25489d31262 0x179405c8a389263 0xd5c28b8ae70de6)) (q (w 0x20d443f88871d1e 0x148c4e986631262 0x12a42e284eb0902 0x11cc283841b082a) (w 0x265a498c0b3097e 0xc3c4394a398b36 0xa7c1be430f866a 0x704110870b0ae6)))) (q (q (q (w 0x185c1078259061e 0x18c44a68b1f16f2 0x1bcc375852d0d52 0x155428b895f15ce) (w 0x35942ec425986ae 0x28e444b829f06fb 0x69c3818b210532 0x1e643aa8357029a)) (q (w 0x1054275887f106e 0x14b625f84730a0e 0x103c20d83fd04b1 0xdf212cc4eb0952) (w 0x96441a878f18ca 0x377428b86f311d2 0x12fc49889d30a5a 0x141c25485c509d6))) (q (q (w 0x2c72296c0b308e6 0x148c5a28703869e 0x1b9449686310e5e 0x13ac3cc814d14ea) (w 0x21fc42e889507ca 0xb0c599470b8a12 0x18c470e834f0722 0x6a428b86f30dd6)) (q (w 0x12a4275874f0f26 0x1bac3db8a569263 0x10c42bd85150dd2 0x34723dbce8b11ca) (w 0x37246c0865102fe 0x228414c89c894af 0x254a450cd1d0722 0x1bb44cc88a102fe)))))) (q (q (q (q (q (w 0x29ac52b84310a2a 0x13ac30d81eb1b92 0x284c3db804f0bb2 0x142425484eb1262) (w 0x1c2c23985070752 0x13c60148a1897e 0x2e444285d90bfa 0x147414c839492a7)) (q (w 0x115c21881b9069e 0x23a44a689531112 0x6a428b86f30dd6 0x216c3a988870f2e) (w 0x13ac38584bf1142 0x2cc28484a90662 0x10c4444470b8a5a 0x1ee444848a190b6))) (q (q (w 0x14240dc8ba513b6 0x13c1be49538a5a 0x3b450384a686fb 0x24f46ff843f1582) (w 0x6e421881a9143a 0x32b44728c91029a 0x303c20e84151426 0xc9c27584a9097e)) (q (w 0x1424283895306fa 0x14b438580b308e6 0x1c2e51185ba8a5b 0x198e2e2866313a5) (w 0x24c642e893110b5 0x5340cf8ac70ab5 0x22543cc889713d2 0x388445b49538c32)))) (q (q (q (w 0x27a61f28a0493a7 0x25341ca834f08ad 0x147437581b90532 0x22240d484310a2e) (w 0x1d4c43f88870f2e 0x309c1cb439589d6 0x29ac02885d90372 0x148c3db831f1ce2)) (q (w 0x142424b839512a6 0x1c2c33189310706 0x231423985070836 0x12a430c848f130a) (w 0x14b425f848109d6 0x5343c743958166 0x18c4590833b106a 0x377428b86f30d52))) (q (q (w 0x395c16382d51826 0x199c301854d0bbe 0x13ac51c85bb0532 0x8844c288c50952) (w 0x339222bc6190ae6 0x201428ec31f18ee 0xd5c0d3814d1d56 0x21fc41b87550f32)) (q (w 0xcec51687fa8cc7 0x20f4318814d0bfa 0x96437988350f1e 0x115c3318ddd0a2e) (w 0x125c25485c509d6 0x15cc110856f097e 0x123c4c28b15072a 0x141c20d86191d5e))))) (q (q (q (q (w 0x96605984730a5a 0x115e43f8c650f31 0x1bcc47481a91d4d 0x324421883270a2a) (w 0x304c60788e5195a 0x15bc12c8a130a3a 0x106c20e84bf072a 0x3abc28388c5162a)) (q (w 0x123c24b89850a12 0x12a4275852d0c32 0x29d212cc0b308e6 0x3a121cac1ab1436) (w 0x1ba4496888d1c4a 0x12fc3b081b30a2e 0x1762296c4eb0952 0x1f6a331c0b91c66))) (q (q (w 0x7fc4f88e47187a 0x2c2ec843f0b3e 0x24f46328e890112 0x22fc3d38b91029a) (w 0x1bcc474888d0cc6 0x6cc28b86e9125a 0xcc443585fd1026 0x12a427584bf0ec2)) (q (w 0x226c422852d116a 0x395a331c2590166 0x31942ec8d6b046e 0x125c2b989f10f4e) (w 0x204c3318619091e 0x23a429688b50bfa 0x1d840d985170de6 0x12a42758845097e)))) (q (q (q (w 0x2c5444d888d10d6 0x106c12c88ad1d5e 0x14b605984730a0e 0x1e9c53a81a91435) (w 0x223445d83e509d6 0x12fc3b084a910d6 0xdf42fe88128cc7 0x1474409437d9136)) (q (w 0x22d40dc85fd1602 0xdf430c84970ade 0x106c2968663116a 0x3abc44d8507162a) (w 0x11cc12c88ad0a12 0x68c3cc40b38166 0x28e05188370eee 0x4c606f81050261))) (q (q (w 0x9663c984310f45 0x23d21bec10f1611 0x67c6da452d81e6 0x1c2e6c183368cc7) (w 0x3a2c6078ac50bb5 0x2a4c26647b78a46 0x1bcc3188d830e16 0x1d8a385c6e9125a)) (q (w 0x6840b2873f035a 0x18342a689208343 0x22b64958d9a835b 0x22dc3d184c116a5) (w 0x24c631186108983 0x1ce44748bbd1959 0x87c296493d8c2a 0x87e3ae87a3101e)))))))) (q (q (q (q (q (q (w 0x254e3b485fd0ef5 0x8cc394493d927a 0x2bdc5a64a0785b2 0x288e5bc8b7a9437) (w 0x281e1a58a070691 0x28b615d82c11045 0x132c21284630a2d 0x231c4b786c50dd2)) (q (w 0x2a82231c6570cb6 0x28e625084a5087e 0x1fbc03481510391 0x10fc5cd4a579a7a) (w 0x28e468f84a91517 0x29ac516872b0c32 0x390c0768e990ff2 0x6ac65e814708c6))) (q (q (w 0x141c40f878d17e2 0x208440a85d907ca 0x13ac2408819104e 0x148c3eb80b30b8a) (w 0x23a472644639c96 0x24c37284a91472 0x2a4e65684cb1736 0x176c3018e510b85)) (q (w 0x2a4c21f8a4b0bc6 0x304c2918e8b07ca 0x380a549c5d9181e 0x24c65e813b1ca2) (w 0xa646078e8b195a 0x2a4c30c85bf1816 0xea47578bb509d6 0x118c283841b082a)))) (q (q (q (w 0x392c2ec85230fae 0x32b40d58c089527 0x2a4c550cc131c16 0x2a1e543831e9527) (w 0x27dc543812d1351 0x118c5498aa585be 0x315a231c5231c96 0x16742dd872b0a9a)) (q (w 0x200a549c41b082a 0x141c54985fd154a 0x118c40e8885176a 0x3acc05985230fae) (w 0x2a4e0a881cc88c7 0x22da552c49b13a9 0xe1c4e44ac38862 0x268448f871118e2))) (q (q (w 0x4e21c3c4310e0a 0x174c30449c9808a 0x5440e48346958b 0x286e57b8a1b1206) (w 0x1d3c0d98ae913d5 0x217441888670ffe 0x2a4e0aa8a9293d7 0x10a421383e51585)) (q (w 0x2b1e39a8e289587 0x27124e7c9cf1135 0x175c30448ad915a 0x2bde5db801295d3) (w 0x1d5414f80931835 0x201444b8bbf0f32 0xc4400e4b09906e 0x366c29482f504b6))))) (q (q (q (q (w 0xa7c73787e71c52 0x69c584401d837e 0xc4641b87990eaa 0x2a1e16f8a8713ed) (w 0x38a2584c91f18e1 0x14f44f44b1d9d1e 0x1ba44b489a11186 0x20543c681ab18e2)) (q (w 0x206441383e509d6 0x2cce40f882d1052 0x324a5a6c5fd0ff1 0x37244118d1d02fe) (w 0x2d34535804f0bb2 0x148c412881f1666 0x2d4e11f81c89667 0xd2a574cae91495))) (q (q (w 0x184409d872f0c3e 0x187e2bd83e50d9a 0x24b460986e90ad9 0x2f422b6c4a90f6e) (w 0x2d0439481fb0222 0x157c21f82210bc6 0xd3c1b989a10c66 0x184430f813b0e5e)) (q (w 0x15ec2b685e50d9a 0x8c429183e511ca 0x148c5da84bf1d16 0x146429c8e0a83f7) (w 0x1b143748c450b4e 0x24b42bd84311332 0xf9426588e50dc2 0x10fc6098e8b0adb)))) (q (q (q (w 0x3abc0fd8a4b0462 0x1f5c2838c0f0752 0x118c0598b330a46 0xa420fdc4eb0a12) (w 0x1ca4306894f0436 0x10fc2af85e30442 0xdcc39786331342 0x15ec30f8611069e)) (q (w 0x148c5da83e511ca 0x169e30485e51d16 0x2efc3cc81a70d21 0x377457247b7906e) (w 0x179430f834f0f6e 0x3a2c2ed88e51922 0x169c25484bf091e 0xea40fd86190462))) (q (q (w 0x148c3eb8507181e 0x142423180b31666 0x2b3437541fb89d6 0x12a428b88e50b4f) (w 0x10fc2ed8a4b0bca 0x2a841188e8b0ada 0x366a2b6c5231826 0x1ede41b8799034e)) (q (w 0x247c3db8ddd18e1 0xd3c39c87370d52 0x187e2bd861f0c22 0x176c3dbc48f0c11) (w 0x324430f8acd8bca 0x9c1188e8b11ca 0x303c0fd85d90ada 0x2cc2848b3309d6)))))) (q (q (q (q (w 0x7ee23185231d5e 0x295c0bd8b530699 0x35142b6c2df189a 0x277230fc5231ce2) (w 0x27dc30f8a578936 0x14242318b3303f6 0x2ccc52c85230166 0x7ee23185090166)) (q (w 0x142475b8e710ad9 0x2cc0fd881d110a 0x2c7443f456d8a46 0x15ec42d84eb106a) (w 0x1604401461f911a 0x1e5c3a9887f009e 0x15b43f4861f1482 0x216c40e88871112))) (q (q (w 0x2cc275846303f6 0x103c4b041fb8a12 0x6ac63844638836 0x187e2378e388adb) (w 0x203c402856d0f15 0xeac283456d8ffe 0x11e46db43a98752 0x2d3441243ab88de)) (q (w 0x1e1a23cc0b308df 0x723c3c96f129a 0x17f46f488931c16 0x19f4375856d11ca) (w 0x303c11887870d46 0x8ec6b682071816 0x17bc2e985750442 0x1824574843f0bca)))) (q (q (q (w 0xcb46de401d9496 0x18743f38e2916f2 0x201c3fd86a9129a 0x3bc1cd83e70f56) (w 0x160437986eb01e2 0x324428b8d951986 0x8c46ee88e5195a 0x12a425f89eb0622)) (q (w 0x762ec84eb003a 0x721f3cac51495 0x103c20d83a914f6 0x187c283847908c6) (w 0x3a00ec1fb1d5e 0x72411d81750f9a 0x11542f783470692 0x2be4525860915d2))) (w 0x34986de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,31738066279019207557824551),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(13,2535548817783202240660741470543901),(14,601705962630126209028945526875),(18,62871522110316105037971596),(19,14966702233),(24,999917878961627271),(26,13423403191),(33,7969961806681882173575),(36,116561924137097),(39,106115153797167),(40,1004403328727646255),(42,747805852612901954708832616486),(43,117660630597718),(54,1094495120404078731),(55,37782510941182860168790047),(69,14631485530),(78,66196547657538609962229900),(81,12886179873),(83,119853277749278),(84,2914887322415409610766),(89,1094496220117393467),(92,16175055023),(99,127242468005662085500534803),(100,119859250946183),(109,5821517076411306152600224191979546),(112,64383048328715367900954771),(123,846779546565230738),(124,1085496717779533997),(125,7674566196924746129544),(142,46528334626506628647488815721754034182),(146,279805884528888647386187292704),(150,16175005865),(152,65289927079803932852248712),(161,37782326473734976247775261),(167,16241795241),(177,119859250954395),(178,702645109115854879),(180,1026939475988119733),(187,23878388113937700028153887),(190,7674696811760306995336),(193,1715904447336759322),(194,121508719665298),(201,8043627195683594010770),(208,105563586494497),(214,8892303527162938843310),(215,85772108308513),(216,12885540897),(225,100617260769454),(226,194621209362531),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(244,6510814431904284138174343830298638),(245,16040878255),(247,2089335797133173826439968242941962),(250,10846928735012546469894),(251,10847144912192706764806),(253,1094503367144325335),(256,100067236446375),(257,95668787273862),(258,100066833784966),(260,71939720181063231424790694),(262,197919140020263),(271,326701315751127591681119802065708235620366),(274,2170465435547780508135207559380998),(278,163425616307353245215308726278),(279,777516413555760094553181634604),(280,1491068),(291,837765199746654346),(292,1076485117055426698),(293,1053944578930204810),(299,212523165492200682788326650029407069528578917757329434),(300,131947905556510),(308,8117436682278578372756),(316,1026921332435419304),(348,601711705544291723930903331009),(354,594274090083935937877033205900),(358,11585073225236054728730),(359,11289920813158069854226),(370,195614173281016867888986054670),(371,100615112966278),(372,1089973376486105234),(375,279806791223248854758038175773),(376,6863008500583537827867),(377,95662813470735),(379,15705227370),(382,63140865383266934065693321275441217602),(386,58336869623076882640805913),(389,12987016787981637378080),(391,6368958896100940945220405467365416),(392,4868315635840297930535970645073967),(393,8670987650769452613770),(395,86747548824779654812786702),(397,100616455241779),(402,53332555817038),(403,14631223386),(416,8781708637711678005421),(418,6899906541816393212043),(420,330793511344467470201311728790091370815645),(424,26216945751939740300780551935304179265296927047712),(431,122609976393818),(433,12482961466),(445,105565801365660),(446,8191327264457543311495),(451,7362824205291480153206371719323709),(458,240188176272918688670088126495),(464,14794739153262386675778),(468,15369740506),(469,1094496219781619895),(472,16617114724944771795730637837180223498),(474,118477903405421912725274630),(477,12027736550504451858438),(486,68916963067816319242567830),(491,53198934889711962890010758),(499,8966140058998543147208),(501,20771479611373918284407259527203119136),(502,12175328519691929477130),(511,1360181098864492558),(514,517249969260297448407461202620828797698114),(517,117660227706966),(520,1071985919098724522),(544,57491443542417847953778846112267059206),(547,12470512451469814947858),(555,86446239315251122252668960),(557,8966135553199758000274),(558,1491059),(561,1058467422225785007),(563,1032515439619671655611281924127),(564,86742825904327642453377050),(567,12483739706),(572,8966113035201688322230),(573,29319661219454985995280398),(574,74054823978158554413744268),(577,972894080295428275),(578,100617394946216),(584,1099011915513610422),(604,999917329071677587),(606,1026940026482163865),(608,326709956584929202385507594057951587049486),(617,8781708649255677567146),(621,106115422855328),(627,824242854582894622),(637,123314123386407213708361757),(639,8892267487368991449230),(644,14832844956),(645,34156139369260889183739936),(654,131956630544534),(655,869287647016394785),(656,1085496717779509424),(657,1917155),(658,1982691),(659,10552240227782786023446),(662,136187610749469958703415500814),(664,1094502817254269082),(676,1621353597059530792),(681,131957033337000),(683,309517351944682983435171766286),(685,309519165923766794971609792538),(686,118210050842771),(689,1085496717980590253),(690,1753270),(692,12953296945),(694,12987588791863825932342),(703,710651029405472784137509625887),(704,279803768724178321057532600345),(707,247614909629780805311978291224),(708,307042076882487431396084695084),(711,8929282590301354418349),(713,1080994218401595534),(714,1085473624679514269),(715,130307833036972),(716,131957301805228),(722,102265051004955),(723,13023964329771623342172),(730,11585037196439035723823),(732,8597124086889448800398),(739,12953395353),(744,56081603338331),(748,1425454),(757,1675403390463148084),(761,8412539555310954938518),(768,1837531326975754294),(782,14351864145614343323654),(783,999920627741270216),(784,14499438098204019736582),(785,1080992561818869838),(786,14362787964),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3023169),(791,3514655),(792,3547451),(793,309519165923766794971811274812),(795,3318025),(796,810742502202245148),(797,3318029),(798,14499591230488700059682),(799,3186967),(800,264943046905883796468719206431),(802,3449113),(803,3547417),(804,1753118),(805,1982678),(807,3416349),(808,1080962878159519856),(809,3547421),(810,3023135),(814,16376324249),(815,8043649714780571410522),(816,14647165183078376472610),(817,106115489980449),(818,14499591248083033849922),(819,1071985917487882413),(820,3187015),(821,819708462857895969),(822,3186983),(823,133605092679827),(825,3350823),(826,11031603344631304355874),(829,11678310537),(831,3481903),(833,3547439),(834,282280554095039643588122443794),(837,4317051569788667977746),(838,1053962166686457949),(840,37783211921949166198521888),(841,32340979549720044529565710),(844,3121467),(845,2515266397298923014271456770277404),(846,3350845),(847,80273610948675),(852,3547457),(853,14942313105852063088706),(854,4462605538907061055616509398958228),(855,80273610948638),(856,1058448728514674830),(857,80273610948710),(858,1089951383434608754),(859,15052993570294320398402),(860,1080944184179867760),(861,2069018727022511956627962493747206),(862,1085487369044762714),(864,34156139369251542462447686),(866,3481935),(867,3514703),(870,309520072839559989372977274906),(871,72544183234994528905068603),(873,2892119),(876,8892402616801510686893),(878,106115557187614),(879,131957033336999),(881,3514715),(883,702641815480746012),(887,13577312604388663763017),(888,264946977058590268120166260767),(891,3383655),(894,31738066224962816010682402),(895,37783101309053563100954672),(896,3416427),(897,12953296957),(899,118210185044121),(900,1711436585126142012),(901,874059421176295198406792937531),(902,277331515939597768003812868140),(903,1878034033922162714),(906,1360165705768886314),(907,132506453704913),(910,132507124793517),(911,35365286459720864111280180),(913,11585118278274758623261),(914,1418702609883955260),(915,10551974491763392094230),(916,1026919683100868776),(917,1085498366912733360),(918,8633923006042299809964),(920,240188176272882659873069162527),(921,100617260695599),(922,1080992561818869790),(925,1711502556964552764),(928,86446239585456102966550550),(929,684627416971264024),(930,9003105606937009897652),(939,109413085282471),(940,58337017233059922631131160),(946,68916778397679510094987403),(947,1049460773465284818),(956,8670811988390598295686),(964,2974049),(974,14362574876),(980,111225787599529900205940815),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(987,134155385626835),(988,12953395357),(989,80273610948686),(990,1026919682631073959),(991,963869287847886934),(993,981864992377716826),(995,80273610948704),(997,34156139261156903793066016),(998,118760209195168),(999,1562766664964194318),(1001,12282150951),(1003,133605831188693),(1005,98967590600828),(1007,999917328870719511),(1008,1094498968963309715),(1010,4746623644123352340063695841746976),(1011,279803768724178326555694850080),(1013,68916963058805820916039834),(1014,133604757168309),(1015,1094478076094898330),(1016,6494033124652764741768),(1017,119861130215514),(1019,106115422879917),(1024,12885426231),(1037,8412584596254762442891),(1041,837768498281513018),(1053,58035080944080237218766879),(1072,12953550881),(1078,86446239720557494717898774),(1080,599230082367074480999647002774),(1081,52174511276858908223245567086349860904),(1083,128103306305670),(1089,981883686357368922),(1096,98967590600800),(1104,1080983763846643793),(1110,309519165923766780676683456544),(1121,12322934001327489499206),(1122,125359158403281),(1123,3383583),(1124,2629919),(1125,1445673074652561430),(1126,19647258394225192691089440),(1127,10551947470165694996502),(1128,19647110820264355939139598),(1129,103366643826715),(1130,837722313356206107),(1131,3383599),(1132,12986944725439260139551),(1133,1589788262728417302),(1134,279803768576604364068803043350),(1135,3383611),(1136,2892091),(1137,1026940026280878283),(1138,16107618416),(1139,8043645193034236928064),(1140,3547423),(1141,264946977058585738679398146062),(1142,100617059221639),(1143,100617059246215),(1144,12953428125),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,1753212),(1148,100617259638807),(1149,68916963040788673358667911),(1150,10551947470165694996494),(1151,86441775180659589822799886),(1152,11142315338119512449038),(1153,1094477525801844870),(1154,109962371203209),(1155,8781713157801831948427),(1156,6899861494274374975636),(1157,14508844018487257410519054),(1158,846779545893945483),(1159,10551974489564368805902),(1160,37781330205425513064038426),(1161,309514328670813196232205615135),(1162,15571017881),(1163,19647258394216945615552526),(1164,3121505),(1165,74053679757549045629042717),(1166,963850593868234838),(1167,3514721),(1168,8892199941072705929384),(1169,1445708812874547232),(1170,24181431311148993462222862),(1171,1364634672860545038),(1172,1292586425543950368),(1173,3121473),(1174,3383643),(1175,2892123),(1176,114856808354456192248676430),(1177,3416379),(1178,2580767),(1179,3121499),(1180,80273610948732),(1181,869296994744795292),(1182,3691784822940072977767628110299150),(1183,1094495120471548102),(1184,34154552733070276633559054),(1185,1080992018237939880),(1186,14496997555),(1187,8781442908839042203787),(1188,869290946961080477),(1189,981886981669904411),(1190,3416445),(1191,133605159698599),(1192,8117414164280642871450),(1193,12215091228),(1194,14315123807345938333762),(1195,8228094636420488282251),(1196,106115422896301),(1197,103366643826827),(1198,2892079),(1199,29319845722916825407553568),(1201,86441553765677612363145245),(1202,132504104698031),(1203,19647258394225192422604814),(1204,3383631),(1205,2892111),(1206,29319698112943135964528654),(1207,3416411),(1208,2744607),(1209,103916131229862),(1210,16108069005),(1211,539802914745270831757384581259),(1212,85766269542459),(1213,8929061886975671803965),(1214,684603224963620951),(1215,131957099700302),(1216,1094475326778589318),(1217,981870487116439579),(1218,16309330130),(1219,14508844000472858901004302),(1220,8191327264458348347539),(1221,8781519474430888452238),(1222,106113409425532),(1223,102265051201563),(1224,869297544702107818),(1225,229),(1226,102816619372691),(1227,8892402621749917253808),(1228,3481969),(1229,14631010397),(1230,1071985917487980717),(1231,131957301846188),(1232,3383659),(1233,94905289007684416478355482),(1234,3481963),(1235,792727553399939208),(1236,1094477526070575272),(1237,981884780365078567),(1238,1026919682966642856),(1239,19647258443766438262210586),(1240,1508723469435748366),(1241,1049464069583937707),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1244,18136064199188913963876366),(1245,71939720181062681064751242),(1246,7121280980950436905129),(1247,1071985919098314891),(1248,1071985919098216587),(1249,1071960626908471438),(1250,14020088508102268911676),(1251,1094495120404332698),(1252,972870438983245972),(1253,999917328870465671),(1254,106115422855322),(1255,131957099700320),(1256,1769577),(1257,856727051368718100774339076155),(1258,1094477526070509718),(1259,1094477526070542490),(1260,68916815340722098231640220),(1261,12953428128),(1262,133603213631638),(1263,8966117539351138853014),(1264,23879015370781403396653070),(1265,8966135555399117086874),(1266,999917328870744214),(1267,1982646),(1268,109412398870107956041179215),(1270,98968060395688),(1271,3579078226246335963158),(1272,133604757135541),(1273,999919527894032538),(1274,1022435325195247754),(1275,1094498968359362743),(1276,100617461899411),(1277,2842911),(1278,2028466290842674116885172300431366),(1279,1292566082363932698),(1280,8634076146574324023500),(1281,11806479192865420607517),(1282,13356005721448725102666),(1283,73450656103665879947215002),(1284,106115489833113),(1285,122610244124758),(1286,27808651491856696322809878),(1287,1089975026156232870),(1288,869298644482187441),(1289,16174817437),(1290,29319698112917294823981070),(1291,10551803340134145040406),(1292,12765709902292852490266),(1293,8965964399368870273158),(1294,29319845736440270149648410),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,528181378281776867204016186337521666637856),(1298,29319698112917294823981078),(1299,16309215445),(1300,13577312604388730871887),(1301,23878019120503932116525078),(1302,1085469776858718266),(1303,8966176068551893532811),(1304,977399330800853170),(1305,97318457368710),(1306,819738705199775883),(1307,1085498367650693292),(1308,4503229787092939360284676012457998),(1309,7969961829224554872966),(1310,133605831123154),(1311,123617277192009961460531234),(1312,106115422724249),(1313,309517654212968340240143351840),(1314,309517654397557380915957006361),(1315,14020606488578863251516),(1316,8966176068551625236614),(1317,999917878962176200),(1318,4612122915974116999197),(1319,1094495120471548039),(1320,999917878962176135),(1321,4612172457219889520669),(1322,16309354677),(1323,8966122040751407194295),(1325,10551803340134145040398),(1326,16175054894),(1327,116010759110803),(1328,118209782268039),(1329,111225344855148633803726895),(1330,100617260744872),(1331,71939757254709658328088714),(1332,8781713157805590659276),(1333,133605830877365),(1334,1085497268139327661),(1335,999917328870596743),(1336,12282380423),(1337,132506722082989),(1338,12765561280205473407007),(1339,8670969634721743126733),(1340,8965959893569615552647),(1341,16175161566),(1342,4868231438084531699681922143084576),(1343,999917329072144584),(1344,309519165813032273038830600224),(1345,8191340772507713495179),(1346,104576695564619044209549341),(1347,8966135553199959400631),(1348,1103507267192979656),(1349,63774416067403188022100000),(1350,4549806655356813774617112663118893514687528970),(1351,1085495614979235974),(1352,1032515441575152628765896966170),(1353,1022419930287661190),(1354,32342344752912628957028366),(1355,601710798259604159010306146443),(1356,1445740694684819470),(1357,309514329630174497402702397472),(1358,13023964301730452537376),(1359,32342344752912630030786589),(1360,12886392865),(1361,61151262720244241241677378726547546126),(1362,73450471757835527735664806),(1363,999917878961037335),(1364,8781442908838840983698),(1365,453113559839192391425502478367),(1366,119857237680263),(1367,1878069771875745852),(1368,864774697848676383),(1369,8670987650767372263578),(1370,869298094457897134),(1371,68916963058801972490772634),(1372,999917878961684563),(1373,1769589),(1374,12765709898993713274909),(1375,14161469587),(1376,999917328870269063),(1377,827016490425324027076103684110),(1379,326709954698558637939305040810972184576030),(1380,123616834470152191827386402),(1381,102816485187731),(1382,1094498969232007285),(1383,14020088509751939129436),(1384,73148203422957272563351750),(1385,8929061901823508857000),(1386,129204428857483),(1387,1085498367919333552),(1388,282280554205729115229634494482),(1389,8191327264457341984921),(1390,1504253408134668358),(1391,1085496717980950733),(1392,68915893012521213693763723),(1393,1630361895557636173),(1394,37783211944481459865616416),(1395,37783211944482009621430304),(1397,8966104026352293486731),(1398,8670969634721742938251),(1399,65289927314005407328051336),(1400,3579078221848289452046),(1401,289712427268365146958739079202),(1402,29319845686869884500394006),(1403,8412557569709195894923),(1405,1058452027854921882),(1406,133603213631654),(1407,1026942225773822109),(1408,16174817440),(1409,1094498966950027442),(1410,2150183021712667094620374800023562),(1411,133057014554791),(1412,15827815375333176762400),(1413,37782916796570231252451357),(1414,1998937),(1415,1004403334030155942),(1416,125358889951436),(1417,125358889861273),(1418,1026942225639629000),(1419,16175005897),(1420,14020498342264422539323),(1421,8929305098402611445928),(1423,11806479192865622130720),(1424,11806479192865622065184),(1425,6774874518287027935400158346993738),(1426,14497259701),(1427,842273747780214938),(1428,134706416484541),(1429,972870438983245974),(1430,1090003065716244680),(1431,1085498367919128657),(1432,8966176086144348250251),(1434,8966117537701804040339),(1435,133605831139541),(1436,16309223605),(1437,8966117539350199099539),(1438,16174817433),(1439,851282596369686674),(1440,1094477525197996179),(1441,1099011913835520147),(1442,7708093149182888012823166202634266),(1443,1080966175620202523),(1444,1089990971155439762),(1445,1589832797848731696),(1447,27808651527886044909617183),(1448,100617260572810),(1449,842269349062525062),(1450,134702188167317),(1451,134706416558269),(1452,71032620132100024831377546),(1453,134706416525492),(1454,133056477995188),(1455,106115489964192),(1456,10588994101593044680733),(1457,116009685147786),(1458,4612122915974116933661),(1459,1058448728716075162),(1460,8929309605301042208942),(1461,309514329630138468605683433504),(1462,14020088505352482938909),(1463,8781713157803979694253),(1464,100059182391311),(1465,14020088496554242351149),(1466,123615100291544634567647238),(1467,11806479192865420779552),(1468,114859759342597481028821024),(1469,117269494144196338226946082),(1470,122407096840658888262115334),(1471,11806208973589042167833),(1472,122105197422654854925770786),(1473,118760611709065),(1474,819754099772031030),(1475,1085498367919390895),(1476,133605831155925),(1477,1071953480082858119),(1478,132502896590990),(1479,8892402596458196713614),(1480,10552519497143533436942),(1481,282280555164973319511150526504),(1482,999920078253801619),(1483,13577312602189237706800),(1484,1589821252104241226),(1485,29319845736440270149992480),(1486,10469998625),(1487,29319698112943136232964110),(1488,100059182276633),(1489,12953395360),(1490,106115020095645),(1491,7121294492848293650486),(1492,8117414157133615882380),(1493,8597119583838906024076),(1494,128105319817350),(1495,1080963972637270070),(1496,12322934001327489499150),(1497,601707171482019217629267410998),(1498,133605830910133),(1500,8855491099955487432747),(1501,1855536378965327904),(1502,10551947455322220896270),(1504,4868357715826667050696222863384602),(1505,8191327264457341853834),(1506,864795044317896860),(1507,6899906535768877908119),(1508,73148203422956718444896391),(1509,98416425255046),(1510,8966135548799832473746),(1511,14564253830),(1512,999917328870326406),(1513,8191340775255217168518),(1514,1094498968963571890),(1515,1094498968963571893),(1516,16616688737389691836617105506075492358),(1517,73450582456316567458594962),(1518,1053910488633172043),(1519,4827778040735130712100415426609286),(1520,8043645190835213647905),(1521,131957301944492),(1522,15704416362),(1523,1053944575707963435),(1524,73147797450454318183530630),(1525,132504104689837),(1526,1049460773398061206),(1527,999917328870326415),(1528,102258474082319),(1529,72544330885527006025695386),(1530,73146875099734884410867855),(1531,34155733468823776722681870),(1532,7896044218846057586715),(1533,56081603338269),(1534,1085498367919390921),(1535,1059696320886729280101571313679),(1536,14362869824),(1538,16107880560),(1539,702630267789516861),(1540,105565330923584),(1541,12886392896),(1542,111228259463236327041671215),(1543,1491022),(1544,12987070831177165439005),(1545,1491040),(1546,83569393803297),(1547,14362140768),(1548,936845488912662543),(1549,160949132097932079029763121166),(1550,105557411618831),(1551,1089968428347703360),(1552,1089970077414260850),(1553,8412584591307564245127),(1554,73147133340642768407642226),(1555,68915892971992665942253714),(1556,579413066993516285054074077322),(1557,102265051635847),(1558,1562793056464879630),(1559,71939498793112749145948328),(1560,98967590600734),(1561,8781496958631842013354),(1562,824256600088977543),(1563,1085464278964977830),(1564,8892402628897749205164),(1565,102816283992218),(1567,708159734268174703672722456607),(1568,1099011915781652655),(1569,981886983817895994),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,8966117537147685855366),(1573,8634076146023963771018),(1574,968374537145409671),(1575,8670987648018593210506),(1576,119857237205085),(1577,16175194339),(1578,53199082463666751589662856),(1580,106115422920864),(1581,1071959527463968907),(1583,71937986160098704962502686),(1584,792729753094504583),(1585,15906709713),(1586,86441553765684210439553055),(1587,1085496714558021774),(1588,16376529063),(1589,133057014562983),(1590,8191345281055142944907),(1591,1002758937318736161087940681743),(1592,12987016787981905813536),(1593,8855509141294314242182),(1594,1085473625350602849),(1595,16443531443),(1596,7969898751338826875028),(1597,914332989407846546),(1598,1004422028345139366),(1599,981843547941068830),(1600,12765628834750780792858),(1601,1089973376687399081),(1602,8191345281055680061597),(1603,599230082440865976838977642696),(1604,130872971697813208642609166),(1605,1004403334030155911),(1606,8043618171433854951451),(1607,1049453073729175692),(1608,12215058456),(1609,106114617516192),(1610,134704335896755),(1611,1094475326778867880),(1612,134702456807590),(1613,16242262122),(1614,64986515114354246910296094),(1615,12953551023),(1616,1071953480082833547),(1617,103366643605651),(1618,12953444512),(1619,869298643206905886),(1620,7969961801733609947271),(1621,1090003063702741172),(1622,1490974),(1623,1071984816164249742),(1624,1085498367784911017),(1625,122060220809417),(1626,6936818041062713122950),(1627,1058448728514674823),(1628,1491031),(1629,918845935957803149),(1630,264946977058585738679398121486),(1631,869294795721678902),(1632,1067478468093370536),(1633,279803768576604378913216659487),(1634,119311374590104),(1635,37783211921949165929889821),(1637,106113677393948),(1639,119860794843274),(1640,8117414164280642871444),(1641,130857656164570),(1642,8633945524040772264110),(1643,999917323769503767),(1644,8929093430319905046642),(1645,986394433816969373),(1646,16242319529),(1647,8892402629993502613647),(1648,73148203422956718444920966),(1649,309519165923789313519502458912),(1650,134156526215318),(1651,8781442908837834277003),(1652,73448995856160252102828170),(1653,71939794188743396533059756),(1654,824254950284607626),(1655,15570804917),(1656,127555631227030),(1657,133606770401461),(1658,8855509141299683229866),(1659,71939498851661743459262606),(1660,16242098272),(1661,12765628834200420999194),(1662,13355924648408021327914),(1663,981870491076845706),(1664,8892389086209204658342),(1665,7121294487350735511648),(1666,72544330894539155700162730),(1667,16107069552),(1668,16242311280),(1669,118209782366361),(1670,15973703895),(1671,1094477526070599854),(1672,124806650757288),(1673,8412557571359201657000),(1674,7121294495048122335393),(1675,8412526040113757872262),(1676,106115422871725),(1677,134706416476340),(1678,106115489980585),(1679,999917328870596758),(1680,1058449279075877039),(1681,1099011914909573335),(1682,842273747645841542),(1683,309519165923789306371401580573),(1684,1012654900665982928595003260938),(1685,106115422748702),(1686,1914091971019407408),(1687,1004388485320908886),(1688,8670969634171383144587),(1689,68915671624569631903293594),(1690,98967590600759),(1691,1090000867967975594),(1692,8412584595156257628337),(1693,106115489980573),(1694,1094478076094898346),(1695,133603213631623),(1696,8412557571358731862166),(1697,8412557571358731853959),(1698,131957100626094),(1699,18777373889419200718953653516160606242),(1700,1071952930192834702),(1701,1982542),(1702,12282093703),(1703,1712329),(1704,1103498469489172659),(1705,792729753094504587),(1706,8781501455634198216843),(1707,968374535332282392),(1708,8855509141299683270826),(1709,1085498363825406094),(1710,118209782366355),(1711,16242245812),(1712,133057081671849),(1713,942110),(1714,15772401839),(1715,9039994589287724515463),(1716,10551929462364255281166),(1717,100617059377302),(1718,1026919682631098536),(1719,12987070831177367224352),(1720,98967590600782),(1721,100060793004071),(1722,100617462005907),(1723,981870484633411611),(1724,86446239585456102966550542),(1725,119853948862539),(1726,264946977058585753522872246294),(1727,8228184700713031303274),(1729,85768014356507),(1730,6862891406993494630427),(1731,963872585039691799),(1732,100953939833753197487767566),(1733,225322920576877649162462814222),(1734,98967590600806),(1735,8966144560948835467414),(1736,702614320642777113),(1737,1094495120404390089),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1740,6442835983),(1741,11806425149670160719904),(1742,11806208974138932191257),(1743,8781600535375890432155),(1744,83022188437600),(1745,8966117539901095993498),(1746,968367938397724810),(1747,8781708621766947348622),(1748,134702322532448),(1749,1094475326913101992),(1750,10588994101595192393760),(1751,23878056036510077672480790),(1752,1876184),(1753,837769598330101899),(1754,106115489980576),(1755,1099011913835569335),(1756,27808651491857247890653210),(1757,106115489980589),(1759,117660629778465),(1760,73451025034039356531531942),(1761,16617195810009183558124995084640542726),(1762,123315045737123898500644930),(1763,8781708649257690849419),(1764,106114617548957),(1765,8966117539901095993546),(1766,11584825526706189361181),(1767,111234162421339913628229664),(1768,68915671624569631903293579),(1769,7084391996402779259034),(1770,995398333932773533),(1771,14362787926),(1772,6936696433977169445003),(1773,11585118260681968443421),(1774,105563317608481),(1775,133605830877331),(1776,122601586999326),(1777,1080949679992873053),(1778,62871226962402128384057480),(1779,117570471193471488694116358),(1781,8892402629446632841386),(1782,7084387477404552478753),(1783,130304678666394),(1784,106115020071065),(1785,106114684526745),(1786,986391133134307406),(1787,68172875292687),(1788,1418650926796947470),(1789,18136064199188363872485390),(1790,15827815375332908326944),(1791,309514329630138465305336471574),(1792,1085473625216540847),(1794,707149264204226696),(1795,8597002492448422625334),(1796,6936682921528952782988),(1797,105559962165281),(1798,7084207325725359611937),(1799,8892402629446767059117),(1800,14020088509750865256508),(1801,122406174417886809864421391),(1802,7674638254519522279564),(1803,1292559484488859662),(1804,132502896590987),(1805,1071953479478657070),(1807,794830952076878642830650073119),(1809,132503701938315),(1811,1982551),(1812,279807093454708262015361998880),(1813,8781708637711677890730),(1814,1085468127255675049),(1815,119853613326429),(1816,133605830647955),(1818,125358554284109),(1819,14955417426364607916704153666395979791),(1821,1103503417291497651),(1822,12766200791903456444442),(1823,119859653066785),(1824,1071959527396843662),(1825,10551893420373096783894),(1826,86441406191725022686732313),(1827,1071957328373555342),(1828,104576695564622343550132250),(1831,1032515439619671655611617468447),(1832,1085492866602918065),(1833,136128068075627420567365118791552516448262),(1834,132506990665897),(1835,71335294353921087464898728),(1836,73450656243292862095245459),(1837,8892402614602017669289),(1838,8781713157805120503947),(1839,824256598142697606),(1840,15791237168294584082458),(1841,942176),(1842,1982560),(1844,842270998598467723),(1845,589328374592813001318297878667),(1846,1094498968694833299),(1847,34155991763780352463994912),(1848,1094498968694874259),(1849,8634076146574324023435),(1850,8191345281055344517259),(1851,15637995654),(1853,13577312604388730609711),(1854,11585393033590585540658),(1855,8966171584196203208917),(1856,8191327264458147504329),(1857,1058448728246075526),(1858,12766200861174904094746),(1859,1032514536947242088814227193882),(1860,12765561280206010277919),(1861,15704965226),(1862,14832828629),(1864,282280554095039643588122443799),(1866,12802864578875546091543),(1867,128655746220065),(1869,386269634417324117662334672943),(1871,309517351981630540618521722909),(1872,864791194214604833),(1874,7707909931336695836263705259753531),(1877,19647258425742143007178777),(1878,121510666371276),(1879,14832845001),(1880,15348200029416728420384),(1882,7969961829224555110547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec29f83ff0695 0x23a44b48199084e 0x1bcc374880b0d06 0x145404985810352) (w 0x304c2188cad1922 0xffe1b78c0f11ca 0x29ec2ec83490952 0x746b284791482)) (q (w 0x7ec757850909d6 0x2c44746401d8752 0xea423183498a0e 0xdc416c88d28ba7) (w 0x15340498d111216 0x88420a85bb195a 0x15bc2b983410532 0x141c20d840f0e56))) (q (q (w 0x303c6098ddd1d1a 0x15cc72a8d6c8cfb 0x123c1a0841b0fda 0x19f430c8b151622) (w 0x14242e980270bb2 0x186423783a91d5e 0x174e05981fb003a 0x39ba1a4c3a90691)) (q (w 0x305414f867d93a2 0x303c60588e51826 0xe6c3d58dc28f0f 0x81c29585831216) (w 0x330c2c0832b01e2 0x365471487e70126 0xa7c6568c911ada 0x8c447287ed1bba)))) (q (q (q (w 0x303c254848f0622 0x17641108c0b0f0e 0x118c1a08573004e 0x174c1a4841b081e) (w 0x7ec05984eb08de 0xc4600e86190752 0x165215cc40f0571 0x3ab20bacafb02ea)) (q (w 0xafc72b42b98572 0x123c4cb841b0fda 0x5d415c8b11118a 0x1f320bac6190752) (w 0x17bc63b8d111baa 0x17641ff84a90c12 0x103c231856f0682 0x29040ba83490836))) (q (q (w 0x7430c831108f2 0x760fd850909d6 0x383a0baca7b03f5 0x208c75682b98b36) (w 0xc460598b39025a 0x27c42b7854d1a21 0x123c20d82b90b76 0xc4458a8b11118a)) (q (w 0x7ec757859b02ea 0x31c20bac01d0752 0x8840d5827d12ba 0xf9c2ba878d17e2) (w 0x176414f881909d6 0x15215cc8291aca 0xcb4195853b0cea 0x1f9c73786830b06))))) (q (q (q (q (w 0x1d246f686f31c52 0xae425484bf0a2a 0x13ac6b285d9053e 0x209441087af0aaa) (w 0x20644148431102a 0xa7c5f8827c8573 0x19bc67683208623 0xc442ec824313ea)) (q (w 0x6ac63886f30d06 0x15bc2b9878d0442 0x106c20782b90c32 0x207c0ba88290692) (w 0x13ac40c882d102a 0x740fd8eaf0166 0x166c687872a82eb 0x3a0c2ba42b988c6))) (q (q (w 0x27741f38b35021e 0x34f40bd89d68623 0x186c1888a870ad6 0x103c20d8eaf0a12) (w 0x7ec00e83ab0a0e 0x34fc2ae877882f7 0x103c0bd86190ae6 0x5d41d585070836)) (q (w 0x31d20bac01d03f6 0x27d20bdc96502fe 0x15bc2b9851d0486 0x5ec1a4841b081e) (w 0x207c02785d90b3e 0xb7c1b780f682f7 0x740ba866f02f6 0x760fd85090166)))) (q (q (q (w 0x19dc02a40f7864e 0x2bf4330868303da 0xcb419586f30b06 0xa7c3f38c711c52) (w 0x15415c888880ab 0x20d4685875317c2 0x1f04440855509d6 0x216c43f82df111a)) (q (w 0xeac28384630fd2 0x7ec059881d01ee 0x118c3f4804f003a 0x3dc1d5887f0a0e) (w 0x2cc0fd801d103a 0x1db4475883e803b 0x1dec4b1879e80ab 0x3de33588048167))) (q (q (w 0x34f20bacc7f0f41 0x321a0bdc7ef00d2 0x7ee00e8a4b0c3e 0xae630c8d5512ad) (w 0x22143cf8a9510c5 0xc4604488930ef6 0x195c1a0c94d148d 0xd262aa8bbd152a)) (q (w 0xb7c4fb8d9f0699 0x2cbc1a443a98c32 0x1e9444c861915e2 0xc442fa888b0f02) (w 0xd3c14980891336 0x155429183a904de 0x186461983730146 0x2d7409643118706)))))) (q (q (q (q (q (w 0x50e27b81428693 0xea62c686670b7d 0x39a1d5c96f1509 0x39e23f85e10196) (w 0x20921f3c5ed0c11 0x1e321ffc77b06ba 0x1e4c3cb87a11d36 0x209c475876a88c7)) (q (w 0x2b4a23cc81d1032 0x11fe4908a6505fe 0x2b4a283c02f0409 0x14263048a650606) (w 0x14760cb88cf1b09 0x2f222b5c30d13cd 0x7a44794575805a 0x24c14f8177053e))) (q (q (w 0x160e28088c083d3 0x109a2cac3670c29 0xdc465a45d3954e 0x198603981888bc3) (w 0x1ada335c18f0f01 0x2302337c4b10966 0x19de3378675947e 0x1de647e88c9163d)) (q (w 0x142609681ad0a11 0x66a3c3cc990c11 0x231c4b485d38ba6 0x1f9e04988688f9b) (w 0x1fa625084710c11 0x37942848b251cd5 0x43c08688770d6a 0x2c441d687e90216)))) (q (q (q (w 0x152c2b588111152 0x342a284c5c10a9a 0x1e1c30489050606 0x21dc4828a608fd3) (w 0x2c461087e9097e 0x2044284841f0b22 0x15342a585bf0ad6 0xb4c6ae45098b82)) (q (w 0x1fa6086898885a7 0x2044027829f1085 0x2c23f6c8990ad6 0x2f4c44548d384c6) (w 0x25c5fb86b507ca 0x15ac4088089012a 0x2f42475c8691132 0x320a485c10d157e))) (q (q (w 0x12c490c28f047e 0x1ad403b80b1120a 0x1de2b588111216 0x1dc485c10f11d9) (w 0x12fc58884bb11d6 0x15ac40888a90952 0x2d5c2724077833e 0x3794030805d0722)) (q (w 0xf74568810b0162 0x154c1e78bed08e2 0x204430686090ece 0x7e449048eb8ad6) (w 0x23ae2b5881111d6 0x2486058807f0379 0x1ad40868abf0941 0x15ac408890b11d6))))) (q (q (q (q (w 0x128406b832292af 0x25414686b5021a 0x22e403b89570062 0x20442ce859f1a12) (w 0x10242d540318ad6 0x10cc37487110a32 0x8405e810080ef 0x1f9c0cd827f0332)) (q (w 0xe8403b88c711ae 0x12d436b86db0c7e 0x389c42a88a7022e 0x204402788430356) (w 0xa3644c87a50ad6 0x19d2204c7e70f49 0x366c35b863f865a 0x229c350807711e6))) (q (q (w 0x13c42187d510aa 0x19d644c856b1022 0x1a9410684331a59 0x18741c686f912aa) (w 0x3bc078811900b2 0x66c13f819904fa 0x19d446388d70812 0x2154453828d0ebe)) (q (w 0x13c42181ab0faa 0x22643d2856b1022 0x11c471a83a0841b 0x1824250854b0db6) (w 0x42c0138915096a 0x2a2208bc4a9022e 0xa3630686090a96 0xe2a1d0c093084d)))) (q (q (q (w 0x1f54453838d0c7e 0x12943ab8320896b 0x22f4254812d0c7f 0x389c43d8275041a) (w 0x1d9a33ac56b1022 0x12d435b83fd051a 0x10240cd88c70d42 0x6ac42a88a71152)) (q (w 0x22643d2804f1086 0x18343af856b1022 0x45c254867501da 0x21ec13a820d117a) (w 0x21542b588111c4e 0x34ca146c8a9114e 0x1e04415813b0442 0x2ef447f819904fa))) (q (q (w 0x6ac45488c711ae 0x15ac408804f1086 0x13bc28c43fd9132 0x12d435b8409885a) (w 0x24c1fe86a10dd2 0xa3428788691116 0x22f409681170ebe 0x13c42181ab041a)) (q (w 0x215445388a904ea 0x12a444c856b1022 0x45e713887b0f4a 0xc7c25083031a35) (w 0xa361968a3e841b 0x20441908b07063d 0xc1c64f43fd8ad6 0x210c02785d9096b))))))) (q (q (q (q (q (q (w 0x2d6c44c856b1022 0x192c25d85530c0e 0x2c3c3b346758b46 0x4346128c6b1a36) (w 0x182444c804f0bb2 0xff42b588110c1a 0xc1c60f839087fb 0x226402785d907fa)) (q (w 0x204442186090b46 0x354a1fec64b0ad6 0xc740878bcb067a 0x320c68e864b0642) (w 0xff433a81f90556 0x2044421804f0bb2 0x14221fec8990ad6 0xc7c58884970872))) (q (q (w 0x30841838e010c12 0x1674454828904c2 0x337466c8a0f0c96 0xff445e82b30722) (w 0x210c44c804f0bb2 0x71a284c56b1022 0x38046ae86759c32 0x9bc66f46d783fe)) (q (w 0xa4c36b8c210db7 0x33643258a0f0a12 0xacc66e8391072e 0x17641fe88bd0b3a) (w 0x15ac4088843009e 0x12dc75a43fd9132 0xc7c55f871d074a 0x2acc18888b88a13)))) (q (q (q (w 0xff42b588110a1e 0x142455482e90172 0x7e46108525063e 0x15ac408864b0b3a) (w 0xba4086867485d3 0x15ac40881ff0c96 0x20440ff867485d3 0x192c17482d30ad6)) (q (w 0x3982174c56b1022 0x4fc28b8311923e 0x63c3c0897b0b06 0x18242548b110e56) (w 0xc6417f83030602 0x20ac2b588111152 0x142644c83fd0356 0x19aa33ac4970171))) (q (q (w 0xd5c573872b0b06 0xc242f888c1075a 0x18242a585e5060e 0x192c45486750c1a) (w 0xff40d5882b0b3a 0x36c393466b9132 0x63c3c08583027e 0x17c446083ad0e56)) (q (w 0x18242a583070612 0x3b433584a90c1a 0x1e940d58509063e 0x8fc02f80691056) (w 0x226445482d3038e 0x7fc2ce864b07fa 0x36e174856b1022 0x63c3c0801b1181))))) (q (q (q (q (w 0xb1c3d28eb5118a 0x357455f80d30196 0x2b5c2df882b038e 0x8cc1318261046a) (w 0xba406d8c211982 0x229c45481f903fe 0x192c44c87d510aa 0x36e2ce856b1022)) (q (w 0x3534174c10d0d69 0x36c14a8ca10642 0x15ac408864b0b3a 0x2b7429e8ae281b7) (w 0x19bc56483508613 0x1b1437485190612 0x195c32d88c70e02 0x28a2184c4310962))) (q (q (w 0x1b1c38884230a72 0xf8c2af87051342 0x2445ba86b70afa 0x10c4184819b032e) (w 0x229c43484b10966 0xff444c87d510aa 0xbac11088bd1166 0xcd41ab88c08613)) (q (w 0x2440048687059e 0x51447486310336 0x10c446c8a250de6 0x3084175830910d2) (w 0x90c11a882b1172 0x7e41498221047e 0x1343ea88551942 0x43c08686b5012a)))) (q (q (q (w 0x22641fe83831bba 0x192c3d2810b0ebe 0x22f4076856b1022 0x103421e430981b6) (w 0xf5c0188d4f0fd6 0x320c3c0888b00e6 0x22a4198813f029a 0x43c08686b5012a)) (q (w 0x10c4512813b0c32 0xc2443480db117a 0x42c6ee80ed0f4a 0x204432583fd0706) (w 0xa3a018c8990ad6 0x20ac11f8351978e 0x254512813b0062 0x3774087810d0d6a))) (q (q (w 0x1e9408583fd0706 0x3b42b588110c96 0x22f444c88690862 0x5741a8403181b6) (w 0x353c4754351847e 0x2b441a88c830aa6 0x18243b3849d08e2 0x186401884a90c1a)) (q (w 0x43435a80950612 0x15ac408864b021e 0xc0c634403181b6 0xc7c06d8b068613) (w 0x15ac40880310642 0x36e4b88bb08063 0x2302174c10f05d1 0xba432543e39502)))))) (q (q (q (q (q (w 0x472174c56b1022 0x75c31386370176 0xcb4048825b0a8a 0x66c2d585ad05ea) (w 0x191c4cc838b071a 0x1bcc37686a911d2 0x10c40d58a2511b2 0x17841f1882a823b)) (q (w 0x65c0b5813b0f02 0x1aa44748c210716 0x16b4737871b054e 0x12a430685430436) (w 0x21544538431023a 0x6ac01882990faa 0x21a444c83fd0f4a 0x42c3af804d0016))) (q (q (w 0x204407682e90c96 0x22f208ec8b30ad6 0x476018811d056a 0xc82174c2b50061) (w 0x204408e831f0612 0x3082174c2e90ad6 0xc840fc82e9054e 0x15ac4088031023a)) (q (w 0x4765f685528063 0x18a2174c0ef0c51 0x14642128dc500b6 0xf8e2878bd28613) (w 0x34ca24ec59d171d 0x3774468450982b2 0x2044076810b0f4a 0xff41c188990ad6)))) (q (q (q (w 0x160e0d587a48afb 0x1fd22f0ce170335 0x17c63d280310fce 0x18de00580110225) (w 0x19ae1fe85831131 0x45a33ace2710f5 0x1fd444c84b30962 0xbec5c041178062)) (q (w 0x13e44604687823e 0x66c46386e90a2e 0x22643d280ed0be2 0x9442f046c78cd6) (w 0xcb45c081d7122e 0x1a1c1c446d78656 0x1f5445386d70afa 0x1d7c01887f507fa))) (q (q (w 0x15ac40886750216 0x231c35086590c8a 0x19ac07685f10336 0x10bc434457d8f4a) (w 0x100c363857d0d56 0x2154453851b0a2e 0x66c46386e91132 0x1e9433580ed0be2)) (q (w 0x23046e286148807 0xe14304862b0bca 0x1f5442a88a70656 0x17c40cd8657129a) (w 0x12cc254866b01da 0xff414d829d1132 0x42c3af8403022e 0x1e942b588110cea))))) (q (q (q (q (w 0x21a21c2c0310fea 0x21a22bec899085a 0x15f428c8401084a 0x1ba432d86c51132) (w 0x3b42f8819b118e 0xe2433b87a50cd6 0x100c08b829d070a 0x17c40cd88c70d42)) (q (w 0x229c33a810b0ebe 0x15ac40887d510aa 0xc43fa83fd1132 0xe163d2866b01da) (w 0x164010820b17b1 0x66413f827d017a 0xbd447486830336 0xe341c587e70417))) (q (q (w 0xff43ea8855114e 0x1bcc35480310fea 0xea201c8990a36 0xe2417d81210786) (w 0x2dec32181010656 0x16c30e80090c6a 0x66405e8d690046 0x24c72183a1084a)) (q (w 0x25a4201829d10d2 0x1ba435488e90c8e 0x2154453851b0de6 0xff444c856b0faa) (w 0x2302004c0310fea 0x10a2011c3fd06c2 0x371429f851712d6 0x16c140869b03ee)))) (q (q (q (w 0x379c3138059027a 0x390c05e86830126 0xee336862b11d2 0x884199834b1055) (w 0x2dec01d80210502 0xe241a780231702 0x15ac3ea8855114e 0x2264004842f0126)) (q (w 0x4ec1fe829b053a 0x1fd44748e430d06 0xa02011c8690062 0x3c431380590fa6) (w 0x2e0431e868f065e 0x20443ea8855114e 0xa6c14e83850ad6 0xff405e80310fea))) (q (q (w 0x12fc2a6863e8077 0x9c325805b922a 0x8c01d832b0ebe 0x204434188e91c86) (w 0x24c1c283fd0ad6 0x8e43480310fea 0x1d7c041802711f5 0x22a4175832b1842)) (q (w 0x204201dc03107fa 0x4061c2856b0642 0x20ac3c0807f1a85 0x2dec3158de709f6) (w 0x6401780b10076 0x4043ab82030052 0x1f5442a88a71152 0xa7444c856b1022)))))))) (q (q (q (q (q (q (q (w 0xff401887f50536 0xee2a682990c96 0x2046108b1102d1 0xa401780b100fe) (w 0x192c01888a90406 0x5ac3c081018202 0x152c2a6803b0712 0x21c201dc29907fa)) (q (w 0x29cc1378b110696 0xc44548cc10be6 0x15ac4088cf10c96 0x18646788349070a) (w 0x204401d85c10b86 0x4ec14c83850ad6 0x10ac01186f30a2e 0x22640048869085e))) (q (q (w 0x152c2a681008047 0x186a01dc2990b86 0x184c2f286070b5e 0x222c287803b0af2) (w 0x30442788a3f0f02 0x1f5442a88a71b8a 0xff401887f5053a 0x230432588990a2e)) (q (w 0x1a9c4a6891f0077 0x10bc21580230d46 0x8e44c800910d2 0x231c4a686e90075) (w 0x10ac01181990cae 0x10bc01887f50126 0x8e44c800910d2 0x2f401080590c51)))) (q (q (q (w 0x390c0cc827f04fa 0x8604988c711ae 0x80c689802f09fd 0x1d7c190831f036a) (w 0x1e044158207065a 0x22a45b28b21147e 0x15ac40887d5114e 0xe2c1c280311132)) (q (w 0x23046e283fd071a 0xee44c8855114e 0x1a840108dc51181 0x1f5442a88a70076) (w 0x10bc01887f50856 0x8c44c800910d2 0x1aa4105838c8013 0x2428b895f0de6))) (q (q (w 0x229c43480930046 0xff444c87d510aa 0x263d280310fea 0x18fa011c9210169) (w 0x15ac408812d070a 0x18c6f7403b8062 0x30845f486b50046 0xc7c3c384a301ae)) (q (w 0x204410183bf10ee 0xe141fe83830ad6 0x22e202cc031004e 0x37bc07c813b197a) (w 0xbc5fa83231a26 0x21a404983851152 0x222c46084f10f4a 0x16400688990a1e))))) (q (q (q (q (w 0x18642df85c10a96 0xa6401887f50076 0x21ec2b58811025a 0x16600484a91c4e) (w 0x204401189050641 0xe141fe83830ad6 0xc7a011c031004e 0x1640118c21128a)) (q (w 0xec30c85c10a96 0x389c43d83850532 0x12a42b58811025a 0x9c31f40238012) (w 0x4b401181170ebe 0xe14018856b1022 0x24713887b0952 0x222c27885188047))) (q (q (w 0x12843e684490dd2 0x1fd404983851132 0x3bc4fe403b8062 0x25a4721842501e2) (w 0x146437986e911d2 0x1d7c44584b309e2 0x230401d80270a1e 0x8c215871708c2)) (q (w 0x389c43d88690126 0x22a43d280090952 0x1fd444c87d5114e 0x25ac28c40098062) (w 0xee10886fc8047 0x1aa41c6820b0715 0x47c05d819680b3 0x83430540bb81de)))) (q (q (q (w 0xf3c36f832081af 0x12fc25280d70203 0x1bcc28d411f804e 0x1e9408b809300b2) (w 0xff43ea8855114e 0x21a421887f50fda 0x47c3af88bd1132 0xc41c280090c96)) (q (w 0xff42c1856b1022 0x231409c40099132 0x2940c840318312 0x47e20b8d36822f) (w 0x12a090c01119cd 0x10c44b6413d87b6 0x5ae27884ca82d3 0x81e16e80cd0699))) (q (q (w 0x312a105c2dd063e 0x71a106c15b01a2 0xc8418f81ff05ba 0x14602888368423) (w 0x145c37689990f51 0x182430384a90a86 0xbae3c489e884fb 0x2f7a17dc9fb09a1)) (q (w 0x319c197c013001e 0x96c12983388667 0xd26643845884a7 0x20721c2c9b10849) (w 0x3aaa1e1c7410a3a 0x20dc40287551306 0x15bc2068a68879f 0xff6275851887b7)))))) (q (q (q (q (q (w 0x2c3a201c1a71d55 0x13dc548441783f2 0x118611b8d4888b3 0x13ee30c8cf70529) (w 0x2da244c489032d 0xbfc2ef40418082 0x8dc26944ff860e 0x69443744d38c32)) (q (w 0x147620587950ee6 0x15ae28e819f18b1 0x136c2b58ba30f7d 0x14766df819f0a3a) (w 0x1e822b5cc4308f1 0x1e643d1879705de 0xbbe3b187930f1a 0x1312172c09305c9))) (q (q (w 0x141c148457d804e 0x13c463845078526 0x314c581872c8b07 0x16be16c81e50b36) (w 0x12b625584ad0d6d 0x17c626f8c7b09c5 0x17ce0fc88a51a81 0x3422305c33f063d)) (q (w 0x17cc130860b13ae 0x17cc3f78d088be7 0x18d630c8e408c17 0x1a431ecd3d1a11) (w 0x84630585f30422 0x84610889d51a11 0x225a2f9c8cb0711 0x148c4fb460b8356)))) (q (q (q (w 0x8fc1208afd16c6 0x18fc10386b88c7f 0x1ae2321c2111a7e 0x21e2322c10d021e) (w 0x22f410886450bee 0x2bf468446438c86 0x19d604a86428cd7 0x65c45f83ab0cad)) (q (w 0x554444877f0346 0xd341a888b70276 0x3b4149859f10ce 0xc643d18643047e) (w 0x19d4420866b0422 0xe2c09d88ca86a3 0xd143bf81a3069a 0xd4414c82670ca2))) (q (q (w 0x190c11f80ed069e 0x7e410883190f46 0x8fc31e88410cd6 0xdac64f42118c86) (w 0x84468c8651068b 0x1daa108c66b03f2 0xd463b1877514ea 0x9ea1d5cab1106d)) (q (w 0x28441cb427b853e 0x24d46ed463d8726 0x376c09f8df88c87 0x19462fa8008827f) (w 0x1342335c3d90aa5 0x18b45314675887e 0x1241e980b08c5b 0x18b46cd4049875a))))) (q (q (q (q (w 0x19de0da8c788c5b 0x306a01fc03f016d 0x5440c346878652 0x2ae05581168d1f) (w 0x2da08bc0270949 0x166c2df469b8376 0x21dc2dc80b08d6b 0x17640278e648b73)) (q (w 0xe941ec84828d6f 0xb4416f8d5f0aa6 0x30dc15487288d8f 0x15f236bc2d11c5a) (w 0x267c1ed46f9892e 0x130444446fd8c32 0x224c0d4875a8983 0x34e41cb47058f3e))) (q (q (w 0x1e640d383aa8e5b 0x1d7e6ee83ab8eaa 0x192a396c19f0e5a 0x1e0616f8d25021e) (w 0x1e261c5892b1c21 0x47a3d2c4131975 0x8fc36b411f881a 0x2c4458981128daf)) (q (w 0x1f4e0de8baa8f9b 0xdcc3e9810b0c95 0x1534394807d16d2 0x1be430d85b30b62) (w 0x1b5c2a587cd074e 0x1e0400583191326 0xb4416f8d5f05ba 0x1f4c2c882728fa7)))) (q (q (q (w 0x1f437c861b0b66 0x2c16e87cd074e 0x8e42a583190dae 0xb7c6af854d0e52) (w 0x1f63c082d11326 0x1464203863b00e1 0x194c48f817103ae 0x1cdc08d832d0656)) (q (w 0x18545738cc70e72 0x224c3bd850106ce 0x22d43e4889d0eb6 0x192c0858651107a) (w 0x17945b4824d0146 0x13403e8dd10c12 0x357c2a687290472 0x264c36b82df05a2))) (q (q (w 0x3542038c3190f02 0x39ea03ece3b08fa 0x46e41b8897139e 0xc6414782ad0d8d) (w 0x2540388781047e 0x11c422f41718f02 0x5c60b885d8880f 0x61c07281230905)) (q (w 0x1cb4051815500e6 0x264c3c0819f0726 0x22dc65e888881cb 0x32f443f445f8f46) (w 0x117c7378799112a 0x1e8c737879888bf 0x22d222fc45f0126 0x194464d8d0904fa))))))) (q (q (q (q (q (q (w 0x8e4139427d9cca 0x38ec13e8d4a84e7 0xb7c03880e509d6 0x4ac23b80e884fb) (w 0x1f40c7818d0c12 0x1cc03ec2d105ba 0x4ae3c0827d02aa 0x269c1a580630169)) (q (w 0x125c59683a7087a 0x186c0138113037a 0x8742d083910256 0x2c16e821b0aa2) (w 0x1c40b882750f02 0x4ae16f82d11abe 0x13c32d89991819 0x21ac42e81970c46))) (q (q (w 0x164a238c79310ce 0xa641c88273037a 0x1744cd847108be 0xd2c09d806302ba) (w 0x8e42a180ed0216 0x33e47138a7c84e7 0x2c6af82730226 0x55403c807c84e7)) (q (w 0x9f4095872904e6 0x1e0416882dd05be 0x3940b8899300e2 0x318c64786c680f3) (w 0x18c035805d1a6e 0x357c03c82450696 0x1c43c082d105be 0x22fc14f884480f3)))) (q (q (q (w 0x1be469b8d4480fb 0x11cc1ec840f0836 0x2d5c30486070f9a 0x44a072c9930016) (w 0x1822095c0270a1e 0x39d427187cd1a36 0x4ae4c9800b0256 0x9ce5a484070c11)) (q (w 0x1b1c0ef86b70701 0x5c403c82d104ea 0x9213ec07105be 0x4943c74407837a) (w 0x29c3d187930f32 0x36546a541258f32 0x1a846cd883c8837 0x11ce72188c70ca2))) (q (q (w 0x216c42e84f10835 0x494684847310d6 0x168408f843c824b 0x9c039861b016e) (w 0x86c092819f0e5a 0x357c2a88543043a 0x4ac13e836f1a66 0xd3c4c980ed05a2)) (q (w 0x1e419e833f01ca 0x1e04038817104ea 0x1e62038c2df05ba 0x25c46cb4079814e) (w 0xa7c3c440e59c86 0x1e3c3d38797023f 0x216a092c7a30f32 0x21ac42e8831023e))))) (q (q (q (q (w 0x24c3cf411f90ce 0x5c660388368257 0x1e3c3d38079158d 0x9f63d187930f32) (w 0x266a20dc19f0159 0x2fca21ec15d02aa 0x11ce30c8245137e 0x11f6005807507ad)) (q (w 0x2c6b082030641 0x388c16882df00e2 0x154603883208907 0x120e24182df160e) (w 0x1ca46b08b070641 0x164e03882d105be 0x77c16f8beb1635 0x264c2c945b39a32))) (q (q (w 0x7e413c45b38b66 0x328c0ee4345868a 0x26441b58cd5048a 0x7764c9834504f2) (w 0x884024808911e9 0x18dc1d1820b010e 0xdbc36e84c50226 0x181c55a84970bda)) (q (w 0x85c1098d5f0c1a 0x67c2ec81dd03c2 0x3b40f68a710c7a 0x25641a28027063e) (w 0x1262d9831d1326 0xd1630c8d0d0039 0x3292155c2ab082d 0x10c445f45b3833e)))) (q (q (q (w 0x185431dc51910d6 0x17ec5fd879c8ca7 0x194c6288d2f0a1e 0x337a35bcc690bca) (w 0x253435b826f0c32 0x372446386e90cae 0x270c2d9834f072e 0x18641c882610522)) (q (w 0x296c3d346b7854a 0x96236bc82d0f06 0x1b7630c842b0b7e 0x19442fd870b1bc1) (w 0x1e7c36e85191236 0xd3c6e482a514b6 0x18644e1808904de 0x6ec6c346dd8a02))) (q (q (w 0x2ef40cd881d0a1e 0xa941cb86dd0f1a 0x18644e180890dae 0x6ec39e46d79b92) (w 0x35e42878bf901ea 0x1dac3b181990336 0x22415283970dae 0x16cc6e486191386)) (q (w 0x1adc15280490722 0x1ade39d8c688b67 0x266c36bc5fb1415 0x253404f85bf0d6e) (w 0x224c0448a5b0cae 0x226c3bb819f0f32 0x2c3c1a7826f1386 0x18641c88dc9072e)))))) (q (q (q (q (q (w 0x1242d9881f054a 0x1ade1f283848b67 0x144236bc6d71125 0xc7c36b8609092e) (w 0xaac44882ff060e 0x327a36bcc9f0b66 0x149a36ec31f05fe 0x209445a877b16c2)) (q (w 0x194236bc6d70092 0x49c262846d09fe 0x33bc63486090a96 0x67c36e80ed0dae) (w 0xc1c4b98375069e 0x182236bc2b10722 0xe4418386d7092e 0x1b5e65286dd0562))) (q (q (w 0x16cc4c982ab04f1 0x1244de42ab8dae 0x9e415e899304f2 0x319442e42799326) (w 0x16cc0cf89da8b67 0x1ddc09f889a8daf 0x21bc04980f511e2 0x1764287879910ba)) (q (w 0x207c15580270eaa 0x18bc36b46dd8092 0x1e640a683370d2e 0x176440f86dd10fe) (w 0xe4236bc0490556 0x1b7613c834f056e 0xaac37cc1df14c9 0x9e436e86d7058e)))) (q (q (q (w 0x9e615585d9009e 0x1b5e155804f0bb1 0x1ddc2d9819f1749 0x35ec0498143062e) (w 0x225444d885d0452 0x1b5c40f879910fe 0x9e415580490bb2 0x16ce0f08daa8287)) (q (w 0x11fc67585b70721 0x18642d986070a4a 0x36a423fc1e503c2 0x12415582790dae) (w 0x67c58041438286 0xc5c23f88948b67 0x21bc42e8e450126 0x207c3aa87991b52))) (q (q (w 0x143c02485d9009e 0x9c13c81430b66 0x24c26041438556 0x219c45f877f0f46) (w 0x5042448abc862f 0x1e7c23fc92d118e 0x2bca244c5fb0d42 0x2de430b825d08d6)) (q (w 0x1cbc0b7816d0b2a 0x22740a0847f0c9a 0xe2c10787c90f3e 0x17ec2fb83671406) (w 0x17ec244883d09ee 0x5be15385d882db 0x9762d483c70075 0xb7c4fb8a5f08b5))))) (q (q (q (q (w 0x1e740ff8a92878f 0x120429186b116ce 0x218a22dce2705be 0x17642fd879f0126) (w 0x1e7222dc08908b6 0x389c2408d3f1526 0x11ae2408e27078e 0x3b42ec88f50f3d)) (q (w 0x2bf40f6831f0c7e 0x116c23589d70442 0x120465c82df078e 0x5b426385fb1c4e) (w 0x116e2f6871682db 0x11ae2fd816d1049 0x17ec3cf806f1125 0x12262fd885888ff))) (q (q (w 0x7fc64a886317a2 0x1306190831f19ca 0xa3c044813f0f25 0x16ce07682c70632) (w 0x23a45ea87410f25 0x184c2fd873910b2 0x16cc18e8c690bca 0x9846b286230a46)) (q (w 0x1dc40cf8863069e 0xe5c1c88cab10d6 0x3b40f282a51b92 0x35c2260c8190982) (w 0x13040fc8c69096a 0xe444b98d148b67 0x13042d982b1072e 0x30bc0fc82088983)))) (q (q (q (w 0x16ce64e87948413 0x17ec045847f1169 0x283c1338c9688ff 0xc745d18393072e) (w 0x190e3218a168b6f 0x19362ec804f10b9 0xd7444644c18982 0x25bc19b84cf06a2)) (q (w 0x35dc6bc86571266 0x3a242e68e1086a3 0x24cc4b7894d066e 0x13c447e814d0cae) (w 0x130405c864c8b9b 0x1304155864c8983 0x343c0a786c68983 0x352a0a7c391156a))) (q (q (w 0x7e40ff8d1719e6 0x193468c8593063a 0xc72326c4c11326 0x124c24445518aa2) (w 0xc7c62989f710c6 0x15444a789930b26 0x1226260864d17d6 0x130424480490c35)) (q (w 0x122466e81dc8913 0x2fac2c98d43063e 0x193426089930aa2 0xb7c05c86f883bb) (w 0x2164518812c8913 0x12246b888630bf6 0x314c4fb80b90b5e 0x29e2244c61b05be))))))))) (q (q (q (q (q (q (q (q (w 0x98465144c1805e 0x328c0e4464d840e 0x30543cc46b19a7a 0x27da092c78f024a) (w 0x81c068864d0492 0x37d2068c9dd0022 0x195c22c885b1a7e 0x21ac3c981a3032e)) (q (w 0x4ec1a788310ee2 0x79416f83731ba6 0x80a0d1c0ed03ba 0x78418389731882) (w 0x193606887ba8493 0x77432681550701 0x186c12489dd0346 0x8fc2d041a385be))) (q (q (w 0x68c4eb81c9145e 0x34fc30d848901a2 0x5ec69f86b08347 0x26b20d1c9dd0346) (w 0x16742e04249855a 0x2c441be464d8a9a 0x7f42a8437d875a 0x14ce2998cc08d8f)) (q (w 0xe3a36bc29f1771 0x6ac44d46dd857a 0x167c6e346f9908a 0x1cee2878dca8e5b) (w 0x1b722d7c59d0b5d 0x341f146dd8376 0x1cf62cd8dea87c7 0x3a7a0bdc17b0d61)))) (q (q (q (w 0x166c1d444f789ee 0x836008820c8753 0x11f2343c1a70d0d 0x18f42db447d83be) (w 0x1ac625f8aee8b6f 0x2c1230fc3a50c3d 0x166c19947418382 0x1e063f2887e8667)) (q (w 0x16742c689070939 0x167c149479d846e 0x4454b47d38482 0x1f9625f8a4e8fab) (w 0x39a23f3cdf711e9 0x36c0cd47eb82ba 0x24c6d385d881b7 0x30b426747ed8112))) (q (q (w 0x2d646698012899f 0xc1c30447ef8c32 0xe441b584848feb 0x34430d436b8fee) (w 0xc642538c168fef 0x9e453287570bae 0x224c0f281df18d6 0x204663485d9009e)) (q (w 0x20ae5328c97160d 0xe5c3e387f71a29 0x7f463582790722 0x204441581e10426) (w 0x2f2a13cc5d9009e 0x9e418e83211b42 0x9e62ec804f1126 0x4fc3bb81b90b6d))))) (q (q (q (q (w 0x207c07687990126 0xc742a88321058e 0x4fe027889b03ba 0x1fde13c82ab1ac9) (w 0xc0c3c3866b0c0d 0xc7413c8cab1906 0x30a41c8466b8aa2 0x264c6a687f71846)) (q (w 0x9e43358cf30aa2 0xc7419080cf05ce 0x1e1e2bd8b0a8cd7 0x5c3d886e70862) (w 0x377c3e389390d72 0x372468c893b033e 0x7e40ee8cf3090a 0x9e4291866b03fe))) (q (q (w 0x1fdc25a8c6a8fef 0x359413c866b18d2 0x21fa13cc2790556 0x4ec0ae865708b2) (w 0x16840768a2f1c86 0x31ac2c9861b13ba 0xd3c44d87990eee 0x53c02781e103be)) (q (w 0x264c0ee85d90406 0x1242a882790016 0xdaa024c63d0372 0x1240a7c1f90562) (w 0x1cec4bb40498aa2 0xf4c46288e3098a 0x16e4306813d0162 0x12142f6828b00ea)))) (q (q (q (w 0x7e41838cab1cd6 0x124005899318d2 0x6e41c88279012a 0x1d615883970376) (w 0x25cc147823506fd 0xe441cb81b900ea 0x12413c82b1012a 0x1e64321877680eb)) (q (w 0x16dc16380ed0372 0x6e640f831d0642 0x28cc0f081df1379 0x13c44d81b90406) (w 0x2c02480750bb2 0xc1c735404984f2 0x28cc14382850426 0x16dc005899318d2))) (q (q (w 0x1240cf8393072e 0x70c2e1404984f2 0x1241d18d4f0b2e 0x2ca462985e280eb) (w 0x36bc14c83911872 0x1d426284930f32 0x2a3c093860708ea 0x350c0ee8275035a)) (q (w 0x15440f6814314f6 0xc7c076863d033e 0x264c0248beb0b26 0x53e0a78550835b) (w 0x53c2ec804f0359 0x6b653d8048829f 0x148c26284930bc5 0x29946af81df00ea)))))) (q (q (q (q (q (w 0x18346778475024e 0xc7c0198a8f0c0e 0xce1cb83910092 0x22543cc8641103d) (w 0x9d40ee8033058e 0x7b40278391069e 0x1240a181ad029e 0xce09f80490586)) (q (w 0x13e024814314f5 0x148c4498a6b0ca1 0x1b6c4e14075809e 0x32c403a8485027f) (w 0xe5c4b2859d009e 0x12401985d90566 0x25942ce813e809f 0xcc2ec82b3072e))) (q (q (w 0x304437340758092 0x30443b9413f9272 0x1ba409f8d5d10fa 0x67c2d9819b118e) (w 0xcc2ec82b3072e 0x3534044804f0092 0x165a027c31f01da 0x120426283a714f6)) (q (w 0x25404f85bf009e 0x152c30484a9024e 0x38046778307063e 0x25940a1859d06fe) (w 0xcc2ec82b3072e 0x284c03a8049029e 0x10e4058404f8092 0x17e31b805f1622)))) (q (q (q (w 0x4f402f8d650495 0xc1c18f8609024e 0x262c0ff8d6d1c02 0x1d402782950526) (w 0x25942ce81431326 0xcc2ec82b3072e 0x116a019c049029e 0x9bc13385bf03ce)) (q (w 0x1260ef81e515a6 0x176c5c4848f0af9 0xcd413b8424809f 0x1aa431889691642) (w 0x218c28d86f30dd2 0x17ec45a8893104a 0x1ac26e8cce80bf 0x102c02f819f0312))) (q (q (w 0xf7c47184b708ee 0x14402785230ae6 0x12a42ec80330856 0x17e031847c809f) (w 0x20546b788e10b69 0x211441a8837107e 0x27e23f836280eb 0x79c462804f0c35)) (q (w 0xb1c1368261069e 0xdec13782670b7e 0x77c53281e515a6 0x152c02486090066) (w 0x6cc0598d4a8093 0x23a4328875b110a 0x192a027c5150de6 0x9cc02784a90946))))) (q (q (q (q (w 0x14416e80711336 0x143c325404f8066 0x9c2ec8e65009e 0x15443ab83731352) (w 0x10ac024861b03be 0x299413782670b7e 0x10b41f6404983be 0x108473f83ac809f)) (q (w 0xf7c1f2888515fe 0xedc0fb40b390c6 0x24043498429053a 0x16d434a86c50cfe) (w 0x71437a86730256 0x1a544d280b30ac2 0x209443185b50452 0x15c17b85fb107a))) (q (q (w 0x2ce2e28033061a 0x2c40da800b10ed 0x14c421083fb00ce 0xc82093c17302fe) (w 0x9405b810b0cf6 0x99c0f383ad024e 0x26a41bd826f04da 0x2cc59b803303be)) (q (w 0xcc4d485d906f6 0x9bc136834f03ce 0x152c0ef8a65058e 0x16c4629859b0c32) (w 0x353405840b38092 0x2b4c2a8867b0406 0x79402485b10166 0x1260ef826d04ce)))) (q (q (q (w 0x170c059c1e70e2d 0x9bc133860d08ea 0x16fa024c0490c0e 0x9bc133859d0166) (w 0x177c04a89808167 0x16f430180b308da 0x7fc13782670b3a 0x124130849d186e)) (q (w 0x116c30440b384ce 0x16742df81e70166 0x126133826f0092 0x8a45a2868d1129) (w 0x24cc4a6833917ce 0x1e32059c1990cae 0x148c059412788f2 0x49c4bc84631aee))) (q (q (w 0x14428780a31336 0x152059c0330bb2 0x20d441b883111ce 0x3a142918b4480ab) (w 0x1544cd89790257 0x195c499896f129a 0xbbc2b58d771af2 0x4f628780330146)) (q (w 0x24cc4b7894d0255 0x25e46bb8d790cae 0x1852095c165024e 0x6c1ae82c90e3e) (w 0x1dd4401842d0962 0x212c440885b0ea6 0x1dc209fc3c50f82 0x119c1ae877d197a))))))) (q (q (q (q (q (q (w 0x3a1428c8517027e 0x1e044b7894d0dd2 0x35e40198657118e 0x35dc4cd85c500aa) (w 0x6bc6c88754827f 0x50c09f81268287 0x4ae4cd812b024f 0x10ac2bc8b870bb1)) (q (w 0xd742678a5308c6 0x1d8c3c68d8307ca 0x1e4c3cb87a10f4e 0x1e32095c99b0256) (w 0x1824385848f1b6e 0x13cc6b78ae50bca 0xd9c28787970f32 0x4fe3b180330f1e))) (q (q (w 0x1bac4a68abb0b29 0x112c2f680e6829f 0x30c407c871d0a46 0x14643d1842b025a) (w 0x12a459c814f18e2 0x1864019878f027e 0xd143d384f30f26 0x1e5c3cc8763035e)) (q (w 0x15ca073ccad0a1e 0x1e7415485bf199e 0x133209fc58d046e 0x387c590414f8f9e) (w 0x15fc47f416586ae 0x11cc627417386ae 0x6e62cc8a68835b 0x27040e1cd590525)))) (q (q (q (w 0x16fc4d985ba838b 0x776208858b07b6 0x6860cf818b0341 0x9b63a980f31005) (w 0x9de3d3894b1d09 0x59c0b1805d0321 0x176404980b282c7 0x1ab40c5419181ce)) (q (w 0x143c09380e684f3 0xdcc0c741278706 0x39042ec428580fe 0x133449b8930850f) (w 0xa2e42d886b09e2 0x1e343d38b6b0f1d 0x53440c42ab8f2e 0x6ba158c79310b6))) (q (q (w 0x33ea164c19f0312 0x17c13c42dd829a 0x32543db42f7833e 0x1dac0a086cc860f) (w 0x207441688271052 0x27046f243639032 0x9ac29983910626 0x353c1ee8a6904de)) (q (w 0x18640ef85530746 0x107c2b7426b804e 0x2eac4d387a5010e 0x21e10d821d037a) (w 0xdae3ba893d0f05 0x50442d826d1b29 0x31c444d437b9306 0xa044d58d731522))))) (q (q (q (q (w 0x196c463867f0dd2 0xdac1bd81990cae 0x31cc01c8089043e 0x178c24d84550932) (w 0xd3c1bf8473067a 0x39c0a180870722 0x1bf42ec80271336 0x33d41108603129e)) (q (w 0x1fbc10d821d0c32 0x21e287849104d6 0xdae0cf83971bb9 0x67c1b583970755) (w 0x25a44cc8aa286d7 0x186463886e90dda 0xdac10f8c0f06f7 0x25d453443839826))) (q (q (w 0x22405883a78102 0x9b4278807c8757 0x10c43dc80db124a 0x66426489aa80fb) (w 0x1c6c34188e90502 0xf7c2b785791452 0xe0c03c8c0f00fa 0xdac60983ab043e)) (q (w 0x88410e821b010e 0x9ac67a86fd0fde 0x143c30c80270bb2 0x1324136407d8a86) (w 0x1c6c47481990336 0xf7c2b785791452 0x9b4278894a810f 0x10c404380db070a)))) (q (q (q (w 0x21e03c88e51826 0x21c609837b11c9 0x21e2878619181e 0x87e3f782370a0d) (w 0xdac124c2491ab1 0x6b430c8cd3010e 0x26cc6ac40878a1e 0x186410f426b8c32)) (q (w 0x2d5473680ea843f 0x20a40b9884081d7 0x3aa136c8bf1112 0x369409a8137036a) (w 0x2242488b37010e 0x8746578cf51942 0x9ac10f81df042e 0x334c2a1860300fa))) (q (q (w 0x1f624886190a1e 0x186420f84130add 0x3ac1568c1881d7 0x104411b8d6d0dfa) (w 0x1864669860d1622 0x8646b641358a1e 0x24142088295046e 0x245409a8b110976)) (q (w 0x143c66980890c1a 0x334c12441358c32 0x202a10ec50f0c32 0x23a40b4890f0a72) (w 0x1bcc6568c9111ca 0x10c447242498a36 0x303c609824904d7 0x2454254808706d6)))))) (q (q (q (q (q (w 0x21e09a821d0c1a 0xfa09acdb3048d 0x1c5201fc391037a 0x86437980390d06) (w 0xb2428b82990426 0x3a40c7899b007e 0xb8c19e8a490686 0x125c24a85e3026a)) (q (w 0x304c30684a9091e 0x1bf40dc822101d6 0x143c30c81df19ea 0x17640138b37068a) (w 0x25ac6384039810e 0x303a01fcc0f1762 0x39c01f81358126 0xb240c788e51336))) (q (q (w 0x143c00680c901d2 0x17640138b37068a 0x26402580b08433 0x29a41ef83a30432) (w 0x9946098a6707b6 0x97c130823d04c6 0x1fbc01386190476 0x2c44306404b8a1e)) (q (w 0xe402584110133 0x143c669807d010e 0x1b1c6b640398c32 0x11cc18981c90476) (w 0xb12025c61919a6 0x26fc4e0818f037a 0x6e4123837901d6 0xcc1a286190dfa)))) (q (q (q (w 0x39c4025802701d2 0x1f62878b370072 0x29a40de83a30049 0x9940b3818f07b6) (w 0x97c130823d04c6 0xd1430c807d03be 0x12c01380e90066 0x143c59b80391ce2)) (q (w 0x63c0de83d6804b 0x26fc4e0806104de 0x15c46ac81df0016 0x9467a83130aee) (w 0x143c30c802701d2 0xcc7388b37068a 0x18ec44d40258072 0x231c4a686e90c22))) (q (q (w 0x32340cc404b8cae 0x7e4530407d9af2 0x8dc12187ef0392 0x186402585790ae2) (w 0x8dc0e140878a1e 0x3b40448d6b0fde 0x39c04383c300fa 0x6b401c8e710c32)) (q (w 0x59a043c50f004a 0x266c04340eb937e 0x134c1bc40878a1e 0x70e1d3818e8373) (w 0x3a40e181a1010d 0x39c40758b37068a 0x143c0d681b90c32 0x21e01c8033004a))))) (q (q (q (q (w 0x1fbc11b81c50625 0x94043810b1ad6 0x2b3428786190072 0x24c0d4852c804b) (w 0x1eec357874303e2 0xe63d687c70d66 0x21e22a82e30bc5 0x2cdc1d6854f0131)) (q (w 0x774534858d0fde 0x1864012850f19a6 0x4b41098c7c804b 0x11c204cc6191962) (w 0xa7c5cb40eb8562 0x46c075809304da 0x9f4436865b1332 0x144306836b0a86))) (q (q (w 0x3b408584970bb2 0x186457e83210412 0x78c0ef80330a1e 0x219a08dc0250132) (w 0x219443581b107d6 0x2fc4423885f10ba 0x1cc3d841ad8126 0x2e4409d8b21031e)) (q (w 0x235c31786a10332 0x225a0dcc27f0d02 0x58c0d041c384da 0xa7c0dc41a1833e) (w 0x9f40d680b30386 0xd1428783790342 0xcc2ec8051004e 0x2cc52b89f68167)))) (q (q (q (w 0x7f40fc802701d2 0x2640ef8e7103da 0x27da04ccb37004a 0x86c08d40b3954a) (w 0xc8404c84970c1a 0x18c0b340998132 0x2f9c30785a88237 0x245c2f0845f1332)) (q (w 0x70c436829f0cb6 0x3ac028827d0126 0x46c14b871d0bb2 0x63c09d816700d2) (w 0x1a601981a10c32 0x22448b829f0385 0x3794028812505ee 0xa441ea85d91796))) (q (q (w 0x12413382610aa6 0x186403f8069069e 0xcc2878025068a 0x39c407480ed0166) (w 0x179404c89850e52 0x183443b85430bb6 0x2cdc24d84970bc6 0x126190810f0216)) (q (w 0x143c30c812b0279 0x26ec11a829680d3 0x644034808901d7 0x24cc4b782771cfa) (w 0x39c05183c30cae 0x1ca416380491336 0x42c24d89850bc6 0x1864059832101da)))))))) (q (q (q (q (q (w 0x264019850f004a 0xc6424d85e28093 0x496024831f0167 0x1b3c6bb8979135d) (w 0x127414983630532 0x5c27b87b08257 0x1b9c49c87c30f76 0x7fc0958221046a)) (q (w 0x1c740d640178066 0x179400b85d900a2 0xc1c4c285db0e52 0x1a40448125058e) (w 0x9459b861901ce 0x266c02480991ce2 0x5e01980a30a1e 0x24541ee85d71475))) (q (q (w 0x2cdc3588d0b097e 0x12401381ff0166 0x128a00bc0170cba 0x12fc48a85d71cee) (w 0x9c0ff865d1a16 0x59a034c0490166 0x270c149818f046a 0x1ed40b987b0824b)) (q (w 0x1f1c49c87c30d5e 0x492095c089012a 0x2612092c07f054e 0x49209ecdb1091e) (w 0x49601981ff0256 0x6b40e1829f12cd 0x9e41a7819f04fa 0x144064871d031e)))) (q (q (q (w 0x1fc09285d90406 0x143c30c813d0f7a 0x2640198025068a 0x3a400b804903da) (w 0x27747388b3700d2 0x9da00bc0490166 0x1bb449689990f52 0x23946078e8b0dd2)) (q (w 0x234c28340498a32 0x183436f83d50c32 0x18d40068bcd091e 0x8041028029005e) (w 0x804153801703be 0xc9a014c1df002e 0x1c74014402f89e2 0x3aa014cb370c32))) (q (q (w 0x2662ec80698c32 0x8c2059c6190e39 0x304c0598049005e 0x2cdc00b80250a1e) (w 0x366c03a40498a86 0x99c13085070bb2 0x214134818f069e 0x2b3c13b407583be)) (q (w 0x239203ac0751336 0x253403a80858e3a 0x1ba437586a9125a 0x304c28d8e8b0de6) (w 0xd1430c84a91622 0x17940f3850f004a 0x32c1638b370e8a 0x5c5e68e310bc6))))) (q (q (q (w 0x2ce718811a80eb 0x25343748653139d 0x12e32b88c70096 0x1f404481ad0131) (w 0xd8c36789790096 0x1c74051899b05de 0xa4012850f0c32 0x2cdc00b87450bca)) (q (w 0xa4413083908097 0x26630c8027054a 0x22427d81350bb1 0x12c04c80e7024e) (w 0x79c012850f1336 0x23c4025c0170052 0x63c06585e28133 0xa44095826108aa))) (w 0x1864153807f012e 0x1a428780b3068a 0x2640258029004a 0xd3)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,31738066279019207557824551),(4,1982578),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,8966135555948604219572),(13,2535548817783202240660741470543901),(14,133605495619799),(16,8377647825138995449960361045000223),(17,1508759207657734176),(18,8966176089995055128756),(19,14966702233),(20,73450582474330965565350055),(23,981884782714298461),(24,4624906896931827901477658102431880),(25,1581239),(26,13423403191),(28,55011733260265456044204074),(29,31738066224965565326655522),(31,55010294193526032163930126),(32,7674750854956036751495),(33,7969961806681882173575),(36,40380026733020773783035039189914222624),(37,601707171629719273210352345244),(39,817072466041644487908191199242),(40,1004408282301333551),(42,579421831926979286975669067790),(43,117660630597718),(44,71946493676246668789299004826024402958),(45,72845971954524671693758614),(47,6494033124652630605963),(52,601707171629719273210352361645),(54,1094495120404078731),(55,37782510941182860168790047),(56,102816619585687),(58,330792015861547782938693285118449378000928),(59,15200626076826045120544),(60,14630494238),(62,86446239720617418101612558),(66,1071973271761952880),(67,1094498968694907027),(69,14631485530),(76,601707171629719277059045753005),(78,66196547657538609962229900),(79,981902378993901600),(81,12886179873),(83,119853277749278),(84,2914887322415409610766),(85,8117508748120295710868),(89,8966135553197878763663),(92,16175055023),(93,708186330525489717430808944659),(99,127242468005662085500534803),(100,119859250946183),(104,1094506113641406611),(107,73148572375853145263628438),(109,279803768244540444497489870862),(112,64383048328715367900954771),(114,23879015370789649801011222),(115,8966122040747715919902),(123,100059920646177),(124,1085496717779533997),(125,7674566196924746129544),(128,1080992017029718166),(139,7969961822625740300438),(141,981886983751221391),(142,8855486616153982566550),(143,594277112398223713987824312352),(144,1071953480082743435),(147,40380047008000318535697199790652358670),(149,601704752634251300943221088390),(150,16175005865),(152,65289927079803932852248712),(154,100058712498191),(159,8892402629446565486765),(161,85772107784223),(167,27808651527870649867649038),(177,544759510679549847462451773586),(178,4928935048016985983930494062166047),(180,34155733468823776454246414),(181,12765709902292852555850),(182,7084391966160370458656),(183,11879686190),(184,864776898751496253),(185,601676641603635984366515249166),(186,1053962164874338334),(187,23878388113937700028153887),(189,8965964399369407094918),(190,7674696811760306995336),(193,1715904447336759322),(194,121508719665298),(201,8043627195683594010770),(209,1094496767792570446),(215,85772108308513),(216,12885540897),(225,601711402685516900879374213134),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(244,34155069282441135797829663),(245,16040878255),(247,2089335797133173826439968242941962),(250,10846928735012546469894),(251,10847144912192706764806),(253,8191349784105954500808),(257,95668787273862),(259,842273747041968275),(261,102816619511955),(262,8634076146022420242579),(264,1080966727188471920),(271,581899224122172415016483283112),(274,2170465435547780508135207559380998),(278,163425616307353245215308726278),(279,777516413555760094553181634604),(280,1491068),(293,1053944578930204810),(297,1414190210337841178),(299,212523165492200682788326650029407069528578917757329434),(300,131947905556510),(302,61146779985817221875004616944688398370),(309,1080963972637270095),(310,4929219810799754452003837983318030),(313,133055538421906),(316,544751652587908354480348020884),(317,11142342363015744405542),(322,8117409660680814149780),(323,1071959527262371886),(325,594281949060732874784256933914),(326,1012672734756945604285812719641),(341,539799892430392990623898796062),(344,119859250315291),(348,8228090126223656927371),(358,11585073225236054728730),(359,11289920813158069854226),(361,118209782390931),(366,104576031409769848825667615),(370,23878683261842879380979743),(371,100615112966278),(372,1012654900665982928595003195398),(373,106692315775975040398090319),(376,6863008500583537827867),(377,95662813470735),(381,1292583126337929242),(382,63140865383266934065693321275441217602),(386,58336869623076882640805913),(388,2158003661430264906565246617357488003359393888857611157510),(389,12987016787981637378080),(391,6368958896100940945220405467365416),(392,13024225557238151340058),(395,72544183234974734742839328),(397,100616455241779),(402,53332555817038),(403,14631223386),(407,71939498793112199188775054),(409,72846451628415734097707150),(416,15385665550033370071100),(418,133605629862103),(420,73148203422957272362016968),(424,36225235799590337028601241597890519054),(431,122609976393818),(437,11812405281),(446,68916963040793071808077959),(450,24181431311140196295327758),(451,7362824205291480153206371719323709),(458,240188176272918688670088126495),(464,12322785372643577421855),(468,1085496716772851885),(472,16617114724944771795730637837180223498),(474,118477903405421912725274630),(477,12027736550504451858438),(483,8966135553199758074039),(486,68916963067816319242567830),(487,4422040717583030599662610818531359),(491,53198934889711962890010758),(497,120410953146515),(499,16309223637),(501,20771479611373918284407259527203119136),(502,12175328519691929477130),(510,1585388571379499040),(511,837755300987322429),(513,2398346975798534291481),(514,517249969260297448407461202620828797698114),(515,515043509718041376025102975116),(516,12986944727088460570656),(523,1004403334030155945),(525,792711609139134497),(542,102814740209757),(544,57491443542417847953778846112267059206),(547,12470512451469814947858),(555,86446239315251122252668960),(558,1491059),(560,1071985915675910286),(563,1032515439619671655611281924127),(564,86742825904327642453377050),(565,7084112724291507142688),(567,12483739706),(573,29319661219454985995280398),(577,102816619585675),(580,8966203109391379914830),(584,1099011915513610422),(598,123314123386405015691821122),(604,999917329071677587),(606,1026940026482163865),(608,1094477526070321287),(615,27808651518889292021841934),(621,106115422855328),(627,824242854582894622),(639,133604757184693),(643,8781469930986696687784),(644,68916852234211894783967389),(645,34156139369260889183739936),(654,14362001441),(655,869287647016394785),(656,1085496717779509424),(657,1917155),(658,1982691),(659,10552240227782786023446),(664,1094502817254269082),(665,130304208887976),(676,1621353597059530792),(680,12550856870),(681,131957033337000),(683,309517351944682983435171766286),(685,309519165923766794971609792538),(686,118210050842771),(689,1085496717980590253),(690,1753270),(692,12953296945),(693,579421831705618354792619565070),(694,12987588791863825932342),(698,8929224050653896237191),(704,279803768724178321057532600345),(705,106390084321065885076414496),(707,247614909629780805311978291224),(708,307042076882487431396084695084),(711,8929282590301354418349),(722,102265051004955),(723,13023964329771623342172),(727,1094507216642728117),(730,11585037196439035723823),(739,12953395353),(742,2535585955985303143781221217329166),(744,56081603338331),(745,55501070142877549440903508809371344910),(748,1425454),(757,1675403390463148084),(760,67103500542408130997485714),(761,19647258430245742634549270),(768,1837531326975754294),(773,1080925487582421023),(782,14351864145614343323654),(783,122060623503573),(784,14499438098204019736582),(785,1080992561818869838),(786,14362787964),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,279807093454649707523289243680),(791,3514655),(792,3547451),(793,309519165923766794971811274812),(796,810742502202245148),(799,8965959893570219761815),(801,37781108803955435071840278),(802,8855405529915917942896),(803,3547417),(804,1753118),(805,1982678),(806,1085481871218172073),(807,3416349),(810,3023135),(814,16376324249),(815,8043649714780571410522),(816,8117288054694580748427),(817,106115489980449),(818,14499591248083033849922),(819,1071985917487882413),(820,3187015),(822,3186983),(823,123314123386405014953541657),(825,3350823),(826,1558361475654434842),(827,7969898749689559433364),(829,11678310537),(830,65286163660250380484608032),(831,3481903),(833,3547439),(834,282280554095039643588122443794),(835,2398324453952106733582),(837,4317051569788667977746),(839,56826413324833400558870668),(840,37783211921949166198521888),(844,3121467),(845,7674714826158548025480),(846,3350845),(847,80273610948675),(852,3547457),(853,14942313105852063088706),(855,80273610948638),(857,80273610948710),(858,1085497268340654256),(859,264946674421302465400494309390),(860,1080944184179867760),(861,2069018727022511956627962493747206),(862,1085487369044762714),(864,34156139369251542462447686),(866,3481935),(867,102816619503751),(873,2892119),(875,72544183090809514660061227),(876,8892402616801510686893),(878,106115489931417),(881,3514715),(887,13577312604388663763017),(888,264946977058590268120166260767),(891,3383655),(892,105561438035999),(895,37783101309053563100954672),(896,3416427),(897,12953296957),(898,10201382945),(899,118210185044121),(900,1711436585126142012),(902,277331515939597768003812868140),(903,1878034033922162714),(907,132506453704913),(910,132507124793517),(911,35365286459720864111280180),(913,11585118278274758623261),(914,1418702609883955260),(915,10551974491763392094230),(917,1085498366912733360),(918,1058470171944280203),(920,240188176272882659873069162527),(921,100617260695599),(922,1080992561818869790),(925,1094495670428688586),(926,1085496717511073962),(928,262473513392659557448776220682),(930,9003105606937009897652),(939,109413085282471),(940,58337017233059922631131160),(943,12886147105),(946,68916778397679510094987403),(947,1049460773465284818),(956,309512515282083774287235506190),(963,309519165923789306921090285597),(964,309520072249192106574746091552),(974,1085496714558021771),(978,111611974221965),(980,111225787599529900205940815),(982,819735405792378934),(984,837749804301860922),(986,864771402066083904),(987,134155385626835),(988,12953395357),(989,80273610948686),(990,1026919682631073959),(991,963869287847886934),(995,80273610948704),(997,34156139261156903793066016),(998,8412692690891015602310),(1001,1058448728581857422),(1002,73451025178174335816687755),(1003,133605831188693),(1005,98967590600828),(1007,999917328870719511),(1008,1094498968963309715),(1010,1094495120403931271),(1011,37478434591168510331969558),(1012,8191327264458348617875),(1013,986391134678147211),(1014,71939757029513726859141135),(1016,6494033124652764741768),(1017,119861130215514),(1018,14497063093),(1024,12885426231),(1037,8412584596254762442891),(1041,837768498281513018),(1053,58035080944080237218766879),(1072,12953550881),(1078,86446239720557494717898774),(1081,52174511276858908223245567086349860904),(1083,128103306305670),(1089,981883686357368922),(1096,98967590600800),(1104,1080983763846643793),(1110,309519165923766780676683456544),(1121,12322934001327489499206),(1122,125359158403281),(1123,3383583),(1124,2629919),(1126,19647258394225192691089440),(1127,10551947470165694996502),(1128,19647110820264355939139598),(1130,837722313356206107),(1131,3383599),(1133,1589788262728417302),(1134,279803768576604364068803043350),(1135,3383611),(1137,1026940026280878283),(1138,16107618416),(1140,3547423),(1142,100617059221639),(1143,100617059246215),(1144,12953428125),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,1753212),(1148,100617259638807),(1150,10551947470165694996494),(1152,11142315338119512449038),(1153,1094477525801844870),(1156,6899861494274374975636),(1157,118209782341767),(1158,846779545893945483),(1159,10551974489564368805902),(1160,37781330205425513064038426),(1161,309514328670813196232205615135),(1162,15571017881),(1163,19647258394216945615552526),(1164,3121505),(1166,963850593868234838),(1167,3514721),(1169,1445708812874547232),(1170,24181431311148993462222862),(1171,1364634672860545038),(1172,1292586425543950368),(1174,3383643),(1175,2892123),(1177,3416379),(1178,2580767),(1180,80273610948732),(1181,869296994744795292),(1183,1094495120471548102),(1184,34154552733070276633559054),(1185,1080992018237939880),(1187,8781442908839042203787),(1188,869290946961080477),(1189,981886981669904411),(1190,3416445),(1191,133605159698599),(1192,8117414164280642871450),(1193,12215091228),(1194,14315123807345938333762),(1197,103366643826827),(1199,29319845722916825407553568),(1202,132504104698031),(1203,19647258394225192422604814),(1204,3383631),(1207,3416411),(1212,85766269542459),(1214,684603224963620951),(1215,131957099700302),(1219,14508844000472858901004302),(1222,106113409425532),(1223,102265051201563),(1225,229),(1226,102816619372691),(1228,3481969),(1229,14631010397),(1230,1071985917487980717),(1232,3383659),(1233,94905289007684416478355482),(1234,3481963),(1235,792727553399939208),(1236,1094477526070575272),(1237,981884780365078567),(1238,1026919682966642856),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1244,18136064199188913963876366),(1249,1071960626908471438),(1250,14020088508102268911676),(1251,1094495120404332698),(1252,972870438983245972),(1253,999917328870465671),(1254,106115422855322),(1255,131957099700320),(1257,856727051368718100774339076155),(1258,1094477526070509718),(1259,1094477526070542490),(1260,68916815340722098231640220),(1261,12953428128),(1262,133603213631638),(1263,8966117539351138853014),(1264,23879015370781403396653070),(1265,8966135555399117086874),(1266,999917328870744214),(1268,109412398870107956041179215),(1270,98968060395688),(1271,3579078226246335963158),(1272,133604757135541),(1273,999919527894032538),(1274,1022435325195247754),(1275,1094498968359362743),(1276,100617461899411),(1279,1292566082363932698),(1280,8634076146574324023500),(1282,13356005721448725102666),(1283,73450656103665879947215002),(1284,106115489833113),(1286,27808651491856696322809878),(1289,16174817437),(1290,29319698112917294823981070),(1291,10551803340134145040406),(1292,12765709902292852490266),(1293,8965964399368870273158),(1294,29319845736440270149648410),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,528181378281776867204016186337521666637856),(1298,29319698112917294823981078),(1299,16309215445),(1300,13577312604388730871887),(1301,23878019120503932116525078),(1302,1085469776858718266),(1303,8966176068551893532811),(1306,819738705199775883),(1307,1085498367650693292),(1308,4503229787092939360284676012457998),(1310,133605831123154),(1311,123617277192009961460531234),(1312,106115422724249),(1313,309517654212968340240143351840),(1314,309517654397557380915957006361),(1317,999917878962176200),(1318,4612122915974116999197),(1319,1094495120471548039),(1320,999917878962176135),(1322,16309354677),(1325,10551803340134145040398),(1326,16175054894),(1330,100617260744872),(1333,133605830877365),(1334,1085497268139327661),(1335,999917328870596743),(1339,8670969634721743126733),(1341,16175161566),(1343,999917329072144584),(1345,8191340772507713495179),(1349,63774416067403188022100000),(1350,4549806655356813774617112663118893514687528970),(1352,1032515441575152628765896966170),(1353,1022419930287661190),(1354,32342344752912628957028366),(1356,1445740694684819470),(1357,309514329630174497402702397472),(1358,13023964301730452537376),(1359,32342344752912630030786589),(1360,12886392865),(1365,453113559839192391425502478367),(1366,119857237680263),(1367,1878069771875745852),(1369,8670987650767372263578),(1371,68916963058801972490772634),(1372,999917878961684563),(1375,14161469587),(1376,999917328870269063),(1377,827016490425324027076103684110),(1380,123616834470152191827386402),(1381,102816485187731),(1383,14020088509751939129436),(1386,129204428857483),(1387,1085498367919333552),(1388,282280554205729115229634494482),(1389,8191327264457341984921),(1391,1085496717980950733),(1392,68915893012521213693763723),(1394,37783211944481459865616416),(1395,37783211944482009621430304),(1397,8966104026352293486731),(1398,8670969634721742938251),(1400,3579078221848289452046),(1402,29319845686869884500394006),(1403,8412557569709195894923),(1406,133603213631654),(1407,1026942225773822109),(1408,16174817440),(1411,133057014554791),(1412,15827815375333176762400),(1414,1998937),(1416,125358889951436),(1417,125358889861273),(1418,1026942225639629000),(1419,16175005897),(1420,14020498342264422539323),(1423,11806479192865622130720),(1424,11806479192865622065184),(1425,6774874518287027935400158346993738),(1427,842273747780214938),(1429,972870438983245974),(1432,8966176086144348250251),(1435,133605831139541),(1436,16309223605),(1437,8966117539350199099539),(1438,16174817433),(1439,851282596369686674),(1440,1094477525197996179),(1441,1099011913835520147),(1443,1080966175620202523),(1444,1089990971155439762),(1445,1589832797848731696),(1447,27808651527886044909617183),(1448,100617260572810),(1449,842269349062525062),(1451,134706416558269),(1455,106115489964192),(1461,309514329630138468605683433504),(1462,14020088505352482938909),(1463,8781713157803979694253),(1464,100059182391311),(1465,14020088496554242351149),(1466,123615100291544634567647238),(1467,11806479192865420779552),(1468,114859759342597481028821024),(1469,117269494144196338226946082),(1470,122407096840658888262115334),(1471,11806208973589042167833),(1472,122105197422654854925770786),(1473,118760611709065),(1474,819754099772031030),(1476,133605831155925),(1477,1071953480082858119),(1478,132502896590990),(1481,282280555164973319511150526504),(1482,999920078253801619),(1484,1589821252104241226),(1485,29319845736440270149992480),(1486,10469998625),(1487,29319698112943136232964110),(1488,100059182276633),(1489,12953395360),(1491,7121294492848293650486),(1492,8117414157133615882380),(1494,128105319817350),(1495,1080963972637270070),(1496,12322934001327489499150),(1497,601707171482019217629267410998),(1498,133605830910133),(1501,1855536378965327904),(1504,4868357715826667050696222863384602),(1505,8191327264457341853834),(1506,864795044317896860),(1509,98416425255046),(1510,8966135548799832473746),(1511,14564253830),(1512,999917328870326406),(1514,1094498968963571890),(1515,1094498968963571893),(1517,73450582456316567458594962),(1518,1053910488633172043),(1521,131957301944492),(1522,15704416362),(1523,1053944575707963435),(1525,132504104689837),(1527,999917328870326415),(1528,102258474082319),(1530,73146875099734884410867855),(1531,34155733468823776722681870),(1534,1085498367919390921),(1535,1059696320886729280101571313679),(1536,14362869824),(1538,16107880560),(1540,105565330923584),(1541,12886392896),(1543,1491022),(1544,12987070831177165439005),(1545,1491040),(1546,83569393803297),(1550,105557411618831),(1555,68915892971992665942253714),(1557,102265051635847),(1559,71939498793112749145948328),(1560,98967590600734),(1562,824256600088977543),(1563,1085464278964977830),(1564,8892402628897749205164),(1565,102816283992218),(1567,708159734268174703672722456607),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,8966117537147685855366),(1573,8634076146023963771018),(1574,968374537145409671),(1577,16175194339),(1578,53199082463666751589662856),(1580,106115422920864),(1581,1071959527463968907),(1583,71937986160098704962502686),(1584,792729753094504583),(1586,86441553765684210439553055),(1588,16376529063),(1590,8191345281055142944907),(1591,1002758937318736161087940681743),(1592,12987016787981905813536),(1598,1004422028345139366),(1600,12765628834750780792858),(1602,8191345281055680061597),(1604,130872971697813208642609166),(1605,1004403334030155911),(1608,12215058456),(1609,106114617516192),(1616,1071953480082833547),(1618,12953444512),(1619,869298643206905886),(1620,7969961801733609947271),(1622,1490974),(1623,1071984816164249742),(1624,1085498367784911017),(1625,122060220809417),(1627,1058448728514674823),(1630,264946977058585738679398121486),(1631,869294795721678902),(1633,279803768576604378913216659487),(1634,119311374590104),(1637,106113677393948),(1639,119860794843274),(1640,8117414164280642871444),(1643,999917323769503767),(1645,986394433816969373),(1648,73148203422956718444920966),(1649,309519165923789313519502458912),(1652,73448995856160252102828170),(1654,824254950284607626),(1662,13355924648408021327914),(1663,981870491076845706),(1664,8892389086209204658342),(1665,7121294487350735511648),(1666,72544330894539155700162730),(1667,16107069552),(1669,118209782366361),(1672,124806650757288),(1673,8412557571359201657000),(1678,106115489980585),(1679,999917328870596758),(1680,1058449279075877039),(1681,1099011914909573335),(1682,842273747645841542),(1683,309519165923789306371401580573),(1684,1012654900665982928595003260938),(1685,106115422748702),(1688,8670969634171383144587),(1689,68915671624569631903293594),(1690,98967590600759),(1691,1090000867967975594),(1693,106115489980573),(1694,1094478076094898346),(1695,133603213631623),(1697,8412557571358731853959),(1699,18777373889419200718953653516160606242),(1701,1982542),(1707,968374535332282392),(1708,8855509141299683270826),(1709,1085498363825406094),(1710,118209782366355),(1711,16242245812),(1713,942110),(1714,15772401839),(1715,9039994589287724515463),(1717,100617059377302),(1718,1026919682631098536),(1719,12987070831177367224352),(1720,98967590600782),(1722,100617462005907),(1723,981870484633411611),(1725,119853948862539),(1726,264946977058585753522872246294),(1727,8228184700713031303274),(1729,85768014356507),(1732,100953939833753197487767566),(1733,225322920576877649162462814222),(1734,98967590600806),(1735,8966144560948835467414),(1737,1094495120404390089),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1740,6442835983),(1741,11806425149670160719904),(1742,11806208974138932191257),(1745,8966117539901095993498),(1750,10588994101595192393760),(1751,23878056036510077672480790),(1754,106115489980576),(1756,27808651491857247890653210),(1757,106115489980589),(1760,73451025034039356531531942),(1762,123315045737123898500644930),(1766,11584825526706189361181),(1767,111234162421339913628229664),(1771,14362787926),(1772,6936696433977169445003),(1774,105563317608481),(1777,1080949679992873053),(1778,62871226962402128384057480),(1779,117570471193471488694116358),(1783,130304678666394),(1784,106115020071065),(1785,106114684526745),(1789,18136064199188363872485390),(1790,15827815375332908326944),(1791,309514329630138465305336471574),(1794,707149264204226696),(1795,8597002492448422625334),(1796,6936682921528952782988),(1797,105559962165281),(1798,7084207325725359611937),(1800,14020088509750865256508),(1801,122406174417886809864421391),(1802,7674638254519522279564),(1804,132502896590987),(1805,1071953479478657070),(1812,279807093454708262015361998880),(1813,8781708637711677890730),(1815,119853613326429),(1816,133605830647955),(1819,14955417426364607916704153666395979791),(1822,12766200791903456444442),(1823,119859653066785),(1824,1071959527396843662),(1825,10551893420373096783894),(1826,86441406191725022686732313),(1827,1071957328373555342),(1828,104576695564622343550132250),(1831,1032515439619671655611617468447),(1832,1085492866602918065),(1833,136128068075627420567365118791552516448262),(1836,73450656243292862095245459),(1837,8892402614602017669289),(1838,8781713157805120503947),(1839,824256598142697606),(1840,15791237168294584082458),(1841,942176),(1846,1094498968694833299),(1848,1094498968694874259),(1849,8634076146574324023435),(1851,15637995654),(1853,13577312604388730609711),(1856,8191327264458147504329),(1859,1032514536947242088814227193882),(1860,12765561280206010277919),(1861,15704965226),(1864,282280554095039643588122443799),(1866,12802864578875546091543),(1867,128655746220065),(1872,864791194214604833),(1874,7707909931336695836263705259753531),(1880,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e07480cb1cd9 0x239402484310515 0xf54057819f1826 0x123c30688770aa6) (w 0x38c40598bcd087e 0x143c012813b0192 0x1a401385e503be 0x186459b87450e3a)) (q (w 0x2ce025807f002e 0x124306848f00e9 0x304c472811f0862 0x9e40c7819f069e) (w 0x32c38e807f0166 0x26403480270bb2 0x18643a285e50096 0x5c59b83450a1e))) (q (q (w 0x12e14281bc8093 0x303a034cd891005 0x273402540758862 0x2cdc0658049068a) (w 0x108402083ac8097 0x5043b440418856 0xa040cc890f1356 0x1bcc049868311d2)) (q (w 0x10428c8c91181e 0x8e401c8c1307f6 0x1764110825f04c6 0x79c0ef8a070696) (w 0x1a201cc1431336 0x1aa44b480551b3a 0x303c37986e90126 0x1061e785191922)))) (q (q (q (w 0x16fc02ac075062d 0x141c2ec80410856 0xd3c5e2833d079e 0x39c0a184db0072) (w 0x37bc02589091336 0x941a286191876 0x21c0ef80170a1e 0xe659b80cb0092)) (q (w 0xdcc133805f02c1 0x17c72880548083 0x5c012816112b6 0x21c01c804103ce) (w 0x17646ee850f0092 0x33440b08b5f0572 0xa41a2850f0082 0x2cdc0658049010e))) (q (q (w 0xf9419340298072 0x143c60783851d16 0x1e41f284ce8083 0x303c02087970f42) (w 0x4d465640418a1e 0x22472085d90097 0xa426d8ddd0082 0x5c01286191826)) (q (w 0xa601c813b0092 0xa1a02acbdd1119 0x21202fc0890126 0x303c60986190862) (w 0x10402f8c0e80d3 0xa40cf8cad00d2 0x2cdc30c80390276 0xa60248017004a))))) (q (q (q (q (w 0x9c11982a70a0d 0x18640ef80490052 0x34d45c24029802e 0x328404b81d88073) (w 0x9c30c82ad052a 0x21c01480170072 0x1acc2fe87ac8083 0xab414a8ca1012e)) (q (w 0x17e1608cb08093 0x239470382c11871 0x6a41f284f1007e 0x1e2c40188130126) (w 0x303c648850f0c32 0x17c472403f9d16 0x24c07983e501b6 0x17f43cf88850e0a))) (q (q (w 0x32446078e8b007e 0xe404380490bb2 0x9400b80290082 0x5c60986190a1e) (w 0x8c40178ace807f 0x12a428d86eb129a 0x31a44a784310bca 0x30e46078e8b11ca)) (q (w 0xe430c82170426 0x34ac0138ddc8083 0x1864618821318be 0x30247054049833e) (w 0x6ac0cf8213072e 0x304c02080490072 0x942878087007e 0xdaa01fc029002e)))) (q (q (q (w 0x1ef410b8213122a 0x4c4021812a8083 0x9c02284bf052a 0x18641cb836b0146) (w 0x3772021c19f0a1e 0x10c10d89150a3e 0x169c63840418082 0x303c745832709e2)) (q (w 0xe402088e50462 0xe2020cc130a1e 0x14d4020861900be 0xa401f87450bca) (w 0x396a00bc025002e 0x9630c83ad0e2e 0xa60cf818d0145 0x16ac5bf84091a8d))) (q (q (w 0x231c4cc86a10dd2 0x370201cc4310cb6 0x3e42a9403f8c32 0x2c4425d8e2b081a) (w 0x10630c86090c0e 0x1742b9841307ed 0x14bc020404384e2 0x10600b85d51a22)) (q (w 0x148a024c8f101cd 0x148a020c0170082 0x5c68880410476 0x128c25f84068083) (w 0x33fc22a83a3077e 0x1ac0e68ccf07ee 0xdcc133899d155a 0x8ec1a3804306da)))))) (q (q (q (q (q (w 0x10461d850f0c32 0x5c29180171a22 0x10e29180168083 0x5c68882a5043e) (w 0x33f202ec50f0066 0x254a02fc6570e02 0x13c4548835d11e2 0x195c118814d0066)) (q (w 0xcc609846f11fa 0x1240198093064e 0x9c2ec8c0f0a1e 0x10400b8d1100ba) (w 0x10449d40498066 0x3444024819f11e2 0x23c449d4049802e 0x10400b8d11033e))) (q (q (w 0x35dc1a7870e80bb 0x15ac0dd8db50cae 0x266c044807d024e 0x270c6dd40698a1e) (w 0x1864152821f00d2 0x10400b82c71a22 0x143c02e80490066 0x23946388c0e80d3)) (q (w 0xcec11085730b1a 0x231c1ef89330dd2 0x186403e83510cae 0x4d42878d771336) (w 0x17642918c1308de 0xb1c00b8d1100d2 0x17401980410092 0x1a5c3718e3c80bb)))) (q (q (q (w 0x9c39182a5043e 0x1e3407387631b06 0x266c02e87970f4e 0x10400b8d110a1e) (w 0x23c402482c70066 0x20c2024c0171a22 0x254202ec8191c9e 0x87a034c13b036a)) (q (w 0x143c0138043054e 0x1d5203ac0171a22 0xd5c20140858d0e 0x2064418874f0133) (w 0x37fa059c7ff0562 0x87c29140c981e6 0x5c2878d11054e 0x11bc0b98c0a8197))) (q (q (w 0x8c40598093064e 0x32c2ec8cad1826 0x12403a80410a1e 0x59414c87ec80eb) (w 0x1d4c3a4876102e6 0x2ce3aa874f0e96 0x35fa065c09302dd 0x32c1c2842b0862)) (q (w 0x32e14c814d02ca 0x1a84463845702dd 0xa64065889b1642 0x32c028816e8197) (w 0x155430c866707be 0x4fc638826c8197 0x20dc42285d909e2 0xe2028c61900a2))))) (q (q (q (q (w 0x31c425984b10b12 0xe646386e90616 0x14fc3558b8104fd 0x146c21384b30962) (w 0x163435a85d90856 0x22d401c81c3027e 0x10240b987d91156 0x5340548555049a)) (q (w 0x1ba432d86c50cfe 0x23f446386a116fe 0x9d43a040398fda 0x27d4163804d14ca) (w 0xce419b804d841e 0xd5c59087791cc2 0x2dfc01c888f1136 0x24cc35086e900a2))) (q (q (w 0x23f432b88c70c5e 0x155412680cb0fda 0x143c3af85230166 0x65a01cc14d0c32) (w 0x1bac28b83890232 0x13c41ab86a30cae 0x2174435883100ba 0x148c059814d0072)) (q (w 0xe630c850f0ebe 0x31c421580f91051 0x394c02c40518a32 0x21b404980f10332) (w 0xa8c2d6405d91d2 0x2df421381d70a72 0x1fb2054c0f1032a 0x18640cd80cb854e)))) (q (q (q (w 0x2a4065819881b7 0x4fc414843101b6 0x25345bc805d0bb2 0x1aa447489691332) (w 0x1bcc37486ed0dd6 0x205441284f100a2 0x1ebc40b8821105a 0x93401c881f1032)) (q (w 0x143c3af85230166 0x5bc3f640398c32 0x1760cc80518126 0x2c7c5bf804d1641) (w 0x1a847308339066e 0x195c463862f1266 0x1554126861900ba 0x143c42d88810a46))) (q (q (w 0x13e4546404d86ae 0x83c6d6862b09fa 0x1a8458f8b7f1642 0xd5c32d88c70d8a) (w 0x189c078819a80bb 0x83c14c81d70fda 0x93430c8b1f1642 0x1a24167822e8153)) (q (w 0x18743138b7b0cf2 0xa643f6819b01e2 0x32e2aa824d0c32 0xb3c11781ef12cd) (w 0x3c431386790d12 0x1a8446f80cb0336 0xd5c2aa824d0152 0xe840278d968153))))))) (q (q (q (q (q (q (w 0xc22027c9670a7e 0x228418580cb8966 0x220442587c11112 0x32c28d40db90b6) (w 0x13c14c85bf0856 0x36c09f858d0bb2 0x1a843538969123e 0x2dd435f80a916fe)) (q (w 0x174028819b01e2 0xd5c02681450292 0x223440e8835110a 0x1f04425888110b6) (w 0x9342e2803910fe 0x148c0598555061a 0xe630c850f0ebe 0x17ac1ef84651735))) (q (q (w 0x18ac11087210ae6 0x83c155404d861e 0x15e430484a9009a 0x2de430a86170bca) (w 0x1aa4318894d163e 0x1e1428c86f30dd6 0x1e9c1ab87970f36 0x962026c78d0f1e)) (q (w 0x1e4026842b01f2 0x171429180390f32 0x143c3af824d0c32 0xe41708d0a8073) (w 0x3444020804900ea 0xa9c56a404d802e 0x13c6768290809f 0x148c11b82e1054e)))) (q (q (q (w 0x12401c8619004e 0x10400b80751a22 0x13402781cc80a3 0x148c0138051189a) (w 0x10402480750072 0xa4201cc0171a22 0x391c4fa832319d2 0xab400b861903f2)) (q (w 0x18645c540418072 0x4147024049855a 0x303c6388c12809b 0x348403e88c70dd2) (w 0x1464cd83810146 0x1761208a931681 0x37fc03ac0f30ff5 0x8c41938c9102e6))) (q (q (w 0x1d7c607826b08de 0x20425e407d8a1e 0x1140da8ba90262 0x1741bc8c1300fa) (w 0x14bc1a2850f00a2 0x1240ec804103be 0xe41568ad5002e 0x37fc1ab807480a3)) (q (w 0xc9c2378c9115ca 0x204058842b0462 0x12a46348b110bca 0x1d7c609894f0a5e) (w 0x143c0ef8017009a 0x6f202ec039042a 0x85402e8c55122a 0x22465787d3052a))))) (q (q (q (q (w 0x1040ef861900a2 0xab456a804903b2 0x2b5402088e50072 0x4c2028c039055a) (w 0x289c012405d897a 0x5c29780510a42 0x1046568039055a 0x9601c82ad15aa)) (q (w 0x1702020c2c10071 0x14bc30c80410e2e 0xe4513854d002e 0x302c14f88e48083) (w 0x23940178e2880a3 0x204c3438760805f 0x1f6042880480eb 0x13c402c86f30ad9))) (q (q (w 0xb9440187fd0f56 0x1d403e802f0a56 0x1d7c6568c0b00a2 0x1764025850f181e) (w 0x960208025004e 0xbe3048c6918f9 0xc7c18e8497129d 0x77c00b802f0baa)) (q (w 0x5e02080250072 0x963d1809310cd 0xe200bc0170085 0x32b2017c0170b8e) (w 0x14600b804b8066 0xcc01781a91921 0x330a017c051002e 0xcf42ec857307be)))) (q (q (q (w 0x12a424785df007e 0x17942bc860918d2 0xd3c1bf8e110c2e 0x186415e87b90722) (w 0x1bac4a6805103be 0x10460788e518e2 0x10c00b80330072 0xc9a017c4f1005e)) (q (w 0xbc11840398066 0x5c019850f0072 0x5e00b80331826 0x17bc017c7b70bbd) (w 0x26441b4039802e 0x67c3218cca807f 0x1d54079803f0726 0x207c402865d029a))) (q (q (w 0xb1c16c82d505fe 0x21fc2f7889b0072 0xfe00b850f0f32 0x12ec0f082c30aa5) (w 0x123c27f839114aa 0x1972020c0171672 0x362021c0170bde 0x11545a14051820a)) (q (w 0x119c2374075802e 0x145c3758231064e 0xe416c86090952 0x39c02080a3007e) (w 0x266c00b85ef0086 0xd9c41640398a1e 0x64a03ec9790ed6 0xe41a7807d05b2)))))) (q (q (q (q (q (w 0x5c2f780750a1e 0x3cc58689ee8073 0x1fec41a874b0eda 0x10c07380390bde) (w 0x10401f80170a1e 0x11bc72786ea8073 0x12a41188c0b1ade 0x10401f835f0c12)) (q (w 0xfe00b82d90606 0xfa020c1630315 0xbfc16d8041033e 0xe400b82d90602) (w 0xe6656850f068a 0x2ce201fc32510b5 0xe40174043891e 0x5a017c0170bde))) (q (q (w 0x5c01789f10086 0x16a4218897e802f 0xd5c521402f8b5a 0x15bc29985768073) (w 0x27e447782e68087 0x1f6589860c80eb 0x15e02b80331bad 0x21642084311061)) (q (w 0x20a204cc3f515d5 0xabc32640a98862 0x17bc53584908167 0x366176862a8197) (w 0x2f2c06681cd0bc5 0x29441fa84a109c6 0x36e00b873b08a2 0x145c28d842f1b89)))) (q (q (q (w 0x3ae1f78b1081cf 0xb1c5ea852301b6 0x1cec271813b066e 0x3e6228850f113e) (w 0x33c0e58b11149d 0x271c6c789f307ea 0x148c16383370276 0x18542f285db0bbe)) (q (w 0x143c22880f909d6 0x3e64a68933113e 0x1e34280070e81 0x30c208fc3c504ad) (w 0x1a3a092c2a7055a 0xf43f8412781be 0x60c30b4097812e 0x4c617888028257))) (q (q (w 0x35ba09ac29f0b55 0x47c28b413d8952 0x1ba41c583890a32 0x195c463864f0d42) (w 0x271c00e411f86aa 0x3400b8c488287 0x143c2288ac082c3 0x110c22286ba82c7)) (q (w 0x3204265801f00a6 0x25a44968c470846 0x534268401f87ca 0x22d41b3877a80a7) (w 0x59e30587a282cb 0x5be58f88c9119d 0x328204fc09f00ad 0x92c51b800b175a))))) (q (q (q (q (w 0xacc658850704c2 0x45a0c1c59d12ca 0xaa461b41178eae 0x15c20c8c1ff0466) (w 0xd5c23441939a0a 0x17f40d2879e8343 0x5c6598afe835b 0x224a0dcc451113e)) (q (w 0x14320e1c5fd035a 0x5c52583a3074a 0x1baa0e2c1b908a2 0x145c07cc3ff01f2) (w 0x7142548893116a 0xcc40dc877b0386 0x17fc6eb84eb0bfa 0x742fc8009061a))) (q (q (w 0x17e400485ff1bae 0x2ce46c641b9861a 0x17f42fc8009025a 0x67c5808ea08387) (w 0xc9c27883e51736 0x12a4431843f08a2 0x17e400488b5097e 0x3a2c2fe85ff1bae)) (q (w 0x5820e2c30d0b36 0x7765e685e3019e 0x17fc6eb8c53038a 0xc3419885f90012) (w 0x78e2fe8704838b 0x224c54d82c31079 0xa642fe88b50952 0x79c53b832683cf)))) (q (q (q (w 0x774291858b0b7e 0x17e4004801703c6 0x227c58884bf0662 0x17fc6eb8893038a) (w 0x7162fe830d0372 0x12a450e814d0f3d 0x114419384f1087e 0x17e400488b5038a)) (q (w 0x17fc6eb88930386 0x12fc38285fd061a 0xc342ff8dd70386 0x23c43bd41c38bfa) (w 0x224c3cf8e0b034a 0x149a0f3c1c30bfa 0x263c00d81a1062a 0x227442783310ef6))) (q (q (w 0x7c62fe879f0f92 0x22415d807f1c29 0x7c43cf81a10332 0x22d40f38b3d107a) (w 0x6862fe88930386 0x4ec0a68da3064d 0x5c2fe879f0342 0x2418685ff1bae)) (q (w 0x148a0d0c1b90bf2 0x11440e281dd01b6 0x17e400485ff1bae 0x6e60dc830d0662) (w 0x283474583df0751 0x13c43cf80f31afa 0x68464881b9064e 0x224c0e188b503ce)))))))) (q (q (q (q (q (q (q (w 0x6862fe8863061a 0x1c5a0dcce811495 0x17f444f81a1144e 0x2418685ff1bae) (w 0x3e428a41a18bf2 0x22d439d84eb0a0a 0x227c2548b1107de 0x23942fe88630862)) (q (w 0x11440ee85230342 0x375c2fc80090662 0x287a07cc30d0bfe 0x1c140a18c7107be) (w 0x264359810502a6 0xebc27583a30a1a 0x24fc52780db1496 0x10c429180f913be))) (q (q (w 0xcc400b886303ba 0x375c22881a111ca 0x17e4004830d0bfe 0x375c51385fd1126) (w 0x17e4004830d0bfe 0x1b744788d8c81f3 0x38443828e0b069e 0x24b4374872f18e2)) (q (w 0x224c278879f1d12 0x218c19381a111ca 0x17942fe80f9116a 0xc342fc80090bde) (w 0x37fc03e87048387 0x1d9c07683a30f3e 0x70c21f84a11496 0x22d4193889f002e)))) (q (q (q (w 0x242ff8dd701f2 0x239444984310bf2 0x17f4431830d0342 0x1cdc0d68b0880fb) (w 0x1f43bd83ff0c2a 0x68447283310bca 0xc9c44984f110c6 0x17f418680f9116a)) (q (w 0x3243cf407d8c12 0x3e419384bf1922 0x218c0d088e50862 0x17fc6eb807d1126) (w 0x78a064c5fd061a 0xc342ff8dd7097e 0x3e4064823081f3 0x5203ec30d00fa))) (q (q (w 0x224a064c37506ee 0x2d2c28c40f992fa 0x64c6ac8d208343 0x10920c9c2410b3e) (w 0x138c1ef84eb0046 0xff426f402389d2 0xe1446383df0dd2 0x8e011813b0332)) (q (w 0x1ed20d6c2e90cdd 0x436019810f021a 0x70e27684ef12a9 0x71658883e70759) (w 0x1d620eecbd50011 0x220f1c7b911e2 0x178c00441e788ce 0x5860b0800883e3))))) (q (q (q (q (w 0x6bc3dc830503c5 0x78e3af81af833e 0xa9c156883b0249 0x5341ab8336824b) (w 0x8061b88d1083fb 0x22102c2a91a01 0xb54004420988a2 0x8662f78008842b)) (q (w 0x2210dc5dd0011 0x177c004421d8bb6 0x8be4818008843f 0x2211bc44f0011) (w 0xb7c004423d88aa 0x91e2f680088483 0x22124c2e30011 0x253c004424b85c2))) (q (q (w 0x9664e3800884af 0x2212fc5c50a49 0x278c004426393ee 0x9a6517800884cb) (w 0x22135c9d50011 0x1f5c004426d93e2 0x9de49f800884e3 0x2213ecb390011)) (q (w 0x2cec00442859352 0xa2e5c48008850f 0x22148cbdb0011 0x2ed4004429597ae) (w 0xa962e28bf4852f 0x2d5a155cbb30011 0x293c00442b18b8a 0xae669180088567)))) (q (q (q (w 0x2215dcd3f0011 0x2bf400442c59a7a 0xb3e2e28d668593 0x22036c06d0011) (w 0x364c00442d58a62 0xb6e6c7800885b3 0x2216fc5c51a6d 0x2a4400442e194d6)) (q (w 0xb962e28b0685c7 0x352a174c5c50c95 0x277400442ef8b8a 0xbde738800885e3) (w 0x15d2180c7e10011 0x171467043038b8a 0xc1e3ea8008860b 0x163a184ce590011))) (q (q (w 0x38c4004430f8b8a 0x7600e80088627 0x2218aca1b0011 0x281c00443178e76) (w 0xc8e4eb8008863b 0xd2206bc5c501ad 0x18fc00443258b8a 0xd1652a8008867b)) (q (w 0x221a3c5af0011 0x122400441a38346 0xd462e28d5e8693 0x22139c5c504e5) (w 0x17145a4417b82f6 0xd8e3f2800886bf 0x22068c0d10011 0x28f400443678982)))))) (q (q (q (q (q (w 0x36e06d800886d7 0x220a1c1430011 0x5c00440cb8196 0x26604c8008802f) (w 0x22043c0870011 0x2cc4004417382e6 0xdfe4ef800886f7 0x221c1ca270011)) (q (w 0x58c00443a5878e 0x260e2800882c7 0x4a0e2c2091895 0xb821d3c2ad054e) (w 0x9742d543a98a46 0xeae2188a2084bb 0x1fea1e1c1a50f15 0xe5a1c9c1ab0726))) (q (q (w 0xf0c4024397833e 0x2c4c09c43c38ed2 0xf1e0cf8809078b 0x32fc1e7c0f70ff5) (w 0xf1c1eac0e307a7 0x67c05780b50102 0xe3c1e740b58786 0x6061e1819f0302)) (q (w 0x10640cf8809078a 0xdd465f40a5814a 0x231405583cf078b 0xf0c0cf88090272) (w 0x2d405280ad07aa 0x1fea052c3c3033e 0x29405080f7072e 0x2dc1e28e088143)))) (q (q (q (w 0xe5a055c3c3033e 0x3dc3fd80ab0136 0xb405087ad019a 0x26e052819f025e) (w 0x4540c4845d0285 0x44039806700c6 0x67c097802d0136 0x2da016c0a50786)) (q (w 0xb4050819f0302 0xf0c01680e307a6 0x26e1338378805b 0x1141e18ba7079d) (w 0xe4c3c5402d805a 0xb6016819f100a 0x37c44a48c931709 0x87a050c3c3033e))) (q (q (w 0x2e843a340a5858e 0x15e401c402d805a 0x2abc35140ab8532 0x152c21d8a6c816b) (w 0xc4c06782da81ef 0x2c42067c29103ba 0x5c10489f31012 0x203c72880b0825f)) (q (w 0x14620c0c8090862 0x20140168181143e 0xf443ff806700c2 0xacc13b87ad075e) (w 0x13ac1ef82d9025e 0x138c12c89f3075a 0xa54104801704ca 0x18606781dd0492))))) (q (q (q (q (w 0x1e2c40988db1821 0x321427187690276 0x5c25380ed005a 0x9dc40284a90412) (w 0x182097c809019e 0x32fc0de40619012 0x129c01580af0162 0x65c0cc80ed0112)) (q (w 0x1ba4463878b005a 0xacc1b184a90a2e 0x14341558415083a 0x18409d815902ba) (w 0xa541048017005a 0x9c42758809019e 0x6045104061900a 0xeb43ff88050826))) (q (q (w 0xac254828b11c6 0xaac0b182b3077a 0x4bc1ef815d075e 0x33c030831709c6) (w 0x202401681dd052a 0x148a030c209002e 0x3ae030880901d6 0xdfa097c2b3062e)) (q (w 0x1eb406684a7179e 0xc5c271806b025e 0x292035c209002e 0xd7457383370bca) (w 0x296409802d0ff2 0x2dc43ee8cb70a45 0x1ffc01683af02d2 0x1e2c4e58af50fbe)))) (q (q (q (w 0x294143815d039a 0x2c543b481430276 0x184104801715fe 0x1bcc318843109d6) (w 0x202403588050616 0x12ec01684a90ffe 0x2943b4412f901e 0x65c07683cd0a0a)) (q (w 0x82400b813b0f16 0x145c379863111d2 0x12a40168809100a 0x2c42052c06b09d6) (w 0x82400b80a513e6 0x356c3ee40a59012 0x6640b189cb16e2 0xa1c541813b039a))) (q (q (w 0x2943c580eb0286 0x82400b812f18a6 0x145c37988e900c2 0x13ac254802d100a) (w 0x2db440940a580d6 0x285c2bc8657129a 0x1fe43c587690ae6 0x1eb4698809900da)) (q (w 0x13ac01684d7019a 0xdfc07682b300d6 0x3ae1048017014a 0x145c63884b10809) (w 0x4be374872f0a32 0x25a44618bfd101d 0x1ff44038813025e 0xebc03584eb005a))))))) (q (q (q (q (q (q (w 0xf043ff81b90aaa 0x159c1ef8277077e 0x1840e681050e8e 0xfd45e5821f0bca) (w 0x5c1bf80eb04b2 0x201410480a50566 0x2012075c0610a46 0x203c3ee878b1b2a)) (q (w 0x1ffc0758c5303d6 0x13ac052837f01da 0xb400b806100d6 0x1ea42bd870880c3) (w 0x1bac4a686ed1332 0x2963978b1880d7 0x1462075ce0d0f8d 0x53417d412f9732))) (q (q (w 0x6d43304181919e 0x22340c0882c836b 0x99603e846e8493 0x210440a87871089) (w 0x9c63b68837107e 0xa1e28d86d30919 0x105415e8ae10081 0x1ec47880af015a)) (q (w 0x264c0aa815700c6 0x1064c984bd036e 0xddc00982bd0d35 0x1040c3803106ea) (w 0x48c09484bd00f6 0x2c08881b7022a 0x442018c9930066 0x106019800b008a)))) (q (q (q (w 0x376403dc9931035 0x2c08881b70082 0x4440db81390066 0x10601880330016) (w 0x38c47886dd0025 0xcc00581110082 0xaf46f940419326 0x2c088804100f6)) (q (w 0x5e44e440418066 0x10450481b700f6 0xcc00581110062 0x1062a689148063) (w 0x12f208ac9930759 0x264c00a41239326 0x4e4c98012802b 0x2c42007c993001d))) (q (q (w 0x264c57f41299326 0x6de4c98b1282f3 0x30ba145c993184d 0x264c68942919326) (w 0xc4e4c98d3285f7 0xf321bcc9931a85 0x264c16d437f9326 0xe4e4c98d6c85b7)) (q (w 0x2ada1d6c9930ec9 0x264c18443bd9326 0xc764c9831c8613 0x39421e1c99315ed) (w 0x264c19943c59326 0xf1e4c987168667 0x2762197c993065d 0x264c28443cd9326))))) (q (q (q (q (w 0xf4e4c989ac879f 0xdf21eac9930f99 0x264c064437d9326 0x264c980088193) (w 0x1721d3c993074d 0x264c067405d9326 0xf6e0198c12819f 0xe221eec52303b9)) (q (w 0xde42a843e7947e 0x215a0f2c1e507ef 0xe6c02943fd940a 0xe6c0b54053873a) (w 0x17f4427416b873a 0x1b14461884c87ff 0xdae11b836a8807 0x101e42485fb109d))) (q (q (w 0x1e4440b87270edd 0x1a7c076837b0132 0x82400b884d17a2 0x102e1ff87fd07c6) (w 0x12a43a681b30755 0xe6c1cc82b306c6 0xffc3fe8033105e 0x6ce4298407109a)) (q (w 0xe7c20583fd10a1 0x1c0436488e9080e 0xe6c42688c30d86 0x211c0d9839910a6) (w 0xe7e5c687e28367 0x4ec03189e10126 0x6ac0d9839b0732 0x1ff4019882f0f22)))) (q (q (q (w 0xe7a1d5c84d07fe 0x964076806701ca 0x1e440d583ab05b6 0xcc417839b0732) (w 0x6cc42683ff0ffa 0x4a21cfc84700da 0xeae18b80db07de 0x103420983c50161)) (q (w 0xfe40ee82950056 0x58c0878523094e 0x6cc1cf83ff0ffa 0xeac00b8209062e) (w 0x6ce1258d5c82c7 0xffc3fe81630d3e 0x6cc3fe4163873e 0x14140af43ab87fe))) (q (q (w 0x43c16d826b06fe 0xffc3fe869f1396 0x58c1cf8209002e 0x2dba0b1c4070756) (w 0xe6c097426b8b1a 0x12a458c412f873a 0x6ac1a48d6f102e 0x20bc1cd83991b2e)) (q (w 0x5c1ff87fd0066 0x1b8436284f1080e 0x5ac496872f0dd2 0x1f8c3c881631096) (w 0x5ae20380170172 0x215a1a4c13d1631 0x4ba0b5c84d02d6 0x215c2188c1509e2)))))) (q (q (q (q (q (w 0x5c68581a3109a 0x58c4258033105e 0x1ff4120816b10a6 0x1b82097c40707fe) (w 0xe6c1cc80530806 0x4bc40b81631096 0x1e440b58853108e 0x4be1aa8dcc80a7)) (q (w 0x14e02985f5109d 0x58e0f286c70725 0x20f20b5c50d1401 0x300400b83558bea) (w 0x2340a581988733 0x14c0778d288737 0x806100831c873b 0x26946cb853d19f9))) (q (q (w 0xe7e1f286e10d8a 0xe7c4228a19106d 0x8a441e878f029a 0xf1c2df439f87ca) (w 0xfe600b85108757 0x9040aa81511cbd 0xa9c63043fd8576 0x8ec1bc81c8854f)) (q (w 0x112408a423b848a 0x13945ca815e86f3 0x38622680e087ff 0x5c2201c9ff032d) (w 0x5c61a7889b062a 0x65a18ac14d0805 0x101e029819b18de 0x21d2205c2a90db1)))) (q (q (q (w 0x186409f40f981f2 0x454123821e827f 0x71c56b825f0496 0x4fc1f784d903fe) (w 0x9ac2b182050552 0x4fe30c858d0f3a 0x1d6a102c4af0a35 0x6ec65242478bf6)) (q (w 0x183410b855084d7 0x102400f86e8881b 0x19bc2598e2f085a 0x14c442889d0f92) (w 0x10ac2df88b0803f 0x18a400f8b9f17ee 0x9c00c83e50eb6 0x2acc1198d25115e))) (q (q (w 0xf0c1e98def1876 0x1f2430c8d8d0626 0x2c9c449888504be 0x85c1a8401980a6) (w 0xbca00fcb270aa2 0x363418980190466 0x20943bd8b27003e 0x5340a0814b028e)) (q (w 0x1e7c44288931c16 0xba422e850f0066 0x14c1d840198276 0x774180891c803f) (w 0x72a0a0c22f0556 0x15c03081dd05ee 0x17ec2fa85fd0282 0x59e0b388408283))))) (q (q (q (q (w 0x3492155cd07002d 0x172c10f42f38906 0x6c1ae8ae70bca 0xfbc1ff84eb117e) (w 0x143c25084a90252 0x33445187d10022 0x56c41480d501a6 0x54c3bf8897034a)) (q (w 0x148c60280530f46 0x239445885f50602 0x239468383088037 0x21ca00dc01b180a) (w 0x18c41c58389041e 0x143c0e240cd8d52 0x356082837e81a7 0x4be3938935025d))) (q (q (w 0x7162788923163d 0x4f648f813d0941 0x2222068c0d10c35 0x5b6019801b02da) (w 0x14210fc1050941 0x14c112423d847a 0xbde0298626844b 0x1aaa184c0530c51)) (q (w 0x14c4aa431380a6 0xdfe029866486a3 0x18821d8c0530c39 0x14c17e43c380a6) (w 0xf4e029871e85fb 0x2dd21ffc05316f9 0x14c116441180a6 0x7be02981ee845b)))) (q (q (q (w 0x3712209c0530e19 0x14c1f5441580a6 0x10660298e1287d7 0x162220ec0531bcd) (w 0x14c202441f80a6 0x108e0298e36880b 0x19ba02cc05300b1 0x14c010442980a6)) (q (w 0x10ee02985868043 0x39a221c0530959 0x14c08f40e780a6 0x70e02981c2823f) (w 0xc8a029c0530359 0xe0411081ad87fa 0x77c076817b11ea 0xa1417881ed03c2))) (q (q (w 0x8442ec82bb0592 0x940198841034e 0x1e8c47282110bb2 0x69e30f850c804b) (w 0x1d7447282411a15 0xc341324025804a 0xff60198ba684cb 0x1182018c0110061)) (q (w 0xcc0c1444b8b3e 0x117406785648307 0x113e2fd8056889b 0x26540e384830fd5) (w 0x71e01388ef0aa2 0x2112228c50f11ed 0x6ac5ce8761131a 0x6a644d87a70352))))))))) (q (q (q (q (q (q (q (q (w 0x33a22ac20909c5 0x17d445a4087810e 0x116e25f84a088b3 0x8c222fc8ed0461) (w 0x278222fc45f021e 0x2e2230c0551296 0x22d42fd887d002e 0x8d611a8e18802f)) (q (w 0x9fc231c53f084d 0x1c6c388868312d2 0x14e4493827e88cb 0x119623285ad0a76) (w 0xa12233c0330df1 0x8843f3446983be 0x3b40f08381035a 0xaec18f81ed0406))) (q (q (w 0xcc12084690592 0x5ec18f42038bb2 0x80c234c2410576 0x15433a81f08407) (w 0xe2c14c87d30a46 0x231c446896f0d42 0x65c3f580630cae 0xc8c103813b1272)) (q (w 0x11a4076833d069e 0x211412082bb063e 0x1e9c43582030066 0x18c23387a680c7) (w 0x83c1278ad880c7 0x24cc18d83368407 0x185a103c1990cae 0x10da127c35b04a6)))) (q (q (q (w 0xdfc1d886cb011a 0x94e27684ef0386 0xc6e3d381ab1089 0x10a09cc1b70271) (w 0x10c401140439a22 0x10de2bd850a86b7 0x119e278892911f9 0xfe2236c2431cb9)) (q (w 0xea238c50f1ac6 0xe3418582f50792 0xee35086e90716 0xfe21e4c2b50bb1) (w 0xfe2239c50f05de 0x11d66b7850f08b2 0x24407782530881 0x1f2400c8199032e))) (q (q (w 0x1102077c42f0bea 0x3ba129c1990122 0x1bcc37488e9125a 0x11c428783f908ea) (w 0x6423940ef88e6 0x11d628783f90bea 0xccc4578e491169 0xb4419d88248667)) (q (w 0x884199831f058e 0x3b42ec8d6b171a 0x28540cb80890126 0x17d4239847108ea) (w 0x18c4474850f07f2 0x146c374892d0de6 0xc7a077c0ef0556 0x65c076832105ca))))) (q (q (q (q (w 0xc2c37988e90032 0x11cc23880ef0b46 0x3be28783f90bea 0x14c34e81d106d1) (w 0x3c427884ef0852 0xf84334835083a3 0x25a421384250776 0xa840e885190dd2)) (q (w 0x3c408c838d0712 0x23a41cd88fd0336 0x2bc425984b10d52 0x107c51441d18862) (w 0xaae15182a10a92 0x16b42d5825b0075 0xc35082ab0716 0x1bec0cc83bb118e))) (q (q (w 0xdfc27884c90cd2 0x311c204851906a2 0x1bcc38d8427084a 0x12cc25881d10d92) (w 0x107c2d540038862 0x746364871b188a 0xcac08c88cf06d1 0x1aa4474838b071a)) (q (w 0x19540cb41d183a2 0xc242a481470b5a 0x7440e781d3073a 0x19a434e86fb0776) (w 0x13bc0e1842906fe 0x12cc25884f109e6 0xc048808d0862 0x11020e7c4a90cfa)))) (q (q (q (w 0x19620e8c519125e 0x111416580dd018e 0x14c1d8862b032e 0x74427781c30852) (w 0xa8c15087c90032 0xc0468091039e 0xe25985f50862 0x143c1fc85f50ba1)) (q (w 0x1f2400c8252818f 0x1bcc37488e9125a 0x11cc23880c70a32 0x12cc28783f90bea) (w 0xe740cb40c781de 0x101445a40dd8736 0x25342668c810b92 0x6406e865712de))) (q (q (w 0x2dcc48b40198bea 0x1a845bc8a3f03ae 0x66c32b894d118e 0xe64001801881bb) (w 0x143c1fc84710066 0x12cc25885130902 0x11cc063842d0852 0xfe42fa87c901de)) (q (w 0x143c1fc845d0a1e 0x143c1fc85f5110a 0x143c1fc85f5113a 0x662fa875a8007) (w 0x39dc2518abf04e5 0x42c4778915097e 0x143c1fc8019004e 0x228421340038006)))))) (q (q (q (q (q (w 0x53440a40199586 0xf0c1da40c7906a 0xfe4001845c81df 0x162c08a40038a1e) (w 0x143c73183f88387 0xb2001c003039f 0x74e01981d18bf2 0x4940248097001d)) (q (w 0x9c0cf80a31c1a 0x11c40d583988093 0xc0e780270cc6 0x25c1588608812f) (w 0x6ae25f850f07f2 0x62402280e30725 0x67c090841b0526 0x4860518073012a))) (q (q (w 0x12fc09087f50249 0xc30c80951386 0x6ac04b8027039e 0x9c001819f194a) (w 0xcc2fc80a08243 0x1c1c04b40a1804e 0x37c25f8132812f 0x67c04b8049020a)) (q (w 0x73c05080a30242 0x126001850f07f2 0x1240e781e30005 0xe3c4788d028007) (w 0x9f44a183448093 0xaf415b88910bf2 0xcc01683970586 0xc40ec4097835e)))) (q (q (q (w 0x12fc09b40318212 0x25c022804d0062 0xddc3ed4031833e 0x197c1c740a186ea) (w 0x42427880488213 0x126018819f0352 0x33e68885f9019d 0xe3a084c033005a)) (q (w 0xddc0674121833e 0x12409080cf86ea 0x1260188033005a 0xc401980cf0059) (w 0x1eea067c19f071e 0x195c2ec819d0126 0x3b42fc82e304d6 0x3e411814d001e))) (q (q (w 0xb3470885e50435 0x1b9449686310e5e 0x208c0a68d111d12 0x49421f845a824b) (w 0x2cfc0508891001e 0x329c03d80c90cbe 0x4841a7837506ee 0xb40018049019e)) (q (w 0x290401880970066 0x10fc0f8400f812e 0x220c27881d3024a 0x28468888910212) (w 0xdd465380c9167e 0xadc430834f06de 0xcc0168031001e 0x30c40d28890801f))))) (q (q (q (q (w 0x1b745af80318c72 0x1260078097033e 0xcc03dc2650059 0xdb45d180308143) (w 0x124007819f0142 0xc632e8096801f 0xb401885f90431 0xef2007c00f0066)) (q (w 0xfcc333403187e2 0x3c25f875e8093 0x2867058892812f 0x32a4007803d0ebd) (w 0x12fc0cf800f0ebe 0x138201ec00f0ebe 0x326001845302a6 0xc0648c6d01d5))) (q (q (w 0x32600780a3007a 0x55c0a185f50141 0x3c051803d01d6 0x48c33b40cf8192) (w 0x33c08280df02f2 0x28c3af80c90a0a 0xc6c44d40c9801e 0x634071809a819f)) (q (w 0x127a04dc073036a 0x2b41e5809b09aa 0x48c08a8047015e 0x1cc03383f1013a) (w 0x28c3af819f0006 0x11c02e409d801e 0x9e2056c50502f2 0x144056818b05fe)))) (q (q (q (w 0x27407580df08a6 0x28c3af803d033e 0x54c0754051801e 0x28c064805102ae) (w 0x452028c03d001e 0xefa04ec00313ca 0x129a056c3cb007a 0xc56d40c98006)) (q (w 0x48614785d88213 0x25c3af810900f5 0x58203dc0ad001e 0x46c04d40ad820a) (w 0xefc1e880b7015e 0x42c0e8409b894a 0x11c02e80b7860a 0xc00e81fb0746))) (q (q (w 0x1d7c25f80a3007a 0x2da08dc00f033e 0xc9205bc03d0006 0x37c25c8bd10cee) (w 0xf400180b7020a 0x3c3af84bf0146 0x17f401640b780a2 0x3ac039809b0216)) (q (w 0xc08d80b7015a 0x2840518051007a 0x67c03d875f097e 0x40406b4051801e) (w 0x1ee001810b0212 0x11c16c806701f5 0x27cc06a817901d6 0x564104845504b2))))))) (q (q (q (q (q (q (w 0x1d7c01e819f0006 0x11e028800f0146 0x8bc0a880df0479 0x1d7c028803d01d6) (w 0x2a82033c00f0146 0x28c033815504d2 0x2a8204dc051001e 0x3c02880a3035a)) (q (w 0x38c1b88186815b 0x1e437f80ce816f 0x24940148093069e 0x59c0d8801d07ca) (w 0x2bc14c82c10856 0x17640098045134e 0x88411c823f00ca 0x26c74b80471c7e))) (q (q (w 0x19c0aa8073016e 0x144007875f0146 0x2432014c0ad033e 0xdcc09380eb02aa) (w 0x14401e819f00fe 0x11e00780a30ebe 0x25c0e8810b1655 0x55405b80130052)) (q (w 0x144007875f0146 0x132009c047033e 0x54405b8015008a 0xf40cf801301d6) (w 0x3c051875f00a2 0xb5c0704013808e 0x19dc0228115002a 0x1740a8810501be)))) (q (q (q (w 0x1cc04080eb0246 0x1d7c05180470026 0x14401e800f033e 0x4e0198e8a801f) (w 0x1442014c3ff1701 0x8cc2ec403d8006 0x11e2fd80f8808b 0x1762026c0030ea2)) (q (w 0x5740ed40518322 0x1761798c3b02b6 0x172033c00305d1 0x1efc01e805d8576) (w 0x375c02b827d081a 0x13400184a9095e 0x11c437404d80ce 0xe2a023c04d0006))) (q (q (w 0x2a746b7404d86a6 0x2dfc31580e680e7 0xa6c14e86a10dd2 0x24c7228917118e) (w 0xc7203fc35701ea 0x176204bc20106e6 0x82c110833d1456 0x154418f81ed0226)) (q (w 0x375c02b824107ee 0xf402e800310b2 0x26e0018dd700ae 0x15c04d80ed05e1) (w 0x26e03380031bae 0x181c11b83d90229 0x9f410c826d198a 0x105a056c0031b1a))))) (q (q (q (q (w 0x1fc2ec80af855a 0x2094431889d0f92 0x2de2fd80471126 0x2ec40c87af0845) (w 0x23a43238b1f0336 0x81451286f30d52 0x1aca05dca4d01ea 0xc041548c8b046a)) (q (w 0x1764033813f0a46 0x218c3e4882500fe 0x11c449809b113a 0xcac0358740819f) (w 0x2ec0668149065a 0xc2c21886f3144a 0xd5c03f80cf180a 0x2094431889d0f92))) (q (q (w 0x2dc056824d1126 0x17fc07a80470006 0x17ec2288399098e 0x1fe01e80670136) (w 0x176451b88dd02d9 0x44c0fc8213042e 0xc7c44988630aa2 0xc30c83f7015a)) (q (w 0x9042fd8451008e 0x19c01e807f00ba 0xc2a023c09b01ea 0x11c2b2405d80d6) (w 0xc32440478006 0x1592023c75f008e 0x11e00180470066 0x11c00182470ea1)))) (q (q (q (w 0x1ae46a887e808f 0xa0203fc01b0d71 0x7c204dc1c1037e 0x34444f6804309b2) (w 0x154a021c0670c32 0x6dc12186070e7a 0x9f403a82190986 0xf4013806703c2)) (q (w 0x92c5a84075808e 0x23bc033804f03b6 0x2bc021404f808e 0xf40138075009e) (w 0x10e0018565008e 0xe9c7238947065d 0x17ec3598619012a 0xc04170800300ae))) (q (q (w 0xf403380430a46 0x1594023802711de 0x17ec05040278006 0xf40e380468087) (w 0xe00180270aca 0x20d2013c5ff0059 0x1b5c13f403d987e 0xec2d640478502)) (q (w 0x13f428c403b8862 0x10a4073404f885a 0x13c195862b00cf 0x28602980e680eb) (w 0x1a8402687110075 0x138c01883788077 0x2c7a018c00302ae 0x110c073404d80ea)))))) (q (q (q (q (q (w 0x110c18980dc815b 0x2be24384ab0a26 0x47a05bc0030171 0x2d1c2f88a5b09d6) (w 0x1f44451801b0efe 0xc04980230862 0x72c0e681dc8037 0x6fc13d87d08173)) (q (w 0x33e110828e8177 0x176205ac0b50711 0x24c23240d58b3a 0xc2436840d7853e) (w 0x39cc0e540dd888e 0xd6a06fc00303e2 0x13ac06d40e18006 0x36e1858c710952))) (q (q (w 0xbb415082a3000d 0x1a840fe8b211b36 0x100c32b88c71266 0x5341ab816f119e) (w 0x38e3178e60800f 0x2c7c59080bf0405 0x24cc35081fd0672 0x5341ab8657118e)) (q (w 0x43c1fa87b081cf 0x3ae16d825907c6 0x27b207ac11f0331 0xc7c190821503f2) (w 0x17c439e81a681f3 0x824008806d0132 0x24c23040118006 0x26c02c406d90d6)))) (q (q (q (w 0x2a440c40fb8d06 0x4060f386a28153 0x41628c89191d49 0x2972084c5f51049) (w 0xd5c2e682ef0126 0x44e001810908b2 0x46e096827d1045 0x1bcc35a829900b1)) (q (w 0x12a40948d6f0b16 0x176438e8bf10236 0x1ebc4108d650b36 0xa4208fc0030856) (w 0x48e2ce80b30e3a 0x1a844c383b11445 0x231c29f83b9129a 0x49643680e50cae))) (q (q (w 0x2fbc253802b02f9 0x20421f818f17a2 0x12fc0948b9b01d2 0x3b40b08a390952) (w 0x4ec0a58147024a 0x17645f8856b197a 0x209c51683e50246 0x2084215811f0752)) (q (w 0x13c440c88250f5e 0x27c1c1801d105a 0xee401440e98006 0x2fc41d080590332) (w 0x23a440c87af1042 0x16615a81228053 0x359408fc3a9078e 0x25345bc80290bb2))))) (q (q (q (q (w 0x1ba437586a912d2 0xe0c07485190de6 0x20b42788825013e 0xc53d40298006) (w 0x319429e805e81d3 0x5c2ec8be700da 0x5e45a886b1176 0x2ae4744405f81d2)) (q (w 0x35bc37180ed0952 0x195c3758bff119e 0x35940b981e70bb2 0xc2788357029a) (w 0x1661d4805880db 0x1642ec809302e5 0x35c202cc05700da 0x2ce2ce80b30816))) (q (q (w 0x1a5c21f80ed0279 0x8a419c8b4f062a 0x16443280b30bb2 0xea42788357029a) (w 0x166001805700da 0x1464036c0ed0621 0xe0c02c842b1bfe 0xd5c03784f100ae)) (q (w 0x44c014814d00be 0x1662fa88848053 0x152c004405f8052 0x166c35a85c10b16) (w 0x259c10a88f88013 0x2414c86bd122e 0x35942ec80930856 0x1b2423140b38006)))) (q (q (q (w 0x44e04980fb12ce 0x48e14c83c70011 0x22141c180b30226 0x22341ab885b1102) (w 0xc6b285d9103a 0x42c02d40b3813e 0x22043e080750ea6 0x1044050405b8006)) (q (w 0x2fc0a481f301de 0x235c4368199136a 0x2c7c48986a1118e 0x334379804f00b6) (w 0x8a44db829d0536 0xe0c08f85d90126 0x1f04442830d0902 0x22341ab885b1102))) (q (q (w 0x17c0598887103a 0xefa014c09f0052 0x14c252843b0782 0x31c40368dfe80b7) (w 0x13c4683805f8862 0x4240a6845906ae 0x335c16e406d85de 0xc463892d119e)) (q (w 0xf942788730813f 0x164014806c8143 0x1bcc47485d280b3 0x1b600186e912d2) (w 0x1192059c0031ac9 0x20645f880bf853e 0x2cc2ec40ef9052 0x209405480ef0227)))))))) (q (q (q (q (q (q (w 0xa7c232803a81df 0x19fc04d88bf0862 0x24c32d88c702e6 0x404590412598ca) (w 0x219c14f886b06ae 0x40605985d9024a 0x1be02b806f11ed 0x164014810101dd)) (q (w 0x146429b82ea81df 0x209c41684f1086e 0x209440c88290152 0x496001861a8203) (w 0x196c21f86c51645 0x49e00188cf0492 0x12a409380ed00b5 0x120404f86e90616))) (q (q (w 0x117c00187d91156 0x13b4277808d0122 0x22fc2188731070a 0x1560a688bb00aa) (w 0x22dc4e98e951af9 0xd5c278805f029a 0x156080814d00aa 0x2b0c29f8001115d)) (q (w 0x196c33f86c5008e 0x1542ec8c650126 0x3a42000c101061a 0x2c7c46781fd05da) (w 0xa8435488e90c62 0x271401c87390546 0x21ac01f83570c46 0x4432886710be)))) (q (q (q (w 0x4040378101061a 0x602c802901de 0xfe2258e47065d 0x216c44480d70225) (w 0xf4a023c8851142 0x184c6e78b1f05f2 0x231c4a689990d42 0x66c03686570cb6)) (q (w 0x15642a0405586ae 0x1c6c38880cd0dee 0xecc37781f50d82 0xbdc1a886710a8a) (w 0xa8415180d7083a 0x16e0a281490f96 0x1c440788dcf0875 0x12a44b4805500da))) (q (q (w 0x2441dc801902d2 0x1d43a940198902 0x231c07186e90216 0x22043e081970be6) (w 0xf0401a405586ae 0x12a402984a50876 0x66448f808d0616 0x15407680e31cc2)) (q (w 0xa8c150801900b6 0x15ec27e84f90f96 0x12044468357020a 0x216c444881d061a) (w 0x22143e088811142 0x22c0018047110e 0x601480590002 0xe0c44d81231641))))) (q (q (q (q (w 0x231c2fd86a100ae 0x398c6b285d908ae 0x442e8893103e 0x112c07c40198006) (w 0x115c47e85d90112 0x226c00380ed01ce 0x155400c88970bea 0x223c449881f061a)) (q (w 0x1e000887f10ba 0x115c11480e70629 0x226c1ab811f0bb2 0x223c40f830d0706) (w 0x113c44a887f10ba 0xa8c5c940199126 0x89c4998aab03fa 0x5bc20181810cae))) (q (q (w 0xa61ab830d119e 0x24416e80c101b9 0x398447e839b0dc6 0x13d401480ed01ce) (w 0xc3444d83570ab6 0x2174240888f0f8a 0x225c2278d7b10fe 0x1c44a8e630032)) (q (w 0x440f889300d6 0x3ac2003c45d0003 0x8c41ab84f103ce 0xc9c2378c0f11ca) (w 0x66000800701d2 0xe5449684a90149 0x5c1f284f11432 0x11bc0a68e8b181e)))) (q (q (q (w 0x2ebc0504017864e 0x1f47458c0f0462 0x1c193801708de 0x460980010032) (w 0x378c07a877e8003 0x1e45187d1168e 0x1f243bd898f01e9 0x112453f4017913a)) (q (w 0x14043bd40198006 0x12ec58b4017802e 0xc8433d80b08053 0xc4359810f054a) (w 0x45404083c702f2 0xd5c00b89b70532 0x17d45f288b50452 0x6408a8adf07c6))) (q (q (w 0x1764049825f0052 0x660008109016e 0xd644e80ad1169 0x2d200cc01905d1) (w 0x2b243ad85e90656 0xf0425d841500f6 0x1f2c3bd84eb0062 0xd5c2bd878719c6)) (q (w 0x1acc3968be5116a 0xf8c084825f1216 0x17d43e4889d0002 0xc600c8d070862) (w 0x31c40a4840107d9 0x6644808bb10d7e 0x235c4b480210de6 0xa7c01d80fb118e)))))) (q (q (q (q (w 0x1f2401885d90126 0x131c2fa8d07113a 0xba400080190212 0xf446f2401985de) (w 0x45413b81b9074e 0x43c08583d501a6 0x6cc16d80eb13e6 0xc104826d0706)) (q (w 0xee2cf803e8063 0x13ac25482b301bd 0xfe1048af5144a 0xfc023c0ed1a3d) (w 0x4ec029c03b0a46 0x9b407080890062 0x17ec02b82090366 0x2dc41288290152))) (q (q (w 0x104402940318006 0x10c407080890122 0xc343e488b10c02 0x9b40d98481016e) (w 0x9da029c0030412 0xe9c04a8de51706 0x43c085864507aa 0x9b405b82db13e6)) (q (w 0x81a02ac0030412 0x55c03f864503fe 0x10ac1ab80550276 0x3840118007117e) (w 0x410481b3016e 0x5e2003c0030032 0x138c4f9850d1966 0x15600182090706)))) (q (w 0x1dfa01dc0890075 0x55c097803f0862 0x8245e8814101da 0x148c0ee82c70276) (w 0x15401d8a6f0006 0x6cc1368053000e 0x6401880b70412 0x3c0030002))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8043645209524763361311),(1,223),(2,31738066279019207557824551),(3,35726897069932524632217362561767833631),(4,8892389107651896017010),(7,1761313),(8,72846451587902579642818674),(9,15705055338),(10,98967590600851),(11,30907715267413304714306008404627546126),(12,475425196888224404083407323167),(13,2676387546073105322885212606340333717418147871),(14,121510666362994),(15,2028456387322359838346022978994186),(16,1022662088029581465168818470943),(17,4503237213220062389126429973667854),(18,1080982120619196528),(19,12214525985),(20,16174997705),(22,12214255649),(23,111230030895605706849525808),(24,298119258667622257203165898195908128145439),(25,1581239),(26,1010265461292569079719721009184),(28,37782916774043986778521632),(29,1058446529827037199),(30,708167596012244501651687473183),(32,132505580937369),(33,12885614625),(34,102815948431406),(35,999917328870596631),(36,8781708637710000169099),(37,1581086),(38,32156604310669429878189600942421055399524454105113),(39,12987070831176561827872),(40,8892172917275247042606),(42,120410952908914),(43,14362820694),(46,309519165923789311320479203360),(48,986406528108871734),(49,102816619135090),(51,8276094665860160089348510792810521),(52,8117414164280441511963),(56,102816619585687),(57,309514329630174497402702463008),(58,3925101312742167678799194081404364583195639833),(59,15200626076826045120544),(60,14630494238),(63,1080984316354281584),(66,1080969470195408960),(67,8338914727844826472562),(75,68613440133636077340803186),(76,8670956121169920614514),(77,166029410197518),(78,968390482211733654),(81,12886179873),(83,119853277749278),(85,71635385522569407101362208),(87,93545240256118402016631196309026825131542653748633614),(89,1925295),(91,1974447),(92,8080642258478279213170),(93,11142914320168420458531),(95,34155954793723863614480398),(99,8043645209524696244251),(100,118211594469526),(101,129207784349810),(102,71946777714161043026866710741162213408),(103,792729752825872427),(104,999901933895573618),(105,8634062633022300176498),(106,16175194158),(108,123616354661143794283773986),(109,7139990078500473355283763900833824),(111,579424250811919991410277793906),(112,542281209981927381692559122446),(113,10589255339508490526746),(114,23879015370789649801011222),(116,1974507),(123,132506990485677),(125,1072086299564922611997035716622),(134,968374535333167168),(137,1925166),(138,14228750536),(139,65289927142860375888961686),(141,8892303523313640947770),(142,8855486616153982566550),(144,792727004046802990),(146,238),(148,14564384972),(149,37782916774041237999403034),(150,16175005865),(152,8043618185727237677083),(154,13577312604387119996975),(156,918822295182672008),(167,27808651527870649867649038),(177,842273747176349831),(178,85768752603197),(181,70730351788229414482444444),(184,58035339211989377478295613),(186,1053962164874338334),(187,23878388113937700028153887),(188,121510733349021),(189,6936818045460558168178),(193,1085496166010273967),(194,121508719665298),(201,1080993118353318063),(208,34155991763780352531103776),(209,999901933895303246),(214,842273747042017394),(217,118209782112370),(225,1085497818096500936),(226,309514329630138468605683499040),(228,94018043199622),(235,14905419600110310195234),(237,95117554827398),(238,1017933926738837618),(242,102816619602055),(244,34155069282441135797829663),(245,16040878255),(247,255045873156951779398740230154),(248,124258908258418),(251,10847144912192706764806),(260,120410953375858),(262,8634076146022420242579),(264,1080966727188471920),(270,134155586912370),(271,8191327264458147045523),(274,264949393471234821048244518918),(278,17531121683048928624328710),(279,842271545871089778),(280,1491068),(283,120410819158130),(285,8670811988390598467730),(288,102816619585650),(295,114859537981668596111482906),(299,118758799892594),(300,986406529451376754),(302,7464206541237453734074509424951330),(303,1859699),(305,1017928977057505394),(306,1523767),(310,115461003321458),(312,594281948101817467360734871584),(315,986407080079966322),(322,842273747310542962),(323,240186967199498103152342990870),(325,7121253958802984001682),(326,1012672734756945604285812719641),(330,1017933926738862194),(331,124257364779122),(339,788225053955506311),(345,986407080079450226),(348,1099002568590942322),(354,846779546565165170),(356,102816619479154),(359,9039904513444537229427),(361,118209782390931),(362,1049459124130234482),(365,986406526230118514),(367,1062978718233084019),(368,124257096343666),(371,100615112966278),(372,1753203),(375,942158),(376,102816619348082),(381,842273747646120104),(382,7707625168855826912316079257256008),(384,1017933924591100018),(385,8191336271652905345139),(386,67103426737384449616429171),(387,71939166909345409331716210),(391,8670893063630325391475),(395,990912328974811250),(401,842273747041992818),(403,14631223386),(416,15385665550033370071100),(419,1085498914386649202),(420,7708187196957802614502143694430240),(426,12885844032),(431,981904029939548275),(433,986406526162886770),(435,842273745229897842),(437,124259512524914),(445,8670956105778502656114),(446,8191322759208849825927),(449,14430150770),(451,7362824205291480153206371719323709),(457,98967590625448),(461,10551947481160811274251),(462,15089589791725851959306),(463,58032387354604975325405231),(466,8338910223695779127410),(469,1085498367919423664),(470,8006679645647136735371),(482,132503232209073),(483,16174973137),(484,16174686254),(486,8043622688235273388188),(487,8080516178031825715357),(489,4317051569790144544820),(490,977393279460065414),(491,53198934889711962890010758),(493,1581152),(494,1053962723757801586),(499,8296297847301297351307029624668192),(501,2535581007247792759326507889188896),(507,102816619528327),(510,869298643206905910),(511,14942272545964605792262),(515,1002817873374779577945752330262),(520,15089702383366206349318),(521,33853944816845430664527916),(524,14942074387581001416719),(539,309519165923820841466545692704),(542,102814740209757),(545,15052993577442018517068),(550,124259512303798),(551,14362820711),(554,8191345281056015335538),(558,1491059),(562,34155954793723862473629710),(563,309514329630138465305336471566),(564,103366643867762),(565,7084112724291507142688),(566,8781713157805120544907),(567,12483739706),(573,29319661219454985995280398),(627,824242854582894622),(654,14362001441),(657,1917155),(680,12550856870),(683,309517351944682983435171766286),(686,118210050842771),(690,1753270),(692,12953296945),(704,279803768724178321057532600345),(705,106390084321065885076414496),(722,102265051004955),(730,11585037196439035723823),(748,1425454),(760,67103500542408130997485714),(761,19647258430245742634549270),(785,1080992561818869838),(786,14362787964),(790,279807093454649707523289243680),(791,3514655),(793,309519165923766794971811274812),(802,8855405529915917942896),(804,1753118),(822,3186983),(825,3350823),(831,3481903),(837,4317051569788667977746),(840,37783211921949166198521888),(844,3121467),(852,3547457),(855,80273610948638),(857,80273610948710),(858,1085497268340654256),(859,264946674421302465400494309390),(866,3481935),(867,102816619503751),(888,264946977058590268120166260767),(897,12953296957),(910,132507124793517),(914,1418702609883955260),(917,1085498366912733360),(921,100617260695599),(922,1080992561818869790),(943,12886147105),(964,309520072249192106574746091552),(978,111611974221965),(986,864771402066083904),(989,80273610948686),(995,80273610948704),(997,34156139261156903793066016),(1012,8191327264458348617875),(1013,986391134678147211),(1017,119861130215514),(1024,12885426231),(1081,52174511276858908223245567086349860904),(1096,98967590600800),(1110,309519165923766780676683456544),(1123,3383583),(1126,19647258394225192691089440),(1128,19647110820264355939139598),(1131,3383599),(1135,3383611),(1138,16107618416),(1140,3547423),(1145,11806425149669892284448),(1147,1753212),(1150,10551947470165694996494),(1157,118209782341767),(1160,37781330205425513064038426),(1163,19647258394216945615552526),(1167,3514721),(1174,3383643),(1177,3416379),(1184,34154552733070276633559054),(1190,3416445),(1199,29319845722916825407553568),(1203,19647258394225192422604814),(1204,3383631),(1207,3416411),(1228,3481969),(1229,14631010397),(1232,3383659),(1233,94905289007684416478355482),(1242,11142315338119445266446),(1243,19647258394225192691040270),(1244,18136064199188913963876366),(1253,999917328870465671),(1255,131957099700320),(1261,12953428128),(1264,23879015370781403396653070),(1268,109412398870107956041179215),(1270,98968060395688),(1273,999919527894032538),(1276,100617461899411),(1289,16174817437),(1292,12765709902292852490266),(1298,29319698112917294823981078),(1302,1085469776858718266),(1306,819738705199775883),(1308,4503229787092939360284676012457998),(1311,123617277192009961460531234),(1312,106115422724249),(1314,309517654397557380915957006361),(1317,999917878962176200),(1335,999917328870596743),(1339,8670969634721743126733),(1341,16175161566),(1345,8191340772507713495179),(1349,63774416067403188022100000),(1353,1022419930287661190),(1354,32342344752912628957028366),(1356,1445740694684819470),(1359,32342344752912630030786589),(1375,14161469587),(1380,123616834470152191827386402),(1381,102816485187731),(1395,37783211944482009621430304),(1398,8670969634721742938251),(1400,3579078221848289452046),(1408,16174817440),(1424,11806479192865622065184),(1449,842269349062525062),(1461,309514329630138468605683433504),(1464,100059182391311),(1467,11806479192865420779552),(1469,117269494144196338226946082),(1474,819754099772031030),(1485,29319845736440270149992480),(1489,12953395360),(1495,1080963972637270070),(1501,1855536378965327904),(1504,4868357715826667050696222863384602),(1505,8191327264457341853834),(1509,98416425255046),(1512,999917328870326406),(1521,131957301944492),(1522,15704416362),(1523,1053944575707963435),(1525,132504104689837),(1534,1085498367919390921),(1535,1059696320886729280101571313679),(1538,16107880560),(1541,12886392896),(1543,1491022),(1545,1491040),(1550,105557411618831),(1557,102265051635847),(1562,824256600088977543),(1571,12322906976431257542670),(1574,968374537145409671),(1577,16175194339),(1580,106115422920864),(1581,1071959527463968907),(1592,12987016787981905813536),(1604,130872971697813208642609166),(1608,12215058456),(1622,1490974),(1630,264946977058585738679398121486),(1645,986394433816969373),(1649,309519165923789313519502458912),(1667,16107069552),(1669,118209782366361),(1678,106115489980585),(1679,999917328870596758),(1682,842273747645841542),(1683,309519165923789306371401580573),(1688,8670969634171383144587),(1693,106115489980573),(1707,968374535332282392),(1713,942110),(1714,15772401839),(1722,100617462005907),(1733,225322920576877649162462814222),(1734,98967590600806),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1740,6442835983),(1741,11806425149670160719904),(1751,23878056036510077672480790),(1756,27808651491857247890653210),(1767,111234162421339913628229664),(1771,14362787926),(1789,18136064199188363872485390),(1790,15827815375332908326944),(1805,1071953479478657070),(1825,10551893420373096783894),(1840,15791237168294584082458),(1841,942176),(1853,13577312604388730609711),(1859,1032514536947242088814227193882),(1861,15704965226),(1880,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x179409d8725066d 0x7c410e84e3058e 0x110c143403f8006 0x5140ca8411003e) (w 0xcda00fc08d0122 0x195c564893305da 0x28940cb85f30886 0x121c6fe8e6080a7)) (q (w 0x10fc00f805301da 0x13ac27c84fd007e 0x22bc2bd8ce30f96 0x23dc1ab80b30a46) (w 0x10c444e87c908f6 0x1c02b8c050bf6 0x400c80b70062 0x43c1ea860c800f))) (q (q (w 0x82416d82d513e6 0x3dc525401f8006 0x184425485790236 0x37a018c0030a2e) (w 0x1ba401884eb14de 0x66432b88c7129a 0x1794416801f0276 0x28b400485230572)) (q (w 0x38401188290856 0xc10481b304da 0x8e0498825089e 0xf5407283af04ed) (w 0x27cc1ef80ed021e 0xc10484e905b6 0xcec1ab8be68063 0x148c0f882c7066e)))) (q (q (q (w 0x365a029c20901d2 0x14141d7831707be 0x19141be84a700b3 0x14c00d815700fe) (w 0x195c32d89330d8a 0x384018813b0332 0x24c10481b30706 0x363200dc0030046)) (q (w 0x14e2e0871d0582 0x26dc573829d015d 0x22bc10e82290bca 0x152c029859b18a6) (w 0x2274275850302f2 0xd5c21585fb0f92 0xcdc06c803480b7 0x24cc3748223041e))) (q (q (w 0x231c6fd85f3122e 0x27840cc848b0cae 0x137c27183df0276 0x1f2444e826d00b6) (w 0x24c23d842f085a 0x16e00183570bf6 0x152c5fe80ab0b81 0x32a02fc4eb02f2)) (q (w 0x152c5fe80530ace 0x17c27283ef022a 0x1232029c0030b36 0xd420883b701fa) (w 0x2bc06686d50de6 0x8a44db829d0536 0x227409d8053115e 0x10bc216842b0f92))))) (q (q (q (q (w 0xd5c2fd809308f6 0x88c14e80d880a7 0xce41c58389006a 0x24cc35086e9066e) (w 0x14c0cc8657118e 0x5c02d843f046e 0x10b460288f706ae 0x11ec44e87c90862)) (q (w 0x8c049830d0bf6 0x1c2ec801b00ae 0x7a003c0010032 0x2443240178366) (w 0xce41c582290532 0x195c46389330d42 0xf141ee401b9032 0x20418b80b107de))) (q (q (w 0x274615802b0a0a 0x3b40448bd1094e 0xf1c00d81970332 0x21ac1ab80170276) (w 0xe0c40c80b70bb2 0x5e001820904da 0x1eec32b80990681 0x3b408784eb0336)) (q (w 0x4ec2d282db08aa 0x7ac183401b8006 0xb1c14c85d903ba 0xcdc1c58d9b0f76) (w 0x38c49986a1021e 0x6c0cc8657118e 0x2064435835710ce 0x8e09d80548037)))) (q (q (q (w 0x13ac30a8699066d 0x7c401f85e5058e 0x82429186230572 0x11c0cb402b90d6) (w 0xec2ec8bff0c5e 0xd5c00d80230056 0x6cc136801710d6 0x113c00188190412)) (q (w 0x400c800710c6 0x225200bce63000f 0x2c8411482990012 0xf1c49986a10672) (w 0x4ec0cc8657118e 0x21740d983830062 0x176444d83571b32 0x207c0008017016e))) (q (q (w 0x1c449844f000e 0x14340248be28013 0x264183846d0be2 0x824485859f0f8e) (w 0x25406740198006 0x3340878bcb0632 0x1ce414c82a11a3e 0x179427586130072)) (q (w 0x273c15c81dd007e 0x223c18680190a46 0xe0c0d98209112e 0xc40f889b06ae) (w 0xc454c8d9a8033 0xd5c00c85d91b32 0x217440f81b31136 0x224c004844f112e)))))) (q (q (q (q (q (w 0x1e0008007002e 0x1c000825f0899 0x5e03085648013 0x34ea00cc00314ed) (w 0xcc013401b87fa 0x1472011c00f0a3a 0x9e016800f0bfe 0x1132015c03308b9)) (q (w 0x4aa016c5230066 0x13c42bd8bc10e06 0x176400982291026 0xb40988803100a) (w 0xd61328033101e 0xd7468e801b0ed1 0xcc01a8813069e 0x6c6718c0e8037))) (q (q (w 0xb440183db09e2 0xcc40780131026 0xc6b2802304ca 0x2dc423382308037) (w 0x15940308803175e 0xcc13288050056 0xcc013801b0bb2 0x4c2015c1830037)) (q (w 0x9942918033089a 0x3141f481ee805b 0x19fc19d8a19136a 0x9541ac893312de) (w 0x53c4dc86570cb6 0x13c45b888fd1b16 0xb422688031026 0x8a4132880b100e)))) (q (q (q (w 0x148c009802b0bb2 0x29ec00d402b8066 0xcc60980030056 0x152c0e1401b8046) (w 0x6c019846e8057 0xf4c0ea84128037 0xc229821e805b 0x6e00d804a806b)) (q (w 0x13a201dc53b04fd 0xc4e540478006 0x14e00189f28093 0x2a0a02dc00315d9) (w 0xc5e1405f8006 0x1b60018d3080d7 0xc0a037c003059d 0xc182407b8006))) (q (q (w 0x1fe0018a3880fb 0x832040c0030239 0xc3f440898006 0x23600181a28117) (w 0x5aa04ac00306f9 0xc06840998006 0xe0018454813b 0x176204fc1f90bb1)) (q (w 0xabc2ec40a183fe 0x2a611f85d8814b 0x1682055c2890bb1 0xa0c2ec40ad84ea) (w 0x2c613a8284815f 0x1762059c28b0bb1 0x31342ec40b5986a 0x32e10885d8818b))))) (q (q (q (q (w 0x1762066c7eb0bb1 0x9d408b40cf98b6 0x35e0c985d881a3 0x176206ccb530bb1) (w 0xa9c2ec4097812e 0x38e0b885d881bb 0x147205bc0b70bb1 0x1cbc1a440e7801e)) (q (w 0x3ae34b88df123e 0x1702077c41305f9 0xae1e383ab0056 0xd207ac5f701cd) (w 0xd9412e4035897e 0x22c08a40f78af6 0x145a014c0290252 0x247c4a6808b85fa))) (q (q (w 0x1c6438984350866 0x133207cc5a90342 0x231c49684070182 0x23e04783ff0832) (w 0x1ba439780770115 0x22e17a80f680ef 0x6c3fd80090f15 0x5c00040c184ca)) (q (w 0x99400d87fb0f16 0x3f600d835481ef 0x30407e80071ac5 0x82407040c18036) (w 0x2114233883501fb 0x21460e847b00ae 0x21043c78831106e 0x304089801b102a)))) (q (q (q (w 0x1e5c48f80da8203 0x19245908b6b0d4e 0x1e64218829f0f4e 0x1c3c687930f46) (w 0x44c06080f70202 0x1adc41a41018036 0x41600d8831018e 0xc82084c3eb0f4d)) (q (w 0x55c3da810d0142 0x6c00381b300aa 0x10dc29c86f080ab 0x15c02a883509e2) (w 0x20f442282710bf6 0x20c441b883f010a 0x6c00388151082 0x15606080f70202))) (q (q (w 0xd5c1048523007d 0x338c27580790c92 0x1e843d3873506ae 0x1e3c3c987a30f32) (w 0x40400d80550f1a 0x3f402b403f8182 0x21460e847b020a 0x21044188837107e)) (q (w 0x3dc080801b000e 0x1e8202ac03f0182 0x1e3c3d187990212 0xfc02a878d0f36) (w 0x1e3a01fc01b0202 0xf600d8815007a 0x10a02ac04301cd 0xfe01f80e70036))))))) (q (q (q (q (q (q (w 0x2400b4043816e 0x99400d80070002 0x10406883208003 0x15c0858007897e) (w 0x43fd883d0bf6 0x10c01f82650036 0x25402c80c88013 0x8240ab87b5021a)) (q (w 0x268c008883e80af 0x1b1402b876d02be 0x66432b865b1266 0x20c440a80310276) (w 0x1fec0d98383183a 0x20f42fa884504ca 0x10c000801b007e 0x10bc25880ee8063))) (q (q (w 0x1ba428b824f085a 0x13c42338933129a 0x20d432b88c7073e 0x2114018803d018e) (w 0x205401f85a30bea 0x307441b88311072 0x441e80090e96 0x20f4227801b0086)) (q (w 0x1a000c01b0002 0x30aa004c73f1aae 0x25416d80190a0a 0xfc00886af021e) (w 0x9943c581b30706 0xa7402640118412 0x244448f86a10536 0xcd409d869711be)))) (q (q (q (w 0x77411482c7003e 0x1e1400885230f42 0x10c00487930f36 0xd5c132878b0366) (w 0x1e7c3cc85f50f4e 0x43c7878d007e 0x10b401640118036 0x291434884b30962)) (q (w 0x661ab8073038a 0x12cc258858507a5 0xa6c4af80390f12 0xf1c35a401f86ae) (w 0x2c8430b82990af2 0x1bcc37586a9129a 0xcb4195801f00ea 0x1e142d185550032))) (q (q (w 0x1a2a00cc3570f36 0xd5c03986910962 0xcac00f8872805b 0x36e4061802d065a) (w 0x1e840ba82290b6a 0x1e5c05380eb0032 0xe0c3d383570022 0x1e6c3c687990bea)) (q (w 0x1e7c3c9801b0f1e 0x9943c580430012 0x4324803f0002 0x2602780668003) (w 0x600d80550001 0x336c00040118662 0x6e12280008033 0x200fc22f0001))))) (q (q (q (q (w 0x56c000402d82ba 0xe60ac80008063 0x201ec3430001 0xd2c000403f867e) (w 0x1361a680008087 0x2027c2410001 0x2a40004045808a 0x1661b9800080af)) (q (w 0x2033c2630001 0x2c4000405b80b6 0x17e02f800080e7 0x8b2042c2970001) (w 0xbec00040958022 0x1b60368000814f 0x2054ca410001 0xb2400040b1858a))) (q (q (w 0x30e56580008183 0x2063cbeb0001 0xc3c00040d18aba 0x3ae549800081cf) (w 0x2077c3230001 0x22400040f7879a 0x3f61e780008113 0x2065c0cb0001)) (q (w 0x442354101868e 0x23604680008023 0x2066c0cd0001 0x154400041058d8e) (w 0x1c603880008213 0x2086c2f10001 0x10f4000411782f6 0x4761b380008237)))) (q (q (q (w 0x2067c0cf0001 0x35c000411f86f6 0x48e1d2800081af 0x2028c0510001) (w 0x364000412798b2 0x4ae0f2800081b3 0x2097cd250001 0x25c000413182c6)) (q (w 0x4ce1fb8000812f 0x209bc1ad0001 0x38c000413d8476 0x27604e800081c7) (w 0x2031c0630001 0x11a40004025804a 0x77401e80d28003 0x44c29180570aca))) (q (q (w 0xfc1c8403d88ba 0x64059809900a6 0x9dc1e881388033 0x264094811502fe) (w 0x14c0058111030a 0x10c06982db0006 0x59402e40038412 0x303c1188e8b107a)) (q (w 0xacc2548c130bfa 0xc01c802d003e 0x77414a836b0032 0x940308209010e) (w 0xf422e81130a46 0x422001c0270aca 0x1e941eb4019813e 0x6f405780ab008e)))))) (q (q (q (q (q (w 0x30c4fc8d75157e 0x4c406c80310726 0xc00c8033008a 0x11e05080dc807b) (w 0xba42fa80c50d65 0xf402680cd0062 0x11c09740318006 0x349c45a4047805a)) (q (w 0x1dec0238043069e 0x29c2fa82ef17ca 0x3f406581130062 0x398c001803d0032) (w 0x28408e81208063 0x3341c081db04ce 0x13c18080b105c2 0x6401e80fd0062))) (q (q (w 0xc01981130a46 0x2dc001803300aa 0x1ac1af80488007 0x3403d8e1b006e) (w 0x51c1288094801b 0x311c50c855f0122 0x25a449689a10736 0x338c37986e911d2)) (q (w 0x15ec1f284f10a32 0x3a2c11883270862 0x32b408988e5181e 0x2dc60980270006) (w 0x3405280a68063 0x14400580d5018a 0x3605b80d68017 0xde022813101b1)))) (q (q (q (w 0x27a449685cf0995 0x338c63883870dd2 0x22d441e83e509e2 0x17d41778be5110a) (w 0x3400180330196 0x108201ec03104be 0x10e42c880830e56 0x1acc1698029002a)) (q (w 0x2c1e480cf07f6 0xf406a82e90bea 0x97c00680190006 0x2e07a8e630062) (w 0xd3c4cd8e871d61 0x3bc05881370276 0x19c0d9843f006e 0xc08985230246))) (q (q (w 0x2c05b80cb011a 0x46c319400d8062 0x1140ed80e301de 0x18c0d980c5087e) (w 0x21409180671122 0x21fc0898523112a 0x640198003001a 0x2dc065808d009e)) (q (w 0x25a006c0310016 0x28c09180b501d6 0x13c006800f0ebe 0xc401980190016) (w 0x13c45dd40038006 0x189400887f28017 0x2ec3d9400d9bae 0x6c16f400f8382))))) (q (q (q (q (w 0x894140401587ea 0x10c1378be28033 0x16c016801b002a 0xa62fa86b2802b) (w 0x181409483ef01cd 0x4cc087806f0102 0x5401481050256 0x204303401581a2)) (q (w 0x414095810f00de 0xbbc6ca8e628063 0x1c400d804d0236 0xc403e802901da) (w 0xc22e80d1002a 0x566b182e91a0e 0xa7c4b3808b1281 0x179c27c86108053))) (q (q (w 0x373c0148433000a 0x1c6c39c802f026a 0x224c2bd80fb0de6 0x17d43e4889d116a) (w 0xa7c186809317ca 0x1174019835505de 0x358c68380150006 0x560198354800b)) (q (w 0xa6c14e807507cd 0xa341c540298012 0x24014802f871a 0x1d6c46386a10dd2) (w 0x24c076810b0336 0xa2018c89d0f92 0xa0201bc6a10dd2 0x19cc1ce81f70456)))) (q (q (q (w 0x7dc00c403d81e2 0x6614e8b7b0cda 0x1aa400c832b16ed 0xa7401e80090de6) (w 0x66472180bd01e2 0x235c0498037118e 0x1a840174019806e 0x322437980090042)) (q (w 0xc4003875b0032 0x1f2444e88b51126 0x24c1748be50bea 0x5417780e9061a) (w 0x16002845d0006 0x1fc4b484a90015 0x1e04983e51b2e 0x228a002c0051ac5))) (q (q (w 0x2e294852b1cf6 0x432002c0f50009 0x2340018e4301da 0xca43ff4015800a) (w 0x8400440198e9e 0x8c46098c910043 0x247c350829f181e 0x2c65688f30d4e)) (q (w 0x1a9446b8999001e 0xc60588f30d42 0x2e00280250ebe 0x304c4058baf08c9) (w 0x9414f809302ee 0x3e00c8003000a 0xbe39f83290f15 0x1d7c0058c0b001e)))))))) (q (q (q (q (q (q (w 0x1d1c01488128017 0xda007c807100a 0x8c46098c91113a 0x1ba404d800f0bfa) (w 0x196c463867f0d42 0x3e04988d11c86 0xa62cd82990055 0x3ec35086f30041)) (q (w 0x1eac4038029071a 0x304c648838301e6 0x14049800f0462 0x866568c0f0006) (w 0x2408c8a3f122d 0x3ec27886f30a2e 0x201c0308029064e 0x3244194832d0f56))) (q (q (w 0xc04982311826 0x641c1802f000a 0x1d7c002800b0042 0x20d2004c5651816) (w 0x20cc01280db0b06 0x231c37485fb01d2 0x1e3c41b883d002a 0x240028063011a)) (q (w 0x88409b400b8ebe 0x77c0f683810502 0x1cc060800103c2 0x196c33f8003000a) (w 0x140468093002a 0x88446640158006 0x1e8c1c0829f026e 0x7840ef81ed069e)))) (q (q (q (w 0x1cc060800101d2 0x143af800b002a 0x28d2004c0090006 0x2e16d80d30112) (w 0x3e19480f3001d 0x231c29f80371b5d 0x32200cce4301ca 0x1fc1d784a91516)) (q (w 0xf9400c80ed000e 0x184405832709e2 0x324400787ab100e 0x24c74582311826) (w 0x2460780050006 0x32b42b28c0b0ebe 0x1c3af8014800f 0x18b41a78000801f))) (q (q (w 0x2340018735004a 0x4b40394019800a 0x1e40ba8b9b0952 0x19c0ee843f0f2e) (w 0x13c001812518a6 0x18c3cc8019011a 0x3c3c78649000a 0x1e00380090ebe)) (q (w 0x218c449809301c1 0x942fe80030f3e 0x26002820901d2 0xc9c60984f10b01) (w 0xcc0018c0f0462 0x1400380e9004a 0x1c0198cad0012 0x2600380331922))))) (q (q (q (q (w 0x2bc423285690ed1 0x1844028803175e 0x1e2c5b887ff1016 0x9400180330012) (w 0x1594002800701d2 0x27b2004c0070066 0xfc0638391057e 0x404019800b03ba)) (q (w 0x284c3bd400b824a 0x8c419385fd0aae 0x494056800b0066 0xc0498523000a) (w 0x159400380090026 0xcc60780070066 0x284c3b4400b800e 0x200a007c0330aae))) (q (q (w 0x2034019800f002e 0x2c5b887ff1026 0x1c09280ad0066 0x260048003000a) (w 0x8c004804b000d 0x41c1734007800e 0x13c18f811f013a 0x2e2004c005000e)) (q (w 0xd8c104803500da 0x242b28005000e 0x20040f48c0e8013 0x2e00280250006) (w 0x2dc44058baf017d 0x304c00587fb0ffe 0x32b40018005004a 0xe02007c009001a)))) (q (q (q (w 0x4f40f081df026e 0x40c08381170e66 0x1c001831f0212 0x3a40078005009e) (w 0x722009c027001f 0xc7c0038103020e 0x1402781370036 0x3e00780a30026)) (q (w 0x3b407f82db1bad 0x17c207850c8027 0xd40ee801f01be 0xdac00383630412) (w 0x662918565000a 0xebc1ef80e5181d 0x1c25f827704b2 0x4c2b280050006))) (q (q (w 0x3c00280190072 0x32009c005002e 0x303a005c0130016 0x5e001877b153e) (w 0x303c04980691979 0x1c0028003003a 0x6602c832709e2 0x8c42fe8d8d002e)) (q (w 0x1047458c13064e 0x2c0028085000e 0x34009800f0a46 0x23c01d400b8026) (w 0x151c03b81d711ae 0x3e41b083650a8a 0x204c278857b115a 0x1eac002880f053e)))))) (q (q (q (w 0x202c0018803100e 0x6454a8768801b 0x200c0018b710ffe 0x15940208b850aca) (w 0x148c042800d1026 0x2c3fd8805101a 0x1400780070026 0x3600a800b995a)) (q (w 0x233414c83ad04ad 0x14110806504c2 0xd3c0f68003000e 0xb40088796801f) (w 0x1e54031800f01de 0x42468584e70002 0x140278007063e 0x154005800d0f1e))) (q (w 0x49458080ac8003 0x1c0dd80010006 0x3da001c0010012 0x2a45d1812713b6) (w 0xc00380010376 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h72 h79 h92 h95 h97 h103 h112 h115 h124 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z965 u115 115),(R u34 Z1910 34),(R (R u59 Z3042 59) u60 60)⟩,⟨⟨(R u72 Z288 72),Z4125,(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3542⟩,⟨Z536,(R u82 Z1322 82),Z2345,Z3803⟩,⟨Z714,(R Z1552 u126 126),Z2762,Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1955,Z3319⟩,⟨⟨(R u72 Z389 72),Z4144,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1197,(R Z2219 u123 123),Z3614⟩,⟨Z591,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2512,Z3849⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R (R Z2855 u103 103) u115 115),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4075,(R u72 Z174 72),(R u72 Z174 72)⟩,Z1064,Z2070,Z3424⟩,⟨⟨(R u1 Z421 1),(R Z4166 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u72 Z1227 72),(R u124 Z2265 124),Z3680⟩,⟨Z622,Z1481,(R Z2617 u55 55),Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R Z2910 u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4107 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2117,Z3488⟩,⟨Z489,Z1277,Z2324,Z3738⟩,⟨(R Z666 u79 79),Z1513,(R (R Z2726 u55 55) u61 61),(R Z3939 u126 126)⟩,⟨(R u82 Z907 82),Z1854,(R Z2962 u123 123),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u34 Z1922 34),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z300,Z4129,Z300,Z300⟩,Z1167,(R u59 Z2186 59),Z3560⟩,⟨Z547,(R u82 Z1334 82),(R (R Z2378 u112 112) u126 126),Z3810⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),Z2778,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R (R Z1984 u47 47) u55 55),Z3327⟩,⟨⟨(R u72 Z397 72),Z4148,(R u72 Z397 72),(R u72 Z397 72)⟩,Z1212,Z2223,Z3619⟩,⟨Z600,Z1400,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z784,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4081,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1072,Z2091,Z3441⟩,⟨(R u65 Z437 65),Z1236,Z2285,Z3688⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),(R Z2671 u60 60),Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R u59 Z2915 59),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4111 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),(R u34 Z2132 34),Z3495⟩,⟨(R Z509 u66 66),Z1286,(R Z2328 u125 125),Z3758⟩,⟨Z671,Z1525,Z2738,Z3944⟩,⟨(R u82 Z914 82),Z1872,Z2972,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z318,(R Z4134 u112 112),Z318,Z318⟩,(R Z1177 u95 95),Z2198,Z3589⟩,⟨(R Z559 u79 79),(R u59 Z1350 59),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3826⟩,⟨Z723,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2795,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4067 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,Z2019,Z3339⟩,⟨⟨(R u72 Z402 72),(R Z4154 u115 115),(R u72 Z402 72),(R u72 Z402 72)⟩,(R u72 Z1216 72),Z2236,Z3635⟩,⟨Z613,Z1447,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z793,Z1751,Z2891,Z3986⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4093,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1081 18),Z2102,Z3456⟩,⟨(R u65 Z447 65),Z1262,(R (R Z2302 u47 47) u61 61),Z3706⟩,⟨Z650,Z1501,(R u124 Z2693 124),Z3929⟩,⟨(R u18 Z887 18),(R u98 Z1829 98),(R u59 Z2928 59),Z4009⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4116,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u82 Z1121 82),(R u98 Z2151 98),Z3505⟩,⟨Z517,(R u18 Z1296 18),Z2332,Z3763⟩,⟨Z697,Z1532,(R Z2748 u125 125),(R Z3949 u103 103)⟩,⟨Z935,Z1887,(R u124 Z3007 124),Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4053 u103 103),Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R u127 Z3260 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4138 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1182,Z2207,Z3596⟩,⟨Z575,Z1381,(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2805 u126 126),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z139,Z4071,Z139,Z139⟩,Z1057,(R u72 Z2053 72),Z3375⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2253,Z3642⟩,⟨(R Z617 u92 92),(R (R Z1471 u31 31) u61 61),(R u59 Z2602 59),Z3879⟩,⟨(R u72 Z817 72),Z1765,Z2904,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4103 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R Z2111 u97 97),Z3463⟩,⟨Z455,Z1268,Z2313,Z3726⟩,⟨Z654,Z1507,Z2719,Z3933⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z2958,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z281,Z4120,Z281,Z281⟩,(R Z1150 u31 31),(R u98 Z2160 98),Z3524⟩,⟨Z525,(R u18 Z1303 18),Z2341,Z3793⟩,⟨Z703,(R Z1548 u126 126),Z2753,Z3954⟩,⟨Z948,(R (R Z1901 u97 97) u103 103),(R u63 (R u59 Z3031 59) 63),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z966 u115 115),(R u34 Z1916 34),(R u124 Z3111 124)⟩,⟨⟨(R u72 Z289 72),Z4126,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1156,(R u59 Z2173 59),Z3543⟩,⟨Z541,(R u82 Z1323 82),Z2362,Z3806⟩,⟨Z715,Z1606,Z2768,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R (R Z1979 u47 47) u55 55),Z3321⟩,⟨⟨(R u72 Z394 72),Z4145,(R u72 Z394 72),(R u72 Z394 72)⟩,Z1200,(R Z2220 u123 123),Z3615⟩,⟨Z595,(R (R Z1393 u95 95) u123 123),(R (R Z2537 u97 97) u115 115),Z3854⟩,⟨Z780,(R u98 Z1735 98),Z2859,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z175,Z4076,Z175,Z175⟩,Z1065,Z2076,Z3427⟩,⟨(R u1 Z423 1),(R u72 Z1228 72),(R u124 Z2269 124),Z3682⟩,⟨Z628,Z1490,Z2647,Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),(R Z2911 u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4108 u103 103) u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3489⟩,⟨Z497,Z1280,(R Z2325 u125 125),Z3739⟩,⟨(R Z667 u79 79),Z1514,Z2727,(R Z3940 u79 79)⟩,⟨(R u82 Z909 82),Z1855,(R (R Z2964 u123 123) u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u34 Z1924 34),(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,Z1168,(R u59 Z2190 59),Z3561⟩,⟨Z548,(R Z1337 u92 92),(R (R Z2379 u112 112) u126 126),Z3813⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),Z2782,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z2011,Z3328⟩,⟨⟨(R u72 Z399 72),(R Z4151 u126 126),(R u72 Z399 72),(R u72 Z399 72)⟩,Z1213,Z2224,Z3620⟩,⟨Z604,Z1406,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z787,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4083,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,Z2093,Z3445⟩,⟨(R u65 Z440 65),Z1245,(R (R Z2297 u47 47) u61 61),Z3690⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R u124 Z2690 124),Z3925⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R u59 Z2916 59),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4113 u103 103) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R u34 Z2137 34),Z3496⟩,⟨(R Z510 u66 66),Z1288,Z2329,Z3759⟩,⟨Z681,Z1527,Z2739,Z3945⟩,⟨(R u82 (R Z916 u66 66) 82),Z1874,(R Z2989 u60 60),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4049 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z320,(R (R Z4135 u112 112) u115 115),Z320,Z320⟩,(R Z1179 u95 95),Z2200,Z3591⟩,⟨(R Z560 u79 79),(R u59 Z1351 59),Z2446,Z3827⟩,⟨Z726,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2800 u126 126),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z2025,Z3341⟩,⟨⟨(R u72 Z403 72),(R Z4155 u115 115),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1217,Z2241,Z3637⟩,⟨(R Z614 u92 92),Z1455,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z796,Z1752,Z2892,Z3987⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2103,Z3458⟩,⟨(R u65 Z449 65),Z1264,Z2306,Z3716⟩,⟨Z651,Z1502,(R Z2696 u115 115),Z3930⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),Z2946,Z4010⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4117,(R u72 Z275 72),(R u72 Z275 72)⟩,Z1126,(R u98 Z2154 98),Z3506⟩,⟨Z518,(R u18 Z1297 18),Z2333,Z3764⟩,⟨Z700,Z1534,(R Z2750 u125 125),Z3950⟩,⟨Z936,Z1888,(R Z3016 u126 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u72 Z382 72),(R (R Z4140 u112 112) u126 126),(R u72 Z382 72),(R u72 Z382 72)⟩,Z1184,Z2209,Z3602⟩,⟨Z581,(R (R Z1388 u92 92) u95 95),(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u127 Z2834 127),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4072,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1058,(R u72 Z2056 72),Z3378⟩,⟨⟨(R u1 Z411 1),(R Z4161 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u72 Z1224 72),(R u124 Z2257 124),Z3651⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u59 Z2603 59),Z3881⟩,⟨(R u72 Z820 72),Z1770,(R Z2906 u128 128),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4104 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R Z2112 u97 97),Z3464⟩,⟨Z459,Z1271,Z2315,Z3729⟩,⟨Z663,Z1509,(R (R Z2721 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z282,Z4121,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3536⟩,⟨Z529,(R u18 Z1305 18),Z2342,Z3794⟩,⟨Z707,(R Z1549 u126 126),Z2755,(R Z3955 u115 115)⟩,⟨Z949,(R (R Z1904 u97 97) u103 103),(R u63 (R u59 Z3035 59) 63),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4041 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z967 u115 115),(R u34 Z1917 34),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z293,(R Z4127 u115 115),Z293,Z293⟩,Z1161,(R u59 Z2178 59),Z3553⟩,⟨Z542,(R u82 Z1331 82),Z2364,Z3808⟩,⟨Z716,Z1617,Z2773,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4059 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R (R Z1982 u47 47) u55 55),Z3323⟩,⟨⟨(R u72 Z395 72),Z4146,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1210,(R Z2221 u123 123),Z3617⟩,⟨Z596,Z1395,(R (R Z2538 u97 97) u115 115),Z3855⟩,⟨Z781,(R u98 Z1736 98),Z2875,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4078 u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1069,Z2083,Z3434⟩,⟨(R u1 Z426 1),Z1230,(R Z2271 u112 112),Z3684⟩,⟨Z630,(R Z1494 u95 95),Z2653,Z3922⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2912,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4109 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3491⟩,⟨Z498,Z1282,(R Z2326 u125 125),Z3741⟩,⟨(R Z668 u79 79),Z1515,Z2730,Z3942⟩,⟨(R u82 Z910 82),Z1866,Z2965,(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z315,(R Z4132 u126 126),Z315,Z315⟩,Z1174,(R Z2192 u47 47),Z3581⟩,⟨Z554,Z1341,(R (R Z2381 u112 112) u126 126),Z3816⟩,⟨Z721,(R (R Z1631 u31 31) u64 64),Z2783,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4064 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,Z2013,Z3335⟩,⟨⟨(R u72 Z400 72),(R Z4152 u126 126),(R u72 Z400 72),(R u72 Z400 72)⟩,(R u72 Z1214 72),Z2228,Z3632⟩,⟨Z606,Z1411,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2884 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨Z194,(R Z4085 u112 112),Z194,Z194⟩,Z1076,Z2094,Z3451⟩,⟨(R u65 Z443 65),Z1248,(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),(R u124 Z2691 124),Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2922,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),(R u98 Z2145 98),Z3498⟩,⟨Z512,(R u18 Z1290 18),Z2330,Z3761⟩,⟨Z694,Z1528,Z2742,Z3946⟩,⟨Z917,Z1877,(R u124 Z2994 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u72 Z329 72),(R Z4136 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,(R Z1180 u95 95),Z2201,Z3594⟩,⟨(R Z564 u79 79),(R u59 Z1357 59),(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨Z735,(R (R Z1656 u95 95) u128 128),(R Z2801 u126 126),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,Z2028,Z3351⟩,⟨⟨(R u72 Z404 72),(R (R Z4157 u115 115) u126 126),(R u72 Z404 72),(R u72 Z404 72)⟩,(R u72 Z1218 72),(R Z2247 u60 60),Z3639⟩,⟨(R Z615 u92 92),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R u72 Z814 72),Z1763,Z2897,Z3988⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2106,Z3460⟩,⟨(R u65 Z450 65),Z1265,Z2307,Z3724⟩,⟨Z652,Z1503,Z2700,(R Z3931 u112 112)⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2947,Z4011⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4118 u115 115),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1129,(R u98 Z2157 98),Z3517⟩,⟨Z519,(R u18 Z1299 18),Z2335,Z3774⟩,⟨Z701,Z1538,(R Z2751 u125 125),Z3951⟩,⟨Z938,Z1898,(R u63 (R u59 Z3029 59) 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z3317⟩,⟨⟨(R u72 Z386 72),(R Z4141 u115 115),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1187,Z2211,Z3604⟩,⟨Z587,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2461 u64 64),Z3842⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u127 Z2841 127),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4073 u115 115),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1059,(R (R Z2058 u103 103) u112 112),Z3405⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u72 Z1225 72),Z2258,Z3661⟩,⟨Z620,Z1478,(R u59 Z2608 59),Z3918⟩,⟨(R (R Z826 u79 79) u112 112),Z1781,(R Z2907 u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4105 u103 103) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1095 18),(R Z2114 u97 97),Z3465⟩,⟨Z462,Z1273,Z2317,Z3733⟩,⟨Z664,Z1510,(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨Z283,(R Z4123 u126 126),Z283,Z283⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3538⟩,⟨Z530,(R u18 Z1306 18),Z2343,Z3800⟩,⟨Z711,(R Z1550 u126 126),Z2756,Z3956⟩,⟨Z951,Z1905,(R u63 (R u59 Z3036 59) 63),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,(R u34 Z1918 34),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R Z298 u66 66),Z4128,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1162,(R u59 Z2180 59),Z3559⟩,⟨Z546,(R u82 Z1332 82),(R (R Z2376 u112 112) u126 126),Z3809⟩,⟨Z718,Z1620,Z2776,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R (R Z1983 u47 47) u55 55),Z3325⟩,⟨⟨(R u72 Z396 72),Z4147,(R u72 Z396 72),(R u72 Z396 72)⟩,(R u72 Z1211 72),(R Z2222 u123 123),Z3618⟩,⟨Z598,Z1399,(R u34 (R u18 Z2551 18) 34),Z3857⟩,⟨Z783,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),(R (R Z3980 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4079 u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1070,Z2088,Z3439⟩,⟨Z429,Z1235,Z2276,Z3686⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),Z2654,Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R u59 Z2914 59),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4110 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R u34 Z2131 34),Z3493⟩,⟨(R Z506 u66 66),Z1285,(R Z2327 u125 125),Z3756⟩,⟨(R Z670 u79 79),Z1516,Z2732,Z3943⟩,⟨(R u82 Z912 82),Z1867,Z2971,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1936 98),Z3197⟩,⟨⟨Z317,(R Z4133 u112 112),Z317,Z317⟩,(R Z1176 u95 95),Z2197,Z3582⟩,⟨Z558,(R u59 Z1345 59),(R u127 Z2420 127),Z3823⟩,⟨Z722,(R (R Z1653 u92 92) u95 95),Z2789,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4065,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z2016,Z3337⟩,⟨⟨(R u72 Z401 72),(R Z4153 u115 115),(R u72 Z401 72),(R u72 Z401 72)⟩,Z1215,Z2230,Z3633⟩,⟨(R Z612 u92 92),(R Z1418 u60 60),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z790,Z1746,Z2886,Z3985⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4091 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2096,Z3452⟩,⟨(R u65 Z446 65),Z1259,(R (R Z2300 u47 47) u61 61),Z3703⟩,⟨Z643,Z1500,Z2692,(R Z3928 u103 103)⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),(R u59 Z2926 59),Z4008⟩⟩,⟨⟨⟨Z244,(R Z4115 u112 112),Z244,Z244⟩,(R u82 Z1120 82),(R u98 Z2148 98),Z3500⟩,⟨Z513,(R u18 Z1293 18),Z2331,Z3762⟩,⟨Z695,Z1529,(R Z2747 u125 125),Z3947⟩,⟨Z924,Z1886,(R u124 Z2995 124),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4051,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u72 Z332 72),(R Z4137 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,(R Z1181 u95 95),Z2203,Z3595⟩,⟨Z565,(R u59 Z1361 59),(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2804 u126 126),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R Z2034 u8 8),Z3357⟩,⟨⟨(R u72 Z405 72),Z4158,(R u72 Z405 72),(R u72 Z405 72)⟩,(R u72 Z1222 72),(R u124 Z2252 124),Z3641⟩,⟨(R Z616 u92 92),(R (R Z1470 u31 31) u61 61),(R u59 Z2596 59),Z3878⟩,⟨Z815,Z1764,Z2898,Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4101 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1088 18),Z2109,Z3462⟩,⟨(R u65 Z452 65),Z1267,Z2311,Z3725⟩,⟨Z653,Z1504,Z2710,Z3932⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2948,Z4012⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4119,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1132,(R u98 Z2158 98),Z3521⟩,⟨Z524,(R u18 Z1302 18),Z2339,Z3784⟩,⟨Z702,Z1540,(R Z2752 u125 125),(R Z3952 u112 112)⟩,⟨Z941,(R (R Z1900 u97 97) u103 103),(R u63 (R u59 Z3030 59) 63),(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4056 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1021 u92 92),(R u98 Z1950 98),Z3318⟩,⟨⟨(R u72 Z388 72),(R Z4142 u115 115),(R u72 Z388 72),(R u72 Z388 72)⟩,Z1191,(R Z2217 u123 123),Z3613⟩,⟨Z588,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z3848⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u127 Z2847 127),(R (R Z3975 u79 79) u115 115)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4074,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1063,Z2064,Z3422⟩,⟨⟨(R u1 Z420 1),(R Z4164 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,(R u124 Z2259 124),Z3670⟩,⟨Z621,Z1479,(R u59 Z2614 59),(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1795 u97 97) u103 103) u115 115),(R Z2909 u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4106 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),(R Z2115 u97 97),Z3467⟩,⟨Z486,Z1274,(R Z2323 u125 125),Z3735⟩,⟨(R Z665 u79 79),Z1512,(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4124 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z1154 u31 31) u55 55),Z2166,Z3540⟩,⟨Z531,(R u82 Z1319 82),Z2344,Z3801⟩,⟨Z713,(R Z1551 u126 126),Z2761,Z3957⟩,⟨Z960,(R u34 Z1906 34),(R u63 (R u59 Z3037 59) 63),(R Z4038 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
