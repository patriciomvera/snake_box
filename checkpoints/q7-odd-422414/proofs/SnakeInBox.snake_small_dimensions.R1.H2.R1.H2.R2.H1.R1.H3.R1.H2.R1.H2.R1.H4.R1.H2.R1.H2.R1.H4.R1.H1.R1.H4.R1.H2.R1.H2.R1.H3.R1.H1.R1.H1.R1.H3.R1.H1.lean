import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (lf 18144022470681) (lf 1441187618913386528) (lf 136904835915977)) (node (node (lf 112711552966797) (lf 15369224222) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 58829979639883) (lf 136905641074869)) (node (node (lf 5570256915) (lf 16107044918) (lf 5570256915) (lf 5570256915)) (lf 26941189333009) (lf 1080978823360118928) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405351) (lf 1558296054712647754) (lf 3490127))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 4362346521) (lf 1663171) (lf 15906726059)) (node (node (lf 81605370723237347941498886) (lf 1597603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8560118009301034123400) (lf 6241755211) (lf 8120901689)) (node (node (lf 10182981059645553156114) (lf 136351925076026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524493969) (lf 7852466261) (lf 3195173)) (node (node (lf 87421711769747) (lf 16107044965) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 6241820701) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 352291) (lf 98531217821732469624815622) (lf 139104396091597)) (node (node (lf 113811198828687) (lf 1982627) (lf 113811198828687) (lf 113811198828687)) (lf 7315234829) (lf 1695823) (lf 2072763)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827363070096) (lf 5973401623) (lf 3473717)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 193520221159456) (lf 3244397))) (node (node (node (lf 11476787339) (lf 128653330300956) (lf 11476787339) (lf 11476787339)) (lf 1482925) (lf 7047159881) (lf 132506990739632)) (node (node (lf 97316510998665) (lf 128654538260526) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899417102) (lf 5436465169) (lf 1139544861982818492)) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (lf 7852236853) (lf 5973286937) (lf 3547567)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 1892455) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 35736342749209) (lf 106115288670369) (lf 136905372803241)) (node (node (lf 43431850270731) (lf 16241639454) (lf 43431850270731) (lf 43431850270731)) (lf 7046832169) (lf 99740291233316286277107722) (lf 991319)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 12470386349580669698066) (lf 3211543)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 1515577) (lf 121510733439131) (lf 3293523))) (node (node (node (lf 13355786375) (lf 95667712540696) (lf 13355786375) (lf 13355786375)) (lf 106113677910173) (lf 11953940565911115726914) (lf 68727060930667)) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 58827831861259) (lf 7315628109) (lf 136905641238745)) (node (node (lf 117108525703317) (lf 113262583201856) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849681) (lf 14832804051) (lf 3326245)) (node (node (lf 120407060603027) (lf 16643981413) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 105181121517887267174711324) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 86871887822876) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400995) (lf 118210990497927) (lf 9298240007368016167116)) (node (node (lf 7600842271574581174410) (lf 16912769148) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11611234445) (lf 1504246261309030414) (lf 1925339)) (node (node (lf 87421443301511) (lf 1597541) (lf 87421443301511) (lf 87421443301511)) (lf 11289650596080848748562) (lf 119311441649815) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 16644980856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311931) (lf 13060754226330580041762) (lf 3375473))) (node (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 15638012103) (lf 16443662563)) (node (node (lf 114910844690577) (lf 138550143057966) (lf 114910844690577) (lf 114910844690577)) (lf 96218744414351) (lf 7583965257) (lf 3227907)) (node (node (lf 101715094462601) (lf 15369617486) (lf 101715094462601) (lf 101715094462601)) (lf 12148170901) (lf 119311441764505) (lf 3260741)) (node (lf 1288047087694561294) (lf 139101174472877) (lf 128108608643239) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 119856431841296) (lf 1335435) (lf 1335435)) (lf 4362346527) (lf 106115489988768) (lf 9150666052578913616040)) (node (node (lf 43432789811215) (lf 11678277678) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 120410282221707) (lf 712759)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 133604958691475) (lf 3490077)) (node (node (lf 50029725442067) (lf 131956025983066) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023607) (lf 990912328639266970) (lf 3391835))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 88521223381137) (lf 1745097) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 1876131) (lf 113810124972175) (lf 113810124972175)) (lf 102816082649227) (lf 15906480331) (lf 136905574121688)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 16443449557) (lf 3359023)) (node (node (lf 120407194820755) (lf 128658296356966) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120764072) (lf 139103053717661) (lf 3260777))) (node (node (node (lf 1812062219) (lf 102265050841116) (lf 1812062219) (lf 1812062219)) (lf 434221) (lf 127008023044231) (lf 1974385)) (node (node (lf 82209907356971112272592904) (lf 11677491246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906250925) (lf 936862535504150670) (lf 2072701)) (node (node (lf 118208171532423) (lf 15704342595) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 118761685926038) (lf 3522875)) (node (lf 121508719730843) (lf 68723839311925) (lf 827491) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 10603642910) (lf 86321394720907) (lf 86321394720907)) (lf 56628540203047) (lf 14027399305) (lf 1099011914909499570)) (node (node (lf 7674638256168252850312) (lf 1597494) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96768768688270) (lf 114912858316945) (lf 3350935)) (node (node (lf 101715094446217) (lf 16242032718) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 136903762026649) (lf 3211591)) (node (lf 88521357582479) (lf 9298023808194401697964) (lf 127558852821158) (lf 3416479)))) (node (node (node (node (lf 873787397950750854) (lf 131951059927056) (lf 873787397950750854) (lf 873787397950750854)) (lf 2214830097) (lf 614467) (lf 1630362445917470762)) (node (node (lf 25840603750407) (lf 12483584058) (lf 25840603750407) (lf 25840603750407)) (lf 15637815465) (lf 129206509461643) (lf 8121131097)) (node (node (lf 15944596496403) (lf 126456320278586) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783085) (lf 8929206032956583854226) (lf 3473695)) (node (node (lf 32437673615371) (lf 15435874405) (lf 32437673615371) (lf 32437673615371)) (lf 35737953443865) (lf 8389369947) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 10201374744) (lf 40133852274697) (lf 40133852274697)) (lf 725166411895472272) (lf 1026937276964864194) (lf 110016824881924623227781164)) (node (node (lf 113811198697611) (lf 15704809578) (lf 113811198697611) (lf 113811198697611)) (lf 3288703019) (lf 15906611405) (lf 136904768684216)) (node (node (lf 47832447000599) (lf 136352327729216) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 16443416725) (lf 3522863)) (node (node (lf 8043618172539944263826) (lf 138553901154406) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414163272303001626) (lf 1135028616763637916) (lf 3391851))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (lf 1482915) (lf 5973286983) (lf 1657386792259289136)) (node (node (lf 97316511015053) (lf 119858445107246) (lf 97316511015053) (lf 97316511015053)) (lf 8707709976289488486540) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 1982531) (lf 1253401) (lf 1253401)) (lf 7852171315) (lf 5973401625) (lf 3440961)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 1876195) (lf 3309941))) (node (node (node (lf 112710479093899) (lf 113260301500446) (lf 112710479093899) (lf 112710479093899)) (lf 127005338427527) (lf 8560262142083443769480) (lf 136905641320661)) (node (node (lf 1812111379) (lf 827446) (lf 1812111379) (lf 1812111379)) (lf 35737416622125) (lf 132505178579089) (lf 3383707)) (node (node (lf 119309428007049) (lf 14362124374) (lf 119309428007049) (lf 119309428007049)) (lf 9002857885867424759956) (lf 1117012018828214424) (lf 3293515)) (node (lf 87971601793166) (lf 1581121) (lf 108807751456828358694338600) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 95667175669776) (lf 155655) (lf 155655)) (lf 35736342749213) (lf 1441187618644951072) (lf 136904835915945)) (node (node (lf 774704907479523466) (lf 126454441230366) (lf 774704907479523466) (lf 774704907479523466)) (lf 3288670247) (lf 50033081278475) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 1982518) (lf 5570453523) (lf 5570453523)) (lf 62125695688745) (lf 1080978823360086160) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 16242098262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405335) (lf 1558296054712647706) (lf 3539279))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (lf 4362346513) (lf 1728707) (lf 15772442827)) (node (node (lf 87420906365067) (lf 13825064995) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 7315497035) (lf 66528306077785)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 7852499029) (lf 3227941)) (node (node (lf 87421711769739) (lf 16108003440) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184565) (lf 8389369933) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 16241590296) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 118211393167559) (lf 139104396091565)) (node (node (lf 6420178585566483398790) (lf 16643981347) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 90673421238059478307651596) (lf 44535523139599) (lf 1990891)) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1466419) (lf 5839151127) (lf 3359031)) (node (node (lf 33537051025429) (lf 16242311280) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 193519952724000) (lf 3309933))) (node (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (lf 1876141) (lf 5973286921) (lf 132506990543024)) (node (node (lf 114908697043081) (lf 131953073193006) (lf 114908697043081) (lf 114908697043081)) (lf 1360113478899384334) (lf 62127843434513) (lf 3162371)) (node (node (lf 101715094462613) (lf 117661569302606) (lf 101715094462613) (lf 101715094462613)) (lf 93091568025198314593337364) (lf 8120901657) (lf 3178821)) (node (lf 1302559) (lf 106115557138589) (lf 7047274567) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 2214846489) (lf 869298094524989600) (lf 136904835670185)) (node (node (lf 17043571204103) (lf 136350046027806) (lf 17043571204103) (lf 17043571204103)) (lf 7046897705) (lf 120410416455883) (lf 991287)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 120410953392339) (lf 3424537)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558581) (lf 14832853195) (lf 3342675))) (node (node (node (lf 10134610055) (lf 10200989720) (lf 10134610055) (lf 10134610055)) (lf 88521357598865) (lf 1679555) (lf 62129722712141)) (node (node (lf 96216999387271) (lf 14630469667) (lf 96216999387271) (lf 96216999387271)) (lf 90068884478223274941366282) (lf 6241755149) (lf 136905641238713)) (node (node (lf 954862087250813074) (lf 117660629778496) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751766673) (lf 16443416787) (lf 3211559)) (node (node (lf 102814874558603) (lf 16644874360) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 121510733455517) (lf 3260771))) (node (node (node (lf 900812294652502150) (lf 10940022812) (lf 900812294652502150) (lf 900812294652502150)) (lf 1466531) (lf 127008023109831) (lf 9298240007368016167084)) (node (node (lf 7600842271574581174406) (lf 11677384750) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218155) (lf 1504245711217672206) (lf 1925307)) (node (node (lf 118208171548823) (lf 1876163) (lf 118208171548823) (lf 118208171548823)) (lf 133602810945683) (lf 118211661586583) (lf 3391803)) (node (node (lf 86322065875085) (lf 16913416316) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 133606435250403) (lf 3408241))) (node (node (node (lf 7453250302387237781643) (lf 10603487262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724216359) (lf 13490512009) (lf 16443662547)) (node (node (lf 6493974569610265067656) (lf 12482723894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 5436416017) (lf 3260675)) (node (node (lf 119307280507017) (lf 126457662455886) (lf 119307280507017) (lf 119307280507017)) (lf 16443154611) (lf 136903762043081) (lf 3293509)) (node (lf 1288046537603203086) (lf 139101174472861) (lf 128108608413863) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 15369109520) (lf 1597579) (lf 1597579)) (lf 18143888220177) (lf 106115221553312) (lf 1925227)) (node (node (lf 43433863553039) (lf 442403) (lf 43433863553039) (lf 43433863553039)) (lf 15637749927) (lf 129206375243915) (lf 1684412238180040758)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 133605361377491) (lf 3522845)) (node (node (lf 50031738724379) (lf 16242131034) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 1810525) (lf 3473755))) (node (node (node (lf 13355901063) (lf 113259898847256) (lf 13355901063) (lf 13355901063)) (lf 106113677893785) (lf 1876169) (lf 68727060930605)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 8633913991695816810658) (lf 14832771277) (lf 136905574121656)) (node (node (lf 17044108140551) (lf 128655746220096) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607913) (lf 14564368533) (lf 3408175)) (node (node (lf 102815008776331) (lf 131956831289446) (lf 102815008776331) (lf 102815008776331)) (lf 1531963) (lf 139103053652125) (lf 3309929))) (node (node (node (lf 5033287691) (lf 105563585773596) (lf 5033287691) (lf 5033287691)) (lf 10773348927599370633250) (lf 7896134315035445444742) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072140) (lf 13087653934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 114363102478478) (lf 1711436585663037532)) (node (node (lf 711652314142883974) (lf 15705071722) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639475) (lf 118761685827734) (lf 3350935)) (node (lf 103914386137229) (lf 68723839311917) (lf 860261) (lf 3506545))) (node (node (node (lf 95117487743115) (lf 102265185058846) (lf 95117487743115) (lf 95117487743115)) (lf 56628003266567) (lf 15638143177) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 13825065014) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768768655502) (lf 132505178595529) (lf 3482023)) (node (node (lf 119307280490633) (lf 136353267253326) (lf 119307280490633) (lf 119307280490633)) (lf 12685058197) (lf 136903761928345) (lf 3342663)) (node (lf 720663361889681550) (lf 9298023808194401697948) (lf 127558852591782) (lf 3473789)))) (node (node (node (node (lf 1105927) (lf 16241524752) (lf 1105927) (lf 1105927)) (lf 4362346525) (lf 680003) (lf 1630362445917274154)) (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (lf 12416524425) (lf 8634058123378647646346) (lf 8121131065)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526737) (lf 5973385299) (lf 3490079)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023593) (lf 6241869853) (lf 3318163))) (node (node (node (lf 9740205152083120300038) (lf 15369175064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 864779649745617040) (lf 1630279) (lf 139104396091627)) (node (node (lf 96217938911367) (lf 16107044899) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 14832738445) (lf 2072819)) (node (node (lf 30238650327059) (lf 138551351017536) (lf 30238650327059) (lf 30238650327059)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3162419)) (node (node (lf 8043618172539944263818) (lf 131957099724906) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272302936090) (lf 5973352481) (lf 3457387))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (lf 1417385) (lf 7047028807) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 11677769774) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 5436465229) (lf 16980549821)) (node (node (lf 84626873552489231146975240) (lf 1982659) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4094107701) (lf 8120901717) (lf 3473729)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 1908965) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 783718705347707014) (lf 1663051) (lf 136905641320629)) (node (node (lf 3422740499) (lf 1876022) (lf 3422740499) (lf 3422740499)) (lf 26941189365777) (lf 132505178546321) (lf 3424519)) (node (node (lf 6789122479188201341064) (lf 15369683030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655859) (lf 1794139) (lf 3359055)) (node (lf 87971601760398) (lf 35738221944865) (lf 136905372803303) (lf 83572547584016))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664118800) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2214846493) (lf 106115557171361) (lf 128108608430249)) (node (node (lf 1171471) (lf 128653464518686) (lf 1171471) (lf 1171471)) (lf 7046766631) (lf 58829979607051) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 16643981366) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 1080978823225868432) (lf 3457297)) (node (node (lf 7969822190145161560200) (lf 136353804124246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691307031) (lf 1558296054712582170) (lf 3162451))) (node (node (node (lf 79187223900077411688054791) (lf 10200834072) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88521357631641) (lf 1859779) (lf 1062978719843958954)) (node (node (lf 96216999387275) (lf 13825761358) (lf 96216999387275) (lf 96216999387275)) (lf 58827831877675) (lf 7315529805) (lf 66527500640313)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 7852433429) (lf 3260709)) (node (node (lf 102815008792731) (lf 1982565) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 6241755165) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 136349643374616) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 127007486189767) (lf 132507057627309)) (node (node (lf 7600770206283894702214) (lf 16644333688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879686315) (lf 1504246261309063238) (lf 1990875)) (node (node (lf 87421443301523) (lf 14630469699) (lf 87421443301523) (lf 87421443301523)) (lf 32439284441139) (lf 119311441748167) (lf 3408183)) (node (node (lf 51131384569883) (lf 136355548954736) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026797) (lf 1585317652275527712) (lf 3342701))) (node (node (node (lf 11476885643) (lf 16241623068) (lf 11476885643) (lf 11476885643)) (lf 1876149) (lf 14027399367) (lf 132506722107568)) (node (node (lf 114910844559501) (lf 16241770542) (lf 114910844559501) (lf 114910844559501)) (lf 1360112928808026126) (lf 7583965261) (lf 3187075)) (node (node (lf 119307280507029) (lf 119860592590926) (lf 119307280507029) (lf 119307280507029)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 1288047087694594070) (lf 139101174472885) (lf 7047274535) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 113259361976336) (lf 1597575) (lf 1597575)) (lf 35736342749201) (lf 106115490054320) (lf 8855486620552901755048)) (node (node (lf 43431850270727) (lf 138549069316126) (lf 43431850270727) (lf 43431850270727)) (lf 11879653543) (lf 129206509478091) (lf 843863)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 133605092925651) (lf 3522841)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558569) (lf 14698569931) (lf 3211609))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 106113677910169) (lf 1745091) (lf 68726792478797)) (node (node (lf 113809185431687) (lf 14631067738) (lf 113809185431687) (lf 113809185431687)) (lf 102816082665643) (lf 14027432139) (lf 136905641107641)) (node (node (lf 954862087519248530) (lf 119859653066816) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 14295916693) (lf 3244331)) (node (node (lf 120407060603019) (lf 16912449637) (lf 120407060603019) (lf 120407060603019)) (lf 136901614182553) (lf 121510733389981) (lf 3309923))) (node (node (node (lf 1138699) (lf 95667980976156) (lf 1138699) (lf 1138699)) (lf 1859747) (lf 118211393151111) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 114912858267791) (lf 1794235)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 837768498751226002) (lf 118761685926086) (lf 3473723)) (node (node (lf 103914386186389) (lf 138555109113976) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860077) (lf 8634112179769926238370) (lf 3441009))) (node (node (node (lf 9887797121270329483274) (lf 10940039198) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 56628003282983) (lf 14564335817) (lf 134706483716307)) (node (node (lf 7674566190327676371080) (lf 12885426230) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688294) (lf 7583965201) (lf 3293443)) (node (node (lf 119309428007063) (lf 128656685744206) (lf 119309428007063) (lf 119309428007063)) (lf 12685090997) (lf 119311441666201) (lf 3342661)) (node (lf 88521357615255) (lf 139100905971869) (lf 127008828350631) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 2214830105) (lf 1597507) (lf 59930564976683)) (node (node (lf 25840603750411) (lf 1335350) (lf 25840603750411) (lf 25840603750411)) (lf 12416589993) (lf 129207314800843) (lf 2039929)) (node (node (lf 14161436819) (lf 12483076154) (lf 14161436819) (lf 14161436819)) (lf 62125695639569) (lf 133605092909203) (lf 3359007)) (node (node (lf 32437673615379) (lf 136354072559706) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 6241869909) (lf 3490139))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (lf 106113677893777) (lf 1745101) (lf 110016382146554406048989228)) (node (node (lf 96217938911371) (lf 15436374118) (lf 96217938911371) (lf 96217938911371)) (lf 8633913990596238000266) (lf 15906513101) (lf 136905573990584)) (node (node (lf 30238650343447) (lf 131954281152576) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 16443482325) (lf 3457327)) (node (node (lf 120407194820747) (lf 16242229350) (lf 120407194820747) (lf 120407194820747)) (lf 33539064422427) (lf 1135028616763703500) (lf 3342697))) (node (node (node (lf 2885902347) (lf 13087506460) (lf 2885902347) (lf 2885902347)) (lf 1384611) (lf 8486430125394151096454) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072136) (lf 113261375242286) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 114363102445710) (lf 1711436585663037500)) (node (node (lf 963853893275631750) (lf 16107044931) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074931) (lf 118211594469526) (lf 3375425)) (node (lf 121508719730837) (lf 68723839311901) (lf 893029) (lf 3539313))) (node (node (node (lf 112709673787531) (lf 105563719991326) (lf 112709673787531) (lf 112709673787531)) (lf 88859811120682653817520134) (lf 14564270217) (lf 13724918087123332661300)) (node (node (lf 1204243) (lf 14362001462) (lf 1204243) (lf 1204243)) (lf 96218677297294) (lf 114912858284177) (lf 3514795)) (node (node (lf 119309428007061) (lf 138552290541646) (lf 119309428007061) (lf 119309428007061)) (lf 16443220149) (lf 1117012018962530504) (lf 3162443)) (node (lf 720663361889681550) (lf 9298023808194401632412) (lf 127008761233574) (lf 3506557)))) (node (node (node (node (lf 4764803079) (lf 136349106503696) (lf 4764803079) (lf 4764803079)) (lf 35736342700049) (lf 811075) (lf 1630361895557480490)) (node (node (lf 43433863536647) (lf 12886237248) (lf 43433863536647) (lf 43433863536647)) (lf 15637881001) (lf 8634058124478159274122) (lf 8121032793)) (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 7852433491) (lf 3522847)) (node (node (lf 50031738740763) (lf 15704342629) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 68725718605853) (lf 3375457))) (node (node (node (lf 9740205152083657170950) (lf 126454038577176) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 864779649611399312) (lf 43435608825863) (lf 132507057873101)) (node (node (lf 113810124955783) (lf 16107462768) (lf 113810124955783) (lf 113810124955783)) (lf 7315267629) (lf 15906480269) (lf 2072811)) (node (node (lf 47830836371475) (lf 13825065027) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320592) (lf 1761367) (lf 3309875)) (node (node (lf 8043618171440365453450) (lf 16242262122) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414162721943142426) (lf 193520221225040) (lf 3506539))) (node (node (node (lf 13624254603) (lf 15369207836) (lf 13624254603) (lf 13624254603)) (lf 1482921) (lf 5973352521) (lf 132506789224625)) (node (node (lf 114909770817679) (lf 15369355310) (lf 114909770817679) (lf 114909770817679)) (lf 26941189316623) (lf 5436465225) (lf 16980484317)) (node (node (lf 84628054252200188107210772) (lf 16644595832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852204085) (lf 5973385241) (lf 3506497)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 1941733) (lf 3162487))) (node (node (node (lf 112710479126669) (lf 119857371365406) (lf 112710479126669) (lf 112710479126669)) (lf 1035920284480454790) (lf 50033081294923) (lf 139104933028053)) (node (node (lf 5570224147) (lf 15435874358) (lf 5570224147) (lf 5570224147)) (lf 62125695688749) (lf 1080978823360118984) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655847) (lf 51133398278171) (lf 3408207)) (node (lf 87421510402190) (lf 1441187618913452080) (lf 132506789404873) (lf 85771570872336))))) (node (node (node (node (node (lf 1138823) (lf 102264245534736) (lf 1138823) (lf 1138823)) (lf 18144022437905) (lf 106115557105825) (lf 136905372803273)) (node (node (lf 17043571204107) (lf 131951999451166) (lf 17043571204107) (lf 17043571204107)) (lf 3825606697) (lf 99739700883462732043010058) (lf 991335)) (node (node (lf 10403094675) (lf 16912449590) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1728595) (lf 3326229)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 1558295504352788506) (lf 3277139))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 88521357631633) (lf 696393) (lf 1941613)) (node (node (lf 113809185431691) (lf 14362001443) (lf 113809185431691) (lf 113809185431691)) (lf 58827831894059) (lf 5436448781) (lf 13872496542763149099064)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 14564368595) (lf 3309861)) (node (node (lf 120407194837147) (lf 1982693) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 8389369885) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 127008023060679) (lf 139104127393965)) (node (node (lf 7600842263877932630150) (lf 16912449571) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992683) (lf 1504246261309063182) (lf 1990843)) (node (node (lf 118207768879251) (lf 14631329882) (lf 118207768879251) (lf 118207768879251)) (lf 32439284424723) (lf 119311441748119) (lf 3211577)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 1859683) (lf 3285391))) (node (node (node (lf 13624369291) (lf 136349911810076) (lf 13624369291) (lf 13624369291)) (lf 1026919682631073954) (lf 14564270279) (lf 1085497268139327664)) (node (node (lf 114910844559497) (lf 136351119769646) (lf 114910844559497) (lf 114910844559497)) (lf 97318524477583) (lf 5436448785) (lf 3195139)) (node (node (lf 101715631349911) (lf 13825253454) (lf 101715631349911) (lf 101715631349911)) (lf 12685058227) (lf 136903762043093) (lf 3227973)) (node (lf 1288047087694594062) (lf 106115557073053) (lf 128108608643271) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (lf 2214846481) (lf 106115490054304) (lf 9150634525732254580904)) (node (node (lf 25840603766799) (lf 11677319203) (lf 25840603766799) (lf 25840603766799)) (lf 12416524455) (lf 113813212455051) (lf 843831)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 62125695672337) (lf 118211795902611) (lf 3244315)) (node (node (lf 50029859676187) (lf 128657491050586) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 14698569883) (lf 3359067))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 106113677910161) (lf 1679561) (lf 68726792478765)) (node (node (lf 96217938927759) (lf 1335397) (lf 96217938927759) (lf 96217938927759)) (lf 96218878664843) (lf 14832738507) (lf 136904835801273)) (node (node (lf 1237015) (lf 15369502784) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 14832836821) (lf 3375405)) (node (node (lf 102815008776339) (lf 16913309820) (lf 102815008776339) (lf 102815008776339)) (lf 864792845361676440) (lf 139103053766813) (lf 3342691))) (node (node (node (lf 1006739467) (lf 10469425180) (lf 1006739467) (lf 1006739467)) (lf 368681) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 44533509398541) (lf 105564793733166) (lf 44533509398541) (lf 44533509398541)) (lf 11879686285) (lf 114363102478534) (lf 1135040162709586106)) (node (node (lf 118208171532435) (lf 15436636262) (lf 118208171532435) (lf 118208171532435)) (lf 1089970077883973778) (lf 972895731106496662) (lf 3506491)) (node (lf 103914386186381) (lf 68723570860061) (lf 8929278099347788546210) (lf 3457393))) (node (node (node (lf 9887797121271134789642) (lf 95668115193886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 30239724199943) (lf 15638077641) (lf 16309313747)) (node (node (lf 7674638256168252850316) (lf 548918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 792729753094504590) (lf 132505178595533) (lf 3326211)) (node (node (lf 101715631349909) (lf 131955220676686) (lf 101715631349909) (lf 101715631349909)) (lf 12416622741) (lf 136903762043033) (lf 3162439)) (node (lf 88521357615247) (lf 139100905906333) (lf 127558852821190) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 128652524994576) (lf 1597587) (lf 1597587)) (lf 35736342732817) (lf 581699) (lf 1630362445917470794)) (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 11879653513) (lf 120410416439435) (lf 8121131113)) (node (node (lf 1220629) (lf 15369453626) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 8043744303020015894674) (lf 3408159)) (node (node (lf 50029859659795) (lf 138553095848026) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023605) (lf 6241869901) (lf 3539291))) (node (node (node (lf 13745036271623) (lf 119856968712216) (lf 13745036271623) (lf 13745036271623)) (lf 106113677861009) (lf 1876173) (lf 110016824868412175078228012)) (node (node (lf 113810124955787) (lf 15704342563) (lf 113810124955787) (lf 113810124955787)) (lf 1417261) (lf 14027432077) (lf 1121530463204868280)) (node (node (lf 47830836387863) (lf 16241918016) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 14832803989) (lf 3506479)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001642) (lf 1135028616763703452) (lf 3359083))) (node (node (node (lf 9597722763) (lf 113260167282716) (lf 9597722763) (lf 9597722763)) (lf 1417379) (lf 8486466154191170060422) (lf 1657386792527724592)) (node (node (lf 79724190736521) (lf 117659421818926) (lf 79724190736521) (lf 79724190736521)) (lf 15906218125) (lf 113813011087502) (lf 1711436585662906428)) (node (node (lf 963857191810515078) (lf 16107724912) (lf 963857191810515078) (lf 963857191810515078)) (lf 3557187605) (lf 1777753) (lf 3408193)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 958565) (lf 3178869))) (node (node (node (lf 95118293049483) (lf 13087522846) (lf 95118293049483) (lf 95118293049483)) (lf 127005338443943) (lf 15638012041) (lf 139104933028083)) (node (node (lf 1543675923) (lf 14630469686) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 132505178595473) (lf 3547567)) (node (node (lf 119309428072601) (lf 119861129461846) (lf 119309428072601) (lf 119309428072601)) (lf 16443154581) (lf 977398781112287384) (lf 3244363)) (node (lf 87971601793174) (lf 9298010295745849426076) (lf 1908841) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 138548129792016) (lf 1543626759) (lf 1543626759)) (lf 2214797329) (lf 1630403) (lf 15906726115)) (node (node (lf 43433863667727) (lf 1335363) (lf 43433863667727) (lf 43433863667727)) (lf 15637749897) (lf 1679437) (lf 8121032761)) (node (node (lf 46731190542357) (lf 16241868858) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 6241853525) (lf 3178789)) (node (node (lf 85231410240267290920763402) (lf 15705350250) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 94300641405253634983526424) (lf 8389369941) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 128653061865496) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 56630151012359) (lf 132507057873069)) (node (node (lf 113811198697607) (lf 1982499) (lf 113811198697607) (lf 113811198697607)) (lf 7315365933) (lf 8707854109071898132620) (lf 2072795)) (node (node (lf 30238650327047) (lf 13826023502) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497287824) (lf 5973401683) (lf 3326259)) (node (node (lf 8043618172539877081226) (lf 136355146301546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 846779546229620890) (lf 193520221224992) (lf 3539307))) (node (node (node (lf 10403045515) (lf 126454307012636) (lf 10403045515) (lf 10403045515)) (lf 1876137) (lf 7047094345) (lf 132506990739664)) (node (node (lf 114910844559503) (lf 126455514972206) (lf 114910844559503) (lf 114910844559503)) (lf 1360113478899417126) (lf 7583965263) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094074901) (lf 8120901705) (lf 3522881)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 2007269) (lf 3211639))) (node (node (node (lf 112711552868493) (lf 10604027934) (lf 112711552868493) (lf 112711552868493)) (lf 1035923583015338118) (lf 58829979623499) (lf 139104933028021)) (node (node (lf 3422773267) (lf 15704342582) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 941365585509941392) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 128657222615126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655831) (lf 50033349713947) (lf 3457359)) (node (lf 1318945) (lf 1441187618913452064) (lf 132506789404841) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18da4e7c5130a99 0xc5c46749d18baa 0xc1c40449d38612 0x13124e9c9d31006) (w 0x11b421c49d589be 0x135c23284d293af 0x276e21d854c93b3 0x1c524eec08f05c1)) (q (w 0x277e3aa87158ff2 0x1fe43aa49e183ca 0x27964ef840093c7 0x1d7a4f3c19d03c9) (w 0x1bd43ae475f8dee 0x17ba4f4c71b0806 0x15b421c49eb8b96 0x27be3fc873093db))) (q (q (w 0x1e724f8c2110b85 0x27d60f489f38e2a 0x1ffa3a4c7f90e91 0x18424fbc88709da) (w 0xac26a49f98526 0x27f625689d693f7 0x1fe43e449ff89aa 0x13c427a84389403)) (q (w 0x281624784389407 0x1f0238ec6f70e39 0x10a431b87670fc2 0x1f064f787c88c6f) (w 0x1c62503c3070805 0x170a504c7350fa2 0x154a505c4ed043e 0x6740f34a0d829a)))) (q (q (q (w 0x235a508c211141f 0x1a444824a138d12 0x1a2c47a4a158d12 0x135a50bca15130a) (w 0x1a2c47e49ff93fe 0x1a3c4db4a198d0e 0xb824dbca19120a 0x1a9432c4a1b854e)) (q (w 0x1e743e484030b86 0x1fa439d46a58eaa 0x94c1a4871f0e77 0x11a42f5860e943b) (w 0x288624784ce943f 0x1a121fec3c907f9 0x12d43304a2386e2 0x4d40f44a258cca))) (q (q (w 0xd941a64a278416 0x28ae3a487549453 0x8441e483ff076e 0x28be2fd8660945b) (w 0x7a2518c56f0d71 0x99a519c40113be 0x1fc43cf4a358742 0x52c0fd4a378fde)) (q (w 0x235c0a581f69473 0x52c47a4a3b90de 0x3044b14a3d83ee 0x28fe0fb81f90296) (w 0x62520c0c103f1 0x62521c9431152 0x23244b088e9016a 0x291e37c87ec948b))))) (q (q (q (q (w 0x1d74524c7a50f45 0x1dfa526c5c11497 0xccc209477f8fa2 0x1e063d28780949f) (w 0x27cc2e04a518e6e 0x1fbc3f8875694a7 0x295e3fc878e94ab 0xfac0f04a598f3a)) (q (w 0x297637a874e94b7 0x1c5c52fc7f10e95 0x297652e879494c3 0x22b64a388ad0031) (w 0x624a3ca570fd9 0x62531c8c912c2 0x6244ec927113a 0x68c44cc90d1132))) (q (q (w 0xb341fb4a658342 0x133a533c40f0826 0xb442084a698896 0x28d61d38a3494d7) (w 0x1cd24f6c56913d9 0x1cc417147358de6 0x3c0dc47318df2 0x22c400c41b98376)) (q (w 0x1fe43a141bb8872 0x196437b87d48e87 0x25cc34588f29163 0x24ac34888ec94db) (w 0x21c4348887a94df 0x23c444a801894e3 0x29d637b873894e7 0x104253bc2af05e1)))) (q (q (q (w 0x29ee1f48a798632 0x24ac47a83911309 0x29f63488906930b 0x1c6a3f7c7f10fdd) (w 0x15bc35a46f58dea 0x29fe05b81f88e37 0x23ec44a83db1469 0x304178489591d6)) (q (w 0x25ec4548266946b 0x2a063b184289153 0x23264d788c904cd 0x2a0e438868b1115) (w 0x1bc612986f10e51 0x7da394c0b503f1 0x2a1e0d78a85828a 0x1002544c6770d69))) (q (q (w 0x2d40fe4a8b9496 0x107c2118554951b 0x23b43458938951f 0x2a4e193840c9523) (w 0x1dea3a2ca5f0e89 0x6c40fb4a47948e 0x2a5e3fc877a952b 0x1fc43c84a998f3a)) (q (w 0x26e42fd89c69537 0x23a419389c6953b 0x2a8633b86b0953f 0x25f2551c77f0e31) (w 0x1042552c9810bf6 0x7540964aa7865a 0x30a554c3730a6e 0x30e26a84cf00c6)))))) (q (q (q (q (q (w 0x2aa222bc41f08ad 0xf1c4344aa9820a 0xf1c48f4aab8792 0x27a40f44aad90ca) (w 0x22444698018955f 0x24fc45280189563 0x24fe2d681d8914b 0x2ace1718a0903d1)) (q (w 0x2ad62d983ef03bd 0x143e2b4850f0aa1 0x198c330846f0c1d 0x220c0c6885e956f) (w 0x177c3594ab99232 0x11cc3324abb8bb6 0x12b42824abd88da 0x2afe26a84d708da))) (q (q (w 0x1412560c6f30f9d 0x1eda561c431086a 0x113c26a47f98ff2 0xf3c15383ba958b) (w 0x2b261828402958f 0x193a565c6270cc1 0xa743328661096a 0x8940fb4acd84be)) (q (w 0x153a568c14b159f 0x29541ff4ad38a16 0x2b5e3fc87ec95ab 0x11e256cc1a103ed) (w 0xdb41fb4adb853a 0x5440a7801895bb 0x1364331898095bf 0x2b8e2ee864e95c3)))) (q (q (q (w 0x2b961ff8a2b0771 0x1c7c573c7e90dc5 0xb92574c253000a 0x36c0bd4aeb854e) (w 0x2bbe23a804895db 0x1b8e37286e30009 0x1f2a372c7b70c35 0x1be437247b78fde)) (q (w 0x2bc601984d48dcb 0x1cca579c2c50569 0x1d2e3a58af58fe2 0x2bde1c783911089) (w 0x1032515ca2b0775 0x96c12e833307ee 0x248415388e695f3 0x2bf61c788ea95f7))) (q (q (w 0x1d4257fc4f30871 0x189c36c46f78dee 0x2c061e786d68ea3 0x7ea581c7490fd9) (w 0x169c3694b05817a 0x1dee500877a960f 0x1bce3e786f30eb5 0x5c4f681470a9d)) (q (w 0x1f3e3e887ba8a9f 0xb341784a018e9a 0xa341784b09858e 0x2c36153861a9617) (w 0x280630d8a010775 0xb82587c7f10f71 0x2bd43dc4b118f82 0x1e163f487848f73))))) (q (q (q (q (w 0x1fa43ba4af58ec6 0x10a424387630eeb 0x238c18288189627 0x2c5e16d8307162b) (w 0x1b6258ac9d31629 0xe4c49c4b198c52 0x2c6e31486568727 0x134a58ec44b09ad)) (q (w 0xf3c4294b1f80be 0x2c8e29784389643 0x133a592c0c109a5 0x11342aa4b278886) (w 0x2cae05e84d69653 0x1a0a596c5290871 0x2cbe35886b906e2 0xcf619f825b0679))) (q (q (w 0xcfe2fb86730d61 0x1ac435a829d0c19 0x2cce14c86b89663 0x135a535c2d514d5) (w 0x22c439c4b358182 0x20c441380188e73 0x104c1b68410904f 0x1be43f686d89163)) (q (w 0xcc402580ec8df3 0x1d8a59bc0a301de 0x1d8e214800515ce 0x47c08c8039006e) (w 0xde109815d02be 0x2ba201cc367081d 0x1a120afc345068e 0x75a109c6df06ea)))) (q (q (q (w 0x6236fc07707ce 0x28c0fc425584aa 0x2ce61f381e095cf 0x2cee20982cd081d) (w 0x2cf64bb819310b1 0x114a2e6c5d90b99 0x2a2c2df4b3f88ce 0x16dc21a85b89517)) (q (w 0x16e627685c28b6f 0x15425a0c7a50fa5 0x27b45064b438a26 0x1ac414e86b4941b) (w 0x232c0478804968b 0x2d264f985be968f 0x1fc438b4b4b83ca 0xee453081e68fe3))) (q (q (w 0x17ca5a6c3c9041a 0xeea5a7c46f08ca 0xf541ff4b5194c2 0x193e25c864e96a7) (w 0x1be62c086f90f1d 0x2d562a585490a75 0x137c2638a990b79 0x2d66314861696af)) (q (w 0xa6c014846b0095 0x2d6e2fd86648537 0x1e425aec233081d 0x16144f387918fe2) (w 0x63c2c247f1833a 0xb443274b5f8902 0x1e4a5b0c6650cbe 0x99a3ddc7bb0fa2))))))) (q (q (q (q (q (q (w 0x9e413b8019055e 0x1984322843896c7 0x1b0c28c4b65957a 0x27cc2e14b678d92) (w 0x13845b5c1e716d3 0x6340f24b6d8122 0x3bc013804a96df 0x112c2aa4b7181e6)) (q (w 0x2dd62cc858496e7 0x2c7a585cb0b05e9 0x29642df4b1f80ce 0x7ea5bcc58316ef) (w 0x2d043d14b7b8456 0x2d060d381f88f47 0x2df6051822b03e5 0x170c5bfca990989))) (q (q (w 0x2da65b481e49703 0x21325c1c4df0ca5 0x82c10a886f0346 0x2e1e26e85c2970b) (w 0x238a5c4c3310825 0xfac2074b8b89be 0x2e3e1058828971b 0x10a25c8c3dd16b9)) (q (w 0xd42f8476d8eda 0x2e5652a86d89727 0x2e5e1e4822107fe 0x7925ccc1ff03ed) (w 0xcc2a84b9b93e6 0x13642674b9d8a9a 0x134c01784ce973f 0x2e8e1e783b89743)))) (q (q (q (w 0x2e9632987a30b79 0x15325d3c77b0ca5 0x79a5d4cb9d08aa 0x137c32b4bab93e6) (w 0x2ebe52c85c0975b 0x180c2f8828f0d71 0x1d9e3b384289763 0x2ece32987b70da5)) (q (w 0x17bc2f8803508a5 0x17bc4fc85f4976b 0x2ede2fd86b093f3 0x21ba5dcc79d0b81) (w 0x2b7c0a38b8f971e 0x2eee46988910032 0x18325dec19d0779 0x6742c24bbf8526))) (q (q (w 0x1dae3b584289783 0x7ec0d080a90031 0x213440181a315be 0x86c1118a3b10de) (w 0x234c44881ff0422 0x2a642e0484d8a7a 0x10a2448c091098e 0x1e943ca4adf95ea)) (q (w 0x1e3e4f1878e8f2b 0x15324f1c1290a75 0x2c0c36b4af58896 0x2f162fd865e9787) (w 0x13225e3c09103cd 0xe3c2014bc98876 0x173612685cc9797 0x9fa13dc24704f5))))) (q (q (q (q (w 0x108c28b427f848e 0x1a0e2ef86828a2f 0x114a2e7c24d0b9d 0x92c1a74453883e) (w 0x14662118518869f 0xad2159c2490565 0x91c13e42b58492 0x287e2ed8a1e84fb)) (q (w 0xd3222ac41f08a9 0x177c511434d8496 0x1a162ef86849447 0x193224dc4210935) (w 0x108424e464d8bba 0x27f621089fc893b 0x1842306c5db0c19 0x177432446118bb6))) (q (q (w 0x192e2ee864a8c93 0x28a2307c5db0c1d 0xfe458a4a298496 0x2bce1248af2962b) (w 0x84a59fc41f167d 0x108c5b342138a6a 0xaae12082aa96cf 0x122220bc4170881)) (q (w 0x106424344418832 0x12262e985f8890f 0xd222fcc5d70ce9 0x175431c43498486) (w 0x18d62ea86348c73 0x9d2284c41b0a11 0x9142e44275847e 0x143e0a3850e8b93)))) (q (q (q (w 0x287233ac0811569 0x9245b14a1d8486 0x1bb63768004956b 0x12377c6ef0009) (w 0x1ba400246e78dce 0x1637580048dd3 0x94a012c6fb0049 0x1c8412946eb8e3e)) (q (w 0x1c7e39182528df7 0x94a390c72504a5 0x1cbc16142538e4e 0xd8e3a083628587) (w 0x10a2391c7650851 0x1f7c34944298ed2 0x1c9e3f186928e4b 0x1c2a349c7dd0d25))) (q (q (w 0x1f9c012470b8fce 0x1c163e88704804b 0x1c32388c7a50e21 0x1d84389470d8ec2) (w 0x1cbe3f487a88e27 0x1a4a3a0c7e90edd 0x1fac37346938fd2 0x1bee3f586fa8dcf)) (q (w 0x1ba2391c7eb0e45 0x1f8438f46e98fc2 0x1d863f087668e3f 0x1ec23b2c7c70f55) (w 0x1f1c00247678f8e 0x1c863e38720800b 0x1de2214c7c70851 0x1e6c3c447698f36)))))) (q (q (q (q (q (w 0x1bb63cd86ec8edf 0x1bfa3b5c79b0ed5 0x1d4c38046ff8ea6 0x1c1e3a987068e03) (w 0x1bba39fc7530e7d 0x91c00c46ef8ea6 0x96612c8018848f 0x62126c24d0031)) (q (w 0x92c00c42498492 0x95e12b80188497 0x623a9c89f0031 0x21b400c4779915e) (w 0x1e6e45a80188f13 0x623d2c8c10031 0x212c00c47a9917a 0x1ec646280188f57))) (q (q (w 0x623e3c8b90031 0x2c13340199002 0x4600882668017 0x99a00ac01504cd) (w 0x10742e442679142 0x10942e645c98ba2 0x173e2ec85ce8b9b 0x84a3e8c293143d)) (q (w 0x109412642138bbe 0x105620a8752849b 0x99a3a9c9490ef1 0x21dc3c442679296) (w 0x1e264a7879a8ef3 0x1ea23cdc95b0f49 0x21543d547a592ae 0x1eae4ae87b08f53)))) (q (q (q (w 0x623d8c9530f8d 0x83c5b640199016 0x1f7654d877c8f8f 0x2e8a3efca5f0771) (w 0xbc22a47e18326 0x44005824a8fc7 0x1fa625c86628fcf 0xed430d47eb8812)) (q (w 0x212e37986569003 0x1cf242ac79103cd 0x1c5a436c3490dda 0x2a8c0f347df8fbe) (w 0x2140c381f8913f 0x126a457c5851143 0x135426788b580c6 0x19941688ae29173))) (q (q (w 0xf4c37848bd8cbe 0x1b644a385849183 0x23161e7859d0326 0x7624a4c679176d) (w 0x252e0d181f900ae 0x2d7a50fc3e70821 0x2b0432b4b638b3a 0x2e8e5ca840096db)) (q (w 0x2d625e6c10f0a2d 0xdcc0954bcf8b8e 0x7dc0ec81dd020a 0x2f3e3e78bce820b) (w 0x1b52425c84b0801 0x29a446a4bd18f6e 0x2ac25e9c47b0902 0x2f5600880150016))))) (q (q (q (q (w 0x2f5e2fb82690be5 0x6f244fc89f098d 0x138c44f4bd98012 0x17ec5b04bdb8122) (w 0x189c17b8ba297bb 0x2e8e2fd865f0cca 0x10425efc6c511b1 0x13225f0c2f70782)) (q (w 0xffa21fc08d087e 0x291c2624be38ebe 0x291e31484810da6 0x2f9631484810df1) (w 0x198a5f3c7910b05 0x2fa617b86d90c4e 0x132a5f5ca570b05 0x4bc2a94bed8efe))) (q (q (w 0x2fc6016824697df 0x18d631a876b0f85 0x7ea558c0631561 0xb3419d4bf38152) (w 0x10425fac413081e 0x194a5fbc32d07b6 0x141c2a84bf98c52 0x2ff633986b497f7)) (q (w 0x2ffe20186f30cb1 0x4aa600c2f70821 0x300e0f081dd020e 0x2f52602c02f0aa9) (w 0x2b7c2844bd591ba 0x301e010841695bf 0x1542604ca490b79 0x16cc21c4c0b8296)))) (q (q (q (w 0x1f8c0fd45b18b62 0xa7c0c147e38aa6 0x1f1637887c4981b 0x2392607c22107fd) (w 0x18a43694c118d76 0x213642688289827 0x305621d85070a99 0x43c28c4c178b02)) (q (w 0x17ba60cc5530a9a 0x9ea60dc4470bfa 0xcdc2084c1d8062 0x2136110884c983f) (w 0x1422610c4470bdd 0x11bc3304c238202 0x52c2a94c258cc6 0x14243b787ac984f))) (q (q (w 0x160430b81010b92 0x1fb452b87f916ea 0x100c467476f8da6 0x1602614c2f7066e) (w 0x1312611cb751846 0x200a603c4c7180e 0x16ec27086631852 0x1d7c3bf8c0709b2)) (q (w 0x1e1c61187970f26 0x18b439184290ee2 0x120446888db0ede 0x16ee19b86648853) (w 0x301a316c6c311c9 0x1e1c3b88509084e 0x1608080050dce 0x16142c080510042)))))))) (q (q (q (q (q (q (q (w 0x2a5c52b84c5098e 0x232a010c5bd0f3a 0x308e47388db8d16 0x30a646c86c511c9) (w 0x16a63b087990b51 0x11023ccc3e30021 0x14e26484c500a6 0x2eec0a8814d171d)) (q (w 0x2eee0008416971f 0x16fa615c6f10f69 0x30be36b8c2d946e 0x30c61ff8a4b0b7d) (w 0x792619c4510aa5 0x20042c24c3594a6 0x60c5548184986f 0x119460c4aa9881e))) (q (q (w 0x111c60c4c398862 0x17f445e4c3b8862 0x4bc5fd4c3d885e 0x2f9e5f381e4987f) (w 0x2cba620c6f10fb5 0xbdc5654c438862 0x16b42d584389597 0x311619b84128b57)) (q (w 0x1b5c1c486730d65 0x1e7c3af87ef07fe 0x2e8c26c85c10f4e 0x1c7c39682aa9747) (w 0x31260a88c32988f 0x200a5d1c5fb1745 0x2e3c41480a3043e 0x21bc0fb8a3b03f2)))) (q (q (q (w 0x2a0251dc1ff11ae 0x1b62029c0530eea 0x169c1e785c1146e 0x17bc01a827a8eeb) (w 0xe242014c4b8be2 0x154c0428bc8989b 0x149c4fe4c4f83fa 0x314e303843898a3)) (q (w 0x31562b585670871 0x308262bc6010bdd 0x1d7c6264c218c02 0x15cc2b88438989b) (w 0x31661d584128ae7 0x275e29784b313ad 0xffa62dc3ab0d71 0x1ecc2444c5d8792))) (q (q (w 0x31861e4840098bf 0x318e218846f165d 0x2752632c5f70bdd 0x141c2bf854d0876) (w 0x1b4c19f86528aff 0x1e7c3f787a11582 0x319e1ba8682867f 0x1ae2634c67d0d61)) (q (w 0x18ec3048661052a 0x31ae1e48a8a8c77 0x1b5a636ca590b09 0x1a3446f4ad595aa) (w 0x17ec5c54c6f91ae 0x223c46888df0042 0x137c3148ba49717 0x31ce34788ca98e3))))) (q (q (q (q (w 0x1664240853d1716 0x2e2e61188e10aae 0x238c5c585fb18dd 0x238461185f718e2) (w 0x1aca5c5c5990aae 0x16fc33d87a7189a 0xcbc19a822117aa 0x16ec33288cf05ee)) (q (w 0x137c27088e31006 0x223c468802109b2 0x31cc626cc2311ca 0x14f4611856f1052) (w 0x31be24085570b32 0x199e322832f0ccd 0x2e2e5c58c6f11c1 0x30f2637c3c91745))) (q (q (w 0x1a444654c7188da 0x2e2c63bc8d718eb 0x239435d862d11d2 0x16042bf85849717) (w 0x194c3e48a9714ae 0x166424084df0c52 0x31e663988de8aff 0x308c2bf88e30bf6)) (q (w 0x160263dc5f711c2 0x1fb43b78a570a36 0xcfc36985e30b7a 0x137c314857f148e) (w 0x15fe29e85990902 0x197c1d6864517a9 0x313426c8829117a 0x308c44788d10042)))) (q (q (q (w 0x23a42cc88e10902 0x1dbc31384288043 0x166424085610aba 0x100c56586168853) (w 0x1e9c3ce875f0ff2 0x22f433388028edf 0x1dbc2e084d909c2 0x19b4605886f0422)) (q (w 0x312c5ea88cf0b8e 0x10a441483ad0756 0x166424088df0042 0x1ae41c4867b0a7a) (w 0x1ac4339857f11c6 0x239447088e918f6 0x8663b8c731846 0x82214c3c117c5))) (q (q (w 0x18b44728b8b0d76 0x17e421384888043 0x15fe09a81e4884f 0x2f7a333c1ad03b1) (w 0x2fe2010c8e50042 0x172c610476f89be 0x234639786ea911f 0x2c4523c22703f1)) (q (w 0x18f631e84389597 0x7ea5c5c44b0bdd 0x200c5c280b1171e 0x82c10f886f1476) (w 0x2c40fc480383fe 0x200e29e880290df 0x154a51dc6810d69 0x17d24fdc44d13f6)))))) (q (q (q (q (q (w 0x2e2c3018553183a 0x2fe44714b858896 0x13525efc5f70bf6 0x112c53489fb1562) (w 0x2f8e3d186569563 0x112c558810f0aa5 0x110c60c4ab195ea 0x1842694c1d8862)) (q (w 0x2e3c28385549847 0x135423d80630b02 0xc4c3784b8f899e 0xd4c50e4c4d861a) (w 0x31ee23d84d298e7 0xea463ec02d04f5 0x13645ef86b30be6 0x11ec2258bd309ae))) (q (q (w 0x17dc17b865497bf 0x31e263fc6b3081a 0xf244678c3717be 0x1b1c36288cd11b2) (w 0x1f6c2134bdf8c52 0x239a213c6f10f6a 0x1e743fc8a5717be 0x19cc36c87a11582)) (q (w 0x18a43cf87ef0da6 0x8446a8c7711c2 0x1f642fc4bdf91d2 0x19ec5ea47d98ed6) (w 0x1ad420782cd0532 0x15bc1d5841318b6 0x200c4268829119e 0x8446a8c7511ae)))) (q (q (q (w 0x2d72426c1ff11ce 0x21342df48cf8756 0x238c472862d17be 0x21362578b228c5b) (w 0x18b647286bb0c59 0x30dc5d284d917a5 0x1fbc36986d90d2e 0x1e743cf8a570ff2)) (q (w 0x2f3c4fc4ba58c52 0x2f4c5c7856d0f26 0x200c26c88291562 0x112c5d285bf0b7a) (w 0x238c01088d511ba 0x1a1c46f48038d2a 0x23644708a131006 0x1b1c36286c3119a))) (q (q (w 0x1aec31688e511d2 0x19bc5c2462d91ca 0x23542ab8c7715ea 0x160a401c8e70042) (w 0x200c63c482997f6 0x233662085f89007 0x1b4c1b085210fb1 0x200c47243618db2)) (q (w 0x197a316c8db0c5a 0x13bc2fd8a690962 0x234c62a8c791007 0x31dc01088d511ba) (w 0x123426748d38c5a 0x23762778afe91b3 0x2edc57a866d1715 0x181c45e48df8bf6))))) (q (q (q (q (w 0x31e2470c43909e6 0x239431688d311be 0x2c9a010c02111aa 0x14542a844f389e6) (w 0x860108c768c5b 0x239a469c10d1451 0xa5433240218042 0x29a445a84d491bf)) (q (w 0x236c01048b58896 0x10bc21a85748043 0x238e03381f891b7 0xd9c1a648e789ae) (w 0x2ac611484109427 0x170a57fc4af1659 0x17ec5c54b278f46 0x2e1606d8048965b))) (q (q (w 0x30a25c7c44f09ad 0x8601088e90b32 0x2bd2474c5270a31 0x2e962258553021e) (w 0x27e62f7847313f1 0x2f3e30183ad0d71 0x9ea222c44518ad 0x1e8c32c4bd3851a)) (q (w 0x2f7e27685b917ab 0x309a010cc110041 0x29741dd4c1193da 0x309e42a8b6294bb) (w 0x2cba614c5fb0bdd 0xea435c4c378d8a 0x315e02b80829883 0x1acc63ac5310d05)))) (q (q (q (w 0x13b45f185b898ef 0x31e61ba86b297c7 0x160a640c0b103f5 0x2ff436b4c838326) (w 0xc4087824697fb 0x31ae2cc8c6a990b 0x321e50b844b136d 0x2412644c1a114e5)) (q (w 0x1941244c8b873a 0x16645268c60991b 0x135c278849a991f 0x324e1e786d89923) (w 0x27fa64ac2a305e1 0x2ca422685530a4e 0x32260d18c88992f 0x2c6a64ccb9518c1))) (q (q (w 0xe746184c9b8de6 0x664377439d8ac6 0xd7436b4c9d832a 0x318264fc3d107fe) (w 0x1bb2515c3c91456 0xffa650c1970336 0x29ca1cac3c3072a 0x328e47d80150022)) (q (w 0x23f447f89eb1205 0xb41738bd2994b 0x329e28a8b7297a7 0x3192651c00b1945) (w 0x1b0c4814c658b8e 0x2ae05582f29953 0x323a655c32905e1 0x16f2656c223060a))))))) (q (q (q (q (q (q (w 0xbc2636c19d18da 0x1b144814caf863a 0x2e426b4cb191ee 0x2c2c13e82f49967) (w 0x32a665488fe9617 0x2bce1798af305e9 0x241a1a5c34b0ce1 0xad265ac9030d76)) (q (w 0xca41794cb78d82 0x32ee06084d49973 0x126a5e6c5271799 0x29642c04cbd895a) (w 0x6bc5394cbf8b7e 0x2a642634cc18366 0x328e47d8ca29533 0x287a661c3a70825))) (q (q (w 0xf8c2074a1f8656 0xf9c1f18ca2998b 0x77408381e0998f 0xa7c23b8b709993) (w 0xa4c13e4ccb81e6 0x333e2d3884e999b 0x154a351c6a30da5 0x104a668c1fb005e)) (q (w 0xf646514cd3845e 0x64c5634cd587b6 0xe841d38ca299af 0x336e0c781e699b3) (w 0x2c6266ec2191091 0x337e1e78ac71606 0x338622680ad09a9 0x338e2a68c850aa5)))) (q (q (q (w 0x2c4239cc73905c5 0x7f2588cb1b054e 0x154a672c14f0362 0x23a62268b2911d2) (w 0x1352125c10d0495 0x339e59a8cbd997a 0x2bca674c4090479 0x154a675c2f500ca)) (q (w 0x2cd4628c4d518a2 0x1b52676c44d1652 0x53c54a4cef8c5e 0x33c62338454952b) (w 0x3182679c5550aa2 0xbd264dc3171936 0x2cd267ac249048e 0x33b267bc41f0842))) (q (q (w 0x33a2676c0c102a2 0x1a4585417782ee 0x33a626a84d30896 0x22b2473c0b711cd) (w 0x9ea67cc151029e 0x9ee2f785f50526 0xeea67dc221106d 0x1d2c1db4cfd8e96)) (q (w 0x1ee63dc861a8e97 0x209a67fc14f03ed 0x17d2680c835029e 0x16bc0ee4d038896) (w 0x3416225827a8b5f 0x7ec0da81510f35 0x9b45744d0783f2 0x1e8c2e2426d84e6))))) (q (q (q (q (w 0x169c66f42739636 0x342618488068b8b 0x17dc3398bd10ca9 0x26aa5e8c6b90d6a) (w 0x12cc2824d0b9576 0x176c5c5899a9a1b 0xc1c5e54d0f8bb2 0x2c746288b729a23)) (q (w 0x123c2694c518896 0x10742e88ae89a27 0x345e22585f29a2b 0x346623984690aa5) (w 0x2d141b68405075d 0xbc67844058d6a 0x17d2678c5550aa2 0x154268dc02d005e))) (q (q (w 0x3c0aa4115822a 0x136463d4155800e 0x34762fd85f098f7 0xeda68fc26905bd) (w 0x7ea690c3450796 0x188c24d4d23810a 0x18f655e863c8c47 0x71a692c1a303f1)) (q (w 0x1ffa08cc1910232 0x2032693c093013e 0x349e6938879011e 0x170a694c4e30cb1) (w 0x202254cc4df1532 0x16fa695c875041e 0x1a444bb4d2d8b4e 0x137c2634d2f91ee)))) (q (q (q (w 0x24a404f88749a63 0x206c19289369a67 0x44005879a9a6b 0xc640054d37934e) (w 0x9241764d39863e 0x91c13380110016 0x226269dc0110016 0x34f648b80110016)) (q (w 0x7ea69dc2671a75 0x2a1269fc1490176 0x1f742634d418362 0x17c5f84d438b0a) (w 0x34f25f8c2f105da 0x1b1c1a74d3d802a 0x5469d434f877e 0x162429485189a77))) (q (q (w 0x2c00887788b13 0x351644080151102 0x2c00880151139 0x2ec44e492f925e) (w 0x352625a8ae29a8f 0x9626a5c6610cca 0x351a6a6c0b50176 0x172c2f84d47816a)) (q (w 0xa5414782ec9a9f 0x354e1158bf29aa3 0x25ba6aac04302f9 0x21a26abc4e109da) (w 0x23126acc5990b36 0x158c41b4d5b8902 0x2a5c2634d5d932a 0x2ec147827c9abf)))))) (q (q (q (q (q (w 0x247a6b0c2f105da 0x17226b1c9230d76 0x13126b2c6f10f5e 0x68467f4d678902) (w 0x33ce28a8cf29ad3 0x6267fc1af19fd 0x35ae05d80af016a 0x160421d8bed0f25)) (q (w 0xe8c1d4800a97db 0x2e943578b8a9adb 0x35c62f586b09adf 0x356442d85a7132d) (w 0xefc086834e9ab3 0x1d463f787509ae7 0x103a6bac0931009 0x17dc2f84d7787b2))) (q (q (w 0x35ee14b817a9af3 0x35e26bec03103f5 0xea42094d798b8e 0x360631488849aff) (w 0x1b2c36385cf0be1 0xac01882f29b07 0x140421785029b0b 0x140e21a84fe8a03)) (q (w 0xad26c3c4df0b81 0x96c6a882f300c2 0x5f2147c295051e 0x7401e4d51808e) (w 0x3542e184c908c6 0x182446f403d89c2 0x1b841b686b291bf 0x12042c24d898cfe)))) (q (q (q (w 0x363627d84389b17 0xeea6c7c5fb1105 0x27bc3a482e100a2 0xa9c30c4d91854e) (w 0x36562cc887c9b27 0x6fa6cbc6030be1 0x9841fa4d9980ce 0xfbc37043f387e6)) (q (w 0xd467143f58b62 0x184623786108dc3 0x91a6cdc2c705d9 0x27020d8c1b1036a) (w 0x44c2a84d9d8902 0x15342348ba89b3f 0x368e03082ec9b43 0x36961f383e31a89))) (q (q (w 0xbca674c0b919d1 0xcb46a24da39b46 0x1a3c6c74da78666 0x35126c7c8711506) (w 0x18f26d4c3a90746 0x1ae46a586b30a62 0xa6414982f28c7b 0x36b60a78cf49b57)) (q (w 0x15fa6d7c6091a95 0x543d842018402 0xe8c4cf8d6d0022 0x11ac024457f8752) (w 0x84411187fe9b63 0xccc1968ca29b67 0x240426f88f29b6b 0xcac1988ca29b6f))))) (q (q (q (q (w 0x36ee09381849b73 0x16ba6dec09f11e5 0x52453945af834e 0x10942e74dbf828a) (w 0x32162118c848b9f 0x16225e6c5471799 0x177432745898226 0x2efe2ed8bbe8c9f)) (q (w 0x2132695cdb31a55 0x108c57f484d8842 0x1f9e00a87e695ff 0x30e26a9c1491aa5) (w 0x15ac61d4c3988da 0x34561228d149877 0x2b7a506c00d1419 0x175c3ec4adf8836))) (q (q (w 0x33a60038ce88fb3 0x36ba1fac26307e9 0x1c59b4daf84b6 0x2d961318b64966f) (w 0x9b264bc00d192d 0x1c065426d847e 0x99c3f340c98192 0x1f9e2b58c1c8197)) (q (w 0x2cda60ec6bf186d 0x8841ce4b37845e 0x30de0608ce6873b 0x282326c2cb0c99) (w 0x21a2050c6e90e06 0x245c69e4703840a 0x30160158c0499cf 0x173a69ec68d1231)))) (q (q (q (w 0x31e42074db38c3e 0x2e4c2294dc18746 0x2f62229c9eb0b96 0x17ac66649eb800e) (w 0x13b44024b93806a 0x29242df4bd9845e 0x25d4270881e9b87 0x368c16582b49b8b)) (q (w 0x10bc5714dc785da 0x21643ba89869b93 0x176c2ee86609b97 0x183e6e4860e9b9b) (w 0x1e7c6e4c7ef1631 0x374631486189b9f 0x2fc26e9c21510a5 0xb4c2084dd580ca))) (q (q (w 0x2e361148b8c9baf 0x17ca615cc2b0911 0x173c2f74dd98876 0x33161148cc49bb7) (w 0x377605f80b90ef1 0x103a6efcda5081d 0x5467a4de183fe 0x99c69c80111bc7)) (q (w 0x1eaa69cc319063e 0x26ac0058011002a 0x379e3148be29bcb 0x18726f4c4810b0d) (w 0x12f445e4deb8902 0x166449d44bd8cbe 0x37be4a386d69bdb 0x23da6f8c4770095))))))))) (q (q (q (q (q (q (q (q (w 0x1f4426a4df38d8a 0xf6469d47d185e6 0x1b1448f4df587b6 0x37e62cc8df79226) (w 0x269c6fdc0151a6d 0x4400a824c9bfb 0x91a6ffc5d90016 0x99c0088e01802a)) (q (w 0x1a0e29586829c07 0x381640d84e312e1 0x381e433859d1329 0x38261d4831f0819) (w 0x1bba5c7c0bf171d 0x361a705c18b0312 0x4cc3774dcf9b9e 0x38363f78bfc8267))) (q (q (w 0x383e58c87b71635 0x2c6a708c33f1b0d 0x2c8a709c5c10f46 0x15442aa8a8f08ce) (w 0x183e3078d4a88cf 0x222470ac6c31109 0x1acc63a86b89c2f 0x1aca63ac3a90c06)) (q (w 0x64c6a14e198752 0xe8c6ff4e1b8902 0x340270cc6b31c32 0x1f42680c53d02a2) (w 0x5441347d18182 0x20ec005883b0022 0x4400587b09077 0x92270ec99f002a)))) (q (q (q (w 0x229270fc0150016 0x25a400a80110016 0x388e199840c9c43 0x26d6481868f1369) (w 0x26d2712c18d10b5 0x1acc2fd8e278d76 0xa9c3dc8a1a9c53 0x38ae2fd8c4a8f73)) (q (w 0x177c33b867f1bf5 0x10341968e231c52 0x34de35d8d369c47 0x1a546858e29802a) (w 0xf9671183e507d2 0x388c30486db0d65 0x19dc35943e587ca 0x28061538a008db7))) (q (q (w 0x1fc2711c19d1c49 0x190c7144e258902 0xf941d483a30bba 0xe8c1d48d369c53) (w 0x1aec4d34d3787ca 0xe8c69b80151c5b 0x368a1f2c3e50752 0x38be12b8d3784fa)) (q (w 0x20d2718c09312e1 0xef2719c141026a 0xa9c47f47458e8a 0x17ec4da4e3591d6) (w 0xf9435d832d0cc2 0x8543fd43e59c52 0x1a2c4814e298432 0x343704e379392))))) (q (q (q (q (w 0xad417846e1800e 0x212271cc007005a 0x214271dc193033a 0x4dc47a4e3d831e) (w 0x283a09bce331056 0x62719c2e11412 0x2c3c44e3f8022 0x39064cd8011002a)) (q (w 0x29461708a51098d 0x1cda721c08f1c65 0x83c7214e459b86 0x13dc3324e47854e) (w 0x361c04f89f49c93 0x392e117841093eb 0x1002726c5311445 0x8241ff4e4f860e))) (q (q (w 0x1541554e51871e 0x1222155c3b70772 0x3102142c5e5050a 0xe940a945e58c06) (w 0x2aca729c00f000e 0x1f42da4ab3813e 0x2aba72ac1db03ae 0x1f6a72bc305011e)) (q (w 0xd641a485f90e7e 0x1f6e34889828e7f 0x39662ef85db0d61 0x396e58b89d31269) (w 0x286c47f82711361 0xff4499427185c6 0x2e541fe4e5d9382 0x397e3148d92972b)))) (q (q (q (w 0x32aa730c3250821 0xcac2084e63815e 0x399e52e85849ccb 0x39a616b82d101dd) (w 0x39ae0ce808f03cd 0x1daa736c2a71c85 0xf444604e6f8b3e 0x34fc0d18a4287a3)) (q (w 0x168c2cf876c9183 0x2e1e2af8b869ce3 0xb7a737c5a31cdd 0x1eb42e4474b8e96) (w 0x194c23085c29ce7 0x1a8c2de4e7589d2 0x167c26f8b128d47 0x2c6c73a85990b46))) (q (q (w 0x1fbc5608a491632 0x10043ab875b0eba 0x6845424b138c52 0x2b60568ac4950b) (w 0x18da562c0af03f1 0x1b144bb46378952 0x39e62cc85c09cef 0x312a73dc0b905e1)) (q (w 0x68c5734e7d851a 0x1fd43508dc295cf 0x30c26e1c6d715aa 0x30c66e1869b0d32) (w 0x1aca0ccc1990dc5 0x9dc6cb4dc38bf6 0x28bc1658d4a9b2f 0x17844c08aa51cff)))))) (q (q (q (q (q (w 0x3a0e17b83fc9d03 0x2602155c72d0555 0xffc5d187571b92 0x1a3c4be82110b32) (w 0x1cb61e488f5142e 0xdfc1bd87df13cd 0x25fc0ce872d0422 0x23d436286c312ee)) (q (w 0x260c43d892b0792 0x89451f472d9222 0x2c923efc187167a 0x2dd42e0847b09b2) (w 0xee43a787951492 0x1f7e4bb85990fbe 0x7f251fcba31301 0xc5c6944b25830e))) (q (q (w 0x20d454288589a53 0x203c521821d042e 0x7fc05780bb016a 0x3a160328a429b93) (w 0x292450b8d87147d 0xaaa743c3ff0eba 0x1bdc3f7871f1632 0x1e9c3cf830d06f6)) (q (w 0x260426f8d87191e 0xf2445389791746 0xaae1c5838d0b32 0x42c1788d851d09) (w 0x3616347897c8e3f 0x2c6451f4e8591ea 0x18542c24a3f8b32 0x28fc50b4e898db2)))) (q (q (q (w 0xf241ff87570fde 0xdec3ef4e8b92ee 0xe3c41a82ab12c6 0xb6c47a8e8b130a) (w 0x1b144bb892b0792 0x3a2e74286c312fe 0x85c41a88c110b1 0x7ec0fc810b043a)) (q (w 0x2e5210bcdc903fe 0x87631483c90b32 0xde452181a307e5 0x19ec41a81651a7e) (w 0xe244c2838f17a2 0x26044548629043a 0x203c194831b0642 0x42c38f82f7042e))) (q (q (w 0x7fc6e481fb03f2 0x1b0c4bb897f1d16 0xf2436888f50d8a 0x85e39689111256) (w 0x260a10ec7df12c5 0xf9c4544217842e 0x10441d08d3886f3 0x4dc042823316ba)) (q (w 0xfce4bd89e7141e 0x32521a3c3470779 0x1c7e0f383bb010a 0x104c1f383a71151) (w 0xe845ae47df8822 0x8cc3ef88c187c6 0x26163ce8d868fbf 0x129422e85250fb1))))) (q (q (q (q (w 0x1b642e081c70dae 0x383a521c5a70b7e 0xc944c0880f09da 0x1c7a5cac2f7064e) (w 0x25f238fc71d0dee 0x155c4c08673176e 0x2c6436b8a170d1e 0x1c7c3d387f70b7e)) (q (w 0x67447a8599172a 0x22c46bf83788e3f 0x1c7c4bf4b958822 0x1c7e36186c512ee) (w 0x189c3148bc51301 0x1a2c347836112fa 0x11fc22e84d9142e 0x16645ba85bf0b82))) (q (q (w 0x1e7447a89791282 0x1c5c38a8a9b0fde 0xf3c42c83f317a3 0x25fc0ce871f0782) (w 0x244436286c312ee 0x22a21f9c87b042e 0x1f7c460831f0632 0xde61f183788e3f)) (q (w 0x20d21f9c3f31305 0x82c3efc8590e3e 0x29840f54c95840a 0x21ea6e4c3bb14c3) (w 0xfce1f98217192a 0x1ad2707c6c312fd 0x155c745c67b0746 0x25fc3148be3142e)))) (q (q (q (w 0xc9440782f70d86 0x260418f83191152 0x39e2746c217064e 0xe8c6624e7989da) (w 0x3a3674689829d1f 0x3044b184e11c35 0x18a46e54e1b810a 0x386c1788e8109da)) (q (w 0x1b14361897712fe 0x1a3c3ed85a712fa 0x8a44078859142e 0x244436888f5045e) (w 0x372e74683f3042e 0x1fb42638b1915c1 0x16143c98a570efe 0x21406089630902))) (q (q (w 0x2cf416a8b090b3a 0xa3c1bc88a910b2 0x1b14361897712fe 0x22c44c183c11222) (w 0x372c570c4110826 0x372e1f982171d1a 0x203c460821910b1 0xc7c18c88a9064a)) (q (w 0x386c10f88349c37 0x85c192880f1b96 0xfcc6e581ff15c2 0x4fc3714217842e) (w 0x15cc4a4843887e7 0x372e04d86e295c3 0x92a155c2ab1d0d 0x34fc0fb81f9016a))))))) (q (q (q (q (q (q (w 0xf2415588f49c37 0x1b144bb821d0b32 0x23d450b868f12fa 0x24ac1e4834305b6) (w 0x25dc51f8e0e843b 0x285c347897d0d8a 0xe3c60787570fde 0xf2447a821d106a)) (q (w 0x1b1459e421d9256 0x244410e82168557 0x68c125421d8e5a 0x2bc70d8d3f03f6) (w 0x88c42c8835101e 0x85c4a1821b0442 0x8740ff872d1256 0x11743b1421d9306))) (q (q (w 0x13c29280f7003e 0x16fc2e086d7094e 0x7240e381e703ca 0x1c4437a8a490fda) (w 0x169c1dc874f0e92 0x279a027c3cf031a 0x25fc4bb819d17a2 0x30d2253c6c30d8a)) (q (w 0x129a396c19d0b32 0x13c42c871f026e 0x244410b8343192a 0x8744a08979114e) (w 0x22a2253c98310f6 0x103c18f831906ca 0x67473b471f8822 0xc7c6bf8a168ec7)))) (q (q (q (w 0x85c114871f06f2 0x285a51fc4a7043a 0xd9c1fb831918b2 0x85c368822d0e3e) (w 0x2a4a5e8c4a7043a 0x290a64ac36706ca 0x29243f681c7023a 0x4763a787490e22)) (q (w 0x1b144bb8b3d0fc2 0x23d44a085a70d16 0x21641e782170686 0x28fc5e888351222) (w 0x1f7a51fc8f50fb6 0x2bc407821f0432 0xd34086811103e6 0x28fc0ff871f06ce))) (q (q (w 0x85e10b821d094e 0x85e10b86bb130d 0x333210ec79116bd 0x166c64144a7805a) (w 0x85e10b89828e3f 0xee23efc6bb1305 0x290e1ff8a3f86f6 0x27664ec8d0d09a5)) (q (w 0x11025afc22d1985 0x1c745e344419776 0x2f4626c8bc49777 0x343616f8381076d) (w 0x18f435c853116c9 0x26045528a2f1b86 0x18f64be894312f6 0x1f6a70dc2a71c1d))))) (q (q (q (q (w 0x343273bc8f50d86 0x1d2a740c9ef0e92 0x1d541fe837b06fa 0xeba3a5c3c91d02) (w 0x12d413084fb15c2 0x28bc6d78d4b0cca 0x18f44c08aa5101e 0x1d2c17b8307060a)) (q (w 0x1f6c73b897f054e 0x25ec50b8d850bc2 0x235c47a89111286 0x24ae4958987042e) (w 0x198c55e84b90871 0x297c3b183ba95c3 0xeac31e47638e66 0x17245138e5f106a))) (q (q (w 0x1d3c3d787cf0dea 0x37241db8c9d0e9a 0xbdc13783850702 0x25043b182e105ca) (w 0x18f63478987114e 0x36164c08aa51c91 0x121e3d68769090d 0x2c642e484a10b32)) (q (w 0x1f3c3f68e5f0c36 0x57c1db874d0e92 0x361431482fd0606 0x229c4bc894105ee) (w 0x121c2e4476992c6 0x364c30d84ab0b32 0x1fb431782c30db2 0xd442748c2a8587)))) (q (q (q (w 0x22a43148b1b0caa 0xcdc198832b1302 0x1952243c8a712f2 0x36143148e5f1af2) (w 0x1d343e782c3090e 0xb7c686826904d6 0x1a3c4be89630d2a 0x1da43b18e810f92)) (q (w 0x26404f808f101e 0x1b0c4bf863d012a 0x24444c3821711ae 0xb0e47a868f1256) (w 0xef20cac1950331 0x9ac375819514c2 0x66613783850702 0x1bd451388cf1069))) (q (q (w 0x25040cc82e50e6e 0x23d446b88a712f2 0x21641e583cd0782 0x1d141c34199879e) (w 0x4dc375815f032a 0x36141c483ab0606 0x250416f82f70816 0x12ae47a88a712f2)) (q (w 0x1f3c2438e5f1b09 0x17241de874d1582 0xb74375872f032a 0x25e44a0838104d6) (w 0x2643478695114e 0x23c407809f12c6 0x260419b8d8485bb 0x1bb464e8346890f)))))) (q (q (q (q (q (w 0x397c2e487ad0f5e 0x1ccc52f8b0f090e 0x203c11a82dd0956 0x26404f808f12c6) (w 0x1b0c4bf8199012a 0xf3c1e683cb10b2 0x250434782c30782 0x85c46b88f5114e)) (q (w 0x386c4958911130e 0x260c10b88d71222 0xfca04ac87b142e 0x8a415540998276) (w 0xaae1d1840e8333 0xccc19683791152 0x166458c8981172a 0x3a02161c977167a))) (q (q (w 0xb0c5ca87ed05ee 0x6644bf86c5167a 0x87c70942c391ea 0x77440784ed0b26) (w 0xcb4167832b1302 0xeac1d488351152 0x103c42c82f70746 0xb0c1e083cf0822)) (q (w 0x664361897f054e 0x85c46b8911030e 0x285c4c3892b012a 0x4762d3811c8333) (w 0xf3c08e8ac71c1d 0x8a41168859106a 0x1b5a08ec94103fe 0x386462542c38b32)))) (q (q (q (w 0x2a945178333065a 0x2c6433986271302 0xb764be86d70db2 0x2e5404282f705c1) (w 0x169c4bb88591682 0x1b0c4bf82dd0b32 0x1d343a487350fda 0x23d434788d70776)) (q (w 0x25da16ec8d71c36 0x2145248b411cf2 0x87c58d8b110fa6 0x1b0c40784ed12fe) (w 0x22a4196832b1302 0xe8c1d583a9106a 0x1044207885905ee 0x47416e83c1079e))) (q (q (w 0x85c46b89110332 0x1a544958095130e 0x189c5174095942e 0x1f7c04a8982823b) (w 0x195422f8488812b 0x66615d82bf0cae 0x2b8210bc13710f5 0x120473342bf8a5e)) (q (w 0xb861128a3c85bb 0x2f021a3ce890775 0x1e342b243798902 0x2c4c30d43f38e46) (w 0x1fe415386291b22 0xf2418384010eaa 0x19943228c5288bf 0x13e46c644878cc6))))) (q (q (q (q (w 0xeda2b2c4870957 0xd6431a863d854e 0x129429087d904a2 0x1d243f786d90dae) (w 0x31ac3aa875708ba 0x16641e48401191e 0xedc07f8c7284a3 0x1ec07740ff8776)) (q (w 0x148604984c6894b 0x199231ac7c50c71 0x283a31cc5fd09f6 0x1e2c2844645813e) (w 0x1d162408b0c8e5f 0x1d8e1538d1f0be1 0x1da61538cfd1435 0x1e362cc8b491cd5))) (q (q (w 0x1eb64e685991329 0x1ebe0f48a0905c9 0x2e6a3e2c0bf05e5 0x150e5bc85bf0a86) (w 0x150c29f854117cd 0xb541668a2e8a83 0x1f7e06e8caa8a87 0x1221b5c36b0d69)) (q (w 0x137c40c447788ee 0x2d2a407cd57101a 0x180c2f94859831e 0x1a4434688fc914f) (w 0x166427089649153 0xbc2467c5bf0b86 0x21c246bc2ad0636 0x322c41548f59b7a)))) (q (q (q (w 0xe4c417491195ee 0x9a46ec439395ee 0x4dc09c88229257 0x27c0f441398a7a) (w 0x99c0088e1e9283 0x19fc1d286b492c7 0x2b241be82e292f3 0x21624bec75f14ea)) (q (w 0x2db438c48598b36 0x28261838bac9303 0x298649480931011 0x2a9650487a31b0d) (w 0x4b608385390259 0x14e626f8bd51b0d 0x2042570c48116e9 0x13fa57bc81f0b32))) (q (q (w 0x2c3661286630966 0x2642589cd951119 0x281a59ec863031e 0x336a5a5cd871496) (w 0x6742a0421d843a 0x241c2708cac8a83 0x64c42b4b79900a 0x1a2c4334b9592ca)) (q (w 0x1bf401e4b9b909e 0x1bf62fd86b8807b 0x2eb6212841f0bdd 0x39c2252c32f0949) (w 0x5471f4bd587a2 0x169c4324be78016 0x1c00481be9897 0x322e0ce88ea98a7)))))))) (q (q (q (q (q (q (q (w 0x3662655c07d03b1 0x1502656c4bf1992 0x2bec4df4cfd8b32 0xdf41bf8ab295f7) (w 0x1d541c287309a1b 0x347e38481428e63 0x1c5452f87551485 0x32b40ee4a438e2e)) (q (w 0x1ba4387819e995b 0x1ff2374c101033f 0x1ad2387c21b0446 0x5f26abc3a50cf6) (w 0x7ca6bcc52f0a6e 0x25ba0f9c1490152 0x361a6c2c96d0c52 0xe444b94d8d9496))) (q (q (w 0x29f44c34d9191e6 0x29f64548e84930f 0x4400580150f51 0x2df60d18b7c9b2b) (w 0x4400580150f49 0x198416a8d4a9b33 0x27042cc898e9b7b 0x376633d86b29b93)) (q (w 0x214a707c7dd1781 0xa9c5de4e13840a 0x386e16a8660977b 0x387e0cd84850b0d) (w 0x203271fc2c512c5 0x37fa72fc8791cd6 0x1a2c6f24e77865a 0x3a061d083a719b2)))) (q (q (q (w 0x336e2cd8a5319b5 0x3a164ca868b11ed 0x3a1e102820f0ff9 0x25b2746c2370821) (w 0x2232748c90f1436 0xa9c4dd47038e06 0x1a2c4e64e93923a 0x33743ff4e95920e)) (q (w 0x27c4394cdd9d0e 0x342448e4e97921e 0x25bc184880c9a13 0x1d463a886629d33) (w 0x3a6e475868b1241 0x1e3274ec7ed1631 0x88449a478d841e 0x82c4174e9f9082))) (q (q (w 0x8844114ea18422 0x1a2c4e24ea38422 0x1a3c41e4ea59202 0x2c4564ea79056) (w 0x2082754c0150022 0x2122755c20b040a 0x3aae7558823042a 0x25ca6ccc9a31b31)) (q (w 0x2482756c8330ac6 0x3aa24cac995033a 0x158c3fd4ea99316 0x170475684e1103a) (w 0xcac7254eaf8b7e 0x3ace4098be69d63 0x38a4410821f0ff9 0x20ec10a8d949c53))))) (q (q (q (q (w 0x211c2b189cc9d6b 0x16fc2cc8dc49d6f 0x166475b4eb98b86 0xcdc6cc4eb79d5e) (w 0x3adc75c4ebb8656 0xcc411a8d7e9d6f 0x83c10f88229d7b 0x1ffc10587fa9d7f)) (q (w 0x9cc4df4ec19d7e 0x1a344c64ec3938a 0x24c408497792ee 0x36144ba4ec592ca) (w 0x20cc10a88569d8f 0x20dc2cc88469d93 0x218a765caf7043e 0x2172766c841042a))) (q (q (w 0x3ad675a883b042a 0x3b3e4ba8d850db1 0x75c0ee85370255 0x16645a489e69da3) (w 0xcac196880e9693 0x342e68580ca9da7 0x3b5611a832b0815 0x3aa2622c2351889)) (q (w 0x259276bc3e707c6 0x307a5a4c90f1692 0x233c4084ed9846a 0x170c75c8dc51db7) (w 0x265c6ae88ce9d73 0x35767578eb715ee 0x2d264ba8ead1691 0x265a756c3e71da9)))) (q (q (q (w 0x198a76ac923033a 0xcdc45a8a690962 0x12cc2da44b189ee 0x287e11a8a1e9dbb) (w 0x23c408819d100d 0x15e276fc1e903ca 0xf9c3cc4ee1886a 0x25c4270881a9dc7)) (q (w 0x243c72f89649dcb 0x248c15389c09cbf 0x3ba626f89709dcf 0x17ba6fec3d91bf9) (w 0x13846af4eeb8bb6 0x14ac60c4d5f8f3a 0x154a776c44b15ea 0x2c7004eef8896))) (q (q (w 0x2592700c01104ce 0x79404f8e97033a 0x10844ff4ef183d2 0x3bce2258b1d13ff) (w 0xccc77ac5ff1a95 0xf0463f4ef784b6 0x1fbc3698b190ce6 0x31fe3d0879f1582)) (q (w 0x2cfa2dccbab0b71 0x2f9a5d5c0330a92 0x83c74388131182 0x8cc771840a9027) (w 0x23461e588d097cf 0x26f24ffc9ff09ad 0x1a3443d4e878c52 0x2f7e1848bde90f7)))))) (q (q (q (q (q (w 0x3be65b789e710b5 0x365277dc2371711 0x2c644c8485d90ba 0x3bf60d18a7e9b2b) (w 0x1b623bac6290ee9 0x7e2743c3cf1d0e 0x39a277fc0a3036a 0x19263258649096a)) (q (w 0x1042471c0a311c5 0x12a70dc32d1c36 0x12e07580ef08e2 0x7da238c3e7154d) (w 0x24c4b94aa78346 0x38c440d4e69903a 0x37c614f8df09c63 0x3772096c3770259))) (q (q (w 0xb6c72d4ddd8182 0x34060a58d009cb7 0x3aea740c3ab1d01 0x396460e4ebb8662) (w 0x2b9e1138ae6983b 0x2ada63ac25d18e9 0x10cc6314ab79b9a 0x174e2e98c2a98c7)) (q (w 0x395a31bc5d50c6d 0x175431a4c2b841a 0x13e102804e8c6b 0x57a0ccc24f0331) (w 0x98c243415f8486 0x121e1318564849f 0x28e22b2c25b1c5d 0x8a45a04e2f845a)))) (q (q (q (w 0x318e2368c629caf 0x121a15fcdcd057d 0x81442c4487865e 0x336e1028cda90b3) (w 0x140a780c4e1098d 0x132476345038862 0x195c2fb85ef0876 0xb2c4b14f038cb2)) (q (w 0x201c10f882c9e0b 0x3c2636388069e0f 0xa9c7498309102d 0x3c360c38bea9e17) (w 0x21a2787c3db1d61 0xf9c6f24f118326 0x37f61ed8dfc9e27 0x2c426b2c5d11ac9))) (q (q (w 0x64c4c64f1589c6 0x183c55b4f1790be 0x2ade2cc85be8c1f 0x205253cc3e714f1) (w 0x2fba78cc9b30612 0x13b457b4bef8876 0xf9c18c840c9e37 0x3c7e36689929e3b)) (q (w 0x9d278ac3091e29 0x1bec50e872b0006 0x17546c942438486 0xd5414182430ba2) (w 0x2ef41dd82e50576 0x2c3c39a82a71436 0x67438b871914be 0x9d60d583be8487))))) (q (q (q (q (w 0x362a141c31f0825 0xd562cd8d8714b2 0x2dbc42f45d18326 0x90c32245d59106) (w 0xfa4732472b813e 0x3c862408a509ccb 0xbc2791cd4d1a49 0xb240254f2580d2)) (q (w 0x3a8c43a4f2785e2 0x87c4044f299d42 0x351c1118d6a9e57 0x2424110882c9a8f) (w 0x3cbe10888889e5b 0x2dea798c05f0f35 0x30b41614b7b815e 0x2b9c3d24c2d8b32))) (q (q (w 0x33de67b8cf49e67 0x3cd60d781a50f51 0x196279bc75f140d 0x1a7c79b4b27964e) (w 0xc1c2e18b270f4e 0x19643798a068d3f 0x1bce183869d0d42 0x21d2795cf2b105d)) (q (w 0x8c40eb4e139c26 0x86c10888489e6f 0x84443c4e139c26 0x8444414f399252) (w 0x2bbc0bd4f3b9262 0x8443bc4aef82fe 0x11c0764f3d913a 0xda61b481de9e7f)))) (q (q (q (w 0x39323eec7dd1acd 0x1eaa726c6710d76 0x272a0d7c1af0366 0x8c40774f418d82) (w 0x308e0348c229e87 0x30c27a2c1df10c9 0x2e7a7a3c5990792 0x23742674b9f88f6)) (q (w 0xa1c15c8a1c9e93 0x8843fd4f4b86a6 0x8644044f4d8446 0x173a7a7c70f10a6) (w 0x1b1c4c14f518d92 0x23a600488e89307 0x135267bc0c119ed 0x29dc0084f5380c6))) (q (q (w 0x1afc4e54a779a72 0x108c20f854c9a73 0x3d5e1e788569eab 0x3d662ed85dd0cbd) (w 0x11527adc64f0cc5 0x3bac4fc445588d2 0x338c1268d0288d3 0x173a4fcc44b174a)) (q (w 0x1b246ed4eeb8d7a 0x1b9615186e49bb7 0x22d209cc139042d 0x3c5210bca69095e) (w 0x1640414f5d8126 0x2fce0a88bf28107 0x7da7afc14b16f5 0x53c3164f618b12))))))) (q (q (q (q (q (q (w 0x3d8e0a7879a8c5b 0x103a7b2c1491609 0x2b52109c2131446 0x1ae435883890ce6) (w 0x1ad451486709ecf 0x2aea7b4c6790a1a 0x3dae132825f075e 0x17c47b6c28d1b5d)) (q (w 0x3dc67158f6f8bf6 0x17ec34083af0d71 0xd327b9cbb71762 0x19c201cca290072) (w 0x252514c5290a6a 0x54466849839306 0x3dd6232854c99a3 0x2c6a7bbc317100d))) (q (q (w 0xe3c5ff4f7997c2 0x23fa7bec3171ef7 0xf3c74a4f7f8d16 0x24c7904f819736) (w 0x207c4ba89971dce 0x1f746c54f219382 0x3e0e1c988ec8fbb 0x23fc4278cdf1201)) (q (w 0x362c4cb4cdf920e 0x28a27c2c9c112ea 0x265a7c3c24b049a 0x36544c74f119e22) (w 0x2a6c7c285831b2b 0x371c3314f898fde 0x1e1c14387209f17 0x318464f82b90bae)))) (q (q (q (w 0xffc36b851d0a12 0xbc01585528baf 0x24ec3148d5a805f 0x214c49689331252) (w 0x4345144721926a 0x1b1c35885e71ed2 0x43629485510a9a 0x207a6adc19d0b05)) (q (w 0x1e446ad4f698122 0xd447104f8d93ce 0x15842ae831d0fb2 0xbdc1288c6b0042) (w 0x12e41c4866315aa 0x16d435a849f0966 0x18246d085290cd6 0xe744b98f6718de))) (q (q (w 0x259449488330792 0x1aec2c98967127a 0x29246ae42518ca2 0x1d5a7b3cc610eba) (w 0x3d9c1ff82f70ea2 0x1d4654883c91222 0x20fc7b3c3c90739 0x1d427c7c933137e)) (q (w 0x1a3c49847518d76 0x1d7c6308f9191da 0x3e4e24085810f2e 0x205c7cac4e1191d) (w 0x3e667c98f979266 0x263647b868f1319 0x12e433182f71f32 0x2ea428385290b6a))))) (q (q (q (q (w 0x1d447cccbdd0c0e 0x1b0c2c98f5916c2 0x8a41128251044e 0x1d460ff86bb0b6e) (w 0x1d4476ec5031db9 0x1d4635d85b7044e 0x1d540fb85071e19 0x9441ff814b1816)) (q (w 0x24a411183c91b22 0x1d442c98965101a 0x322434587aa84a3 0x7dc28a802f0346) (w 0x36460a58c0b03f6 0x189c3af8e830cc5 0xf242c086f90f2e 0x295c45784ca8df3))) (q (q (w 0x2fa41fe48af952e 0x2fa61e487550fda 0x2fa428389db115d 0x3a1424089110df2) (w 0x22be6c88f8f1522 0x1d442db859304a2 0x2bca128c6bb0d86 0x353479181fb190a)) (q (w 0x1f8a19cc2610672 0x198c19c83af0296 0x19ac2da86b50972 0x181c6d085150a52) (w 0x1b1c1288bdd0c12 0x3d645b087510b6e 0x19c2128c6c30d76 0x53c01c8a290426)))) (q (q (q (w 0x15342a88da10bce 0x2012109c6c70d76 0x286c0498e690d16 0x12042c0879714ea) (w 0x23fc34589be8673 0x1f8c19c8e848fc7 0x164c109850714da 0x1a3c6da42138d86)) (q (w 0x19ac35a83a31c82 0x841098bdd1b42 0x198c17b8333064e 0x16dc12884710c9e) (w 0x1aec7ac8b610ea2 0x22bc53642138d86 0xcdc7ad42518d86 0xa9c3a5433988e2))) (q (q (w 0x25b449488f3115f 0x1be624086f893b7 0x276c44e87b1115a 0x198c73182f70042) (w 0x1ad425c82b50712 0x14a433585b5090e 0x2f746d085070a2a 0x84c573833904a2)) (q (w 0x1b0c2c98f5916c2 0x334435d85b70d8e 0x53c7c342138ea2 0x140c2948ae70aa2) (w 0x334410984b30b6a 0x84e35d85b70ea2 0x2a5c52b8c171acd 0x7fc2e042518902)))))) (q (q (q (q (q (w 0x24ec11185c08ea3 0xbdc7908a9e93b7 0x276c238864f161a 0x3714128879d0ea2) (w 0x19442db8593103e 0x1d464cb89751382 0x2b9c668862d14c5 0x84c3a8822713b7)) (q (w 0x1aec2db86c70d86 0x2f74347896a8427 0x1d467ac88f314da 0x3d1c3cb8bbb1039) (w 0x2a44541819d1782 0x1c545f44b0d8902 0x205c0ce8391178e 0x221447f8933137e))) (q (q (w 0x1d447cc8e85161a 0xe462c98f5916c2 0x84c35d81ff0d86 0x2f742838da0961b) (w 0x25942c98b491f1a 0x2eee09a88f29693 0x1b1c43c88331692 0x1aec7ac8b610426)) (q (w 0x2f046c74b498d86 0x6745e34c178902 0x295c60b8885102e 0x3abc3d3879d0e3a) (w 0x1fac35a4c179d0a 0x3684294866b0b6a 0x1aec7ac8b6117ba 0x8cc5a48c170d86)))) (q (q (q (w 0x16dc2c981ff161a 0x3b747ac8b610426 0xe423f5c6c30d76 0x208a1c8cd2b1dba) (w 0x2c3643a888b1ece 0x1b0c35d82130721 0x2594723880c8723 0x38ca5a4c87912da)) (q (w 0x38747548d4d854e 0x364619982f71b4e 0x230420783a3182d 0x349c2388d9107c6) (w 0xbdc19380211692 0x23044098da69693 0x2d2460bc3331d82 0xe44238864f0cc6))) (q (q (w 0x84c2db85930fd6 0x1aec76e8f5916c2 0x383c78043918d86 0x265c40f84810122) (w 0xe4444689c112ea 0x84c36186bb0b26 0x241409a8e248723 0xf246188e85108a)) (q (w 0x1fae7c78b0d1522 0x26c647f868f1361 0xbdc4d88f931319 0x14a42da84b90cc6) (w 0x1fac5ee8da10a0e 0xe442db85930462 0x3d645b082130ea2 0x3b2586c6c30d76))))) (q (q (q (q (w 0x314c0df805f1be2 0xebc1b7836d1caa 0x19ac2da86b50976 0x18246d085150a52) (w 0x1b1c2c987eb17ba 0x84c3a883910b6e 0x1b0c35d8f5916c2 0xdfc48247eb961a)) (q (w 0x295c5488f4717d2 0x1f8c0ce8e251b16 0x2c363618a831d0a 0x24bc70e86f91d51) (w 0x121c35a8389074a 0x368428385290cd6 0x1fac5868bdd0c12 0x164c7ac8b610ea2))) (q (q (w 0x1aec1c882130d86 0x1d4639689648df3 0x434541872d1d09 0x14d42a88ba9025e) (w 0x12cc27d85b50a52 0xe4410986f909b2 0x84454846f98d76 0x24be10889328fd7)) (q (w 0x363a586c2111259 0x356c49647eb8fd6 0x1ccc4f78a9b17d2 0x846c7809f04e2) (w 0xe2433182f70652 0x19ac2da86b50972 0x2f746d085070a52 0x164c7ac8b610fd6)))) (q (q (q (w 0x3ce435d83910d86 0x1f725a4c2130df2 0x24bc58687dd833a 0x2ea421d810d1506) (w 0x16d429485350a9a 0x2d2426c84b309f6 0x1aec2c986f91e72 0x4361c882130d86)) (q (w 0x32c2598a290375 0x2c6ff8011184a 0x352c14e8339002a 0x8d46e688b10c9e) (w 0x1aec19b8a1f188a 0xca43f440cb8d86 0x14a401084d90b6a 0x1e742a886450b82))) (q (q (w 0x1e5c52b812f0e3a 0x12041088bc10fe2 0x27044ba89971276 0xe44065810d111a) (w 0x16dc36185930426 0x3d7c419410d8d76 0xffc73c838f101a 0x1fd4010875f1492)) (q (w 0xf24767845f0fee 0x25bc4b2892911e6 0x84e4b3893d12da 0x203c19cc2511771) (w 0x205c18b8f968723 0xe461c889331376 0x2644496880f1935 0xe461c8898f1022)))))))))) (q (q (q (q (q (q (w 0x137c6c382510f39 0x334445687a50f62 0x84c1c8822715ce 0x24a4111880c8427) (w 0x88c58c88188723 0x1ca44e944fb8792 0x24d444e8b1b0346 0x7fc3e487ed09f6)) (q (w 0x2044111892c89f7 0x334412884fa8df3 0x88c40b44fb83fe 0x203c37c84fb1266) (w 0x94474e44fb8722 0x1ec426f83c90df3 0x229445687a5113a 0x7fc66884fb15ce))) (q (q (w 0x1b0c2c9862d0426 0x84e35d810d0b6e 0xd4c1bf80fb1439 0x279c1dc8287061a) (w 0x1c7437b8c6107fe 0xf2476787f70ebe 0x25bc4b28929033a 0x24d227dc87912ce)) (q (w 0x1e5c1bf875f18ba 0x221c4808e251782 0x274e240833909be 0x2876314833f1d09) (w 0x274c4c884df1b0e 0x4bc5fd8f8893a7 0x137c6c38c350f3e 0x24cc4dd819d0792)))) (q (q (q (w 0x13ec4e98885131e 0x1be24e9c6c30d76 0xf24108888709be 0xf2c2f185d28df3) (w 0x2c6415c828908b6 0x2c6c3b7861b0d46 0x2b043e7879d0fda 0x18a43c98a570fba)) (q (w 0x24d444d8bc109be 0x178e24086f910ea 0x2212351cb0d10f9 0x1a8c2f186f9925e) (w 0x164c10989d31e72 0x2232109c10d0d86 0x88c108881f13b6 0x24ec26f833903fe))) (q (q (w 0x27044ba8997138e 0x16dc36185930426 0x2c42109c10d0d76 0x203c01080851d32) (w 0x68c57387291a4a 0x178e4b6896f114a 0x1f3e01080851e29 0x226e26f8f33101d)) (q (w 0x170419c8a1d1321 0x17dc33486b0925f 0x19641388f030fc6 0x205c01080850612) (w 0x68c57387291a4a 0x2b0449789bb0f62 0x1e743d08a75152e 0x178c44d85c10f4e))))) (q (q (q (q (w 0x1aec316822919a2 0x141c6ad49d38d86 0x4bc3ce855114ae 0xaaa4edc72d0b82) (w 0x179471082ab87c6 0x1a3c345896b12e6 0x203c50f823511e6 0x287643c896513b6)) (q (w 0x8425d832501dd 0x283c32285b5010a 0x1e5c2a8871d0a52 0x8d47128bc1025e) (w 0x136426f880f110e 0x16dc2c983390902 0x264426f892e961b 0x276a497c593161a))) (q (q (w 0x22144c789bb09be 0x164c4e98a1d125e 0x24be35d85b70d86 0x1b0c3168cd10bc5) (w 0x1141d38aa893a7 0x230450f8e2113b7 0x82c1078833101a 0x274e0ff89d310f2)) (q (w 0x20640a5821f1081 0x1e940d18ae703ee 0x2f8458c4a1d83fe 0x1f243f686571553) (w 0x1f3c4084b0d8c52 0x68c5738d250e52 0x33445868251115a 0x52c10f883e8f9f)))) (q (q (q (w 0x68c57381f7102e 0x226c50e87cf0f62 0x1b0c0ff862d19a2 0x2c4674084128f9f) (w 0x20644608a1f1d76 0x221c105820f1082 0x9445864b4983fe 0x2ee60ff8b4909be)) (q (w 0x3aa45f0ce811711 0x20dc40888c1143e 0x2ee443e820b041e 0x276c70e4bb983fe) (w 0x20fc40b88c1143e 0x2ee4442820b041e 0x24bc0ff89d30f9e 0x1aec2db86c30b26))) (q (q (w 0x29141848f208f9f 0x298c5738d25103e 0x1b0c35d862d19a2 0x2f84464492f8d8e) (w 0x211c40f88c1143e 0x24bc446820b041e 0x271c26f833903fe 0x1f3c4e08975132e)) (q (w 0x1b0c2c9810d0426 0x2262086c6bb0b6e 0x84e1138ae719a2 0x1f3e27082230671) (w 0x84e363862d0425 0x1a2c48c8bdd1241 0x24be47589170d1e 0x21cc108833909b2)))))) (q (q (w 0x24243e788070426 0x243c48985b70b26 0x1aec08686c31236 0xccc33142138d8e) (w 0x11c4460864f19ce 0x138419c81ff1e0e 0x84c06588071dba 0x243c48985b70b26)) (q (w 0x1aec08686c31236 0xfec48442138d8e 0x1fb45868b1b1632 0xce412881ff0f92) (w 0x248c109891d09be 0x434489890f1236 0x1b1c36186bb0b26 0x21b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3724363297651202400308792031746834140789555206),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,1425454),(18,127242025229758921382625287),(23,118761685377159),(27,3122240455364105195389349438561857214248787978),(28,869296994677686418),(30,533621244138844317888064325413173152849934),(37,435805674616520401644369838214),(39,309515235402071392051897032733),(41,454634856505781752285016908601761049657410),(65,774704908217745549),(74,14362820694),(76,117570471175457090184601610),(80,1582191371073917348503010435743750),(85,792729752825897095),(86,1040445877024596103),(97,62871780463815627174445190),(100,927837191354318991),(101,73451135867634433597350033),(127,6368924221690545855929420603539496),(130,544757696257681158551681302668),(134,73450397984372782437875906),(138,972895729025728659),(140,703177750965524787600633831443),(142,1121528813869989997),(150,134700644655253),(153,1012654900665982928595003260938),(155,117657944973335),(156,963857191876878359),(170,117657945956491),(175,2028404386284037923462673126735878),(187,8006720191238593806480),(202,117570471193471488694116358),(204,111234457600773039487164461),(207,1338782645162543749576811622776838),(215,9150427321111833264248),(216,8080547694432385982598),(220,981886983952629915),(221,64080595611984007657504902),(249,5903674260600472608903),(256,10551785325185745502233),(267,70730683838633239379574991),(270,264946977058585738679398146062),(289,5821316506247402456388216608251918),(291,873790146729820294),(292,873792345753075846),(293,873796744135131270),(294,124804368777350),(295,75264524556531677361733805),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(307,107214464712872),(310,2089335797133173826439968242941962),(312,91282533492991351870316558),(313,309519165923766793322409361440),(314,6936818042713054355595),(317,1040455772025503878),(318,126455112851590),(319,126455515504774),(321,869295894897696928),(322,1621361843598065703),(327,1053944579802652841),(333,109413823348873),(341,1121502422235349149),(345,1053944579064430763),(346,1053944578930204810),(351,8892326058356624605360),(353,1711436585662898236),(366,264946977058585754074440089626),(368,5866771765253798281270),(414,1080969475564880016),(415,874060931337305936670510252112),(419,63145348290970494991996903881989120026),(420,1378131176279400466),(421,9003105606938620502163),(422,102266662445202),(423,6936818043812565958802),(426,34156102417216046977228826),(432,63140865398122214537117884574230708290),(433,128150416794022560659816468),(436,66497856869826268782346380),(437,1121515066820567219),(444,104576031414278396255363103),(456,927847086018904097),(457,1116998270905163831),(458,11806208973589042167833),(462,544986136809275417),(488,123617277192009961460531234),(498,139104932995265),(505,2434136767347830231678982132613144),(506,76473561164692741804105885),(510,11806479192865622130736),(514,9187577545776375799960),(522,80273610948675),(523,12027736550504451858438),(531,2434178862145459580921602126446626),(532,1950162546862784544),(543,12322888955985366491143),(544,54837267154132689459542323985201561671),(546,1121523315976560841),(553,73450914556265487358607560),(554,1049465170840576134),(555,1035945575462789254),(559,2535581007247792619714919440703520),(563,8412710711340798935190),(564,9150666051479267909830),(568,1085473624679514269),(571,1049431081818857606),(579,9187564032778806075537),(580,13282196222757367775272),(589,1053962173263995018),(590,1053962173398212746),(594,72845455256526777952116878),(595,128108541042831),(597,8892357580805304238225),(600,596757829619378413292070903953),(606,9298244509318241714317),(633,1085485721589465289),(637,2810220604971443568850141143217908348451512352),(640,131955422773392),(641,117112015798416),(644,1522263958689046546),(647,118211795427475),(651,981902380739747986),(652,1089990970819895442),(656,12322785372643845857297),(668,4169432585602442068000),(672,3394610784961363705887),(673,1121528813870096557),(679,68916704763853643288092819),(690,69520392757271530147299462),(697,9187505488733100589209),(703,9187532497135450030186),(708,133055739748507),(724,2515266406971510306941989988876316),(725,8412710713539151020189),(727,76472638611294281631244428),(728,9335079443521531822237),(731,138553297944732),(732,34155401175202479317590030),(733,1085495067505336465),(738,37783101309035418944249882),(740,23757373539),(742,15705358563),(743,16242262243),(744,34156102417216048789192733),(745,297137347494716228791800496162),(746,708171221535739103332985470998),(747,34714232175997180533953662363984516299432581660690),(753,326709956341550200939531753431987925925947),(754,1121523315305357481),(764,1675405039931916340),(774,1080992019110232232),(775,623996742093032377854448730280),(776,1117024664621293736),(785,1022436975872401546),(790,1094493471136538771),(794,307042983687456028022492430370),(795,307042076882487431396084695084),(796,1085494517279621265),(797,9335174030111171870889),(798,11585037196439035723823),(802,86441553765684210439553055),(804,76171182140358783877128334),(805,1135039063399415980),(806,1080994218401956011),(807,1135037413930541228),(819,66499000473371151367766155),(826,9334975834338937225364),(833,1135041812513841332),(834,1135043461982617780),(841,1751966232590598198),(847,36574175403863942929702944),(849,981890282486972449),(850,124523824041323385426673696),(877,1139547611231748280),(879,58337054090517623562469515),(880,118761685573767),(881,14351864145614343323654),(882,1860080661596823626),(883,14499438098204019736582),(884,1683603422718953213516427619811334),(885,14315123789751604543522),(886,14942159955973048975366),(887,15089733908562725388294),(888,15089887040847405711394),(889,36574175408367542557073440),(890,3514655),(891,3547451),(892,1053947876525031457),(893,14499591230488700059682),(894,1121528813870317752),(895,3350793),(896,3350797),(897,1134993977985957921),(898,3481873),(899,3350805),(901,3449113),(902,3547417),(903,85771571175457),(904,3514653),(905,3547421),(906,3383583),(909,1121530462063755417),(910,3547423),(911,1558295504352665629),(912,5111761502069282085085689812615227),(913,14499591248083033849922),(914,1765477031472709686),(915,1837534625510637622),(916,788217906391629963),(917,2170470394864720200476963125854239),(918,37782289530698984778358806),(919,1837515932604981266),(920,11843057419692470886414),(922,3481903),(924,34155991687194967395319822),(925,3186995),(927,4427745545029807398930),(928,3187015),(929,3383607),(930,109411771653779054783848495),(932,3383611),(933,37781330205429361757511722),(936,4422075362674133422415923133014038),(937,80273610948709),(943,3547457),(944,14647165200672710262850),(945,747785909949320968928634470447),(946,3285347),(947,3285353),(948,32340979549718945017839630),(949,14942313105852063088706),(950,15052993570294320398402),(951,13577366650333239771215),(954,37783101309046964621672477),(956,711649014735487006),(957,3023183),(959,3481935),(960,3514703),(962,3187027),(964,1035908187906162790),(966,37782289566727782803955729),(967,2842945),(968,2842911),(970,3514715),(972,68915893012521213693763723),(973,133050705985670),(977,3023201),(978,1080944184179867760),(980,702641815480746012),(981,1116972981198831736),(982,1135043460169924701),(983,14206428078128464511811598),(984,1053922586415644778),(987,3121521),(988,32644945066125572801159182),(989,2974043),(992,3023151),(994,932341891634348167),(995,396360199998488593),(1000,74961997935707891241967775),(1004,36272091504896278249619508),(1005,16242098231),(1006,264946977058590268120166260767),(1007,8892271992068801568913),(1008,11585118278274758623261),(1009,16644915306),(1011,9187568539678377894089),(1012,1085489020191482032),(1013,9150670556176124723233),(1015,3416445),(1016,27808651491856696322809878),(1020,3383659),(1024,109411771653769707727052827),(1025,9187564043225576104141),(1031,131955220938833),(1033,58337017233056073467043871),(1043,684627416971264024),(1044,104580053358461655569883162),(1053,810742502202212376),(1061,34156139261156903793066016),(1062,1026942225639629000),(1066,1562766664964194318),(1068,409875946682949654),(1070,810742502202245148),(1078,163424407602926079720237907974),(1079,932333094467485841),(1085,117658348216350),(1095,9187573052624927908041),(1096,27808245686013319186735121),(1098,7121294494496553648182),(1100,837749804301860922),(1101,594273484403464446208553656399),(1102,864771402066083904),(1103,24181431311140196295327758),(1104,87971600752655),(1106,927821796849270862),(1107,1121523314097201318),(1108,1884247),(1110,981864992377716826),(1111,37782879758955350617096239),(1112,106115020226720),(1114,70730683825120790760251596),(1116,8634058125577939419334),(1118,9298244509318241714380),(1120,106115020071065),(1122,4612172457219889520669),(1124,1135006073687965820),(1126,297140974198442139580014854178),(1127,106393515834313753359548433),(1128,878975210514106519097813827618),(1129,102266997989527),(1131,842269349196734606),(1132,1058460275534569670),(1133,136354006221005),(1134,8892357580805304344770),(1135,1121528812326559913),(1136,5111783787106199801156788100366530),(1137,914318695957930123),(1139,932353985255563403),(1140,8929206034605582499975),(1146,927828388281180175),(1160,136349642924089),(1173,127558851551271),(1175,76171219020328988810100794),(1183,66196252509633430609363084),(1184,10551893420373096783894),(1187,3121499),(1188,9187573055923462799573),(1189,8117288055794293702795),(1201,1026919682631098536),(1211,126458468679770),(1212,1139547609419391129),(1214,1072075721095066102517565890574),(1216,1292595222710714416),(1217,1753174),(1218,1855545175058276384),(1219,16913186940),(1222,15436824666),(1226,9150566947541339070491),(1240,15705358442),(1242,1982694),(1243,2031846),(1255,1094495120471548102),(1256,13429788191944845393964),(1258,1504264403250921542),(1259,1026942225639678146),(1260,8855432564711244300430),(1262,11142049619144025038865),(1263,2629919),(1264,1445673074652561430),(1265,73752592536779443454320793),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,1292568830941724704),(1269,981886983818403975),(1270,8412692696941886718105),(1271,3383599),(1272,1585315452715278367),(1273,2892063),(1274,34155548960833047976206358),(1275,1080950781651853342),(1276,69823436044572409723961478),(1277,972895730972352647),(1278,1026940026280878283),(1279,8412692695292820635790),(1280,32644945066126123295170586),(1281,8412670175645416308881),(1282,68916594069877852527411339),(1283,11806425149669892284448),(1284,13577312604387052888111),(1285,1585329197147168785),(1286,8412683683694915035271),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,103916332540050),(1290,2031703),(1291,2031830),(1292,1884281),(1293,11142315338119512449038),(1294,594276204486558579124196999201),(1295,106114483200145),(1296,936862535705477259),(1297,1135043461982617785),(1298,132506722082992),(1299,1288059732078305294),(1300,1094498969097773234),(1301,37781330205425513064038426),(1302,37781330205429911647502367),(1303,1121528814205984944),(1304,1121523864993988761),(1305,19647258394216945615552526),(1306,932341891634380959),(1307,3121505),(1308,968361891486441614),(1309,1121515068766748853),(1310,5903674260600472125494),(1311,11584825526706659319834),(1312,932341340871843994),(1313,86742825904327642453377050),(1314,76168193357941247314985006),(1315,716158662750642318),(1316,3514721),(1317,2892097),(1318,176477790928928),(1319,1085473625417785504),(1320,24181431311148993462222862),(1321,157786093256736),(1322,3121473),(1323,3383643),(1324,2892123),(1325,76472675527300427052908684),(1326,1562782060006162458),(1327,3416379),(1328,7600923328665922953231),(1329,1134987379708313724),(1330,6862904954082770862138),(1331,76169447916704787734986908),(1332,1040449725382910154),(1333,130305081319584),(1334,16644685902),(1335,14362869824),(1336,14362591262),(1337,80273610948662),(1338,3547439),(1339,68915892971990466314748043),(1340,869290946961080477),(1341,1139516820342284448),(1342,1884374),(1343,932333094467485835),(1344,14315123807345938333762),(1345,16644292638),(1346,720663362091032723),(1347,842261101920067731),(1348,1139547611231617208),(1349,3394597262067920928800),(1350,788217356300238987),(1351,14430003350),(1352,16644571200),(1353,1085473625686343855),(1354,986406526632845459),(1355,3383631),(1356,4169360520861242884110),(1357,3416411),(1358,9298280537558256320614),(1359,9298028305192797995054),(1360,1139547611231748312),(1361,2744607),(1362,34156139315207796238442528),(1363,720663362091008139),(1364,940892766431206530451080183857),(1365,1134992872366907451),(1366,1089973374874558525),(1367,19647110820264355939139598),(1368,869298093987979421),(1369,23878056036510077672480790),(1370,571997214079711165617330774162),(1371,1585335794418778144),(1372,8486340030308973068315),(1373,16711983288),(1374,132505715417264),(1375,8855414550312466382990),(1376,3481969),(1377,131955691233424),(1378,788217906391629969),(1379,94905289007684416478355482),(1380,11806208971939372072977),(1381,932332544577454225),(1382,76171219020309195453202601),(1383,716158662750707862),(1384,968361341596418201),(1385,8080646800016091431062),(1386,37783211921949166198521888),(1387,3121515),(1388,720663362091008147),(1389,65289669010057027776749704),(1390,9298010295746184970396),(1391,30226318708694410943070226),(1392,12765709907790410670106),(1393,1135037413930401964),(1394,19647258443769736931311642),(1395,87421711687819),(1396,2028404384168011861222355525255174),(1397,11142315338119445266446),(1398,455615435328185125307208048783),(1399,455612715245090992391564951686),(1400,936862532081139847),(1401,8633913992245169733770),(1402,1040450275608510671),(1403,1135026962529230864),(1404,76171218835662161023672476),(1405,9150639005139001606187),(1406,837705268711596057),(1407,1026942225236975816),(1408,14020088509750529450013),(1409,3121467),(1410,932333094467453063),(1411,1711436585663037469),(1412,103915594293390),(1413,1035924132972314758),(1414,1020120928945470868044624134224),(1415,3416427),(1416,869291496649785497),(1417,1135026963468754974),(1418,1080959577744744497),(1419,1080943079768596527),(1420,14020088508102268911676),(1421,13577366650333239574576),(1422,1040449725315760270),(1423,114363102093451),(1424,7084252354570109820987),(1425,8412710712439907877058),(1426,87421241901083),(1427,4169432583403485921312),(1428,968389382498336903),(1429,932356186828955783),(1430,9187564043226314367183),(1431,76171514204269013838266580),(1432,75264635363109006095352008),(1433,1121515066820534441),(1434,932356186829086879),(1435,515043509754858294182025461899),(1436,66498041301227763498385548),(1437,106115221528736),(1438,8855419025868774957083),(1439,977398780709625990),(1440,986376289995956366),(1441,1094495120471548054),(1442,136905573990569),(1443,783705503623798799),(1444,8855306436980622884897),(1445,34155548960842945191600160),(1446,309504657042854804172140847118),(1447,127007620407462),(1448,1292566082363932698),(1449,11806479192865420607517),(1450,73752592532275843088703636),(1451,4169378540207890579470),(1452,13356005721448725102666),(1453,1121528813870252208),(1454,869298094524833945),(1455,869291496448450713),(1456,76171219020335037466517712),(1457,104576695564619044209549341),(1458,72846340898429289400500397),(1459,129206845071506),(1460,3246987262537337356310),(1461,3246987262537337356302),(1462,1914091971287842864),(1463,10551803340134145040406),(1464,515043509127709532471063355532),(1465,1040449725517127830),(1466,1558314196654440474),(1467,190771442155552),(1468,623965304487001026723236462639),(1469,788217356233130129),(1470,5866771764703841624203),(1471,1589814654229102662),(1472,3246987288378746650656),(1473,1657386792527921231),(1474,7379494858986439647366),(1475,1585333594590093344),(1476,869295894494970001),(1477,1044962122311327951),(1478,1139516820946149533),(1479,1040445326933483655),(1480,869297544769020057),(1481,15637995687),(1482,8043708243427744768027),(1483,37782916774043986778587161),(1484,87421510402081),(1485,16644276252),(1486,118761685926023),(1487,113812741693515),(1488,114363102478471),(1489,616566985867709920896671514656),(1490,1040450275608486035),(1491,1508768004824694864),(1492,69521204589670402503540930),(1493,119310837670039),(1494,15571148995),(1495,190771442090016),(1496,1121523315976634537),(1497,37783212016548400826384464),(1498,70126220951341723301773506),(1499,1121530463808970968),(1501,927784406272385047),(1502,94904624852840169098043423),(1503,1080992019110232231),(1504,12765561280205473407007),(1505,1418702609883824188),(1506,1121528814205984976),(1507,10551893412126692425745),(1508,1504311682318065678),(1509,11806208971389683367961),(1510,119861331779735),(1511,1121523315305160857),(1512,1121528814205984849),(1513,11879637135),(1514,2535548816574497813508442351271970),(1515,127006881423399),(1516,7121168379410651947062),(1517,34155069322960886986653713),(1518,623997044324487282064988283088),(1519,4169432583401271197713),(1521,4169450597799847788561),(1522,309519165923766794971811274812),(1523,564558995374124356240726499467),(1525,1860037229746470938),(1526,60147454136610015368790030),(1527,118761684787223),(1528,7158129430352400441490),(1529,968361891486376071),(1530,72542670448848202592682128),(1531,1085473625619144864),(1532,13577366650333239771216),(1534,114857140314817161924935740),(1535,34155991687204313848217632),(1536,106115489857585),(1537,544757697290793403921059741836),(1538,118211594018951),(1539,827042477460455760500823244872),(1540,235851418894416),(1541,972895731106177177),(1542,70427898814747242860322966),(1543,1441187618913452057),(1544,68916704736828746720600217),(1545,14020088509751939129436),(1546,118761684885575),(1547,596745436137271806460102311969),(1548,8929206035155875692742),(1549,1085494518957662409),(1550,1121523865262686420),(1551,1085473625686147217),(1552,1121523315976626377),(1553,114363102224523),(1555,2535566147130843000300927109513230),(1556,1121528813870399686),(1557,2398328957001978265617),(1558,4612208486017848016928),(1559,4612208486567603830816),(1561,1040450275608019079),(1562,3394561215127013769238),(1563,70730204160225930347012234),(1564,1089990971021205705),(1565,9187568546825404866761),(1566,9298244509318174605513),(1567,118761684885527),(1568,1121523865061171369),(1569,76171514204269013838266569),(1571,2150183021712667094620374800023562),(1572,1040450275608092807),(1573,133051376967773),(1574,123616834470152191827386402),(1575,827009236169709322316370542671),(1576,8523422700980246069390),(1577,981886983952621703),(1578,9187505488733838868674),(1579,774704907479539853),(1580,1121502421899804825),(1581,1121523865061171353),(1582,11806479192865622130720),(1583,14905509701243808317480),(1584,11806479192865622065184),(1585,1135044011537080521),(1586,127006881423459),(1587,1135041812513849533),(1588,1139547610493419733),(1589,37782289566731082144284704),(1590,27808651554918638796890143),(1591,616566985867709920896671506464),(1592,9298244509318174679241),(1593,30225248662412552634171410),(1594,9298280542513239957673),(1595,76171514204269013099806900),(1596,1121523863249158325),(1597,113808983597131),(1598,95668787273871),(1599,7160307142566063540267345339310172),(1600,932333094467453073),(1601,12765561280206010277917),(1602,116009685147786),(1603,16644694215),(1604,716158662817660982),(1605,837719562094108699),(1606,873792346357121158),(1607,37782289530702285125320736),(1608,579421832554398342737652990090),(1609,14020088505352482938909),(1610,1085473625216540847),(1611,8412683685340961161351),(1612,309517654212968340240143351840),(1613,309519165923712737481087778833),(1614,123615100291544634567647238),(1615,114859759342597481028821024),(1616,122407096840658888262115334),(1617,98967590600758),(1618,1044943972315480118),(1619,8966158069548157419667),(1620,868406),(1621,66498483964537087903039633),(1622,321263112565330333312722423503567937839244),(1623,1085463729074946190),(1624,737334),(1625,932356186829086859),(1626,1015862),(1627,1139539360129310858),(1628,1085463728604979342),(1629,936862535235526815),(1630,70730204160228680669446282),(1631,3394610785512663367712),(1632,842260551895662646),(1633,869291496448458905),(1634,869295895300268189),(1635,869298643206905910),(1636,8117414157133615882380),(1637,70427603630808318149271692),(1638,128108541042822),(1639,85770296336438),(1641,869295894964723857),(1642,869298644482064438),(1643,94905289007702009469853725),(1644,869296444452053046),(1645,409871548636438542),(1646,86871888756769),(1647,5111761502066994175337067939487770),(1648,968388282986668167),(1649,7969961822627082592394),(1650,986406526565638286),(1651,837768498281513018),(1652,968388282986913931),(1653,8633913992245169840270),(1654,8412683685342639022215),(1655,14020088509751536091181),(1656,8486470663288824971407),(1657,73450730012249808406995078),(1658,7158124910807975280774),(1659,7637740263871517638790),(1660,8043748777478558138458),(1661,981868287690809377),(1662,4612095893826194112543),(1663,968376734960574611),(1664,968361341193633816),(1665,1040455773166624934),(1666,8523413693780991524998),(1667,73148092728951241339715726),(1668,8855274904080005603375),(1669,6789212565475876470904),(1670,23878388113937700028153887),(1671,125908511481958),(1672,96718234826095207838384153),(1673,936862535705018507),(1674,29922832695026112912244742),(1675,1044962121573064870),(1676,128107534688406),(1677,127008760782983),(1678,1121528813870399654),(1679,118477903405421912725274630),(1680,11585118260682304167978),(1681,87971601760271),(1682,720663362090942603),(1683,927828394320977935),(1684,13577312602188029632529),(1685,105563720646689),(1686,1585335794216992797),(1687,14631485530),(1688,1504264403250921486),(1689,7600923336362504347663),(1690,1089968428347293712),(1691,8486295003659353809030),(1692,16242139260),(1693,8412526042313250930856),(1694,126456320155706),(1695,788217906391621767),(1696,986376289995923603),(1697,27808651518889292021841934),(1698,810742502202261534),(1699,7084337941660231131169),(1700,1135037413930442924),(1701,9298244509318241452204),(1702,264946673646399610962649014286),(1703,1094503917638443174),(1704,65289410570967669760229521),(1705,87421443252359),(1706,65289410570967669760229511),(1707,1121529912375025817),(1708,138553096110173),(1709,12765561280206010277919),(1710,871585959134110393705593700384),(1711,1589814104137277454),(1712,8486335536606225973407),(1713,12483264570),(1714,3763581675990113648674),(1715,12322906976431257542726),(1716,968361891486474387),(1717,788217355763310608),(1718,9187505475537685807239),(1719,75264155684704447117074579),(1720,9187577554024525258919),(1721,6936818043812565958807),(1722,648561780674912271),(1723,869297544769216672),(1724,8154420235271450837128),(1725,55617118610871343442477204),(1726,752189109372567687),(1727,1121502421899878560),(1728,8633787863964255625246),(1729,1044962120163614886),(1730,8855491110951476633678),(1731,1585329197416046624),(1732,9335174027362191507637),(1733,12765628834750780792858),(1734,1445717608967561248),(1735,132506788806686),(1736,2687558336943755922861233536153656749277315086),(1737,13355929156955920621615),(1738,940906974040123966614305194044),(1739,1121523315976298665),(1740,1080962878159519856),(1741,851277098341736614),(1742,9298212923638247186507),(1743,972895727415115923),(1744,70428415467721786926940354),(1745,96768768655499),(1746,7121294485151041167390),(1748,9187347845151808798750),(1749,128104850071694),(1750,532372856252041408883350126726),(1751,9298280541963685331113),(1752,896308694488260742),(1753,16242286819),(1755,131955220422710),(1756,869293696008462390),(1757,65288783476248604570755208),(1758,9298244509318241558704),(1759,716156463526002742),(1760,1121523863517569184),(1761,1121530463808970936),(1762,1135020365459718225),(1763,8744810635517526139046),(1764,1135035763588415581),(1765,963141229284086599958348816394),(1766,16175112368),(1767,37783101309053563033845792),(1768,13356005721448725102634),(1769,864776894657339417),(1770,7158129430351393734795),(1771,869291496716894349),(1772,1121529913448792245),(1773,1089998668676423878),(1774,932341339932188702),(1775,58337459954917691727519774),(1776,106115490054177),(1777,4624869764775942602002249773301894),(1778,1116991675178483832),(1779,37783101309051361929986065),(1780,12765628834200420999194),(1781,13355924648408021327914),(1782,1135012665455501376),(1783,1562817797959680060),(1785,16308191286),(1786,68915893012529460567990440),(1787,12482986042),(1788,102262970753082),(1789,1089996466230231208),(1790,1089977225380847784),(1791,124806650757288),(1792,1026919682631073959),(1793,8412526040113757872262),(1794,1089984369185923153),(1795,9150566931049000927325),(1796,1121502422705234089),(1797,123615100178952994481725446),(1798,126039704146252481790967868),(1800,5050854819189338533398784720363552),(1801,105563720744993),(1802,133601266843678),(1803,10604068894),(1804,9187577554575019221164),(1805,1085495066498539680),(1806,1053941280395296874),(1807,12765628834200420605963),(1808,927840490828922958),(1809,981870484633411611),(1810,264946977058585753522872246294),(1811,2072806),(1812,85772108693537),(1813,9187564043226314031272),(1814,2072805),(1815,968380033428299918),(1816,1089984369185382415),(1817,225322920576877649162462814222),(1818,1053944571010342955),(1819,2031858),(1820,70729023428980979902242951),(1821,711654509138894875),(1822,6862891406993494630427),(1823,1026919682966642856),(1824,1035926881885814886),(1825,225322920576877649162462814225),(1826,166582186344480),(1828,1085495067438088337),(1829,869298093987979409),(1830,74962366951659658565591218),(1831,11806425149670160719904),(1832,11806208974138932191257),(1833,9187311814154826997899),(1835,986394431937814670),(1836,16711983320),(1837,1080969473349263407),(1838,792357796103220073476047437872),(1839,5801308950768048777645503533146144),(1840,869298093920878737),(1841,1085463728873529489),(1842,1139516820207960209),(1843,27808651491857247890653210),(1845,86441553675605619815735313),(1846,264946673646399610962649014289),(1847,14942425704639981224002),(1848,15053106169082238533698),(1849,27112816739),(1850,13578388967448719728672),(1851,8892353066758370107560),(1852,12987070839973459787793),(1853,932341891634380939),(1854,8560329705971848167591),(1855,623997044324487282614945054891),(1856,106115288629401),(1858,16644784218),(1859,940907578502614932566477070365),(1860,7708172341677700124820318760296474),(1861,1121529912375124149),(1862,869298093987930257),(1863,1121502422235340957),(1864,747786513489713412628992614414),(1865,8855491099955487432747),(1866,16913465468),(1867,7600896314764337471503),(1869,16644522042),(1871,1080969473886650401),(1872,105563317084191),(1873,86871619674145),(1874,16644964464),(1875,15436283928),(1876,981883686357368922),(1877,86871888822305),(1878,869295894763380881),(1879,106394622638973023098208288),(1880,869298093786652817),(1881,810742502202146832),(1882,6641602578040793268257),(1883,871585959134056320822713999392),(1884,106394770266998495116984352),(1885,869293696008462448),(1886,1121502421430018193),(1887,86871619411985),(1888,86871620321313),(1889,41210936227030990205973649263390228512),(1890,8043708236831480209423),(1891,9298240005716868702286),(1892,927827295346475041),(1893,9298140881440928931873),(1894,1080949682677350433),(1895,940910601039015841510602686524),(1896,465519862336850895076083253388),(1897,927847637990088785),(1898,9298140900131283918875),(1899,8043649714780571410522),(1900,1085473625686122641),(1901,871575681714783856259198812192),(1903,708167595791243854139286085654),(1904,1117012018358452376),(1905,8412584596254762442891),(1906,133054732566609),(1907,9298212957725321977899),(1908,133054732312657),(1909,16980525283),(1910,74055635715979087561023695),(1911,1040450275608486038),(1912,5801308950768048777592174132060182),(1913,69823878775441777262977166),(1914,76171219020334484220641449),(1915,9298244509318174482601),(1916,86446239585456102966550550),(1917,869295894494912657),(1918,932333094467510411),(1919,986376289995858059),(1920,1504245711217238030),(1922,1067478468093370536),(1923,837753103238774817),(1924,133600326926352),(1925,594281947880267333963476230187),(1927,869297544030838929),(1928,9298140883638609731611),(1929,74960522110598757613805688),(1931,8486484144393913065499),(1932,8855473062466562695215),(1933,9298140877040802046033),(1934,869295894897729693),(1935,16241877082),(1938,914327493124669579),(1939,3570137421548684402711922130141318),(1940,105563720712225),(1941,864774701003046945),(1942,864793393237540897),(1943,133051510693921),(1944,1089956331773878406),(1946,6899798441129537486876),(1947,56825306493165181198278796),(1948,927847086958428193),(1949,1035933478015516705),(1950,7084261373319203307553),(1951,62871558931738411075223692),(1952,16241877116),(1953,62870636581023926715531404),(1954,73148129500838899546685468),(1955,4612231004014441357344),(1956,72846193301955953345216706),(1957,30225248662412552969740306),(1958,83572547919905),(1959,105563586428961),(1960,16242204891),(1961,936862535571259531),(1962,14497276099),(1963,7600761188634916790331),(1964,16175112400),(1966,37783101309046414865981457),(1967,968370137823649937),(1968,8929219543202287313046),(1969,8929192493016616616070),(1970,932333094467477639),(1972,9297807599670978142223),(1973,136904567160984),(1974,9298280541963685273767),(1975,76171514199766513923932329),(1976,76171514199766513923932334),(1977,616566985868164852638690050200),(1978,972895731106586825),(1979,6862837375893064073265),(1980,911182205488357403853501104189),(1981,279805883901577738494843027481),(1982,279805883901577738493769228305),(1983,15704465514),(1984,1135043456008691771),(1985,1116998270905221177),(1986,856730678146176996341057290266),(1989,72846414644858892733243558),(1990,27808651527885493341773846),(1992,15436611648),(1994,309512515798619631599208366097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c26388a11b15 0x399a109c481152e 0x1204128c193079e 0x230435785788673) (w 0x305c15f43fb998a 0x16d406584710966 0x7fc29786bb0b6e 0x20cc2b78a6c8f9f)) (q (w 0x25944948c6b0442 0xbdc35d855712ea 0x2a445ee8f909143 0x16fc3d3875f18c2) (w 0x12cc21b85570b26 0x24b24e9c52f0b6a 0x1ccc1e48a9b1b16 0x205a399ca1b0ed2))) (q (q (w 0x24cc3d882231aa6 0x6846a380210e66 0x7dc04281870346 0x1cce0ff814b03f6) (w 0x1da675382211f21 0x20fa4edccfb1259 0x1da25dcc9330442 0x274c399857917ba)) (q (w 0x10dc21785b70b26 0x274e29785b50966 0xe644e6856f108d 0xed430d86350736) (w 0x295c3fc84031f0a 0x1e741e283c30ebe 0x155c2df8a8b0f4e 0x298a1ccc8c71382)))) (q (q (q (w 0x2b9c6a9814b15b2 0x88c110881f108e 0x24ec240839903fe 0x22844e989c1132e) (w 0x164c32882bf05ee 0x12cc24f85b70d86 0x1aec086852f0b6a 0x7dc0d085e28737)) (q (w 0x2b9c4198d011aa6 0x16fc0ff83910442 0xf2476787f51492 0x9ca2f1c9751252) (w 0x18d6635893509be 0x268428e862f1199 0xb0c36c82871176 0xf2464f8c5d1632))) (q (q (w 0x2c6431488008c5f 0x160431a862f126a 0x1e9c3af8d8b0902 0x1fbc3ce87f914ae) (w 0x3652317c5bf0f3e 0x2a4231ac92d0792 0x155c31786951e8e 0x2bc11380ee9143)) (q (w 0xc5c17b8021102e 0x24cc4dd8c6b060e 0x1e7c3f786351142 0x2c52450c5570b7e) (w 0x28746a389351aa6 0x7dc04281a116ae 0x7fc0a5873303f6 0x16f4109879c8e67))))) (q (q (q (q (w 0x12043998e9f09be 0x30243fa473383fe 0x264431a84df1177 0x52c56c87b0919b) (w 0x205c41f8ae71aa6 0x1ccc49982230442 0x155c45081ff119a 0x228618b8bca8e67)) (q (w 0x89c423881f120e 0x1d7c10981ff044a 0x137c2de87a70f3a 0x27044cb89c71276) (w 0x164c1cd85e30e66 0x12cc2db85570d86 0x43429785b50976 0x3ce4635439b8d76))) (q (q (w 0x178e4ba89651252 0x24b4499837910e9 0x1e743af8a5718c2 0x1faa399c5bf0f4e) (w 0x1b0c3998f290ade 0x1aec2ab82f70bc6 0x120410883988e67 0x27044cb893b111a)) (q (w 0xafc17b85e30e66 0x1b0c2c9865116c2 0x12cc24f84370aae 0x1aec086852f0b6a) (w 0x3ce427d43998736 0x3d1c43a44fb92ea 0x295c240862f1782 0x175a2f1c5bf0f3a)))) (q (q (q (w 0x356c1e483bb01fa 0x22dc499819d13ce 0x295c3f785e3110a 0x1e7c3af871d0dee) (w 0x175e2df87a70f3a 0x221c26f88bb1631 0x31b22f1c3c90422 0x24d443a862f89be)) (q (w 0x175c37c84810bc6 0x120431745d7919a 0x27044cb89c7111a 0xe6427d85d70bc7) (w 0x1aec2c9853d0736 0xe6608685570d86 0x64270809314a1 0x540088481054e))) (q (q (w 0x38847548e1d0016 0xbdc193802107f6 0x2d8415f84710532 0x10dc21786c30196) (w 0x8a429785b50966 0x25ca1cdc6bb0b6e 0x3b4c34b8e210746 0xa5417b82730caa)) (q (w 0x1b4c1e0840f0822 0x1e7c56087ef1d9e 0x25d46c285bf0f42 0x388227dc96d12de) (w 0x203450f8e8f1d7a 0x29b42b78833043e 0x8a42ab859309f6 0x2a40a7889a8baf)))))) (q (q (q (q (q (w 0x61c40781f703f2 0x18be52b8d8b0426 0x137c1e08c0104e5 0x8a431789911b2a) (w 0x1fae7bf8ec28e67 0x1324138892b05c5 0x226e53c80210126 0x1acc1e086731859)) (q (w 0xf9c75848b7881e 0x22dc2bf889b102e 0x8a429c85f70fd6 0x1e7454b87a714ea) (w 0x1fae4dd84df0b7e 0xf9c740857f0af1 0x1fac17b84130822 0x1e7c3f78733131e))) (q (q (w 0x8a42ab85bf0f3a 0x3aec5af8d988aff 0x3662399ca1f1182 0x1ccc2bc8e8f1d7a) (w 0x1cce26f880f143e 0x18bc4c88f791b29 0x3af470e47eb8452 0x20fc10f8817143e)) (q (w 0x1fac3f1856f1d1e 0x1e84560879d0afe 0x1ccc2de879f0fde 0x18bc4cb457f8aae) (w 0x16f43ce857f1382 0x8a41cd85d70e66 0x16dc2ab86c30b26 0x14bc35d85b5085e)))) (q (q (q (w 0x9c21cdc399021a 0x23042bc8bdd1c8a 0xc9c0108d271b22 0x32c15f82f7065a) (w 0x155c36185930f9e 0x12cc21b842f0b6e 0x43429786bb0b6a 0x1d42065c39b0732)) (q (w 0x8cc40788331776 0x155c2c984fb046a 0x3ca138c9750b6e 0x230471080450662) (w 0x82c4068833143e 0x21e413881ff041e 0x16d425d84b30b6e 0xde474242718a5e))) (q (q (w 0xde444344379506 0x20046c543799322 0x13ee3fc8a570902 0x204447b8091144d) (w 0x15fe3d3871d046a 0x20dc2bf84df1ef1 0x18a458c84fb10fa 0x295c21b856f06f2)) (q (w 0x1fbc3d08ac10f3a 0x164c2ab85bf0f3e 0xc9411a80ee86f3 0x840428817086f) (w 0x6743228a0f178e 0x1c741bc8885131e 0x155c2c985bf0f4e 0x13ee5548b1a86f3))))) (q (q (q (q (w 0x1e843cf8ac10fde 0x2d2426f85bd0aff 0x15bc3f145d783fe 0x175c442820b107e) (w 0x178c2ab859306f2 0xe641cd80cb04e2 0x16dc2da84b30976 0x155c36186bb0b26)) (q (w 0xb82065c10d0a5e 0x9c649085790d16 0x3c0421f8089033d 0x544125419f89c2) (w 0x201c1138ae703ee 0x173448c8671033e 0x4041388bdd0d52 0x2a5c52b8585030e))) (q (q (w 0x16fc65f879d0a0e 0x14bc2ab85930a7a 0x78c240890b112e 0x1aec5b081c11236) (w 0x1b1c48b89d70d86 0x354c0d08898833f 0x52c40381f716fa 0x24240ff8f2d0446)) (q (w 0x9cc1138f768497 0x1e7448e862f09be 0x10bc12585bf033e 0x155c2c985b70b6a) (w 0x246c489810d0a5e 0x248c484890f0d86 0x67e36386bb0196 0x43448b89d7125d)))) (q (q (q (w 0x1b1c06586bb0d86 0xbdc37282f08497 0x9cc01080850f3a 0x137c5528b571b0e) (w 0x92c48e86290422 0x164c484819f10e6 0x1aec491810d0aae 0x1b0c48d89130902)) (q (w 0x67e36380cb121e 0xcb467383fb0b6d 0x2d8415f84730532 0x275c29786c30d76) (w 0x2c32138c6c7122e 0x16dc11484df0426 0x244c2c98271123a 0x1b1c48d86bb1246))) (q (q (w 0x10dc40342138d86 0x21474b80910042 0x16dc2da84bb16ae 0x84c439824b123a) (w 0x246c4eb8481033e 0x32c48b8913121e 0x164c08685570a5e 0x32e36386c30d76)) (q (w 0x32c216842b0b69 0x4d44f040cb8d76 0x10c42da410d9ca2 0x357c2e0419f885e) (w 0x92e27080930427 0x35fa138c67b176d 0x148440f42738666 0x362a15fc9751b8a))))))) (q (q (q (q (q (q (w 0x294c5e342e18f22 0xe245fe437989c2 0xe6e25987e88733 0xfee0ce8a5d1ab5) (w 0x10de6638ed91009 0x205472083371161 0x9cc23884370d1e 0x1dbc21d8c64886f)) (q (w 0x1fe45608d670c2e 0x137c3f687f3152e 0x10fe2408b190c52 0x11ce4b5868f11e5) (w 0x362a290ce591661 0x2ef22dacb19128e 0x4d44fa45b78706 0x360444345d78416))) (q (q (w 0x26cc34789008bc7 0xea45998d7e8c5f 0x1b9634788048c8b 0x1cce1088baf1781) (w 0x26423a2c6290e89 0x39023a8c96509be 0x20547478ebd143e 0xa0e1d382828f9f)) (q (w 0x2f023f4c48116b1 0x241a3f5c21116ee 0x112450647f38d1e 0x2e6c2e887e29137) (w 0xca431c48b79d4a 0x48c0a3817c9177 0x21e426f8886919b 0xe5e1cb86ea9257)))) (q (q (q (w 0x3982497cf4d1e55 0xcc46bf4947846a 0x221c59e8c269343 0x361436949b39376) (w 0x274e240824a939b 0x3bd2448c4e11121 0x23437449e184b6 0x131c2c08d8b00a2)) (q (w 0x17043ce8a9714ae 0x2aa028c48109c2 0xb840f340ab84f2 0x154c2838bec85c3) (w 0x28362ab86e98aa2 0x2a6250ec1a515a1 0x137c4dd4a5d8902 0x25b46c286189553))) (q (q (w 0x9dc453461992ea 0x114413c85f4914f 0x13242408aa884f3 0x29246c34aa98996) (w 0x22461078890962b 0x2cc6110838f1695 0x2aba599c09f05c1 0x2d260488b3d862e)) (q (w 0x21c25a5c2111115 0x6ac0eb4b778422 0x2eee7b0855096fb 0x186a4e4c68b1391) (w 0xbc40104be18902 0x2fb6042809317d3 0x28ea5fdc6091881 0x31dc5fd4a3b8746))))) (q (q (q (q (w 0xf9412e86090752 0x4dc09c887097fb 0x342c1ed834c826f 0x94209cc40d06ce) (w 0x12043dc42518b3a 0xf6e196824e86cf 0x248a3dcc2f30041 0x399a600cf851e22)) (q (w 0xf3c48c4c098326 0x8744284c1790be 0x876489890f1236 0x34ea612c02d04f9) (w 0xbc2613c3a90746 0x38f2253c2ed094e 0x37d2616c1e513ce 0x7a255dc40d1576))) (q (q (w 0x102408e4c318122 0x272c33986b90da6 0x4761f28bb70bf6 0x10e40c7850b1325) (w 0x136427a84f1186a 0x2e942a98153015a 0x4d44ad89a715ea 0x1f6c22588431112)) (q (w 0x122c5344409936a 0x2164278899309eb 0x269c204855718aa 0x26d43ed89c912b6) (w 0x10264218889026a 0x6340c78f1f123d 0x10244b884df186a 0x22244328843026a)))) (q (q (q (w 0x7fc1178235046e 0x272c743891e8813 0x310635f86cd0d92 0x2192622cbd705c5) (w 0x376a632c2291882 0x10ec63289c30bf6 0x31964e489b50992 0xc9c6a5856716c9)) (q (w 0x1b244e185fb023a 0x38c40108c410d7e 0x26d43ed895b18ca 0x21944b880cd1392) (w 0x392c27f411d8452 0x37f41938665144a 0x1b3c7158c3b165a 0x2d962fd83e50b9e))) (q (q (w 0x19945128c3909fd 0x219261cc5fb064e 0x386474786731602 0x187c517832d1bf6) (w 0x272c2fd8bfd134e 0x26d4365891f07ca 0x398c61c4b019392 0xc9c5178621165a)) (q (w 0x233a596cbfd1c56 0x1ae446e81ff0aae 0xe8c1ba8681081e 0x292440d8dfb1c32) (w 0x197c3fa8337065a 0x2cb430f8b01145e 0x2ff42fd89cb16ca 0x26d44ad89a707ca)))))) (q (q (q (q (q (w 0x39e230fc7db1392 0x12b4311468183fe 0xac01884d50bea 0x26d43ed844b11d2) (w 0x338c6814623800e 0x122c24a8c550b9e 0x1256225895b134e 0x1f6c4e480070c46)) (q (w 0x4d459e4623936a 0x32ec05988891036 0xe3c4e185cf04f6 0x200c24680850442) (w 0x315477989fd1086 0x256c4d385670ade 0x26d43ed844b1392 0xbdc17848cf8c46))) (q (q (w 0x2ffc1c486b491d3 0x9ec031806911d2 0x270c2e78b8b0bee 0x13644e48eed176e) (w 0x256c4fc84991172 0x233c60c84350c46 0x23a64da87db0896 0x7fc10181d910c9)) (q (w 0x27e402e806711d2 0x269c57f862312b6 0x306429689c90fce 0x26d44678af50896) (w 0xbdc7bd42038fb6 0x1ca4178884303fe 0x136410188890296 0x10d45db89c31172)))) (q (q (q (w 0x154c4e48c191dda 0x9ec033806300d2 0x173c5c585f70896 0x256c46789f90932) (w 0x125c3ed89b50c46 0x26d44ad88cf13f2 0x1252101c6230fb6 0xfac3674495892e)) (q (w 0x104c2068abb0472 0x35bc65d80b305ce 0x173c13d8d031b2e 0x315477989fd091a) (w 0x1e6c4fc85670ade 0x1254225895b134e 0x365c51d8a7685cf 0x173c62a843904f6))) (q (q (w 0xb9c24c848f00c6 0x80c49b84950fce 0x27244ad89a70c46 0x80e4da87db0896) (w 0x15bc28c815316e5 0x2edc28242e78ace 0xb9c60c8eed086a 0x1c00780b7014e)) (q (w 0x80c58e8a690896 0x1f6c4e487e7136a 0x103601789f885cf 0x23941848c45164d) (w 0x1c7451388890182 0x87c50587a714ea 0x210c27889c31036 0x159c2b78c551e92))))) (q (q (q (q (w 0x27244ad89a70aae 0x21453484d90896 0x1f6c4da8203163a 0x142c5b385ce891b) (w 0x103465982e71a0a 0x123457a8ba5005e 0x256c2258203163a 0x2aba101c9b50fb6)) (q (w 0xb9e1838a070e62 0xbdc1838c59126d 0x12561ba8dfa891b 0x27c1838d0d05cd) (w 0x1f5438e894085cf 0x125e39c8659070a 0x27c40d8e050612 0x125a28cc20312e2))) (q (q (w 0x8dc26f848d013e 0x17dc10189710a32 0xeac37e89c318b6 0x27244da87db0ade) (w 0x2fd406d8c58891b 0x52c1168e2f0306 0x125224bc3ab0ade 0x179462c840f0656)) (q (w 0x15bc1d586b5136a 0x7fc4d389c90fb6 0xb6c24b8889091a 0x26d41d586fd0bca) (w 0x2fd43ed89c90ade 0x125c444848d03fe 0xeac37e85e505b6 0x26d44e487db0ade)))) (q (q (q (w 0x103c18c8494891b 0x1ad44da85e518b2 0x27243ed856f0756 0x247c0c68378892b) (w 0x1afc4e586cd0b4e 0x21940488cdb1326 0x8cc40d8e051112 0x12540ff8237045a)) (q (w 0x1bf44e1848d0042 0x25c44da89a70756 0x27243ed856f0406 0x1240968180891b) (w 0x31240a58225189e 0x1c7454b8c311112 0x2ffc3ea87c906fe 0x206c70283171a52))) (q (q (w 0x123449b820312e2 0x15bc37e89c303fe 0x4b64e489b50fb6 0x1c7420081c503c9) (w 0x2ffc3ea837f0ebe 0x71626f86590a72 0x166c2d38d391325 0x14b61ea86d6892b)) (q (w 0x1bac0c581891b95 0xdfc1c581e503d2 0x2ab415682d88313 0x1fc0c483ff0782) (w 0x19f433f84391bf6 0x194c313852d1396 0x1d7c38e8ac10fde 0x361c3d387a10f3e)))))))) (q (q (q (q (q (q (q (w 0xbdc1868313092a 0x222443284df038a 0x269c096822b0462 0x22fc4ac89a512b6) (w 0x123449b820312e2 0x1bf44e18bcf03fe 0x18042fb86b50ce6 0x27243ed856f0d72)) (q (w 0xdfc572407f936a 0x290c5b7812d8706 0x247c4328aad031a 0x1d7c62e89ca8317) (w 0x132421c87830cea 0x154421d84470a16 0x269c50789930aa6 0x80c4b889b512b6))) (q (q (w 0x24dc4e487db0ade 0x4541a7418d891a 0x247c1f082ad077e 0x15bc5e38187031a) (w 0x25c404889c90fb6 0x147c1f941158406 0x27c42e084590942 0x1dfc3ce84c9098e)) (q (w 0x24408a87190e2a 0x89440d8ee51112 0x1a2c4ac89a50462 0x56410189710d22) (w 0x4560ff848d126e 0x26f20c6cb531e81 0x1b34365899316c6 0x1d5452b86c11396)))) (q (q (q (w 0x80c4b8818b031a 0x636432848d126e 0xbdc55682ad17d9 0x2a5c20183ff0992) (w 0x17043d3879d0ebe 0x206c21d84e1092a 0x634444822b0aa6 0x5bc6fd811510ca)) (q (w 0x1fc1c483a502ce 0x24dc1018971134e 0x26d45e781ff091a 0x1fe4e487db0ade) (w 0xc14264897d0f05 0x206c718843b09c2 0x25c40a5822b0aa6 0x27243ed856f0406))) (q (q (w 0x4560ff848d126e 0x5be55787310805 0x37ec31f8a2f05ee 0x38ac1b883890b9e) (w 0xb9c4e18bb70dfa 0x239408a8889013e 0x26d44d38bcf00fe 0x1f6c2b7820312e2)) (q (w 0x7fc24689371392 0x4565f784c880ff 0xe342d38a530311 0x1e7437d803c8313) (w 0x1c541e987050efe 0xc5c6188a330e32 0x2874432403d8122 0x3184200891f07aa))))) (q (q (q (q (w 0xf4e2308052838b 0x170c73c86310b3e 0x34a458d86570b82 0x1d7454b8ac11492) (w 0xc5c0e287550eb6 0x123449b8959134a 0x15bc0a585530876 0x25c426f87db1392)) (q (w 0x16641e943e18406 0x17042e186310b3e 0x292458d86590cae 0x1d6c3ae8a971582) (w 0x25644d281c50eaa 0x154c21d848d126e 0x1f6c4e4856f0296 0x716101897109be))) (q (q (w 0x7141838b7b0041 0x123449b83e11036 0x1a0a0e2c7db0296 0xf4e5db86fd06e2) (w 0x26d460581c51386 0x1b444e487db0ade 0x1e6c02f82ee838b 0x7640f08113058e)) (q (w 0x1e6c05280ea87c3 0x1e9a084c10902e2 0x16242e081d70852 0x1ec08483e10b26) (w 0x2ffc17b83171036 0x63435885f71726 0x137c03f87db0ade 0x123449b82e70042)))) (q (q (q (w 0x37ec1c4820312e2 0x270c4d389c9075a 0x26d43ed856f07a6 0x1a0c0e288891392) (w 0x30cc34186b50da2 0x15bc36885510aa6 0x4264e489b50fb6 0xe940bf83770d69)) (q (w 0x27243ed856f0212 0x36344e1410980fe 0x26d44e48ba307fe 0x247a0c6c20312e2) (w 0xf541e4886504ea 0x1dc33342758782 0x169c2cc88651326 0x1dc5be43778b26))) (q (q (w 0xf541e48865123e 0x37ec1bb818d0782 0xe241d283ad02c6 0x123449b89c9134e) (w 0x5340a3879b00fe 0x35ca1bbc7db0212 0xac40d5827506d6 0xf541e48865123e)) (q (w 0xdac1df42758782 0xf2158c3df0562 0x1c40c6881b071a 0x26940ed81d70b26) (w 0x4bc03f8159117e 0x270c173802104ea 0x71444489b50dfa 0x1e6c1bb820312e2)))))) (q (q (q (q (q (w 0x24dc084814d028e 0x27243ed856f091a 0xdae03881d8807b 0x1adc30080490b56) (w 0x1cb44c9803d06ea 0x256c4d382b1123e 0x5340a3879b025e 0xb9c01084df0212)) (q (w 0x24dc4da86fd1386 0x25c40e28889091a 0x49c1a8825d0406 0x15bc1bb807f1b76) (w 0x264a01ec9c90fb6 0x61c0d68c350b32 0x4bc0e28889007a 0x4240a681470f36))) (q (q (w 0xddc37e89c309be 0x27244da87db0ade 0x2db201ec20312e2 0x6243d08633061a) (w 0x26942d3818d1b0e 0x25c426f88bf12b2 0x38343cf41898406 0xb9c01082751b0e)) (q (w 0x22244da86fd1386 0xddc1018971038a 0x4240a681470f36 0x1f6c2b7848d126e) (w 0xc846fd418d9392 0x7640b080eb0636 0x28ca158c071014a 0xac440d8091062e)))) (q (q (q (w 0x164c2cc8993035a 0x624432803d031a 0x270c173802104ea 0x5343cd83770dfa) (w 0x269c084812f028e 0x15bc1018971136a 0x123449b89c90fb6 0xf60e2888900fe)) (q (w 0x26d4084ceeb1841 0x1f6c4e4803d1396 0x22240a58bba8313 0x1f6c2b786c10316) (w 0x272403f848d126e 0xf44e581890b62 0x38aa0c4c95b134e 0x28bc18e86bd0b9e))) (q (q (w 0x19f46fd84390c8e 0x256c4d38bb70cfe 0x161a0c6c9b51392 0x1c7454d81e5187e) (w 0x12046b387830efa 0x247c4c9843b033a 0x1f6c36086bf1832 0x37ea0e2c20312e2)) (q (w 0x269c1fa86b5074a 0x15bc4da8bcf12b6 0x26f213ac9c90fb6 0x9d435e867d038a) (w 0x123449b86c10316 0x2f3c0c689c309be 0x15bc01e89cb136a 0x80c4b887db1392))))) (q (q (q (q (w 0x2fc40ee818a838b 0xb5421c86c10a1e 0x3c1432382d705a2 0x270c1738021038a) (w 0x80c4b8895b031a 0x62403f848d126e 0x272c5e789791bf6 0x1f6c2b789b5007a)) (q (w 0x272c08489a71392 0x27243ed89b5007a 0x7dc0898f30807b 0x31240a58c0b03f6) (w 0x26d401e88890213 0x1fc4e487db0ade 0x15bc08489b4807b 0x3cbc03f89c90fb6))) (q (q (w 0xf62468937007a 0x19f42b08bd51395 0x10e42e089f1176e 0x394425a84d918aa) (w 0x1e7431c8a2f0cca 0x17ec17b82ff0eaa 0x270c557881b0e2a 0xb9c04f8c2b1282)) (q (w 0x25644d2895b134e 0x26d43ed89c9117e 0xe3c09a820312e2 0x1fe01e88430412) (w 0x315421c8db31ee5 0xca45178665096a 0x256c4d385fb1176 0xf41fc87db1392)))) (q (q (q (w 0x26d4444807f0042 0x45c0e18f448213 0x1c34728815d0782 0x12dc0c387a70ebe) (w 0x31544eb8b690b86 0x27244ad89a70aae 0x8241c781350fb6 0x56a08bc03d1086)) (q (w 0x3134377803b0236 0x15742b0876d0dfe 0x289c4f880970136 0x1d7438a870b1492) (w 0xe3c09a87550eb2 0x46e18984df0412 0x6262ae85610ed9 0x26c1af80f915d1))) (q (q (w 0x1c34513815d012e 0x2da42e187a70e3a 0x1b0448f415d826a 0xf440c5c3c31396) (w 0x5740c481c3989a 0xc34189811b1ca2 0xe3c45f8959134a 0x137c01e88430412)) (q (w 0x71624f820312e2 0x1bbc36881970b51 0x15840c48b2f1c16 0x361c4f885570aba) (w 0x17dc38a8a4903ca 0x25c04d87550eba 0x714557840317fe 0x26944d38435093e))))))) (q (q (q (q (q (q (w 0x4d44e488bf12b2 0xf44218209071e 0x716101897109be 0xebc3b5828118bd) (w 0x12a42ae856104eb 0x195c6c389f106e2 0x2b0452486b90d62 0x2ffc3ad875d0bee)) (q (w 0x137c10483f90806 0x6240e18e508563 0xac418988bf0236 0x256c4d381c518aa) (w 0xf4421838f0fb6 0x2724345820312e2 0x46e4d289590d1e 0x18c40e1c33f0b81))) (q (q (w 0x2e0a16bc3d11ce2 0x2a5c5608c070946 0xb9e26f879d0f42 0x12842548ba7180d) (w 0x1ed424482e71b0e 0x62a173c4df0ee6 0x313426f8e5105ae 0x1a44104831305ce)) (q (w 0x269c62a82b1117e 0xe3c4e187db12b6 0x80c4b8803d1086 0x256434789c90d16) (w 0x3e40ad418b934a 0x25c04d86ef0076 0x1c543858a2703ca 0x1bfc0c587550eb2)))) (q (q (q (w 0x22fc2b0811b05ce 0xc4c10481350d22 0x269c0e28c550562 0x210c1c787db12b6) (w 0x1a2c1018971007a 0x26944ac868f1392 0x1d7c728403b9386 0xec2e1815d0f4e)) (q (w 0x3154158830d0626 0x4244e184df038a 0x26944ad89a7019a 0x272434788bf12b2) (w 0x80c4b8868b0fb6 0xf44218209071e 0xdc41d7403b9112 0x2edc37e88a701f3))) (q (q (w 0x199426481170876 0x1c6417b85fb0efe 0x2d246188aaf1386 0xec40d8ee50122) (w 0xe3c104807f0042 0x25c44da89c907f2 0x210c44481350406 0x3d444c9403b807a)) (q (w 0x170421d85990bde 0x80c4b884e10992 0x272c4da89c90bf6 0x1c6438a877f0f3a) (w 0x25c4048820703d2 0xf442181350406 0x38ac3ef8e6080ff 0x3c142a1863f0b9e))))) (q (q (q (q (w 0x10e462a8a3b1bf6 0x16ec31c8a2f09f2 0x2ff403f881b066e 0x256c4d385fb07ca) (w 0x1fe4da87db1392 0x318c597843509f9 0x1fc10184fc8213 0x45e444803b126e)) (q (w 0x8469a80ab0095 0x46e40d8085013e 0x1c8c3bb87710881 0x167c2cc85610ec2) (w 0x13242638d870b86 0x2b043bf879d0ede 0x82c0f487190e2a 0x8d4625840882bb))) (q (q (w 0x12dc0ae811b0317 0x4242fb8117093e 0x26944d384d918c6 0x25c4348868f12b2) (w 0xf442181350406 0x206c444807f1386 0x24dc4da89c90bca 0x309a084c9cb0076)) (q (w 0x34d420980ab1e4e 0x269c042809f0042 0x310a055c81b126e 0x102a08bcb711996) (w 0xe8c51d86b518ce 0x269c08b8dd71bf6 0x26d44e485e5007a 0x1ad4633840e822f)))) (q (q (q (w 0xcac6fd83a31476 0x27242f289a7022e 0x62c49b881b136a 0x1fc4e189cb0212) (w 0x206c444803b126e 0x166c35f89928213 0x270c11a840910ca 0x222401d893700fe)) (q (w 0x2e0c30a89d0822f 0x1ebc18182fd0912 0x29ec613411b9566 0x46c0108d350826) (w 0x1f0c3b884170046 0x15843b587230f66 0x361c2e184a10aba 0x1dfc3ce84c9098e))) (q (q (w 0x82c38c87151582 0x45c26f80ab144e 0x269c2f281090da2 0x27243478959134a) (w 0x25c44da86910d16 0xf442181350406 0xec49b807f1386 0x2192084c81b1112)) (q (w 0x2ac11a8409092a 0x8469a82f304ee 0x1c745138941010a 0x82c26f85c30f4e) (w 0x272440d81090aae 0x4d41018971136a 0x1fc4e1803d1086 0x2ae444803b126e)))))) (q (q (q (q (q (w 0x354068830f00dd 0x1dc420b8001003a 0x12843b687230e02 0x361c0e0855d0ac2) (w 0x25644d282390b86 0x627180cd1086 0x219453c82ab1bf5 0x229c0008d87092a)) (q (w 0x1a444e4868f134e 0x1c543ce8705136a 0x1dfc264843b098e 0x4d410381e90e32) (w 0x138c048803d1086 0x24dc03f89c30156 0x80c4b888890076 0x14645eb8ab28003))) (q (q (w 0x10ec00088e50612 0x7a438c877f0992 0x33404884e3040e 0x24dc03f89c30156) (w 0x80c4b889b50076 0xf44218889026a 0x142c2fb8c1c8003 0x11ec02985910ede)) (q (w 0x1dc40d38c07082e 0x166439188651326 0x15842c985a70b46 0x170c6c385570aba) (w 0x25644d287a70faa 0x210c34889c90d1e 0x137c3ed8001007a 0x206a01dc20312e2)))) (q (q (q (w 0x219418b81a5148e 0x31745a98403123e 0x401e8843071e 0x7ec0a88f6280df) (w 0x1cba03fc2291a4a 0x1b5c0e386ef0a4a 0x160c1e787e10206 0x6d40d98993123e)) (q (w 0x53c0c3879b009a 0x25640fd81f902a2 0x1f6c0008691117e 0x1bbc0c480368157) (w 0x1f8408c863106f6 0xe0c2d383cf1926 0x64468a40378fc2 0x185c187831507ae))) (q (q (w 0x2c6c58c8d8b0902 0x247c36589bd0c52 0x22408e8993006e 0x1fbc05584091036) (w 0x1e7c52b87f91582 0x169c2e0879d0f42 0x1bc49b807f10ca 0x1d7c38687130dee)) (q (w 0x22fc4ac89a50076 0x1f6c000803d1086 0x80c4b884df010a 0x264c1138b408077) (w 0x3462d3859910ca 0x8bc4588f271bf5 0x1bc49b8d3518ea 0x3442e087a70ebe))))) (q (q (q (q (w 0x23404e881b0042 0x269c368803b0036 0x401e89b51392 0x80c4b884df010a) (w 0x91c0a781fa8037 0x21942fa822715ce 0x264c6b385d10876 0x173c4de86bf04f2)) (q (w 0x256c36086bd123e 0x174448f403b89be 0x2b9c0d9899310ca 0x5440a7879b036a) (w 0x1ae206ac1fb03f2 0x155c2b08d8904ea 0x17dc50485c30c4e 0x16842d28ac11492))) (q (q (w 0x1d6c3ae8bff0b26 0xe3c68883071662 0x89c1178865126e 0x1a2c3478959134a) (w 0x137c000803d1086 0x4264e4820312e2 0x35635e80d51379 0x1f6c01d88e50212)) (q (w 0x80c4b88001136a 0x17dc7be89368077 0x10ec43285ef00fe 0x1afc4c98d670ba2) (w 0x1af448f85cf137a 0x272c01d881b0d82 0x25c44da84df0036 0x401e88430406)))) (q (q (q (w 0x239200dc0850fb6 0x167469a80ab013a 0x6d402c89930096 0x7e40a8814f0f36) (w 0x1fc117886503f6 0x272c037893718ea 0x80c4b889b51392 0x2143ed8001007a)) (q (w 0x1e0c37b87130ebe 0x6c3be87ef1536 0x12546c3403b9036 0xec06a822710ca) (w 0x410189710fb6 0x6c54b879d010a 0x17444c9403b9036 0x1b0435f89bd123e))) (q (q (w 0x1674055409d8d7a 0x1fbc37b87130d02 0x272c0468a970f3a 0x21403f8865013a) (w 0x1d7c01d88a1126e 0x2a6c01e88430f06 0x25c4000801b0efa 0x3102055c7db0406)) (q (w 0x272c05589930b4e 0x24dc03f8865013a 0x1d7c3f7803b1142 0x21400d87830efa) (w 0xf4421820312e2 0x341a00dc7db0002 0x1e143eb403b952a 0xd1408f85f90a12))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c0e386d70232 0x247c1e781930fc2 0x26f435e86cb1396 0x295c3f784c70902) (w 0x1e7c38986f7152e 0x137c6c387a70f3a 0x25c4348868b1326 0x6c01e88430406)) (q (w 0x13ec69c409d892a 0x1e843cf8ac10fde 0x80c4b884df1b0e 0x27436489bd092a) (w 0x69c54a8ed0813b 0x2a5c5e485f28157 0x39e429c879d0bee 0xb3c05589930b32))) (q (q (w 0x3814558830917a6 0x287c1f388e51036 0x272c63a8dfb14f2 0x80c4b889b5134e) (w 0x1f6c03f801b007a 0x404e88651d1e 0xa9c528407f9392 0x264c48f80ab8902)) (q (w 0x239470285af0d82 0x37ec53d8e65059e 0x26f455883a905ee 0x1fc35e83eb171a) (w 0x269c04e88651d1e 0x6c000820312e2 0x10f456f407f9392 0xdc36b81190a3a)))) (q (q (q (w 0x272c48f83cf0e3e 0x11f44de86bd0d96 0x132426384830902 0x1bdc54b8a570fde) (w 0x1e743cf870d0e26 0x26942cd8d870f4e 0x25c434888bf12b2 0x219400d803d1086)) (q (w 0x8bc702881b0452 0xde000807f0406 0x1e7c54b87ef18c9 0x6c4b88d870f3a) (w 0x4101822f1c0a 0x219401b8993092a 0xde000807f0452 0x1b3403fc2271559))) (q (q (w 0x8440d80af0076 0x1f6c68883ff1142 0xdc49b838f0002 0x48201dc03d1086) (w 0x56c1c38357092a 0x105c001801d0046 0x62454087070e82 0x1a3c4ac89a50942)) (q (w 0x210c2b0855d0d22 0x10ec2a9812f007a 0x170c6c387db0aae 0x210c01b8937071e) (w 0x1d643858743007a 0x131c264875d1492 0x25c401d8755152e 0x18da001c01b0406))))) (q (q (q (q (w 0x116c24082c10b2a 0x195c0698e791b0e 0x1c1452484c9098e 0x1d745ff8a971582) (w 0x228418b87550eb6 0x31a44e5401d871e 0x10ec2cc85571832 0x29242648d870b86)) (q (w 0x25c43aa875d152e 0x3ba400189930036 0x8e4e487db0406 0x272c06a86c100fd) (w 0xffc01080af00de 0x7440d838f1a22 0xdc49b80031326 0x1f6c0008ee90036))) (q (q (w 0x80c4b8803d1086 0xc3431b401d92b2 0x12042cc85950ac2 0x2e0c6c385c317fe) (w 0x2b0452485f7098e 0x1d6c3ae8023152e 0x25c44ac801d0eaa 0xdc49b838f0036)) (q (w 0xc4c9803d1086 0x37ea001c2031dd2 0x21947478ebd143e 0x24dc10f82151036) (w 0x27244d380030442 0xe000803d1086 0x352c27f85431d61 0x306c1938665144a)))) (q (q (q (w 0xf942fd85cf1c56 0x264c2cc861e8037 0x2ff44e5801b0d92 0x80c4da87db07ca) (w 0x272400189c30002 0x2bc46b8d4a8037 0x38ac028881b0652 0x247c36585cf137a)) (q (w 0x16645d18c6f07aa 0x80c4b888bf12b2 0x270c2fd800103c6 0x8844da89c90006) (w 0xf4421801b126e 0x2bc068401d9396 0x155c1e985908047 0x3b9426285c308f6))) (q (q (w 0x1d7454b8a490046 0x10ec0d885930eaa 0x9e42f88c6f18ba 0x173c48f8e2b1852) (w 0x744c986c90d9a 0x80c4b8895b1396 0x24dc110838f0bf6 0xc4e189b50036)) (q (w 0x210c3ed80011392 0x19045e84001807a 0x762ab8c551702 0x30a4240843b031a) (w 0x173c4de89931836 0x269c00086bd0d7e 0x884101897112b6 0x270c4da801b126e)))))) (q (q (q (q (q (w 0x210c3ed89c90006 0x10ec00e4001807a 0x264c6148bb10902 0x1af435f85cf137a) (w 0x80c4b8895b134e 0x26d400d89370442 0x1f6c4e480031386 0x76000803d1086)) (q (w 0x17ec3658f6d1b05 0x1b242e78f6e8047 0x247c63785991326 0x400e89cb0046) (w 0x256c00d89370442 0x270c4e4803d1086 0x3172000c9b50006 0x29c26a400393be))) (q (q (w 0x7608a81e88037 0x8e28d853f15bd 0xde26d85970b81 0x183201dcaa31a61) (w 0x19f45db403d9a32 0x2f141688b5a80a3 0x1fe11381f680df 0x174a04ec6f30d3d)) (q (w 0x448140d18516 0x7644eb81848003 0x5f44eb80f281a7 0x42607281e081ab) (w 0x375208bc0b5195d 0x5cc079411b801e 0x76208ec07d03b2 0x57a090c0710346)))) (q (q (q (w 0x1cd45de82e504de 0x1c6417d830114be 0x23c7358e6d0e2e 0xe3c1ff415b854e) (w 0x57e11681f682bb 0x16020c4c30913b9 0x32f426b418b8b32 0x6463bd84c6831b)) (q (w 0x14120d8c4e10425 0x53c44e41b581d2 0xb4c07941c182a2 0x1e442c341c5859a) (w 0x440058de28407 0x84e6118cb6840f 0x9d61d683a512c5 0x2eb2145c8df0d71))) (q (q (w 0x24447c142b18bf6 0x16c03484be8583 0xb9e7aa894285af 0xbf65db8da10d61) (w 0xbfe2638aa3178d 0xc0e2fd8bad1769 0x2a845d8863b0b9d 0x80c50743458c12)) (q (w 0x1d8c4b64357833a 0x1b0435e890f0b9e 0x2354564875513de 0x20341c882f7063a) (w 0x38843218487145e 0x17ec5d680511252 0x2edc33b867f068a 0x6ea1afc6fd0712))))) (q (q (q (q (w 0x440058641088a 0x1bc5e28dff002a 0x177c33f835f11ba 0x1442fd8bad068a) (w 0x244a028ce27176e 0x6320ddcef9185a 0x8240864345800e 0x2ed423285ee821b)) (q (w 0xdde18b865686bf 0xe1e12082450c39 0x198a100c18f0401 0x17a4176439189ee) (w 0xf741a743bf8cba 0xd3e460834e87a3 0x19921e9c4811121 0x48c0ec43df8bfe))) (q (q (w 0x21f42e8888487c3 0x212443c8873110e 0x102645b8e8487eb 0x105e4bf869111fd) (w 0x1ac2214c36d18f1 0xdf416f443d8bce 0x11063af8a750806 0x5be04f8d0d02dd)) (q (w 0x1ae2222c3a31bb1 0xbb207cc6b101f2 0x170a22dc2f1184a 0x166c2c2447d89be) (w 0x12265e984d48907 0x3422246c5570b7d 0xb9617182e51e16 0x38fa17fc09105fd)))) (q (q (q (w 0x1256208840f052a 0x23b2241c1930905 0x32240fb44a19526 0xc2c18883968947) (w 0xbfa1cbc40107fe 0x26ec4b7880f0902 0x67448e42ff9032 0x197479244a99322)) (q (w 0x2d46748b8b163a 0x13f618382de89f3 0x16fa236c46d0a09 0x3132282c62918fe) (w 0x26040f3450b8786 0x195a28cc08f09da 0x8c46a841918322 0xe3c09a8aae8a3b))) (q (q (w 0x14b630284788a4b 0x5ec0bf84751645 0x3a607481088a7f 0x2642084cd3112e9) (w 0x82c41e45899366 0x1cc02545919106 0x16641e94073800e 0x16861e08de08b27)) (q (w 0x218c443809f0b11 0x22c4c96f138e 0x90c0f345a58d86 0x15c41d74243833a) (w 0x121c33c89491b86 0x1322243c25b04c2 0x1b1c000457189c6 0x1fe423d8b588b53))))))) (q (q (q (q (q (q (w 0x1a442d488ea8b5f 0x174e19284128b77 0x17e63468cfd1105 0x1bf42988abd0aed) (w 0x42c0fd45779b86 0x2300c0c11482 0x1b144b246058cf6 0x25dc2fc89b88c3f)) (q (w 0x108426b45f98d1a 0x12b426a441f883e 0x8bc640462389ae 0x18ce36280008c63) (w 0x18de198832b1c05 0x199231cc32d1c41 0x1824332463b8652 0x19062ee8f048c7f))) (q (q (w 0x102a00dc01b0185 0x3cd2061c331074e 0xf9402846438366 0x30e11b80c280a3) (w 0x45a08dc0130235 0x89c0904117855e 0x191e1128a848243 0x3c2a329cf5519c5)) (q (w 0x167419c46578766 0x199e217889a8673 0x1ca104c2090a49 0x3d645b0407384b6) (w 0x19d67aa8ba88a4b 0x3bc233ecf551b41 0x83c1bc467f83c6 0xd7e5d6835e86f3)))) (q (q (q (w 0x311a103c267040d 0xac424342418482 0x6e003801a84cf 0x146208ec2310239) (w 0x10cc33344878612 0x10fe2cc843e8867 0x23c18289e503cd 0xe9c1d0800a811f)) (q (w 0x2d6c1338d48860b 0x69c5674267945e 0x199e51a80208a33 0x11a201dc03b03d1) (w 0x1252340cc4908a2 0x194a341c8c10466 0x346c22580071de6 0x153234fcd051a06))) (q (q (w 0xf3467746b78cda 0xc6458484108d7b 0x1b0602b8ed08d7f 0x2062365cf691119) (w 0x137c3ba46cd8126 0x1bfe43d88828de7 0x21ca2fcc5f91a79 0x1c043b6421d843a)) (q (w 0xa94154811f00da 0x1b61dd81c70392 0x23da08fc8550b05 0x7820e3c837026a) (w 0x6e60df81b900b2 0x6040bf82370091 0x1c061198a788303 0x21cc4468c8f10e9))))) (q (q (q (q (w 0x674487470590fa 0x37a2383c87912ca 0x1b9440a470b833a 0x1c3602f81be8dcb) (w 0x26c437283d31319 0x1272391c4731b1e 0x3b4c208472f80c6 0x1ce66ce89968e63)) (q (w 0x4264ba89c70212 0x384a3a0c7f31371 0x24e23a1c1ff03ba 0x119427f47599696) (w 0x1f8c2cc8b328ec3 0x1d8e7428e9514da 0x8a298c5310d09 0x1a3c48c445d88ba))) (q (q (w 0x120430b476f91d6 0x1dc67428a6d0fc6 0x24b40f4838f0005 0x23dc48981c7106e) (w 0x4361e4810c8007 0x1c1c48789291066 0x4d4396470791e6 0x1dde57d8dea8ee7)) (q (w 0xe744438c6f1115 0x208c70a83c9087e 0x2234589887310ea 0xe76794887910fa) (w 0x21d444383170ffd 0x27b446647058e0a 0x241c10488468ef7 0x1e462cc89748f0b)))) (q (q (q (w 0x17043ce87f90ee1 0x21441ea89228ee3 0x6e40ed43d59556 0x1e463c889648373) (w 0x3b1a3cdcded1259 0x1ed632c865509be 0x1f0e76088c119b9 0x316a3ebc3c91931)) (q (w 0x137c49445738ae6 0x137c48e47db926a 0x52401381fa8fbf 0xc8c31f414983fe) (w 0x170c26e8e708c7f 0xaf437544dd8b7e 0xffc14386d9193e 0xae412042bd8802))) (q (q (w 0x1561dc83b700aa 0x110c46e8f5309e5 0x1b6458183ba8483 0x13ce35486708573) (w 0x149632f86dd0a49 0x1bfa32fc0cb0d9d 0x14d435a88d308ce 0x10e429785291452)) (q (w 0x1b1c2e688771102 0x60c1b7817c88cf 0x63c71d88508a53 0x24b20c7ce231226) (w 0x12fa36ec837071e 0x322c47b46ff80c6 0xdde27183768fcf 0x20a4271c557156d)))))) (q (q (q (q (q (w 0x135403189f88fe7 0x32a40dc9fb14d2 0x2467948238d8a 0x20f61d18d769053) (w 0x2d6a421c5070b01 0xa1242aca2f096a 0x15a42a848658d3a 0xe4c607487b8a1a)) (q (w 0x1e121c9c8451272 0x22344ba893b013e 0x37ac22087be8f0b 0x241c4e089750442) (w 0x39da440c8471dce 0x22044cb48899dee 0x100c1fe8f2c9103 0x208410d882e9123))) (q (q (w 0x2c2c01a83449137 0xeea1a2c0c105ea 0x51464648b79786 0x2dec5628e631a7e) (w 0xd5c5cf8b6a917f 0xa5472048cf833a 0xa7e14f847691ab 0x11de36286bb0f35)) (q (w 0x1c4095837303b9 0x396c58d479b801e 0x11bc45c48d7926a 0x12cc2578ba09173) (w 0x23a635d800091cb 0x252481c02b15e1 0x12e40ee45f98bf2 0x1aa16cc08105b2)))) (q (q (q (w 0x2c7c24780751846 0x142c044b9814e 0x3bfc3d4400596ea 0x246607d8c729223) (w 0x50c3138a2f1151 0xd741ca89050daa 0x1b9c37583970e12 0x224c47c83c90dc6)) (q (w 0xc2c18882f711de 0x9f46d789b68287 0x4f404a8c9718a2 0x23cc3aa87ed0286) (w 0x244045874905de 0x24645a683b9010a 0x184c1d982a30552 0xf2404780210da2))) (q (q (w 0xbdc09788fb11f2 0xb0a177c30b0622 0x1b1438d898d0ce6 0x20ac62889b5136e) (w 0x50c09e8131012a 0x23cc04280870116 0x1d543f68bc703ce 0xeec3a787490dea)) (q (w 0x23ec1e483b305de 0x21b209ec389025e 0xee404580fb06a6 0xaa438a874903ce) (w 0x4f42008a2b0eaa 0x4f647788930792 0x198418e83231945 0xd441ac86d50c4e))))) (q (q (q (q (w 0x285445483490bf6 0x325c6288b0a8287 0x50e47d8143012a 0xc5c32a86970e7d) (w 0x18a458c86d50a46 0x1bb439e81431202 0x21c04582a301f6 0xeec1dc88f3010a)) (q (w 0x1fbc5608bc703ce 0x1d5c3ad87150e92 0x23c01083b30eaa 0x4bc47788930792) (w 0xc5c09e8900810f 0xf240438c6107fe 0x15dc29e8724810f 0x56422d86950bc2))) (q (q (w 0xa8c34a8daf073e 0x184c36883890e8e 0x18542c38df2827b 0x4f4482869b0daa) (w 0x1cec00083490206 0xc5c37586fb1202 0xa941a982f70622 0xeec1dc8c6107fe)) (q (w 0x297c54d87ef0eaa 0x21c0f287170e2a 0x23c01088f91126 0x4b40f240878792) (w 0x21e1e480871486 0x23e0a8814f0f55 0x4b60d180a303e9 0x24844df8afb05b9)))) (q (q (q (w 0x6f41128578827b 0x155460d850d0b52 0x2462484510d02 0x43488983000e) (w 0x1eaa0a1c633136e 0xe4a0acc1a30342 0x8bc1158939078e 0x1e742e084e1103a)) (q (w 0x120c3cb8a570ebe 0x26fc24081ff0b36 0x18cc742868b0b4a 0x24840ac8b9b0457) (w 0x7f40fd8143035e 0x1a444c18c5112e6 0x50e34589ab136e 0x3172152c6bb1d29))) (q (q (w 0x3a5475b82dd9496 0x89c49c82c10d76 0x3a1400088670452 0x24840ff814b0c66) (w 0x1a444c184c10d16 0x1a2c49081430456 0x36ac27c861085df 0x5445c58d0519d2)) (q (w 0x436382ee8623 0x50c047831112e6 0x1a2c3488983136e 0x2e6c10a840885df) (w 0xd26345892112e6 0x398c1a9c79d1d5d 0x854241813d14ae 0xd2435d8d591f02)))))))) (q (q (q (q (q (w 0x61c0d780651242 0xbbc69281f91736 0x211418889730902 0x50c0a8814b011e) (w 0x26dc00086911306 0x16944df86331d0a 0x3d3c1a941438d16 0x46c7318a57064e)) (q (w 0x3e044b9813d1b16 0x1944908e07163a 0x23c0d7815900ce 0x7ec0c381510296) (w 0x26fc3198e8503f2 0x1aec74a868b0b4a 0x1a444c18001136e 0xb0416e8eae835f))) (q (q (w 0x8a411282271272 0x1a2c4b9822b10ce 0x8a41c9422b83fe 0x120c30e83b510ce) (w 0x1d7c52b87f90b0a 0x13642e087a70f3a 0x2c7426a814b08f6 0x26ac115844b18a2)) (q (w 0x171c2d289bf1d0a 0x6bc0ff8e950286 0x44db86bb0f5a 0x1a2c31986911306) (w 0x8ae3638920835f 0x6be000868b035e 0x2e6c4b9818706a9 0x52c1128c5103fa)))) (q (q (q (w 0x26ac4db86911306 0x16944df86331d0a 0x7fc34581af138a 0x1e742d78b1c85df) (w 0x260c2768e790ee2 0x18a474289b70d22 0x8aa188c68b137e 0x8bc49c82c1172e)) (q (w 0x1eb43148311103a 0xbbc42288e91d2a 0x26fc319800103fe 0x27140a185c70b4a) (w 0xa92115c68b035e 0xb06240800116b2 0x1e546c58e070549 0x2c744b982c10f7a))) (q (q (w 0x544047815900ce 0x8ac0fc81fb030e 0x50c2e381af138a 0x26dc00086911306) (w 0x16944df86331d0a 0x329c3d541438d16 0x56605e80b7011e 0x50c68d866f1809)) (q (w 0x26dc34889830002 0x2143d681b0835f 0x50c0ac89730902 0x1a444c18001136e) (w 0x3a1434585a5137e 0x57a115c8e90c66 0x2a440c382c18296 0x87c1118d43108a))))) (q (w 0x21411587ad09c2 0x50c0ac89730902 0x1a444c18001136e 0x3a1434585a5137e) (w 0x115c8e90c66 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,242),(1,4422040718791808723724159963881486),(2,258938448297058821765872230395646399585404398933721094),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,7674777888649368551563),(14,6775032974612055878588697816588302),(16,1425454),(17,3689749680743579713554),(18,127242025229758921382625287),(23,118761685377159),(27,1585317101915709472),(28,869296994677686418),(29,34155069322960886986620942),(30,8855486620552029077654),(37,435805674616520401644369838214),(39,309515235402071392051897032733),(40,1139547611097399374),(41,454634856505781752285016908601761049657410),(42,52174349017582079009859655311515041832),(54,1925026923132544780176493977511391988094770153046390546448),(55,1121528813870252205),(57,53199119357152700186869899),(63,716158662750683281),(65,774704908217745549),(67,309517350985362219609727647761),(71,9150553421901131235448),(74,14362820694),(76,117570471175457090184601610),(78,4464621016580431929376),(80,1582191371073917348503010435743750),(85,264946674421302480245042307086),(86,1040445877024596103),(97,869298093518168209),(100,927837191354318991),(101,1094496220117393614),(104,297137347494716231541116469282),(105,310372248648528833011484091986929035346056),(106,310374242490502703344517289643383903584392),(116,66498631664601462463430801),(124,9187523502581048737944),(127,6368924221690545855929420603539496),(130,544757696257681158551681302668),(132,827020117424760862824603811854),(134,37781330205429360616488985),(138,100953275899579284265820174),(139,1085463729074856075),(140,703177750965524787600633831443),(141,96768768565387),(142,4462667441652123926058495919726737),(143,27808651527870649867649038),(144,8117283551094550700171),(150,5903674262249538723979),(153,1012654900665982928595003260938),(155,117658348617751),(156,58337460004466084392616056),(158,41210814413745933865844880046157168666),(161,136350113316919),(164,716156462586454049),(170,117657945956491),(172,614091710252454354856151474296),(173,145657470237971673661908501195201980801034),(174,11806208974138932199449),(175,869282149592932502),(183,23878683261842879380979743),(187,8006720191238593806480),(192,4381495708741934918596408827347078),(196,11142342353119804121105),(197,1558314196654506058),(198,8634058125027579117706),(199,8043618172539943247899),(200,34156139261164601313984526),(202,117570471193471488694116358),(204,111234457600773039487164461),(207,138553297944777),(215,136350113259575),(216,3394556734617197617166),(218,8855378519866314465441),(220,4462669911486872350414054800654482),(221,86446239720617418101612566),(224,7932964730244871307328),(225,616559426170573551440281337888),(226,7674696810111240904840),(227,981868287690530839),(249,5903674260600472608903),(256,10551947467966604615705),(257,1292583126337929242),(259,8412526041763293757582),(260,2398324453952106733582),(265,9335106457972940046507),(267,70730683838633239379574991),(270,38884340952089902412651269944559009806),(277,136350112604177),(288,596756015640326154993389813899),(289,2170470394863982308192167309598734),(291,873790146729820294),(292,873792345753075846),(293,3394556734618204373009),(294,124804368777350),(295,75264524556531677361733805),(296,4612095886679368613917),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(307,5111783787710920992413176739266705),(310,2089335797133173826439968242941962),(312,9187573055923462799541),(313,1121528811319795872),(314,9187505471138766872729),(316,1040455773166362759),(317,1040455772025503878),(318,126455112851590),(319,126455515504774),(321,869290946692645017),(322,1621361843598065703),(325,9187564043775399035049),(327,1053944579802652841),(333,109413823348873),(335,128102769434758),(338,16644989052),(341,1121502422235349149),(344,136905372786883),(345,1053944579064430763),(346,1053944578930204810),(348,37782916774041237999403034),(350,64475265903537215234865257122017591328),(351,100954604024655382099607599),(352,968380033428308121),(353,1711436585662898236),(363,8707854109071897878667),(364,507612242114560930430376452250),(366,13023964301730452537376),(368,264946977058585738679398121486),(370,747788327911460538984306098190),(371,14497112150),(382,616567892931419408538531381442),(383,4868357723079779336615812139311130),(385,75264524642109967228846280),(386,8412584594056007590023),(412,37782879876059936313393181),(414,1080969475564880016),(415,874060931337305936670510252112),(418,70730646931628243079741599),(419,63145348290970494991996903881989120026),(421,9003105606938620502163),(422,102266662445202),(423,477901681577526655508297228434),(427,27506087995559712257204238),(431,8560329705974331482318),(432,63140865398122214537117884574230708290),(433,128150416794022560659816468),(435,267427390608980068933149515790),(436,66497856869826268782346380),(437,66496823744058005491163275),(443,13577312604387052888081),(444,414374598507970577),(451,199018785882147),(456,1085497266461343889),(460,114857140314784724117061689),(461,132505983885488),(462,41875611064752729560320977636286464030),(479,72846377854976078946623658),(488,58337570689430827004280978),(489,3948017612972643049489),(490,1135009371148263485),(493,75264524556531677361873069),(495,1085494517749383337),(496,66496823744058005826723980),(498,139104932995265),(505,2434136767347830231678982132613144),(506,4868357726708844525028054034284574),(509,27808651527886044909617183),(510,11806479192865622130736),(514,9187577545776375799960),(518,69823436044572409724002442),(522,80273610948675),(523,15705227370),(527,13893132430),(531,2434178862145459580921602126446626),(532,136904768463029),(537,118210990121095),(539,75264524637588222035337232),(542,9187577554025263595719),(543,69820078277728850099691580),(544,130868618297737561342558240),(546,1121529913448865973),(553,73450914556265487358607560),(554,1049465170840576134),(555,1035945575462789254),(557,1035924683063902376),(558,3689749680743915290642),(559,2535581007247792619714919440703520),(563,5050921700899005575513860916625438),(564,9150666051479267909830),(566,1080983221607956624),(568,1085473624679514269),(569,15436726350),(571,133603548438592),(574,1585329197147611168),(577,1558295503815794717),(579,34156139112519972201644049),(580,936862535235543207),(582,193528609865760),(586,8412584595705812050080),(587,616566683046265496742223143065),(589,1053962173263995018),(590,1053962173398212746),(592,8892177421424763863094),(593,5903674262249538633782),(594,72845455256526777952116878),(595,1049465168827113642),(596,8855419042361449373723),(597,8892357580805304238225),(600,596757829619378413292070903953),(604,936862535705043083),(606,9298244509318241714317),(622,1010265462141132818458998226976),(625,1585386374235381792),(633,75264598438093461523153074),(634,8523382168583667310797),(637,7708226831593123118503808989888592),(638,11142342363015744405542),(640,131955422773392),(641,117112015798416),(642,5050797891779629989605933996245024),(644,1522263958689046546),(645,1012669107979486760398422941730),(647,118211795427475),(651,981902380739747986),(652,986375740105891990),(654,65289410557456870878118033),(656,9187577558973267247304),(658,1085496168627806416),(660,7969808679346279465096),(662,69823436013043914066174088),(664,1135043461982658740),(668,4169432585602442068000),(671,4624936620792319960538468557439124),(672,3394610784961363705887),(673,1121528813870096557),(679,68916704763853643288092819),(690,69520392757271530147299462),(696,12322933991431280402446),(697,75264192587193745604616345),(703,874044004309795995606527475792),(708,41875550224951558840868848560834469920),(712,1035914785915191329),(713,4612167953620597465105),(720,106115220611105),(722,235),(724,187),(725,8412710713539151020189),(728,9335079443521531822237),(730,309519165923766794971609792538),(731,777458686794466667999950790679),(732,34155401175202479317590030),(733,712762),(738,37783101309035418944249882),(740,23757373539),(742,15705358563),(743,16242262243),(744,34156102417216048789192733),(745,869295894897623185),(746,708171221535739103332985470998),(747,34155548960837447029350425),(753,8855491084563197567006),(754,1121523315305357481),(764,76170813119897923394715680),(768,932341340871843987),(770,16712114357),(774,1080992019110232232),(775,623996742093032377854448730280),(780,896344759624742151614636867626),(783,133604487938126),(785,113813212414094),(790,1094493471136538771),(791,16108011632),(792,932351236409311377),(793,219),(794,7707909931336695836263705259753531),(795,68915892971991565759291526),(796,72845381559633472119963726),(797,1085495067505189009),(798,11585037196439035723823),(799,1121528812326477993),(800,130304208887976),(801,842260551895662620),(802,1121515067424448672),(803,87421711753363),(804,76171182140358783877128334),(805,1135039063399415980),(806,1080994218401956011),(807,1135037413930541228),(809,972895730300936330),(811,72544182901655031775617067),(815,76170960707363512923046074),(819,932341891298746414),(826,8486475169637500305608),(830,8597218685024632193230),(831,708167596529302768272017711126),(833,8412584595705207955609),(834,1135043461982617780),(841,1751966232590598198),(847,69823878815974173909311662),(849,981890282486972449),(850,124523824041323385426673696),(859,9039999095636198351046),(862,14020088509751536082989),(863,869290946961080462),(864,3813538712263482532463274011779211),(869,9297870661063897899023),(870,8855085735304879267855),(877,1139547611231748280),(878,8043645190834743615543),(879,58337054090517623562469515),(880,118761685573767),(881,14351864145614343323654),(882,15436218384),(883,14499438098204019736582),(884,534855082268526168386226962446),(885,14315123789751604543522),(887,15089733908562725388294),(888,15089887040847405711394),(889,37783101309046414865858589),(891,3547451),(892,1053947876525031457),(894,1121528813870317752),(895,71334740861516985543000203),(896,869290946961055897),(897,1134993977985957921),(898,41875550185329618828039415126827466782),(899,4422075382927551971043691956125727),(901,104576031409769848825667615),(902,8043618172539877081231),(903,85771571175457),(904,3514653),(905,3547421),(906,3383583),(909,1121530462063755417),(910,3547423),(911,1558295504352665629),(912,5111761502069282085085689812615227),(913,4888640140846853606863975239254108),(915,1837534625510637622),(916,788217906391629963),(917,2170470394864720200476963125854239),(918,37782289530698984778358806),(919,1053962173398212751),(920,7600927856462121926737),(921,27808651518886542639063071),(922,3481903),(924,9298212975317508284491),(928,16913318012),(929,66498004475292510776819745),(930,896306371543924372040243961903),(932,3383611),(933,37781330205429361757511722),(936,1080983771161509969),(937,80273610948709),(940,1116998271308333089),(943,3547457),(944,941365585509933200),(945,5111781309109910651090365283819546),(946,3285347),(947,3285353),(948,126456723341345),(949,14942313105852063088706),(950,15052993570294320398402),(951,15436562490),(953,309512515835486095948766240793),(954,37783101309046964621672477),(955,60152597426261308719339885742076420175),(956,711649014735487006),(957,4624921765511848427887129443590280),(959,3481935),(960,3514703),(962,623984046563803188568453939247),(964,1035908187906162790),(966,37782289566727782803955729),(967,2842945),(968,1135026966689980494),(970,3514715),(972,68915893012521213693763723),(973,4462655047742850250367179798225035),(977,3023201),(978,1080944184179867760),(980,702641815480746012),(981,1116972981198831736),(982,1135043460169924701),(983,14206428078128464511811598),(984,1053922586415644778),(986,911200040096166714914433204272),(987,3121521),(988,96768164479022),(989,2974043),(992,3023151),(993,869294244489199649),(994,932341891634348167),(995,396360199998488593),(999,75264118642566722313043984),(1000,74961997935707891241967775),(1003,37782916774043986778521632),(1004,36272091504896278249619508),(1005,1080977173152145472),(1006,264946977058590268120166260767),(1007,1080966170586767418),(1008,11585118278274758623261),(1009,16644915306),(1011,981886976972283931),(1012,109412398870107956041179215),(1013,27808651554915339658027039),(1015,3416445),(1016,27808651491856696322809878),(1017,7140264899977870862888630715940890),(1020,3383659),(1024,109411771653769707727052827),(1025,9187564043225576104141),(1031,131955220938833),(1033,58337017233056073467043871),(1037,69823436044572960352682178),(1041,133605495595214),(1043,684627416971264024),(1044,8966153565948462940307),(1053,810742502202212376),(1054,1121502422638174368),(1057,1558361475721683018),(1061,34156139261156903793066016),(1062,1026942225639629000),(1066,1121528813870227632),(1068,409875946682949654),(1070,810742502202245148),(1074,1621353596187115559),(1079,932333094467485841),(1085,1094492921246458006),(1088,343043510197258061073272750520393330458671),(1092,623994626214580122774450634929),(1095,9187573052624927908041),(1096,792339660444858289422978187312),(1098,7121294494496553648182),(1100,837749804301860922),(1101,864776900562919448),(1102,864771402066083904),(1103,24181431311140196295327758),(1104,96718234826095206831693841),(1106,927821796849270862),(1107,1121523314097250473),(1110,981864992377716826),(1111,37782879758955350617096239),(1112,106115020226720),(1114,70730683825120790760251596),(1115,37783211921946417352228890),(1116,70730757612092687283462342),(1117,1085494517279613073),(1118,9298244509318241714380),(1119,72844938756699913473695889),(1120,106115020071065),(1122,4612172457219889520669),(1124,1135006073687965820),(1126,65289927079803932852248712),(1127,4198949039717762180863334860185614),(1128,878975210514106519097813827618),(1129,102266997989527),(1130,8486335538805383463014),(1131,7464521003396424265348751452274735),(1132,1058460275534569670),(1133,136354006221005),(1134,8892357580805304344770),(1135,1121528812326559913),(1136,5111783787106199801156788100366530),(1137,914318695957930123),(1138,121509928083591),(1139,932353985255563403),(1140,253),(1146,927828388281180175),(1153,114363102060679),(1160,542266100106548402828392579100),(1173,1080977170870444062),(1175,105563317993505),(1183,66196252509633430609363084),(1184,10551893420373096783894),(1187,869298093920854161),(1188,9187573055923462799573),(1189,8117288055794293702795),(1201,1026919682631098536),(1217,1753174),(1218,1855545175058276384),(1219,16913186940),(1222,15436824666),(1226,9150566947541339070491),(1232,1121502421430042769),(1240,15705358442),(1242,1982694),(1243,2031846),(1254,940906974040069923420387377230),(1255,1094495120471548102),(1257,32342160285471892935278609),(1258,1504264403250921542),(1259,1026942225639678146),(1260,8855432564711244300430),(1261,981890282084319265),(1263,2629919),(1264,9298244509318174343337),(1265,73752592536779443454320793),(1267,10551947470165694996502),(1268,1292568830941724704),(1269,981886983818403975),(1270,8412692696941886718105),(1271,3383599),(1272,1585315452715278367),(1273,2892063),(1274,34155548960833047976206358),(1275,1080950781651853342),(1276,69823436044572409723961478),(1277,972895730972352647),(1279,8412692695292820635790),(1280,32644945066126123295170586),(1281,8412670175645416308881),(1282,68916594069877852527411339),(1284,13577312604387052888111),(1285,1585329197147168785),(1286,532359555005559852862892752910),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,103916332540050),(1290,2031703),(1291,2031830),(1292,1884281),(1293,11142315338119512449038),(1295,106114483200145),(1296,936862535705477259),(1297,1135043461982617785),(1298,132506722082992),(1299,1288059732078305294),(1302,37781330205429911647502367),(1304,1121523864993988761),(1306,932341891634380959),(1307,3121505),(1308,968361891486441614),(1310,5903674260600472125494),(1311,11584825526706659319834),(1312,932341340871843994),(1313,86742825904327642453377050),(1314,76168193357941247314985006),(1316,3514721),(1318,176477790928928),(1319,1085473625417785504),(1321,157786093256736),(1322,3121473),(1323,3383643),(1324,2892123),(1325,76472675527300427052908684),(1326,34156102417220997933694990),(1327,3416379),(1328,7600923328665922953231),(1329,1134987379708313724),(1330,6862904954082770862138),(1331,76169447916704787734986908),(1332,1040449725382910154),(1333,130305081319584),(1334,16644685902),(1335,14362869824),(1336,14362591262),(1337,80273610948662),(1338,3547439),(1339,68915892971990466314748043),(1340,869290946961080477),(1342,1884374),(1343,932333094467485835),(1344,14315123807345938333762),(1345,16644292638),(1346,720663362091032723),(1347,842261101920067731),(1348,1139547611231617208),(1349,3394597262067920928800),(1350,788217356300238987),(1351,14430003350),(1352,16644571200),(1353,1085473625686343855),(1354,986406526632845459),(1355,3383631),(1356,4169360520861242884110),(1357,3416411),(1358,9298280537558256320614),(1359,9298028305192797995054),(1360,1139547611231748312),(1362,34156139315207796238442528),(1363,720663362091008139),(1364,100954161428869262558674958),(1365,1134992872366907451),(1368,869298093987979421),(1370,571997214079711165617330774162),(1371,1585335794418778144),(1372,8486340030308973068315),(1375,8855414550312466382990),(1376,3481969),(1377,131955691233424),(1378,788217906391629969),(1379,94905289007684416478355482),(1381,932332544577454225),(1382,76171219020309195453202601),(1384,968361341596418201),(1385,8080646800016091431062),(1386,37783211921949166198521888),(1387,3121515),(1388,720663362091008147),(1389,65289669010057027776749704),(1390,9298010295746184970396),(1391,30226318708694410943070226),(1392,12765709907790410670106),(1393,1135037413930401964),(1395,87421711687819),(1397,11142315338119445266446),(1398,455615435328185125307208048783),(1399,455612715245090992391564951686),(1401,8633913992245169733770),(1402,1040450275608510671),(1403,1135026962529230864),(1404,76171218835662161023672476),(1405,9150639005139001606187),(1406,837705268711596057),(1410,932333094467453063),(1411,1711436585663037469),(1412,103915594293390),(1413,1035924132972314758),(1414,1020120928945470868044624134224),(1415,3416427),(1416,869291496649785497),(1417,1135026963468754974),(1418,1932106368723574816),(1419,1080943079768596527),(1420,14020088508102268911676),(1421,13577366650333239574576),(1422,1040449725315760270),(1423,114363102093451),(1424,7084252354570109820987),(1426,87421241901083),(1427,4169432583403485921312),(1428,968389382498336903),(1429,932356186828955783),(1434,932356186829086879),(1435,515043509754858294182025461899),(1436,66498041301227763498385548),(1437,106115221528736),(1438,279794095989244148338743451662),(1439,977398780709625990),(1441,1094495120471548054),(1442,136905573990569),(1443,783705503623798799),(1447,127007620407462),(1448,1292566082363932698),(1450,73752592532275843088703636),(1451,4169378540207890579470),(1452,13356005721448725102666),(1453,1121528813870252208),(1454,869298094524833945),(1455,869291496448450713),(1460,3246987262537337356310),(1461,3246987262537337356302),(1465,1040449725517127830),(1466,1558314196654440474),(1467,86865781112865),(1468,623965304487001026723236462639),(1469,788217356233130129),(1471,1589814654229102662),(1472,3246987288378746650656),(1473,1657386792527921231),(1474,7379494858986439647366),(1475,1585333594590093344),(1476,869295894494970001),(1477,1044962122311327951),(1479,1040445326933483655),(1480,869297544769020057),(1481,15637995687),(1482,8043708243427744768027),(1484,87421510402081),(1485,16644276252),(1486,118761685926023),(1493,119310837670039),(1494,15571148995),(1495,190771442090016),(1497,37783212016548400826384464),(1499,1121530463808970968),(1500,1053947876122378273),(1502,94904624852840169098043423),(1503,1080992019110232231),(1504,12765561280205473407007),(1506,1121528814205984976),(1507,10551893412126692425745),(1509,11806208971389683367961),(1510,119861331779735),(1511,1121523315305160857),(1513,11879637135),(1516,7121168379410651947062),(1517,34155069322960886986653713),(1518,623997044324487282064988283088),(1519,4169432583401271197713),(1520,13355929156955451023402),(1521,4169450597799847788561),(1522,309519165923766794971811274812),(1523,564558995374124356240726499467),(1524,96768432914478),(1525,1860037229746470938),(1529,968361891486376071),(1530,72542670448848202592682128),(1531,1085473625619144864),(1532,13577366650333239771216),(1533,1121528812863496361),(1535,34155991687204313848217632),(1536,7018337715373481954060030478090332),(1537,544757697290793403921059741836),(1538,118211594018951),(1540,27808651491857247890653213),(1541,972895731106177177),(1542,70427898814747242860322966),(1543,1441187618913452057),(1544,68916704736828746720600217),(1545,14020088509751939129436),(1546,118761684885575),(1547,8486340029207381065789),(1549,1085494518957662409),(1551,1085473625686147217),(1552,1121523315976626377),(1553,114363102224523),(1555,75264044855604722401665196),(1558,86445058993852977741291542),(1559,4612208486567603830816),(1560,10551893412126692392977),(1561,1040450275608019079),(1562,3394561215127013769238),(1563,70730204160225930347012234),(1566,9298244509318174605513),(1572,1040450275608092807),(1574,123616834470152191827386402),(1576,8523422700980246069390),(1577,981886983952621703),(1578,9187505488733838868674),(1579,774704907479539853),(1580,1121502421899804825),(1581,1121523865061171353),(1582,11806479192865622130720),(1584,11806479192865622065184),(1589,37782289566731082144284704),(1591,616566985867709920896671506464),(1592,9298244509318174679241),(1597,113808983597131),(1598,95668787273871),(1601,12765561280206010277917),(1602,116009685147786),(1603,16644694215),(1604,716158662817660982),(1607,37782289530702285125320736),(1608,579421832554398342737652990090),(1609,14020088505352482938909),(1610,1085473625216540847),(1611,8412683685340961161351),(1613,309519165923712737481087778833),(1614,123615100291544634567647238),(1615,114859759342597481028821024),(1616,122407096840658888262115334),(1617,98967590600758),(1618,1044943972315480118),(1620,868406),(1621,66498483964537087903039633),(1622,321263112565330333312722423503567937839244),(1623,1085463729074946190),(1624,737334),(1625,932356186829086859),(1626,1015862),(1628,1085463728604979342),(1630,70730204160228680669446282),(1631,3394610785512663367712),(1632,842260551895662646),(1633,869291496448458905),(1635,869298643206905910),(1636,8117414157133615882380),(1638,128108541042822),(1639,85770296336438),(1641,869295894964723857),(1642,869298644482064438),(1643,94905289007702009469853725),(1644,869296444452053046),(1645,409871548636438542),(1646,86871888756769),(1647,5111761502066994175337067939487770),(1648,968388282986668167),(1650,986406526565638286),(1651,837768498281513018),(1652,968388282986913931),(1653,8633913992245169840270),(1654,8412683685342639022215),(1656,8486470663288824971407),(1658,7158124910807975280774),(1659,7637740263871517638790),(1660,8043748777478558138458),(1662,4612095893826194112543),(1663,968376734960574611),(1664,968361341193633816),(1665,1040455773166624934),(1666,8523413693780991524998),(1671,125908511481958),(1673,936862535705018507),(1675,1044962121573064870),(1677,127008760782983),(1678,1121528813870399654),(1679,118477903405421912725274630),(1680,11585118260682304167978),(1681,87971601760271),(1682,720663362090942603),(1685,105563720646689),(1686,1585335794216992797),(1687,14631485530),(1689,7600923336362504347663),(1691,8486295003659353809030),(1693,8412526042313250930856),(1695,788217906391621767),(1696,986376289995923603),(1698,810742502202261534),(1699,7084337941660231131169),(1701,9298244509318241452204),(1702,264946673646399610962649014286),(1703,1094503917638443174),(1705,87421443252359),(1706,65289410570967669760229511),(1707,1121529912375025817),(1708,138553096110173),(1709,12765561280206010277919),(1710,871585959134110393705593700384),(1712,8486335536606225973407),(1713,12483264570),(1714,3763581675990113648674),(1715,12322906976431257542726),(1716,968361891486474387),(1717,788217355763310608),(1718,9187505475537685807239),(1720,9187577554024525258919),(1722,648561780674912271),(1724,8154420235271450837128),(1725,55617118610871343442477204),(1726,752189109372567687),(1727,1121502421899878560),(1730,8855491110951476633678),(1731,1585329197416046624),(1733,12765628834750780792858),(1735,132506788806686),(1737,13355929156955920621615),(1739,1121523315976298665),(1740,1080962878159519856),(1741,851277098341736614),(1743,972895727415115923),(1745,96768768655499),(1746,7121294485151041167390),(1748,9187347845151808798750),(1750,532372856252041408883350126726),(1751,9298280541963685331113),(1752,896308694488260742),(1755,131955220422710),(1756,869293696008462390),(1757,65288783476248604570755208),(1758,9298244509318241558704),(1759,716156463526002742),(1760,1121523863517569184),(1761,1121530463808970936),(1762,1135020365459718225),(1763,8744810635517526139046),(1764,1135035763588415581),(1766,16175112368),(1767,37783101309053563033845792),(1768,13356005721448725102634),(1769,864776894657339417),(1774,932341339932188702),(1775,58337459954917691727519774),(1778,1116991675178483832),(1779,37783101309051361929986065),(1781,13355924648408021327914),(1783,1562817797959680060),(1786,68915893012529460567990440),(1787,12482986042),(1788,102262970753082),(1791,124806650757288),(1792,1026919682631073959),(1796,1121502422705234089),(1800,5050854819189338533398784720363552),(1801,105563720744993),(1803,10604068894),(1804,9187577554575019221164),(1805,1085495066498539680),(1806,1053941280395296874),(1807,12765628834200420605963),(1808,927840490828922958),(1810,264946977058585753522872246294),(1812,85772108693537),(1813,9187564043226314031272),(1814,2072805),(1815,968380033428299918),(1817,225322920576877649162462814222),(1818,1053944571010342955),(1819,2031858),(1820,70729023428980979902242951),(1821,711654509138894875),(1823,1026919682966642856),(1824,1035926881885814886),(1825,225322920576877649162462814225),(1828,1085495067438088337),(1829,869298093987979409),(1830,74962366951659658565591218),(1831,11806425149670160719904),(1832,11806208974138932191257),(1833,9187311814154826997899),(1835,986394431937814670),(1836,16711983320),(1837,1080969473349263407),(1838,792357796103220073476047437872),(1839,5801308950768048777645503533146144),(1840,869298093920878737),(1841,1085463728873529489),(1846,264946673646399610962649014289),(1847,14942425704639981224002),(1849,27112816739),(1850,13578388967448719728672),(1852,12987070839973459787793),(1853,932341891634380939),(1854,8560329705971848167591),(1855,623997044324487282614945054891),(1856,106115288629401),(1858,16644784218),(1860,7708172341677700124820318760296474),(1861,1121529912375124149),(1862,869298093987930257),(1863,1121502422235340957),(1864,747786513489713412628992614414),(1865,8855491099955487432747),(1866,16913465468),(1867,7600896314764337471503),(1869,16644522042),(1872,105563317084191),(1873,86871619674145),(1874,16644964464),(1875,15436283928),(1876,981883686357368922),(1877,86871888822305),(1878,869295894763380881),(1880,869298093786652817),(1881,810742502202146832),(1882,6641602578040793268257),(1884,106394770266998495116984352),(1885,869293696008462448),(1886,1121502421430018193),(1887,86871619411985),(1888,86871620321313),(1890,8043708236831480209423),(1892,927827295346475041),(1893,9298140881440928931873),(1894,1080949682677350433),(1895,940910601039015841510602686524),(1896,465519862336850895076083253388),(1898,9298140900131283918875),(1899,8043649714780571410522),(1901,871575681714783856259198812192),(1903,708167595791243854139286085654),(1904,1117012018358452376),(1905,8412584596254762442891),(1907,9298212957725321977899),(1911,1040450275608486038),(1913,69823878775441777262977166),(1915,9298244509318174482601),(1917,869295894494912657),(1918,932333094467510411),(1919,986376289995858059),(1923,837753103238774817),(1924,133600326926352),(1927,869297544030838929),(1929,74960522110598757613805688),(1931,8486484144393913065499),(1932,8855473062466562695215),(1933,9298140877040802046033),(1934,869295894897729693),(1940,105563720712225),(1942,864793393237540897),(1947,56825306493165181198278796),(1948,927847086958428193),(1949,1035933478015516705),(1950,7084261373319203307553),(1951,62871558931738411075223692),(1953,62870636581023926715531404),(1955,4612231004014441357344),(1956,72846193301955953345216706),(1957,30225248662412552969740306),(1958,83572547919905),(1959,105563586428961),(1962,14497276099),(1963,7600761188634916790331),(1966,37783101309046414865981457),(1967,968370137823649937),(1970,932333094467477639),(1973,136904567160984),(1976,76171514199766513923932334),(1978,972895731106586825),(1979,6862837375893064073265),(1986,856730678146176996341057290266),(1989,72846414644858892733243558),(1990,27808651527885493341773846),(1994,309512515798619631599208366097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd42df81871731 0x1df454b8a9b0f3a 0x155c2aa843b0996 0x1eac3d686e90a2a) (w 0x8ac40e80a3011e 0x25cc2408085035e 0x44db814302b2 0x16944df86911306)) (q (w 0x3a543198e850d16 0x1a2c445808f91d2 0x16645068b568287 0x3b2a0acc6911306) (w 0x15bc54c8b570d76 0x1a444c180010aae 0x1b0c39781fc835f 0xc240c88627097e))) (q (q (w 0x61c54680790042 0x111c21c858714c6 0x3564283850d08a2 0x154c4dc881f135e) (w 0x18b435d86e90aa2 0x2a3c0ac8501035e 0x131c3be8a9b0d1e 0x15ec0658651101e)) (q (w 0x260c0a184c10002 0xa1417141598d22 0x24ea0c8c3090cb2 0x8439482291142) (w 0x1dac0d187b30322 0x361c28f85611ab2 0x211c10f8a0b006e 0x207c4d6895f14c6)))) (q (q (q (w 0x29d43af868b0d76 0x2a5c3e4879d0f06 0x15ec328880f098e 0x2ad20d7c4c10002) (w 0x87c00c422b9d16 0xa160a781511a02 0xc240c884610cb1 0x64436188168323)) (q (w 0x1fa414287290042 0x1e1c3b287670b92 0x146c0ff81010a12 0x2d5c6c38581030e) (w 0x53c0d7859916ea 0x1f240ac81510296 0x29d454d8b0f0f3a 0x131c3c1877d152e))) (q (q (w 0x1a3c3458651101e 0x434889830982 0x2a5c52b80048203 0x1e740448159811a) (w 0x3c1c2708ab70362 0x225c348868f100e 0x782044c5991216 0x19ec1138dc306de)) (q (w 0x12f419c88530852 0x12ac15388af1bfe 0xca47b580211ee2 0xac419a8337065e) (w 0xbdc2b3856f0bf6 0x260c260857b0196 0x22220c8c0010d22 0x2adc5308e291d1e))))) (q (q (q (q (w 0x1ef453a8a491436 0xa9c4578deb0f7e 0x260c2b785570982 0x171c0c882f70d22) (w 0x202427085bc835f 0x1d7c524889108ee 0x12171c7bf0f7a 0x5640d84005811a)) (q (w 0x20bc2de821f0f3a 0x1a3c23b8809124a 0x31aa046c0010d22 0x2f1426c808d1e9a) (w 0x18741c386270552 0x370c1c482e30c2e 0x436383270cd2 0x1a444c1856f0aae))) (q (q (w 0x2362e3848105ee 0x64404681af0041 0x68c0d08246811b 0xc9c0fe81fb047a) (w 0x3dc45e980351756 0x64404685f10bde 0x15bc26085fb0562 0x24ea01ac6911306)) (q (w 0x2a5c15f8a9f1796 0x170c3d3879d0ebe 0xbdc40f8dc5043e 0x3dc42e38880811b) (w 0xcdc194893b0042 0x120401a8847011a 0x155c32883b30c26 0x15ec35d82f70ade)))) (q (q (q (w 0x1a444c180010982 0x1b0c4e04035811e 0x2ee46358932811b 0x11141968e1c82b3) (w 0xd404681591dee 0xbdc2b785570d76 0x404785fb0d86 0x263a01ac6911306)) (q (w 0x292476d408d8d8a 0x3184010875d0652 0xbdc49689db115e 0x11141968ea882b3) (w 0x1aec4cb81591dee 0x130401a808d0d8a 0x17ec361856f0aae 0x1a444c18001011e))) (q (q (w 0x3bdc2228638806b 0x884635408d8bf6 0x1aec4ba808d1252 0x155c41986c512ca) (w 0x23636182f70ade 0xac44018d0f18a9 0x64642a8c5482b3 0x236158808d12d2)) (q (w 0x23401a8dcd0321 0x1a444c1868f02b2 0xd604782b10002 0x215421c86691835) (w 0x1adc60d408d8562 0x64645e843908ca 0x22243368c0b01f1 0x1b0c5508271176e)))))) (q (q (q (q (q (w 0x6be37e82950bf6 0x17c47b8831d1c01 0x1bf43618295035e 0x39642fd8aa104e2) (w 0x25245db8e59011a 0x1a444c1808f006a 0x223c0c840358002 0x25245db8aa10872)) (q (w 0xac46e6885518aa 0x37fc68e408d8bf6 0x19a47b841919c02 0xa543618191063a) (w 0x2edc1388aa11cb2 0x24ca0d7c5fb0dfa 0x27c0b780031a9a 0x1e14362839d0e0e))) (q (q (w 0x841d980011e52 0xc22288888007 0x5642b782f70b96 0x6bc2fd86bb0d1e) (w 0x260c0008035011a 0x39f42f840038d22 0x404685fb0006 0x19c2001c6911306)) (q (w 0x24a20b7c5ef0a8a 0x24b423b880907a6 0x8f636284031cba 0x8f43ae8a491d71) (w 0x674043423d8d8a 0x1b1411e839c857f 0xe241b2816f0b96 0x64435d867b1b86)))) (q (q (q (w 0xc741938ec11ed6 0x56400183290646 0xbdc0d785570ade 0x260c34785fb011a) (w 0xd41d980010d22 0x3a5415f8e848007 0x83400086bb0d8a 0xca4193881d1272)) (q (w 0xd434580031116 0x20743e18e4282b3 0x22bc54883371112 0x1aec3628e951d0a) (w 0x222c1d9802115f6 0x172c4df82f7006a 0x56434580030002 0xc00085cb137e))) (q (q (w 0x1b0c57d41598d16 0x390c3628e8482df 0x2a4419b881d041e 0x1aec74a816f0e96) (w 0xc44583b30002 0x8417b80350d16 0x340c32e848882df 0x3a520d7c44b1716)) (q (w 0x2f1c35d8a430792 0x3a140ce81af12e6 0x207449c86c5041a 0x5640b78329064e) (w 0x222c00086911306 0x56601a868b0006 0x3a520b7c3c91485 0x1a2c4df848116ea))))) (q (q (q (q (w 0xa8c1de41af9d0a 0x279c042838305e2 0x1e5c38e86f7141e 0x56400086c3035e) (w 0xc4458e85033a 0x3c4a0d7c0350d16 0x104442288670506 0x1d6410582051162)) (q (w 0x836345888b03fe 0x410686bb035d 0x8f601a800302b2 0x379215fc1ff0ec5) (w 0x219c15f88b108e2 0x26fc4f08afb0672 0x5641d980010d86 0x222c0108e85033a))) (q (q (w 0x3a543458973006a 0x5bc50842bf8006 0x24e4445819d0eb2 0x1aec74a82bf0d16) (w 0x25cc11e8021013e 0xc4458e850002 0x325a11ec0350d16 0x340c6828c7d0062)) (q (w 0x1364097872c8063 0xd444584d518a2 0x112c34580031356 0x2ada15fc6911306) (w 0x27e438a85570f3a 0xafc04280b9141e 0x3a144ae86911306 0x564106868b1116)))) (q (q (q (w 0x10e215fc0350006 0xafc15242e38c46 0x2e2c2ff803104f2 0xc4d58001047a) (w 0x1b1434889830d16 0x6bc3bb40318002 0x172c4df85c70766 0x18cc742868b0002)) (q (w 0x2bd20d7c0030062 0x1e740d7897309c6 0x1a2c38b8715161e 0x18cc74286911306) (w 0xc00086bb1d2a 0x179c51289ec835f 0x4d42aa8551108a 0x8f64d5895d025e))) (q (q (w 0x3a140ce81af03c9 0x564018823d0c66 0x260c00180351116 0x4f20d7c68b0d22) (w 0x307c3d689730782 0x83440e87590962 0x1aec0d781ff041e 0x172c1d986911306)) (q (w 0x18cc742819d0002 0xc44581590062 0x433780350d16 0x15bc60540318062) (w 0x81410a88831d4e 0x26dc34889830d1e 0x844578930806b 0x1a3c18e832d027b))))))) (q (q (q (q (q (q (w 0x19c20acc2f70062 0x56a0d7c6b511a6 0x26c44418021041e 0x1b0c4c680b70172) (w 0x12e436284d30dca 0x253400084ef091e 0x13434780311332 0x19e40d7855082b7)) (q (w 0x1734470820d8a1a 0x315402886c3047b 0x4348898302b6 0x1a3c4a7899b0766) (w 0x56e2608031136e 0x130462a80510479 0x253c4cd86c300a3 0x3afc4678882847b))) (q (q (w 0x1b9404280bd0a0e 0x33842268c971652 0x155c347899b1206 0x1a444c189b70ade) (w 0xafe28a834a854b 0x1a444c182a513f5 0x182446f86b2854b 0x4f2177c2bf1c82)) (q (w 0x289431f833305ee 0xbbc33d86a91c82 0x17344d886bb1372 0x263415287890d86) (w 0x26dc11e84ef0d8a 0x1a444c180010766 0x4f6347815b0062 0x13bc4a78159049d)))) (q (q (q (w 0x26c421a86bb1372 0x26dc347823d0d86 0x434889830766 0x182414541598062) (w 0x4f433d8e41049f 0xa943c4815905de 0x1b0c2e686c5131a 0x1a3c0ad823d09de)) (q (w 0xecc00086911306 0x235209ec031136e 0xbf435c86650cf6 0x1f620acc94f0cfa) (w 0x29242df855d0ac2 0x303c24f8ad50eba 0xf2421c8ea70ed2 0x24c43038389074a))) (q (q (w 0x19ec74586b10d6a 0x16641278e4106a2 0x564289850d131a 0x253c4a6899b0d16) (w 0x26e43488983027a 0x1a3c4db80010d76 0x164471241598062 0x20a4097814f1106)) (q (w 0x1384002415b92d6 0x217c57386e50362 0x295c3c48483009a 0x220c3ce8151152e) (w 0x22cc4a68e250b7e 0x1aec4dc85990aae 0x120434889830002 0x1a3c018813d12d6))))) (q (q (q (q (w 0x1f3c42f4005825e 0x13610f85910ed2 0x3a9c34789b7006a 0x362c5928882847b) (w 0x1e746788a571782 0x12040ad85bf000a 0x1b144d8898d0b32 0x155c09e896b0d86)) (q (w 0x435d89b90ade 0x1a3c4db86911306 0x15bc11e80058062 0xc44db86911306) (w 0xa2e36189b082b7 0x25ac65f82a58902 0x16642838557027a 0x26e40ad8513131a))) (q (q (w 0x260c0ac80010d76 0x56e34780310d22 0x1da410a843710bd 0x56c0ff82ef843e) (w 0x260c0ac856f1d4e 0x1a3c01889b70d22 0x159c1ed876882b3 0x1a444c1894f0ade)) (q (w 0x5643478031136e 0x1a3c1778ea682b7 0x3162177c1ff136e 0xbc3c442fd865a) (w 0x205442f84a5025a 0xbf449882230436 0x1a3c31682ef0296 0x26dc00086911306)))) (q (q (q (w 0x3ab440a431183fe 0x81410783ab10be 0xc4444185911e76 0x1a3c01889b702b6) (w 0x14341ed415b82b2 0x253c0008c5b0cfa 0x260c4db856f0d1e 0xe0c2ea43118d22)) (q (w 0x217c55c804f02de 0x22cc4cc894d0766 0x3d0a1a4c68f1106 0x2054042832f00f6) (w 0x25ac0b78bc703ce 0xc4449883491106 0x1aec4dc815b027a 0xc4347800102b2))) (q (q (w 0xd2e362898c8693 0x1a3c4418349033a 0x3c5a1a4c0310002 0x31721a8c18715a2) (w 0x1e5c3af86f7147e 0x26342cc83510b06 0x52c6058b430a0e 0xc4449883c90692)) (q (w 0x1a444c1813d0ade 0x26dc0ac86bb1372 0x56c018868f0002 0x292424686b48623) (w 0xffc56a875d0ce6 0xfe41e4838f075e 0x1aec4dc825b04c2 0x1a3c00089b702b2)))))) (q (q (q (q (q (w 0xc41888ea702b6 0x217c60b806c8693 0xdc2b084e10f9e 0x1bdc3ce85bf0b82) (w 0x362c3cb8a570e26 0xd2449886c31362 0x26644a683b30b32 0x1aec4dc813d12d6)) (q (w 0x56c3478001136e 0xde01883111d4e 0xdc78b83e71561 0x16641a48931065a) (w 0x1aec4dc8633131a 0x564018868f0002 0x4d4712828a806f 0x26342cc80371106))) (q (q (w 0x56c1888ea70c66 0x25ac00086bb1372 0xde3478031027a 0x10c42b3850d0ce9) (w 0x56e35d874082b3 0x3902188cf750ce9 0x24c47458bfb05fa 0x1a3c0ff822305de)) (q (w 0x160217ec9b70002 0x17043ce8a57054a 0x1664188850705fa 0x13644b586bb1372) (w 0x4f40ac84ab0dca 0x1a444c18001136e 0x1a3c4a7899b006e 0xf240ae42a58062)))) (q (q (q (w 0x14240884282bb 0x1e7452b86c31362 0xbbc4dc85c30b32 0xa942ab856f0d76) (w 0x1a3c01b84d912d6 0x401889b7027a 0xc41a586911306 0x37bc64140058002)) (q (w 0xecc42f8c170b3a 0x30c7568e408063 0x164479d83c10756 0x1e743f68d870586) (w 0x356c1bc8a57102a 0xde2cc8883033a 0xeac167812b03c1 0x2ac4322840f1c82))) (q (q (w 0x2f94145413d8452 0x434789310792 0x26342cc80050c5e 0xf9c72042a58c66) (w 0xa94114813d0c8a 0x1431780370c5a 0x26e40ac896b131a 0x260c31980cb0d76)) (q (w 0x19ec339868f0d22 0x4f201bc9b70002 0x57416189310782 0x1e9c3cf875f0fde) (w 0x484372821f1b0e 0x302c3c48ea70256 0x25ac002862f0c5a 0x26e44c6859902b2))))) (q (q (q (q (w 0x1a3c31980cb0d76 0x2e744db867b0ce6 0x1a444c180370a0e 0x15cc79d42a58002) (w 0xa94441872d0b22 0x19d433e812f085e 0x266c01b85070aa2 0x1aec4dc898d129e)) (q (w 0x434889830c66 0x1431784df136e 0x2c5201bc68f12d6 0x1b5c28387f5006a) (w 0xdc42f8c170062 0x1431783b30ce6 0x26e44c6859912d6 0x1a3c00086330d76))) (q (q (w 0x3c5c2da828a8063 0xecc000868f182e 0x26342cc80050c5e 0x145409e40358c66) (w 0xeac33e83e70b22 0x2d1435a86b11c82 0x1e2201bc1591d16 0x52c40a812d1aa6)) (q (w 0x3cec3b482230c5a 0xd40ff80371262 0x32c35d89b90062 0x434889830c66) (w 0xde347896b136e 0x2c64189837b00a9 0x323c1ff8c9f1c9e 0x2664002862f0792)))) (q (q (q (w 0x18cc4c685990d1e 0x356c09e888280ab 0x19f41f385070a2a 0x3a2c5a286b11c82) (w 0x295c3f780551262 0x1e743cf875f0dee 0xd401b8d870f4e 0x26e426f85990062)) (q (w 0x2634002862f0d76 0x18cc065868f12d6 0x260c00089b702b2 0x13ec14540318d22) (w 0x2b0400080350452 0x220c3cf87ef0f42 0x1d7c0ae89310ee6 0x26342cc85bd0f4e))) (q (q (w 0x18bc26f85570c66 0x15bc753896b000a 0x1a444c189b70062 0x85402640358d1e) (w 0x26dc2b78ea70d1e 0x56a01bc6911306 0x40188037006a 0xd609a89e68063)) (q (w 0x2ac43e782f717c5 0x24c444183c1182e 0x1fbc0ae80351632 0x1e9c3cf875f0e3a) (w 0xdc75385990b7e 0x1a444c185570ade 0x18cc4c689b70766 0x436189b10c52)))))))) (q (q (q (q (q (q (q (w 0x18bc34788e91372 0x110c45c404d800a 0x13429086b1085e 0x434889830d86) (w 0xc431989b7000a 0x1e2405b8d12809b 0x1f040c440558c5a 0x1b9478c82a70caa)) (q (w 0x260c67484b90042 0x26e431480310d22 0x14317868f11d2 0x1c7411e8034827b) (w 0x1544418633131a 0x19e42a684430872 0x2e744a7899b136e 0x260c018804d0cd6))) (q (q (w 0x4753868f0d22 0x1af446885c882b7 0x1efc3fb8d930daa 0x51c176802102b6) (w 0x220c09e8789056a 0x22cc4cc83b300aa 0x18a45ce85510ce6 0x23a44dc86c31362)) (q (w 0x26dc33c84390c5e 0x17dc347894f1336 0xa64140825b177e 0x19ac2a684430c1a) (w 0x260c0188001009a 0x2eca09ec0050d22 0x17dc09e84d90b32 0x1343398633131a)))) (q (q (q (w 0x436189b10c52 0x18bc34788e91372 0xeac753413d800a 0x1704111821f1262) (w 0x280c3728599067e 0x253c4cd89b709b2 0xeac79d415b8d1e 0x1fdc38e89e7047a)) (q (w 0x1431785991826 0x26e4319898d136e 0x220c026867311d2 0x1ae40ad80550d1e) (w 0x4bc2218439027a 0x15442a68b9d0c52 0x260c361866b1362 0x266c002862f0d22))) (q (q (w 0xc4319898d129e 0x19e434788e91372 0xc600089b7009a 0x1e7c3f78c130515) (w 0x155c01b85990b7e 0x26e402686730062 0x18bc319898d11d2 0xc600280010d1e)) (q (w 0x19bc126814f16e5 0x2dc060869f006f 0x112c68789ff017a 0x1ec452e8cf8809b) (w 0x53c0a888a50f4a 0x12fc535864a80ab 0x28c02b8c550a02 0x197c39780550026))))) (q (q (q (q (w 0x2142ab86bb0d8a 0x120442d405583e2 0x27341e784c710c2 0x1e7454b8109185e) (w 0x35642df879f0fde 0xa9c6f58618827b 0x25b4049881682b7 0x205a0aecec502b6)) (q (w 0x26420c4c9bb17be 0x17dc0c4850502b6 0x8a46ac415b8d66 0x180c3578bf502b6) (w 0xb9408482690be6 0x29d41d9802102ba 0x1e743fc8a970f4e 0x56e2ab880f0b86))) (q (q (w 0x192c2f482d705e9 0x229c53b8261088a 0x19a41268c5502b6 0x5442a484250b8e) (w 0x1b1432f8055029e 0x140436186bb0766 0x50c2b3804d000a 0x260c000803103c6)) (q (w 0x17ba0adc68f0d22 0x3a4c1dd418989e6 0xbdc1e080210cb2 0x17a4025840f05ea) (w 0xecc2fb86030d5e 0x386431b8072847b 0x2b0411e84450be6 0x13643d387a10dee)))) (q (q (q (w 0x2cdc0c380650b7e 0x2b9c03a81f91ab2 0x9340ad8c55045e 0x15ac2ab84250cd2) (w 0x53c0a885490ade 0x1a3c2b3804d00aa 0x78c0a180310d86 0x1a444c183b3000a)) (q (w 0x15600086c50d76 0x271c4c887e110c5 0x1e8437b8ac10f6a 0x3a3c40785c30f4e) (w 0x4e41a682f7064a 0x17dc30186af0686 0x1542f7827b0312 0xecc34586bb0d8a))) (q (q (w 0x1343618557000a 0xc40f181430ace 0x15242a3868f0002 0x1a444c1814f02a2) (w 0x4e61a6867080ab 0x15413285d90bbe 0x1a444c18547029e 0x13ea02ac3b30002)) (q (w 0x2b043f782290b32 0x1e843cf885d135e 0x11f426f85d11c5a 0x267c4d186c51d52) (w 0x99412f826312d2 0x17d468d824682b7 0x6841a686710a8a 0x8a40fb81fb0346)))))) (q (q (q (q (q (w 0x4443384189951e 0x7ec02f81bd0a2a 0x3d5c767423d83ee 0x214140c1090992) (w 0x10ec1a6811103fa 0x1a444c185550ce2 0x356400283b30002 0x31f454682568517)) (q (w 0x9ea0f7c1ef1a36 0x7f44f581bd14ee 0x17d43018e0103de 0x2a3c28a85450bde) (w 0x7be3628189047a 0x1e7c54b87ef0515 0x62436285c30f3a 0x1340ad81ef0d76))) (q (q (w 0x155c361868f0ace 0xecc0188055000a 0x78c0a186911306 0x8f4117880f0002) (w 0x13436283b30312 0x78c0a1868f0ace 0x40188055000a 0x21820c4c6911306)) (q (w 0x30bc1e788630c52 0x7f40c38f850da6 0x295c3f7813d010a 0x8bc3ce879f101e) (w 0xecc6ac8a670b7e 0x12fc06f8500827b 0x1cbc1f381cf0c96 0x7dc0fd840f0826)))) (q (q (q (w 0x19dc356813d0452 0x2a3c62a81890ce6 0x1b0c0ad86c50196 0x13402a80050aae) (w 0xc40f181430ace 0x434889830d1e 0x1cbc62b84be827b 0x6f403384be8313)) (q (w 0x20e0c481fd0106 0x140404186bb0c95 0x3a3c15f823d045e 0x32c09e82610cf6) (w 0xecc0ad86c518aa 0x1343618557000a 0xc40f181430ace 0x402a8a8f0d1e))) (q (q (w 0x1552041c6911306 0x25b209ec5e70cde 0x840ae8d930992 0x2a5c1d986271b8e) (w 0x3564140415b8ff2 0x2140ae87b88313 0x8bc0bb880f0312 0x203c0e2873082ef)) (q (w 0x7ec042818909b2 0x2a5c3fc87ef02ee 0x35642df879d0f3e 0x68c06341778aae) (w 0x29e450f81f703f6 0x17b414d81770452 0x1acc70c843b08a2 0x1aec33786690aaa))))) (q (q (q (q (w 0x134361856f000a 0x1b142e3868f0ace 0x50c02a8083027a 0x260c000803103c6) (w 0x20459c404d8d22 0x64c41040558452 0xdec36e838f0772 0x1e9c3af86f707fe)) (q (w 0x356439085bf1556 0x155c35d8083800a 0x260c0f181430ade 0x42e5804d0d22) (w 0x2dc01b413d8062 0xde2ec8ef3017a 0x5de1a68a1306d1 0x396c0ae84c71d21))) (q (q (w 0x1ac0c4c02108f6 0x77c1f882c71612 0x6220f7c3b30256 0xd0416b84bf05e2) (w 0x7bc12e82610c96 0x1e7453a8a970ff2 0x203c0f885c30f4e 0x1aec57381050a02)) (q (w 0x53c12680790346 0x155c00283b302a2 0x172c2e3804d0ade 0x315436280cb027a) (w 0x159c01b84250bb2 0x260c01881e30286 0x1e72082c0010d22 0x1cbc2e184bf02b6)))) (q (q (q (w 0x7f419e8501101e 0x1e40d18a8d15ce 0x10ec22885ed049a 0x1435d866f0aaa) (w 0x172c2e3804d0aae 0x315436280cb027a 0x159c01b84250bb2 0x260c01881e30286)) (q (w 0x56e08280010d22 0xb9450d837d1cb9 0x1d7c53a87f902ba 0x396c2e187a70f3a) (w 0x57600283b3101e 0x572096c2270259 0x2a34010812d0d76 0x171c02685570346))) (q (q (w 0xdc362813d0b96 0xc40f181430ace 0x41400086911306 0x155c03f815c8313) (w 0x6842e585c7009a 0x159c01b86c5027a 0x56c01881e30286 0x43488983020a)) (q (w 0x203203fc0010d76 0x25bc41989291142 0x1e743af8a970992 0x2bc40785c30f4e) (w 0x1fc0108af3010a 0x14542aa843b0bda 0xdc082818902b6 0x141d980010b96))))))) (q (q (q (q (q (q (w 0x159c2b785570062 0x1a444c181e30286 0xc5c40f407f809a 0x41662e8403138e) (w 0x211c41f8c9b0ff5 0x14082838f1082 0x1b146b3892c820b 0x20a09ec9331252)) (q (w 0x155c0fe8ce50342 0x1aec361804d0ade 0x53c5b981e30286 0x1a444c185150062) (w 0x41409e415b8002 0x1e9c3ce875f152e 0x56c057880f0b86 0x1b0c35d8b730876))) (q (q (w 0x428a814f0aaa 0x15bc2ab8031000a 0x1a444c181e30286 0x200421f413d809a) (w 0x24b4314848116ea 0x24d449d89331252 0x1d7c52b87f9020a 0x203c2e187a70f3a)) (q (w 0x3bca0adc031000a 0x10fa0aecd0f0182 0x227453181898792 0x22943d287b1115a) (w 0x1aec041815b15ce 0x4f4362815d0d86 0x14000868f04f2 0x159c2b785570062)))) (q (q (q (w 0x1a444c181e30286 0x227209ec07f009a 0x1d4c20a87b108be 0x2eac56c8a630f4a) (w 0x89c5738bf304f6 0x155c01880050106 0x260c0f181430ade 0x8403f804d0d22)) (q (w 0x20e35d86c3027a 0x20c0adcd0f0d3d 0x1b143478567027a 0x78c0a1807f0062) (w 0x20e34889830002 0x41449d88d71265 0x1e843af8ac10d86 0x20c40785c30f4e))) (q (q (w 0x4f4010815b0d76 0x4347804d00fe 0x15bc2ab8031000a 0x260c0f181430ace) (w 0x36b40fd404d8d22 0x1fe057822715ce 0x20e2258d0f05c5 0x1dd442d807f1021)) (q (w 0xb9c26f843f1936 0x1a444c1804d1892 0x402082c3c90062 0x22b404280af0902) (w 0x3842057c1e319ea 0x8a4692413d89be 0x4f46ac847702b7 0x50c08280af016a))))) (q (q (q (q (w 0x18b462482e703c6 0x1a444c18001009a 0x20a057c6290062 0x27e405c8ce91586) (w 0x31246ac879100fe 0x1c4c37b806c80ff 0x20cc1e78c930fee 0x2b9c7af8857172a)) (q (w 0x33a44b3893d101e 0x136400286911306 0x1b46b58cf480db 0x70c27284e909da) (w 0x1a3c31480af00fe 0x18b462482e7000a 0x78c0a18c21009a 0x260c00080310d8a))) (q (q (w 0x1434041406d8d22 0x17ac17a407f95ea 0x29dc10380f9055e 0x15340d78c0b0cf6) (w 0x2d472c8d970aa2 0x24d47458a76815f 0x1e5c1c4875f18ba 0x141c33585810d6a)) (q (w 0x1fc4b78481015e 0x26443d28599016a 0xb9c002868f00da 0x1b14610862d1892) (w 0x260c6cb80010766 0x13472c80310d22 0x77a036c1e30286 0x10141d780b986de)))) (q (q (q (w 0x349403c8ad10452 0x1ad42e888690346 0x1fc33580cb12ea 0x265c5318a45015e) (w 0x14347806d138e 0x1b1416d862d1892 0xecc10684391b2e 0x78c0a18c211cb2)) (q (w 0x260c02682e70062 0x24ca036c0010d22 0x31746d182f10456 0x1e9c29c875f05ee) (w 0x1ac46c383890bee 0x1fc335896d0d6a 0x37243d880b5015e 0x1a3c03689bb1382))) (q (q (w 0xb9c624862d0d86 0xecc3628c21000a 0xc434889830002 0x78c0a1804d1cb2) (w 0x19a421e854c80db 0x50c35d806d0cde 0x4026803103c6 0x1ca036c6911306)) (q (w 0x3592039c0a3045e 0xa9c6e88d21048a 0x1fe43ea86f70d1e 0xf9c00a407f8f92) (w 0x101c6fa40af87c6 0x3e653c8ce6816b 0x7ec0fe822913d5 0x8a46b4410582a2)))))) (q (q (q (q (q (w 0xb1c2a184a6827b 0x17bc2668760835f 0x116c06e86c70b9e 0x96c1568bf7195e) (w 0x19843328d4b096a 0x7f63638e3683df 0x116c54982ad184d 0x7f46d785fb016a)) (q (w 0x2d636881ef1b9a 0x22c45fb829d1a75 0x7bc05a8dcd0826 0xa4c6d140b58da2) (w 0x129c16382b50c1e 0x1f8c1708a6c83df 0x45c10e8e3b1506 0x15520fec57b1cf6))) (q (q (w 0x29cc6c7851503e2 0x2e6c74d800519b6 0x7f40428a171c6e 0x7fc2bd8d59010a) (w 0x1364176802d1726 0x2c2416382d50cc6 0x1b445498dbd1e3a 0x1f8a016c0b50826)) (q (w 0x295c3f783bb1d12 0x1e9c3ce879f0dee 0x35641e08e3b0b82 0x7f674d857b0da2) (w 0x20b42ab812f0301 0x21cc1008ab7185a 0x38da100c8eb10a2 0x38ec2c185070ce2)))) (q (q (q (w 0x1c7452b8a490402 0x1b643fb87ed0fea 0x198c71c85e90c4e 0xf040fe84d91f16) (w 0x32542fe841303fe 0xf8c6ac837506e6 0x3bdc6e6802d1a76 0x2a4c05a8dbd03de)) (q (w 0x1f420fec57b0da2 0x8062e08d5d09b2 0x26f2103c1931735 0x3a2428383bf0ce2) (w 0x81c1dd85830546 0x1fbc36c86270cc6 0x1e743cf86f714ae 0x1b446ac82010f4e))) (q (q (w 0x8bc1168e9b0af6 0x32541f1837503fa 0x7bc77b802d1a76 0x7fc1e080b51b9a) (w 0x1b445498dbd0826 0xad40038d36805b 0x36bc2fd81af08b6 0x1b445498dbd005a)) (q (w 0x41453e402d816a 0x5642fc41ef8af6 0x166439184ab136a 0x6342fd857b0da2) (w 0x9f4174800d03de 0x2d4147857b1726 0xe8c24a81ff055e 0x129c1658663035e))))) (q (q (q (q (w 0xb46e68c270bf6 0x4ac1cd81de82b3 0x314c11c850309fe 0x37400480bb0f8a) (w 0x108c00b81388013 0x1a4439688ea8177 0x260c09b853b08ce 0x237402881250a22)) (q (w 0x13bc36780bb0aca 0x15ec36880c50472 0x373461383ab016a 0x7fc2e6802d0746) (w 0x29f2028c0dd09b2 0x3040f884550aa6 0x564579800900a2 0xb2c16484950cc6))) (q (q (w 0xe8c25381af055e 0xeac61386af0d56 0x37342bd85fb0c0e 0x652004c02d016a) (w 0xb60f481e50116 0x124028c2970825 0x22e0bd817f08ea 0x1ca205ac0bd0209)) (q (w 0x17ec73f40bb8346 0xbcc5c984d4818b 0x6740f540dd8cca 0x4de2a183f0824b) (w 0x90209cc6c103f1 0x112c40d41598862 0x7be3168000835f 0xbc2a88113104d)))) (q (q (q (w 0xf241cc8c5c83fb 0x32e06580008403 0x45604881151861 0x3922103c50d0001) (w 0x165c540420d8652 0x2dfc2de421d8b2a 0x2fcc6b488268457 0x1e6c090423995ce)) (q (w 0x8e43488834847b 0xfe444d81ff1056 0x126a120cf4d1d46 0x2102122c4d70b4a) (w 0x3a9a13cc5b5000a 0xf3c13c8833163a 0x1b0c35d883f108e 0x20b400080a31056))) (q (q (w 0x238c0fc81870366 0x20dc2cd88270146 0x120441f41b397e6 0x442086c316ae) (w 0x20ac0fe8557000a 0x20cc04288210b36 0x20b40fd81f70162 0x6cc0078cff029e)) (q (w 0x20dc0ff88211d56 0xaac41d41b38c66 0x21120fecebd143e 0x7fc0d981fd0d16) (w 0x7f6120882f1056 0x9e6402809111e5 0x23cc47b89d31195 0x2072140c8ff100a))))))))) (q (q (q (q (q (q (q (w 0x23aa145c88b041e 0x260c3488417054e 0x3dc422285ce8527 0x1114000429b8bf6) (w 0xa962298000853b 0x492155c6790001 0x2a240004125813e 0xafe2e58000855b)) (q (w 0x35d2161ce8b0001 0x642164c8f31b72 0x3aaa16bc06f04e2 0x78c0ff8ea114f2) (w 0xba6120882e85c7 0x23aa177c21f104d 0x261c149884f0672 0xa4e34884171a5e))) (q (q (w 0xee217ec32518b1 0x30c2188c19d0792 0x3b1219ec4e114a6 0xef21a0cea90656) (w 0x29d437b82df0702 0x22940c387450f7e 0x4140fc8d2514c6 0x8a434880951ad2)) (q (w 0xa9c1d980851cae 0x16a467388c510ba 0xb2417b83410902 0x3aec70e86291c42) (w 0x41619583311192 0x280456084c31635 0x339c56383cf0e9a 0x21740fc8187036e)))) (q (q (q (w 0x387431481051cae 0x3aec117808505ee 0xcac19888c91c42 0x6de366896e820b) (w 0x1fc53a826b05bd 0x2c6a03fc2a70faa 0x16a4487807f101e 0xadc17b896d12ea)) (q (w 0xb2400086bb036e 0xb7e196832b04c2 0x203c58d807f1e11 0xb7c0498817103e) (w 0xadc17b80010d76 0xcb40db82610592 0x1fe00086c30656 0x25b44ba821f1bcd))) (q (q (w 0x1b6c0db880d1066 0xcc42ab856f1a9e 0xa6414682950666 0x187a146c2f70bca) (w 0x3a3c43c42b7956e 0xb7e4198ec90416 0x25d43e98a49056d 0xb7c36186bb0f6a)) (q (w 0x370c2fb855712de 0x19ec2228e8b0e36 0x260c1468e210746 0x23cc2398a6d0d22) (w 0x2c4a146c07f05ee 0x1664362885b1d1e 0x3a3c43442b78b4e 0xadc423888d042a))))) (q (q (q (q (w 0xade33d83a30e36 0x261c3488e8f199d 0x16f415b898314e2 0x1ed459387d31492) (w 0x155c2fb809f09be 0xade2228e8b0d86 0x1c6c48e8ecd0099 0x1a44207898307b2)) (q (w 0x221c4808e8f045e 0xbdc16d833b056e 0x974146809f00fe 0xade745867b0746) (w 0xb7e19b85fb0dc9 0x111416f86bb056d 0x23aa15bc28d0126 0x330474a884f0b8a))) (q (q (w 0x1aec3f18ea51912 0x1b0c19b8bf3030e 0x2a0c402822f03f2 0x21415b8a170286) (w 0xade146809f0126 0x1fbc2e185a10da9 0x18a43e987cb1492 0x205c339881f1636)) (q (w 0x1acc36d880f036e 0xa5419986c30aae 0x3acc37285e50532 0x50c049807f05ee) (w 0xadc164828d013e 0x1b0c35d8104836f 0xadc0db83311a8a 0x403f828d013e)))) (q (q (q (w 0x416289800080ff 0x20dbc6710001 0x19a4000428d8cde 0xb263368000856f) (w 0x216fc5150001 0x2524000433b8cd6 0xd264e780008683 0x21a5ce4d0001)) (q (w 0x99c000427184e2 0xd46411800084cf 0x201bc0370001 0x21ec000435388ee) (w 0x236046800086ab 0x216bc2d70001 0x1eec30d40019aae 0xd7612d8acc86b3))) (q (q (w 0x64c2ce83cf068d 0xc8418d8010868f 0xc862b781ee8637 0x2c7467b80691469) (w 0x33346a540698182 0xd9600383271b46 0x1c2a1b4c6331d09 0x141c0c543798a0e)) (q (w 0x19cc2ab86a686f7 0x1e541bd81b70a9a 0x213c30d81770f7a 0x3a5450b83390902) (w 0x1a2c74d87e314da 0x17a400788e90b52 0x17dc32d8da31726 0x193c15982a30c4e)))))) (q (q (q (q (q (w 0xad402d80650c96 0x188416588e90b52 0x2a420bbc7e506d2 0xc9c74d8e9507fa) (w 0x1d540bb8d4b05ee 0x23a432585a90566 0x29b20bbc2cb0c42 0x1fe41bdc7e317c2)) (q (w 0x1884151862702ee 0x12820bbc9b706d2 0x1fb436a83c10792 0x3a5434d837b0ff2) (w 0xa8c313868b1d36 0x23a432585a90566 0x5dc1c482cb0c42 0x24120bbc6331d0a))) (q (q (w 0x192c0bb8921000a 0x16a447482cb0c42 0x370c21480b882ef 0x88c7ca40b98bf6) (w 0x371c65c82f7100a 0x2e41b2827d11da 0x23fc4798339109e 0x193c1518005120e)) (q (w 0x18402d8065000e 0x18fc3208605056a 0x2b8c25a85a90566 0xb2c474864b02ee) (w 0x9d404440b98c42 0x370c24085570652 0x248c4758271018a 0x2e43b7891b121e)))) (q (q (q (w 0x18fc32086050bba 0x2b8c25a85a90566 0xb2c474864b02ee 0x1447b40898c42) (w 0x23a432580891226 0xb2c31085a90c66 0x2e63f786d88113 0x13bc61185a90569)) (q (w 0x224165862115c6 0x12d410940c591d2 0x224062864d0c96 0x772062c6210596) (w 0x9020bbccc9037e 0x137c5c041bf8442 0x218410288848427 0x354c6df84a284eb))) (q (q (w 0x10bc77042cb95ce 0x350477f8a7286cb 0xdee0b980ec86d3 0x20ac47683ab081d) (w 0x392a1c3c20b0422 0x21c44768ebd198e 0x31621c9c20b0442 0x2b9c539439583fe)) (q (w 0x36fa1cbcbf3027a 0x1c46df439995ce 0x285a0fac1f501da 0x299c1ca81791816) (w 0x9841958eb1038a 0x85441588e903fe 0x8144388219100a 0x2bb46694179909e))))) (q (q (q (q (w 0x44c083817919b2 0x29cc0af81fb150e 0x20ac0ff8d531b7e 0x21c410c8805042a) (w 0x36e20afc84f040a 0x3b450b816b0586 0x1d471781fb01de 0x814438815f0146)) (q (w 0x8544158219100a 0xa4a03ac1ff109e 0x7e44c18cc10b4a 0xc9406f88cb1c5e) (w 0x7fc6a9836911d2 0x64c66f88ca82bf 0x285c44a85a51ebe 0x57c1ca84131c96))) (q (q (w 0x23dc47489070b4e 0x8144388d5306d2 0x8544158219100a 0x12ac47981ff109e) (w 0x864402807509e2 0x213c47888fb086a 0x64c2d28cde80eb 0x232c2078cd511d6)) (q (w 0xcac198832519b2 0x23dc42788e9066e 0x57e0ff8d5306d2 0x7bc51e80a30379) (w 0x285466a8e2f13da 0xe545af8e4b142e 0x354c1b485a702be 0x241c0ff88f111f6)))) (q (q (q (w 0x1d603a884f11d2 0x213c03a82151055 0x1d410c880480eb 0x8144384075909e) (w 0x14fa03ac84f00ea 0x32a20afc4350a6e 0x86c47641798b6a 0x36e203ac84f00ea)) (q (w 0x36fc5bb88ed1182 0x71603a81ff02f6 0x7d410dcb7711d9 0x71409381cb1b72) (w 0x7fc07680f100e2 0x7cc5bb41c580ea 0x48c2058a7311da 0x1c40ff81d30396))) (q (q (w 0x104c47641f580ea 0x5ec6df829396ee 0x1d403881ff03ea 0xf8c6dc40e581ca) (w 0x2ddc0908dbe86d3 0x275c074836911da 0x23c447d818502f6 0x2dda090c07503fe)) (q (w 0xe76476839b8596 0x3ac09081271b72 0x1d40ff81c501ca 0x28c0548a728243) (w 0x37c09182930153 0x37e0ff80750242 0x17c085802b14e5 0x37c069817b038b))))))) (q (q (q (q (q (q (w 0x7fc47888fb01ca 0x3cda06fc12100ea 0x1d40ff80f306d2 0x39406c841281cb) (w 0x29cc0858b7711da 0x5ec01580df1b7e 0x762072c12103fe 0x29c02f815706a2)) (q (w 0x39400780a300e2 0x1d40ff817b0056 0x36e410d40e58242 0x7fc0fa80f28217) (w 0x42a06fc0e501be 0x2a406f8075024e 0x1d409080e50246 0x331c06a81e081bf))) (q (q (w 0x23ec1d083a71b72 0x5b403a81ff11e2 0x7fc1cd40d582ea 0x42e47680e580ea) (w 0x48603a81ff0595 0x42c66c807b01a9 0x29ca06ac0df00ea 0x5f409181cb03e6)) (q (w 0x1c406a81ff1b7e 0x33644768b7700ea 0x42e06f807500f6 0x2dda0e5c2cd07e1) (w 0x75a0f9c0750732 0x36e466380eb038a 0x1d40ff83a1074e 0x7cc47641c582c6)))) (q (q (q (w 0x42e08580df038a 0x36e40e2ccc71d19 0x14a407288ed074e 0x7fc06f80d50216) (w 0x32c0ec40d580ea 0x2ddc05486330246 0x1d40ff8cc711da 0x29cc03082d881bf)) (q (w 0x75c09481230872 0x1d40ff88f111f6 0x14fc06f88da80c3 0x2c40bf81d901bf) (w 0x2ddc05481450246 0x18466388ed0762 0x7fc47888fb04c2 0x37c0bf406180ea))) (q (q (w 0x2ddc05480b1028a 0x7641b683e311da 0x18465181271e6e 0x1d40ff88f111f6) (w 0x2ddc0e288ec80c3 0x11c03a80611912 0x35c06d8045007e 0xe541ce406181aa)) (q (w 0x36c03a81ff00c2 0x331c1ce406181aa 0x354022807503fe 0x23b40b4840e8153) (w 0x2a40ff812116ee 0xcac74640d781aa 0x15d206fccd901b7 0x23ec06f818102be))))) (q (q (q (q (w 0x134a06fc1ff11e2 0xd5421c8a03095e 0x11401f80df0196 0x7fc438838700c2) (w 0x4845bb88ed0152 0x11c47d80750b56 0x18606b88f101aa 0x49c0b88db90815)) (q (w 0x102a06bc07503fe 0x78403d80e119b2 0x2ddc47680d700c2 0x7fc06a80a90242) (w 0x36fc0bd406180ea 0x2a65af894b052e 0x2a406ac20f10e1 0x1d40ff840f198e))) (q (q (w 0x352054c061100a 0xf9c0f082cf1562 0x1d40ff80a919b2 0x23b2054c061100a) (w 0x201405480d78446 0x35c40240a980c2 0x29fc53940df80c2 0x7fc070cf651912)) (q (w 0x201410788710c8e 0x3292072c07500c2 0x6143468f5d167e 0xccc14c82971202) (w 0xf741d38b5f11d6 0x2b4402b81d7198e 0x68c69288cb147a 0x241c0ff80070176)))) (q (q (q (w 0x23cc107887111d2 0x201403a80df01ca 0x32c2ba405780c2 0x5ec0be8d790756) (w 0x7ec28c8027033e 0x39402b8dbf14e6 0x37c10788710c8e 0x1d447481ff0152)) (q (w 0x260a013c061100a 0x1a1c47e86891866 0x103c1d58175120a 0x9c0e6812314e6) (w 0x1d46df81ff03ee 0x15e030880501ae 0x2a603082231009 0xccc4808f5d1951))) (q (q (w 0x2e442098cc711d6 0x58c05488ed081e 0x2ec0d188cb03ee 0x23a448381ff00ae) (w 0x9c030880500ea 0x18440280d511e6 0x83c070887080af 0x2014013812300ae)) (q (w 0x9e03a81ff00c2 0x36e41c98397142d 0x82c438821f100a 0x20ac11088ed03fe) (w 0x260a02bc075004e 0x24140ff83970d12 0x1d410588711d1e 0x23b410f880500ae)))))) (q (q (q (q (q (w 0x9e013882b0442 0x15e38a8a970229 0x1863ab87ef0da9 0x39ea03ac0051d35) (w 0x1f0c69540a9855e 0x340098f3c81ab 0x37e00b877a81af 0x3861d083a70021)) (q (w 0x2272072c20f0031 0x42e6b48ae717e6 0x48617482211ba5 0x516759821910b9) (w 0x371454e863b138d 0x88c44e415f89b2 0x1040bd41718032 0x2edc1b881908083))) (q (q (w 0x5d6191831d0dfa 0x6061ea8b211275 0x67e3af87ed0401 0x71652b87ef068d) (w 0x155c21d84df0455 0x25a42cc84811346 0x267c0018e590bde 0x266c68789171316)) (q (w 0x18cc2d2897b1356 0x1a44345868f0b52 0x232447d85db0bb2 0x994131825f11d2) (w 0x7ce4738c368007 0x3cf20fac3dd0821 0x3d2210ccd2b014e 0x5660018159140a)))) (q (q (q (w 0x86e0538a0309a1 0x80e4f3819d0405 0x8ae02e806703b1 0xdaa10dc0030435) (w 0x23a43d642318462 0xcc2c684d684bf 0x98e08781570056 0x6060c083d51211)) (q (w 0xac01980070489 0x98c28b843502ae 0x2bdc2e04245821e 0x99611981d884c7) (w 0x912149c0e50ef1 0xac0c642cb820a 0x21c43478882831b 0x10345a7808285b3))) (q (q (w 0x151c40d85e1190a 0x2e2a174c4230a96 0x1784041846f051a 0x341218ec423040e) (w 0x1c18e8ddd051a 0x206c087820705d2 0x108c16c854b0a8e 0x80c49142d9848a)) (q (w 0x8ac709431d932e 0x3e344c6422b83fe 0x11ec65943698ede 0x295c76f85810042) (w 0x17043d3879d0e3a 0xc3c1e586ea86d7 0x2c6c58c802d0512 0x1c7456087ef17f2))))) (q (q (q (q (w 0x1e9c3d0879f1daa 0x26442e08c3511d2 0x26244c788111226 0x280c1b589451156) (w 0x141c1b4881b09b2 0xc211820702b2 0xeac19d86b4805b 0x2bdc64d892d0513)) (q (w 0x206c4748a03132e 0x244c4c689911d0a 0x108c1038159131e 0x43c0038153005a) (w 0x169416582d90b52 0x4bc12285470a96 0xe0440243698006 0x196432b8309077a))) (q (q (w 0x26ec1c08bbc86d7 0x345c2fb836b1202 0x2c7404282e504d2 0x23a43a04269833a) (w 0x32cc010859904d2 0x11ec52f8ac10e6a 0x279c10187170e32 0xb962cc8d6284d3)) (q (w 0x80c134847b0435 0x564283836905ca 0x16a40168423040e 0x152c2d282cb05b2) (w 0x56609782450a8e 0x263447485990e81 0xb40ac84d9035e 0xb2c16c85a90846)))) (q (q (q (w 0x9142a3854b0b4a 0x3cfc21c402d825e 0x29c10d848f00ba 0x1dba0acc0031406) (w 0xa24145421b8062 0x9c0ac8d2b0d16 0x1c0a9802d03fe 0x152c2a3810f0846)) (q (w 0x1e22016c245040e 0x6340acca730d1e 0x1694165854b021e 0x914103802d05d2) (w 0x24243ba893a805b 0x6364298933126a 0x562122c58d0935 0x2c2c010426993f2))) (q (q (w 0x1a40da87288513 0x1a65c58d0508de 0x6d658d87a31cf1 0xb2e21a848b0a2d) (w 0xb2c122c5a50489 0x26da16cc10f02aa 0x2374034846f0d62 0x188c26a849b0872)) (q (w 0x43c21181f103da 0x152c146833b02a2 0x1a6001802d0a8e 0x239c4fc821b14e5) (w 0x43c21185a900d2 0xb42a3854b02a2 0xb6410382d9020a 0xd3)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136903694655641),(1,229),(2,16173719607),(4,5050916749138958988341019170283611),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,7674777888649368551563),(14,6775032974612055878588697816588302),(16,1425454),(17,3689749680743579713554),(18,127242025229758921382625287),(19,442401),(22,116012369559703),(23,118761685377159),(24,15435522103),(26,86441553675610017862246425),(27,69823841881953629843873951),(28,869296994677686418),(29,34155069322960886986620942),(30,8855486620552029077654),(32,55616823422429918951276679),(37,435805674616520401644369838214),(38,977368534273679392),(39,309515235402071392051897032733),(40,869295894494969993),(41,454634856505781752285016908601761049657410),(42,66498484113164672034906260),(43,1022603762376443580140264611857),(48,1445724207648178236),(52,8634026599830523150487),(54,788217349924118560),(55,1121528813870252205),(57,58337164829529960352981131),(58,136355616604215),(63,927847637989056527),(65,571993285735001815661434486886),(67,309517350985362219609727647761),(68,15906488491),(69,477900471655506295856448012422),(70,1121528813870309552),(71,16644300855),(74,14362820694),(76,117570471175457090184601610),(78,4464621016580431929376),(80,1582191371073917348503010435743750),(84,932341891634405515),(85,264946674421302480245042307086),(86,1040445877024596103),(87,8412584596254762442899),(90,65894390201300223350005895),(92,1878069771338743868),(93,788217906391654539),(97,869298093518168209),(98,1941675),(100,927837191354318991),(101,121510666363086),(104,297137347494716231541116469282),(105,310372248648528833011484091986929035346056),(106,99516406693921),(107,878307491057909793),(109,869298093786603665),(110,8892267506061763010702),(111,564565645203929936007949082760),(112,8412584594056007590027),(114,5387097863744825597983),(116,66498631664601462463430801),(124,477901076856384955207629643834),(127,6368924221690545855929420603539496),(128,3225259687867441854286529409826830),(132,827020117424760862824603811854),(133,64986847074673984699244608),(134,37781330205429360616488985),(138,6775032974612055878588697816588305),(139,1085463729074856075),(140,703177750965524787600633831443),(141,96768768565387),(142,4462667441652123926058495919726737),(143,27808651527870649867649038),(144,105563586494497),(146,86441553765684210439544854),(150,716158662482206859),(153,1012654900665982928595003260938),(155,623997044324473749823011897524),(156,3813538712263556332951467646402699),(158,968380033428332691),(161,16643448862),(162,6641602578040793202721),(164,716156462586454049),(170,117657945956491),(172,126453636219014),(173,869282149794168971),(174,571993890308614609263431770214),(175,623997043032949425695647121489),(183,86745039536134485736423450),(184,7084207329024163233825),(186,75264524642111066874454191),(187,4462669911486872350414054800588938),(188,309519165370359962562350989338),(192,1135012671697158205),(196,571966081251154740016673464379),(197,1558314196654506058),(198,5111761502068322764302068058947616),(199,8043618172539943247899),(200,75264524642111064458494120),(202,117570471193471488694116358),(204,111234457600773039487164461),(207,8783303496237146274366720655712288),(215,8523368657784785199298),(216,3394556734617197617166),(217,7932802596809591758872),(218,309519165923762285322587865105),(219,134155586912434),(220,4462669911486872350414054800654482),(221,86446239720617418101612566),(223,10201079841),(224,7932964730244871307328),(225,616559426170573551440281337888),(226,1032566825940000646801157218333),(227,981868287690530839),(229,9298023808194401697969),(247,118761685508243),(249,70730204160225930347020447),(250,869297544232173725),(254,968357492499423256),(256,7708108006276379231926934898696224),(257,27506087995559712257204246),(259,14430150867),(260,2398324453952106733582),(262,1085495067438080145),(265,4169360520861243195424),(267,70730683838633239379574991),(268,62568995426430379329896481),(269,15436562487),(270,14315123812294747291714),(277,66498410321676530493775905),(280,66496713050082214595928203),(284,64985666478548567813398552),(286,4462655047742924050855373231497355),(288,83567246057496),(289,2170470394863982308192167309598734),(290,116012168601738),(291,873790146729820294),(292,873792345753075846),(293,3394556734618204373009),(294,124804368777350),(295,1121528812863619241),(296,4612095886679368613917),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(303,136354072559709),(305,106394770266964405961097232),(306,66498041229166870657138828),(307,623997044324487282062571995281),(308,65289927291493455833940102),(310,2089335797133173826439968242941962),(312,1121528813870317749),(313,1121528811319795872),(314,1053929184693141537),(316,927820691699654671),(317,1040455772025503878),(318,126455112851590),(319,126455515504774),(320,579421832443569229817321013280),(321,869290946692645017),(322,7932816107058651807777),(324,1035921382314131502),(325,1116979578671136801),(326,1859795),(327,1053944579802652841),(329,5829828732011913723937),(333,623997044324487282062639145134),(334,136904768495797),(335,128102769434758),(338,8671014676764995207368),(341,16712114389),(342,139104932790456),(344,136905372786883),(345,1053944579064430763),(346,1053944578930204810),(347,2007267),(348,37782916774041237999403034),(350,64475265903537215234865257122017591328),(351,15772475619),(352,968380033428308121),(353,136903694753973),(356,16443531475),(357,7896156836882275721362),(363,75264524642111066874708136),(364,7896156836882141085847),(366,13023964301730452537376),(367,14430134419),(368,264946977058585738679398121486),(369,788225052746457119),(371,14497112150),(375,5608467799828594958353),(382,9187347839653445312657),(383,4868357723079779336615812139311130),(385,75264524642109967228846280),(386,8412584594056007590023),(392,94905288935630121780789279),(397,8412526042863006523531),(398,5111707018196975146580953457221654),(400,1121514515386802323),(412,37782879876059936313393181),(413,2007251),(414,3394556711527386365969),(415,874060931337305936670510252112),(416,1121528813870317781),(418,70730646931628243079741599),(419,940939013525403961419945697309),(420,120411020517574),(421,9150602993386829324466),(422,102266662445202),(423,477901681577526655508297228434),(424,14832820430),(425,12885663808),(426,118211795427478),(427,27506087995559712257204238),(428,1562808451506716714),(430,9298244509315087335593),(431,8560329705974331482318),(432,63140865398122214537117884574230708290),(433,128150416794022560659816468),(434,136354006147224),(435,267427390608980068933149515790),(443,13577312604387052888081),(444,104579868404599722252656671),(445,537328847096122236276697055372),(456,1085497266461343889),(459,64986883968162132118347830),(488,58337570689430827004280978),(489,3948017612972643049489),(495,1085494517749383337),(496,66496823744058005826723980),(498,139104932995265),(505,2434136767347830231678982132613144),(506,4868357726708844525028054034284574),(509,27808651527886044909617183),(523,15705227370),(527,13893132430),(531,2434178862145459580921602126446626),(532,136904768463029),(537,118210990121095),(543,69820078277728850099691580),(544,130868618297737561342558240),(555,1035945575462789254),(557,1035924683063902376),(558,3689749680743915290642),(559,2535581007247792619714919440703520),(564,9150666051479267909830),(566,1080983221607956624),(568,1085473624679514269),(569,15436726350),(574,1585329197147611168),(577,1558295503815794717),(579,34156139112519972201644049),(587,616566683046265496742223143065),(589,1053962173263995018),(590,1053962173398212746),(596,8855419042361449373723),(597,8892357580805304238225),(606,9298244509318241714317),(622,1010265462141132818458998226976),(625,1585386374235381792),(634,8523382168583667310797),(637,7708226831593123118503808989888592),(638,11142342363015744405542),(640,131955422773392),(641,117112015798416),(644,1522263958689046546),(645,1012669107979486760398422941730),(647,118211795427475),(651,981902380739747986),(654,65289410557456870878118033),(658,1085496168627806416),(660,7969808679346279465096),(662,69823436013043914066174088),(664,1135043461982658740),(672,3394610784961363705887),(679,68916704763853643288092819),(696,12322933991431280402446),(703,874044004309795995606527475792),(708,41875550224951558840868848560834469920),(712,1035914785915191329),(713,4612167953620597465105),(722,235),(724,187),(725,8412710713539151020189),(728,9335079443521531822237),(731,777458686794466667999950790679),(732,34155401175202479317590030),(733,712762),(742,15705358563),(744,34156102417216048789192733),(745,869295894897623185),(747,34155548960837447029350425),(753,8855491084563197567006),(754,1121523315305357481),(768,932341340871843987),(770,16712114357),(785,113813212414094),(791,16108011632),(792,932351236409311377),(793,219),(794,7707909931336695836263705259753531),(798,11585037196439035723823),(801,842260551895662620),(802,1121515067424448672),(803,87421711753363),(804,76171182140358783877128334),(805,1135039063399415980),(809,972895730300936330),(819,932341891298746414),(831,708167596529302768272017711126),(833,8412584595705207955609),(834,1135043461982617780),(841,1751966232590598198),(847,69823878815974173909311662),(849,981890282486972449),(850,124523824041323385426673696),(863,869290946961080462),(869,9297870661063897899023),(879,58337054090517623562469515),(880,118761685573767),(881,14351864145614343323654),(882,15436218384),(883,14499438098204019736582),(885,14315123789751604543522),(887,15089733908562725388294),(888,15089887040847405711394),(889,37783101309046414865858589),(891,3547451),(892,1053947876525031457),(894,1121528813870317752),(895,71334740861516985543000203),(896,869290946961055897),(897,1134993977985957921),(898,41875550185329618828039415126827466782),(901,104576031409769848825667615),(902,8043618172539877081231),(903,85771571175457),(904,3514653),(905,3547421),(906,3383583),(909,1121530462063755417),(910,3547423),(911,1558295504352665629),(915,1837534625510637622),(917,2170470394864720200476963125854239),(918,37782289530698984778358806),(921,27808651518886542639063071),(922,3481903),(924,9298212975317508284491),(928,16913318012),(929,66498004475292510776819745),(930,896306371543924372040243961903),(932,3383611),(936,1080983771161509969),(940,1116998271308333089),(943,3547457),(949,14942313105852063088706),(950,15052993570294320398402),(951,15436562490),(954,37783101309046964621672477),(959,3481935),(960,3514703),(964,1035908187906162790),(966,37782289566727782803955729),(967,2842945),(968,1135026966689980494),(970,3514715),(972,68915893012521213693763723),(978,1080944184179867760),(980,702641815480746012),(982,1135043460169924701),(983,14206428078128464511811598),(984,1053922586415644778),(986,911200040096166714914433204272),(987,3121521),(989,2974043),(995,396360199998488593),(1003,37782916774043986778521632),(1005,1080977173152145472),(1006,264946977058590268120166260767),(1007,1080966170586767418),(1009,16644915306),(1011,981886976972283931),(1013,27808651554915339658027039),(1015,3416445),(1016,27808651491856696322809878),(1017,7140264899977870862888630715940890),(1025,9187564043225576104141),(1031,131955220938833),(1033,58337017233056073467043871),(1053,810742502202212376),(1054,1121502422638174368),(1061,34156139261156903793066016),(1062,1026942225639629000),(1066,1121528813870227632),(1068,409875946682949654),(1070,810742502202245148),(1074,1621353596187115559),(1079,932333094467485841),(1096,792339660444858289422978187312),(1100,837749804301860922),(1102,864771402066083904),(1103,24181431311140196295327758),(1106,927821796849270862),(1110,981864992377716826),(1111,37782879758955350617096239),(1112,106115020226720),(1114,70730683825120790760251596),(1115,37783211921946417352228890),(1117,1085494517279613073),(1118,9298244509318241714380),(1119,72844938756699913473695889),(1120,106115020071065),(1122,4612172457219889520669),(1124,1135006073687965820),(1126,65289927079803932852248712),(1132,1058460275534569670),(1134,8892357580805304344770),(1136,5111783787106199801156788100366530),(1138,121509928083591),(1139,932353985255563403),(1140,253),(1146,927828388281180175),(1160,542266100106548402828392579100),(1173,1080977170870444062),(1175,105563317993505),(1183,66196252509633430609363084),(1184,10551893420373096783894),(1187,869298093920854161),(1189,8117288055794293702795),(1201,1026919682631098536),(1217,1753174),(1218,1855545175058276384),(1219,16913186940),(1222,15436824666),(1226,9150566947541339070491),(1232,1121502421430042769),(1240,15705358442),(1243,2031846),(1258,1504264403250921542),(1259,1026942225639678146),(1260,8855432564711244300430),(1263,2629919),(1265,73752592536779443454320793),(1267,10551947470165694996502),(1268,1292568830941724704),(1270,8412692696941886718105),(1271,3383599),(1272,1585315452715278367),(1273,2892063),(1274,34155548960833047976206358),(1275,1080950781651853342),(1279,8412692695292820635790),(1280,32644945066126123295170586),(1281,8412670175645416308881),(1284,13577312604387052888111),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,103916332540050),(1290,2031703),(1291,2031830),(1292,1884281),(1295,106114483200145),(1296,936862535705477259),(1297,1135043461982617785),(1299,1288059732078305294),(1302,37781330205429911647502367),(1304,1121523864993988761),(1307,3121505),(1308,968361891486441614),(1312,932341340871843994),(1316,3514721),(1318,176477790928928),(1319,1085473625417785504),(1321,157786093256736),(1322,3121473),(1323,3383643),(1324,2892123),(1325,76472675527300427052908684),(1327,3416379),(1329,1134987379708313724),(1330,6862904954082770862138),(1331,76169447916704787734986908),(1332,1040449725382910154),(1334,16644685902),(1335,14362869824),(1336,14362591262),(1337,80273610948662),(1339,68915892971990466314748043),(1340,869290946961080477),(1342,1884374),(1345,16644292638),(1346,720663362091032723),(1349,3394597262067920928800),(1351,14430003350),(1352,16644571200),(1354,986406526632845459),(1355,3383631),(1357,3416411),(1362,34156139315207796238442528),(1363,720663362091008139),(1364,100954161428869262558674958),(1368,869298093987979421),(1371,1585335794418778144),(1375,8855414550312466382990),(1376,3481969),(1378,788217906391629969),(1381,932332544577454225),(1384,968361341596418201),(1385,8080646800016091431062),(1387,3121515),(1389,65289669010057027776749704),(1390,9298010295746184970396),(1391,30226318708694410943070226),(1392,12765709907790410670106),(1395,87421711687819),(1397,11142315338119445266446),(1399,455612715245090992391564951686),(1401,8633913992245169733770),(1402,1040450275608510671),(1403,1135026962529230864),(1404,76171218835662161023672476),(1406,837705268711596057),(1410,932333094467453063),(1411,1711436585663037469),(1413,1035924132972314758),(1414,1020120928945470868044624134224),(1415,3416427),(1416,869291496649785497),(1417,1135026963468754974),(1419,1080943079768596527),(1420,14020088508102268911676),(1421,13577366650333239574576),(1422,1040449725315760270),(1423,114363102093451),(1429,932356186828955783),(1434,932356186829086879),(1437,106115221528736),(1438,279794095989244148338743451662),(1443,783705503623798799),(1448,1292566082363932698),(1450,73752592532275843088703636),(1451,4169378540207890579470),(1452,13356005721448725102666),(1453,1121528813870252208),(1454,869298094524833945),(1455,869291496448450713),(1460,3246987262537337356310),(1461,3246987262537337356302),(1465,1040449725517127830),(1466,1558314196654440474),(1468,623965304487001026723236462639),(1469,788217356233130129),(1473,1657386792527921231),(1474,7379494858986439647366),(1475,1585333594590093344),(1476,869295894494970001),(1479,1040445326933483655),(1485,16644276252),(1486,118761685926023),(1494,15571148995),(1495,190771442090016),(1499,1121530463808970968),(1506,1121528814205984976),(1510,119861331779735),(1511,1121523315305160857),(1516,7121168379410651947062),(1517,34155069322960886986653713),(1518,623997044324487282064988283088),(1521,4169450597799847788561),(1522,309519165923766794971811274812),(1523,564558995374124356240726499467),(1524,96768432914478),(1525,1860037229746470938),(1529,968361891486376071),(1531,1085473625619144864),(1532,13577366650333239771216),(1535,34155991687204313848217632),(1536,7018337715373481954060030478090332),(1537,544757697290793403921059741836),(1538,118211594018951),(1540,27808651491857247890653213),(1541,972895731106177177),(1542,70427898814747242860322966),(1544,68916704736828746720600217),(1546,118761684885575),(1553,114363102224523),(1561,1040450275608019079),(1562,3394561215127013769238),(1566,9298244509318174605513),(1572,1040450275608092807),(1574,123616834470152191827386402),(1576,8523422700980246069390),(1577,981886983952621703),(1578,9187505488733838868674),(1580,1121502421899804825),(1581,1121523865061171353),(1582,11806479192865622130720),(1584,11806479192865622065184),(1589,37782289566731082144284704),(1591,616566985867709920896671506464),(1592,9298244509318174679241),(1597,113808983597131),(1603,16644694215),(1604,716158662817660982),(1607,37782289530702285125320736),(1608,579421832554398342737652990090),(1609,14020088505352482938909),(1611,8412683685340961161351),(1613,309519165923712737481087778833),(1614,123615100291544634567647238),(1615,114859759342597481028821024),(1616,122407096840658888262115334),(1617,98967590600758),(1620,868406),(1621,66498483964537087903039633),(1622,321263112565330333312722423503567937839244),(1624,737334),(1625,932356186829086859),(1626,1015862),(1630,70730204160228680669446282),(1633,869291496448458905),(1635,869298643206905910),(1641,869295894964723857),(1643,94905289007702009469853725),(1646,86871888756769),(1647,5111761502066994175337067939487770),(1651,837768498281513018),(1653,8633913992245169840270),(1654,8412683685342639022215),(1658,7158124910807975280774),(1659,7637740263871517638790),(1662,4612095893826194112543),(1663,968376734960574611),(1665,1040455773166624934),(1666,8523413693780991524998),(1673,936862535705018507),(1679,118477903405421912725274630),(1680,11585118260682304167978),(1681,87971601760271),(1682,720663362090942603),(1685,105563720646689),(1686,1585335794216992797),(1687,14631485530),(1689,7600923336362504347663),(1693,8412526042313250930856),(1695,788217906391621767),(1698,810742502202261534),(1699,7084337941660231131169),(1706,65289410570967669760229511),(1708,138553096110173),(1709,12765561280206010277919),(1712,8486335536606225973407),(1713,12483264570),(1715,12322906976431257542726),(1716,968361891486474387),(1718,9187505475537685807239),(1720,9187577554024525258919),(1724,8154420235271450837128),(1725,55617118610871343442477204),(1726,752189109372567687),(1727,1121502421899878560),(1730,8855491110951476633678),(1731,1585329197416046624),(1733,12765628834750780792858),(1740,1080962878159519856),(1741,851277098341736614),(1743,972895727415115923),(1745,96768768655499),(1746,7121294485151041167390),(1748,9187347845151808798750),(1751,9298280541963685331113),(1752,896308694488260742),(1755,131955220422710),(1756,869293696008462390),(1757,65288783476248604570755208),(1760,1121523863517569184),(1761,1121530463808970936),(1764,1135035763588415581),(1767,37783101309053563033845792),(1775,58337459954917691727519774),(1787,12482986042),(1788,102262970753082),(1791,124806650757288),(1796,1121502422705234089),(1801,105563720744993),(1803,10604068894),(1805,1085495066498539680),(1806,1053941280395296874),(1807,12765628834200420605963),(1808,927840490828922958),(1810,264946977058585753522872246294),(1812,85772108693537),(1813,9187564043226314031272),(1817,225322920576877649162462814222),(1818,1053944571010342955),(1823,1026919682966642856),(1824,1035926881885814886),(1829,869298093987979409),(1832,11806208974138932191257),(1833,9187311814154826997899),(1839,5801308950768048777645503533146144),(1840,869298093920878737),(1841,1085463728873529489),(1846,264946673646399610962649014289),(1847,14942425704639981224002),(1849,27112816739),(1850,13578388967448719728672),(1852,12987070839973459787793),(1856,106115288629401),(1858,16644784218),(1862,869298093987930257),(1863,1121502422235340957),(1865,8855491099955487432747),(1866,16913465468),(1867,7600896314764337471503),(1869,16644522042),(1874,16644964464),(1876,981883686357368922),(1877,86871888822305),(1878,869295894763380881),(1881,810742502202146832),(1882,6641602578040793268257),(1886,1121502421430018193),(1888,86871620321313),(1892,927827295346475041),(1893,9298140881440928931873),(1895,940910601039015841510602686524),(1896,465519862336850895076083253388),(1898,9298140900131283918875),(1899,8043649714780571410522),(1905,8412584596254762442891),(1907,9298212957725321977899),(1911,1040450275608486038),(1913,69823878775441777262977166),(1915,9298244509318174482601),(1917,869295894494912657),(1918,932333094467510411),(1927,869297544030838929),(1933,9298140877040802046033),(1940,105563720712225),(1942,864793393237540897),(1948,927847086958428193),(1949,1035933478015516705),(1950,7084261373319203307553),(1955,4612231004014441357344),(1957,30225248662412552969740306),(1958,83572547919905),(1959,105563586428961),(1962,14497276099),(1966,37783101309046414865981457),(1976,76171514199766513923932334),(1979,6862837375893064073265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c034849904d1 0x43c21182d902a2 0x1ad450b4069805a 0x14ac5e681f902ce) (w 0x126c03380b70a2e 0xb4034814b0596 0x1a62c685a5021e 0x41626b802b04f5)) (q (w 0x2ea0b3c8e91b91 0x13640e140bb844a 0x166431480b709a6 0x23a4480890714e6) (w 0x34bc3488417176e 0x14ac22b85a5142a 0xcc4c185170862 0x1a4016810f0a96))) (q (q (w 0x9320f6c633179a 0x41426b802b016e 0x1a40f68b35021e 0xae0878159005a) (w 0x1a40f680b709ad 0x2cac0154105805a 0x7b4034802d020a 0x1e24103869e8057)) (q (w 0x934348868f1306 0x9c016810f19ee 0x912034c0030056 0x2f401984d70c46) (w 0x239a019c02d00d2 0xac0ff81550a96 0x260a019c02d0066 0xcc0a580698d22)))) (q (q (q (w 0xae0158027005a 0x1d04016c4ed0369 0x18bc4d8898d0dca 0xf74341834e8067) (w 0x2dc0ad41058006 0x3ac1488be6821f 0x16c11983251b46 0x16e00182af01c2)) (q (w 0xc2a4856913fd 0x23ac396890682ab 0x566438802711ee 0x784196805f13b1) (w 0x384167832b03ae 0x8cc5ae841102c6 0x17340db415b8006 0x7b601c81b58b4a))) (q (q (w 0x614094868507ba 0x442098645052e 0x56c1f583e701c2 0x2bd40a982331182) (w 0xc00381570056 0x14d4094826482b7 0x153422181ed0872 0xc57a8233020a)) (q (w 0x17424780670026 0x55c015815b02a6 0x34c510405d800e 0xc03c80130466) (w 0x34c02f815481a7 0x5940b6816b13da 0x55c009805d0a92 0x176001800702a6))))) (q (q (q (q (w 0x12cc19887990371 0x1e475680ed01d6 0xc0d581ad00be 0xfac1f3864a81a7) (w 0x7442d281b9097e 0x6ac069850116ba 0x1e41198067035a 0x19e001801313da)) (q (w 0x8cc49f80cb04c9 0xc00989ed00f2 0x5940b6816b00ce 0x174003815302ae) (w 0x5a4119805080cf 0x3b8a069c00702a6 0x56e5ae81058006 0x1c0a9816901a6))) (q (q (w 0x61436f80e081a7 0x1c0a9823301a6 0x32a069c00300ce 0x3240ee806b0b16) (w 0xc6403b82c51d5a 0x26da03bc2330816 0x140421c8479088e 0x32c0ee8c5b00f2)) (q (w 0x4406182990c66 0x55c009840b00ee 0x58c033805d0466 0x34c094812702c2) (w 0x1de001800702a6 0x1e614c8a31136d 0x1e4150860b136d 0x1e6082800704fe)))) (q (q (q (w 0x41403c84470a59 0xacc03540798a02 0xf4a0b2c6c90922 0x29b4742881d0f5a) (w 0x5a6541868b0fc6 0x124c0358089097d 0x140406485e502d2 0x56410d880f02b2)) (q (w 0x203c03c843902ca 0xfac009812f0192 0xc1ee810507ce 0x17411981570506) (w 0x4a40b0816300ce 0x754082800702a6 0x2e24069807703a6 0x34c0b18077020a))) (q (q (w 0x1ae00381530466 0x73407080510309 0xc11983e7020a 0x58c06581b880ef) (w 0x6ac03b823316ba 0x174033806b035a 0x176003815702a6 0x8cc033c3a7149d)) (q (w 0x56c23880e080d7 0x54c119805d00d6 0x95a02ec003000e 0x32a035c14d1eaa) (w 0xc21c40778b5a 0x22600189ec80f3 0x27fa064c0030a9d 0xc5ee40d38006)))))) (q (q (q (q (q (w 0x56001801482af 0x2a008c0030021 0xc470400b8006 0x58e0018c5482b7) (w 0x16aa0b2c00313ad 0xc60841698006 0x5b60018cec82d7 0x325a0c2c0030b61)) (q (w 0xc62841ab8006 0x74e00188dc83a3 0x35b20eac0031099 0xc69d41ed8006) (w 0x916001896283e3 0x29da132c0031de5 0xc25542698006 0xa460018e3e84ff))) (q (q (w 0x1a7a14cc0031405 0xc18242a18006 0x6460018190855f 0xb5a057c003015d) (w 0xc18d42b38006 0x37e00180de858b 0x5d2070c00301c1 0xa3c0f840038006)) (q (w 0xad20bac8b10826 0x5d2165c2f10d7e 0xac77742d794f2 0x16a448542d995ea) (w 0x58c16c42e5800a 0x62a182c80305d3 0x6aa0c5c41b0832 0x1eec0c540bf817e)))) (q (q (q (w 0x25444af894516b2 0x10642d288e90c66 0x23bc1728955083a 0xb9619182f28317) (w 0x29a2100c4e30401 0x79a18dc2d902ca 0x4ca0cdc0970336 0xb92098c18b0262)) (q (w 0x89c085413384ee 0x1a3c01342779012 0x7944ef83fe85cb 0xd3e4f481e68647) (w 0xda60a8814f14c5 0x35a1b5c2c70489 0x88c40540d7802e 0x27dc3824223924e))) (q (q (w 0x100c57e882c86e3 0x2adc3d3875f18d6 0x2adc51b86d2870f 0x18a40e143938b32) (w 0xbf611b82fc8387 0x11a21caccbd1639 0xa1c07f43998896 0x1d7c37b840107fe)) (q (w 0x78c19081428737 0xe761138ac48643 0xe7e2cc8a4d18b9 0x4321d8c1ff1ad1) (w 0x296a086c91d0952 0x62c37743b58b66 0xefe0c5876a8773 0x1b8a1e9c18b0ed9))))) (q (q (q (q (w 0x62c37343d58316 0xd860c5836087b3 0x3282029c18b00a5 0x62c64e43db8316) (w 0x9b60c5826c87e3 0x117a1fcc18b1cdd 0x62c02743fd8316 0x2660c58098809f)) (q (w 0xfca0cac18b0329 0x62c05043f38316 0x10160c584dc8143 0x63a0c5c18b0439) (w 0x3c02e418f83c6 0x876107833c80bb 0x121a14dc3e50535 0x78c080433d841e))) (q (q (w 0x4e600781388203 0x201212dc25b04f9 0x23b447589071936 0xfda13ec90111fe) (w 0xc9473088b105ae 0xd761ae8af887ef 0x7ea198c3311985 0xefc3d9440783fe)) (q (w 0xbbe1778018877f 0x33da204c8b103e1 0xa0c759440d9afa 0x21ca20ac8c114f2) (w 0x24ea20cc9090422 0xb9a20dc88d0422 0x6dc34286a90d22 0x2eb415a8261069a)))) (q (q (q (w 0x29cc12688e90b4a 0x16a4124842d0846 0x226401888f084c3 0x9262d4824904c2) (w 0x9862cc8a53141d 0x96e15a825b15e5 0x3421a6c0170491 0x100c23e835b08c2)) (q (w 0x3463aa879d0802 0xf7a1adc0990315 0x4c40f243df866a 0x1d4426441318336) (w 0x674484441d9552 0xf6468f4423925a 0x66c50789e70136 0x53401f852887b3))) (q (q (w 0x10b63198b12884b 0x2fcc53185991159 0x10c66b48af715ce 0x10de013820b0285) (w 0x10e65f98a951221 0x10f600c82851609 0x110e7608a1f1b51 0x377a222c5d30041)) (q (w 0x3aac22184519d7a 0x82c0ff84439d82 0x34140184453886e 0xc941958dff08ab) (w 0x6d42b3826488af 0x99622b86050586 0x12c16981cf15b9 0x23a41328cd31c96))))))) (q (q (q (q (q (q (w 0xac0a780391342 0x2c45f9863103f2 0x43c21e402b8766 0x9960ff8e291ad2) (w 0x7e43218a6510a1 0x9940588bf30056 0x87c01381ff08a6 0x3ad2015c437042a)) (q (w 0x26844288f0f107a 0x6941e8426583fe 0x35a450f824519ce 0x268410a82651d1e) (w 0x3b420d2c1ff086e 0x1d1206ccab101b2 0x36643d88b1915ae 0x22b421880050b4a))) (q (q (w 0xf041f58a630c66 0x7e41ce802101b2 0x2b9c74789a1143e 0x2c3206ccbf31ad2) (w 0x1ec426f8d8b14ae 0x16946cc8a630862 0x22b4747800511d2 0x61c0d382459ad2)) (q (w 0x287c5738e2101b2 0xac10f80271d1e 0x6940ff89a117e6 0x35645ab4265886e) (w 0x7ec2ab808511d2 0x2aa169c14f03de 0xbdc192802100fe 0x28c0fc80590096)))) (q (q (q (w 0x137c24082d30f52 0x142d2886310c2 0x994764843910b6 0x7fc5f989a1034a) (w 0xac21b8215004e 0x7ec69282848097 0xccc0c841a583fe 0x40440c808d08e2)) (q (w 0x169440888170902 0x21474786e50c66 0x38a4015880d034a 0x9c10f84370096) (w 0x36a4228402b83fe 0xac221404b943e 0xae0ff820b086e 0x40601581fd1d81))) (q (q (w 0x4e20d9c1b31c51 0x20ec17783e700be 0x6946b48645005e 0x6cc74781ff0472) (w 0xbba0fec02b0202 0x1e72087c10f017a 0x20dc76585bd17d6 0x103c0c381cf076a)) (q (w 0x30140f681f70a0e 0x252c02a82ef050a 0x155c2b381630256 0x32c4188e8f03fa) (w 0x43c41984e10c66 0x8e43fd8d69034a 0xac08081ff0366 0x9c08081e30286))))) (q (q (q (q (w 0x53402e82548057 0x7fc198802a80ab 0xf8c1f388c88203 0x4ae746802a821f) (w 0x38740b1c2a70041 0x339c1fd85a507ee 0x4ac1f38b10834b 0x2d72095c02b03fe)) (q (w 0x4ac195802b1d02 0x387415388b68367 0x141c0db85a50ce6 0x3aa40ce8599034a) (w 0x43c6738dff0c66 0xf8c6d280af1426 0x6cc1e083dd07d6 0x4ac192832b0042))) (q (q (w 0x3512080c1ff0202 0x36c087c85d040a 0x30e080802b0186 0xac01383ab0285) (w 0x7fc195841281b7 0x2e246a2412b81b6 0x36e0ff80db0256 0x4ae08783a71df5)) (q (w 0x17dc36a87b71705 0xb6462d867310ae 0x86c2b783ab0e36 0x169413a86291736) (w 0xac01383e90e06 0x4ac10288630782 0x36c06181010056 0x19c08740c38b52)))) (q (q (q (w 0x1d2033c1ff17ee 0xcdc01381ff18b2 0x40401580c300ce 0xdd438d8b9a80cf) (w 0x81401580670742 0x19c1d0840f0202 0x2061c1ff0056 0xac01381430ade)) (q (w 0xb62033c0670186 0x21da061c1d102aa 0x34009801701ca 0x3374460802a81b7) (w 0x10400540e580ce 0xa4a020c14d055e 0x3374015814700ba 0x204c6d2410180ce))) (q (q (w 0x43e66e83e7074e 0x10462982cf03e9 0x5ec14b840a8257 0x36c40644155874e) (w 0x55400a808101be 0x4ac08082930226 0x7fc0ed81e100b2 0x3940338cdd0056)) (q (w 0x2bc1d3805080b3 0xac0338cdd00b2 0x38402840af83fe 0x1040578293020a) (w 0x19c66e805907ce 0x1460ff802b01ca 0x404028810f02f5 0x7fc02c83e70082)))))) (q (q (q (q (q (w 0x3940338cdd0056 0x6b40d4829280a3 0x43c045405999ba 0x7fc1f380410202) (w 0x3940338cdd0056 0xa456980788117 0x204044817d0086 0x78402c814d0082)) (q (w 0x7fc028808b03b6 0x19c06d8cdd0056 0x5346aa404181ca 0x11ac2a940438ada) (w 0x10c080817d00a3 0xac0ff81690ada 0x10403380db19ba 0x1462b680508087))) (q (q (w 0x15bc02cc68b0515 0x14402483a702fe 0x19c015802703fe 0x4440da40498202) (w 0x2c7c26782930a8a 0x288c0ea81650636 0x35e41d5856d030a 0x5f404484bb03ae)) (q (w 0x43c66e804101b6 0x19c080804902f6 0x10c06581ff0056 0x2242a940498082) (w 0x32c0a6844d11ca 0xac02080430092 0xa4a020c06701b6 0x3032021c00b0022)))) (q (q (q (w 0x15bc62d83ab00aa 0x154c014829e8093 0x17403540298306 0x316c02480430052) (w 0x36c0ff856f0756 0xac020812301ca 0x9a020c06719ba 0x106033804100b2)) (q (w 0x545af83a71af5 0x9140de4049820e 0x2fcc06681871132 0x125a028c1e30286) (w 0x1a3c0a187891c56 0x78c024824d04aa 0x2a3c5f982c100be 0x1560a58b7b1472))) (q (q (w 0x17c02a832104ad 0x28e45f98a8f0582 0x15bc0a140558296 0x1660f18a39005e) (w 0x1765ae81cd15dd 0x12412a81451d02 0x1541608a3900be 0x10402c814b151e)) (q (w 0x1260ff80270056 0x31c18c8d9b0821 0xd2c0da85ed006e 0x299c2aa856f0a62) (w 0x191c16f811103de 0x164024825719fe 0x28e402f802700aa 0xd5447482c103fe))))) (q (q (q (q (w 0xac020814b151e 0x15b40a48b848093 0x103c1b9817f02f6 0x52c0ff8a391162) (w 0xac1d0825d0082 0x50c013402b8092 0x1060f1802f0ade 0x12607884b701d5)) (q (w 0x5440ff804103f5 0x7fc5f9892e8083 0x2b6a020c0410056 0x1ec03c800b0892) (w 0x3b202ac00d00fa 0x34ac0ff803f005e 0xac79480410056 0xac79440678082))) (q (q (w 0x4a402a406b8082 0xfc212818302fa 0x19c035814d1a56 0x384c020802b03fe) (w 0x9a02ac0410056 0x15bc033c7590d16 0x10402a802b00d7 0x156020802b1e52)) (q (w 0x1ee020802b1a55 0xac03d803f1e51 0xa54148403f8082 0x5da03dc2f305ea) (w 0x1c3a1858f0b52 0x2c16684b7173a 0x1242128183052a 0x4a4017843300f2)))) (q (q (q (w 0x3ca401f814d02fa 0x34ac02a800d1c26 0x1dc02081ff0056 0x4a414c843300f2) (w 0xfc0ff814d02fa 0x1046958e131e52 0x1ac02a800d0056 0x2e020802b1e52)) (q (w 0x8c40ee81270395 0xc84013403f80e2 0x18cc01581bd0242 0x4840a581ff03ee) (w 0x28c0fd40418056 0x4847a7814b0082 0x902020c02b03fe 0x7fc085822106aa))) (q (q (w 0x702024c0410056 0x156015814b037e 0x12203bc1bf0215 0x1260208ae700aa) (w 0x101a040cae700a9 0x8f2040c0810162 0x52c02a80cb0346 0x7fc03b405583fe)) (q (w 0xf8203bc0410056 0x14325408b8342 0x1694474849d097e 0x22c2158257004e) (w 0x2c09681ff00fa 0x1f404588990c66 0x204005812d03fe 0x20402a80770196)))))))) (q (q (q (q (q (q (q (w 0x1de02086330092 0x7fc44c808b1e59 0xc1c69180aa8117 0x189470e8b7b0042) (w 0x95c12a87a5037e 0x93412488a504b2 0xac0ff88ad113a 0x35a409686330016)) (q (w 0x12b413f84b50116 0x1f403b84d90966 0x2c01581ff0856 0x1240408055025a) (w 0x86a03bc0410c66 0x2a3c0b58079088e 0xac1d8889d037e 0x15409680270016))) (q (q (w 0x10431980490102 0xec40b8404980ee 0x7fc553802b0016 0x124015892f0296) (w 0x398c01040418082 0x1c2c58985808093 0x359c240877d1536 0xfbc1f6801080ab)) (q (w 0x15f458c888680ef 0x2a6c3f78ae1033a 0x359c02a877d000a 0x106c1e485a50df2) (w 0x18cc351841909b2 0x10ec020802b1e72 0x1d62040c8e9004e 0xac794856f0d16)))) (q (q (q (w 0x1532045c041004e 0x35c13f80a3840e 0x36ea055c02b1a56 0x2be16280e71ca6) (w 0x221c5898be51c2d 0x23a420d83c90422 0x2ac79c86330d46 0x22c2a685070832)) (q (w 0x206040802b0082 0x1e42598d9f03b1 0x7fc466851d01c6 0x1f72045c123028e) (w 0x10ec2d286f906a6 0x3ce4351841909b2 0xac04088750c66 0x44c2aa80ab8082))) (q (q (w 0x2240b284b703b2 0x7fc0a381230116 0x35c6958e131e52 0x2a42045c0410056) (w 0x104794856f0102 0x2f9437c40c78056 0x5840dc83c10b4a 0x8404280af01d6)) (q (w 0x1e5c38e812503d6 0x23a420d85991ab6 0x1a8c20c81ff1522 0x24d443a84231e72) (w 0x1c404080d704fe 0x384c005808b1e7a 0xac0208f291a56 0x154c09786330196))))) (q (q (q (q (w 0x2ac063854d0a0e 0x278c1558a908117 0x22c2b480cb040e 0xac7948e130102) (w 0x9a040c0410c66 0x22416c84190062 0x34ac06b8f2909e2 0xc601580810082)) (q (w 0x20610382ab0369 0xf4a045c0b30041 0xb9479d40ab8de2 0x1e40898caa815f) (w 0x51c091850f0aa2 0x3b4386803e818f 0x104057403f81e6 0x1c401f40af8056))) (q (q (w 0x32618d80ca807f 0x5c3198079095e 0x147206dc0af0a1e 0x1ac06340df8ada) (w 0xac0ff80df01b6 0x48c0a380170082 0x384c020802b1a56 0xd42035c0410056)) (q (w 0x28a063c0af05b2 0xca401040a396aa 0x192406fca0101b7 0x28c03c84bf0c4e) (w 0x12041ba836d02fe 0xb3437c80770022 0x3bc2d28045008e 0x61c38683c101da)))) (q (q (q (w 0x7fc0ec822b0372 0x106429e82e70062 0xb6479c86330d46 0x1ac79e8071015e) (w 0x1046958e130016 0xfa051c0c70056 0xc40ff816111d2 0x2c0358f3d0c66)) (q (w 0x384c05180c71a56 0x60a01fc0410056 0x38602280f3052a 0x72c16a86ff01dd) (w 0x1e407080770022 0x7fc01f8553088e 0x2bc29e82e70062 0x2c0358f3d00e2))) (q (q (w 0x4a409380c71a56 0x1040158e130146 0x1e41688cac807f 0x3bc02280470022) (w 0xfc3a1870d01da 0x31c05181270252 0x384c6958f3d00e2 0xac0ff853d05ce)) (q (w 0xc402086330016 0x1c341bd401180d6 0x384c0ff874303c2 0x754064403f9a56) (w 0x15b40578031007e 0x3cf403880d70c66 0x34ac709800b00d6 0xfe01580410022)))))) (q (q (q (q (q (w 0x1be431382f706cd 0x32c2d284bf023a 0x2943868f390042 0xc4042821900c6) (w 0x1e431986a30832 0x1c406b85690ada 0x384c005806b1e7a 0xac02080111a56)) (q (w 0x189c06f864a808f 0x1be40c384bf0902 0x32c2d282310456 0x34ac70980710d46) (w 0xb3403b802b1e72 0x3b4077804502e6 0xfc1e080470106 0x35c79e807900e2))) (q (q (w 0x15b47098d2b0832 0x7fc03580110ad2 0x104319800b0056 0x3ca405785e10062) (w 0x2e2d4802b0082 0x2b2c45280d9011d 0x35a444c8a73019a 0x2b9c0a5822717e6)) (q (w 0x23c75e80508023 0x69c50f8a730057 0x89c5f98ae71ad2 0xc422a88a48063) (w 0x29cc47485a507ee 0x2fcc6b4824d1132 0x445738a1f044e 0x69c01588a48023)))) (q (q (q (w 0x287c00881f70c62 0x2fcc6b48ae714e6 0x33dc22a4011844e 0x2fcc126889914e6) (w 0x23a46478a628057 0x18cc18384df115a 0x29cc00580050f4a 0xac01088a51132)) (q (w 0x35a457380110216 0x2264036822717e6 0x2fcc6b48ae714e6 0xae2d482270016) (w 0xc6487804d11e5 0x1c056844f1921 0x1060058416807f 0x30cc02f81130f61))) (q (q (w 0x28e40a58c0b0582 0x105c3f1856f045a 0x169c4c240459362 0x8cc40b886100ae) (w 0x26ec26f8b3b046e 0x1bf470e89c112da 0x179400082ad05b2 0x105c3f1856f0756)) (q (w 0x11444280411362 0x11e0a3824c808b 0x2bca028c5a91235 0x1e00386e1005e) (w 0x137c23d8a6912d9 0x4d439687f109b2 0x1b400288851376 0x23a448d89c11b92))))) (q (q (q (q (w 0x263c4d884170b52 0x20fc47f80410c66 0x13d40b3402f808a 0x1e742df85c309b2) (w 0x221409a81e90e2a 0x188c1508085006e 0x112c17485570ace 0x23fc020895305b2)) (q (w 0x26c40178045107e 0x59c2eb4057882e 0x15c4b6802f0042 0x11441f88ff0c66) (w 0x23fc002805080bf 0x24c039881680a3 0x9ea035c96d00fe 0x2aa421d854d051a))) (q (q (w 0x1ec43ce8a9700d6 0x7bc16185c11c3a 0x1340b385e51892 0x17c44285a91236) (w 0x26c402889bb09be 0x8402288ff0082 0x263c02b896d005e 0x4e2020c633082e)) (q (w 0x11611481050346 0x1002028c0410fc5 0xb7455b4057878a 0x1ae67e85ba80bf) (w 0x7a2038c5fb0419 0x5402140778e3a 0x213c2cd8540802b 0x2543488d2f11d6)))) (q (q (q (w 0x23fc37989008087 0x1fe47988eb109e 0x2a444828f471d29 0x1d44748e9b011f) (w 0x28e570891a8127 0x3a140f180670125 0x22409a884480cf 0x2262ab895d16d2)) (q (w 0x252049c2471a05 0x301402340ad8d22 0xa841ab850716e6 0x10d41b2847b010a) (w 0x22d4534801b09aa 0x6e22582d903c6 0x2daa023c6891271 0x207455f84ed010a))) (q (q (w 0x19c75240af8aae 0x137c0688658818f 0x32e12f8c348193 0x11f2066ce9b033a) (w 0x1dfc3ce8d6708b2 0x1424385879314ae 0x2641dc818b0f16 0x1ccc44f8595012e)) (q (w 0x4fc09d89bf0902 0x230c48280cd0b4a 0x29b426f8a151352 0xf4a04bce9b033a) (w 0x157c35283230a16 0x1c542ca85970d42 0x6744f38c3516d2 0x2e1c07e80228133))))))) (q (q (q (q (q (q (w 0x2a6c3ce870b08fa 0xd8a011c7170e2a 0x31344ea83c30efe 0xf4c21d80fb01ee) (w 0x157c2a98bff07b2 0x1a7434c86a10ac6 0x264097868b0aae 0x137c39985970b2a)) (q (w 0x295c1bc8554819b 0x11f4109879d0876 0x1ccc2cb8023019a 0x4bc2d288ff0902) (w 0x1a2c47c88930132 0x285474d84df012e 0x31c7428a6d142e 0x25e1cc82d88047))) (q (q (w 0x30c1ca800f02a5 0x266059803f03a2 0x1a2c04285b91009 0x321c75280af157e) (w 0x22448240c38aae 0x6c26c84f1013a 0x78c06180990042 0x285c16c8c871d4a)) (q (w 0x3a5200dce85033a 0xafc00d408991d2 0x3a6c64382d908d2 0x2a440118067142e) (w 0x260c02382110037 0x170200dc01b0016 0x322011c4db0b46 0x11e3aa80570f92)))) (q (q (q (w 0x2e1c1e9855b0809 0x5bc0f240578046 0x6e319801a80cf 0x302204ec13f03d1) (w 0x1baa061c59b078e 0x31e0ce81951312 0x2c7a030c06107fd 0x3ec7a540c983a6)) (q (w 0xc441dd8c5d18c2 0x1c5c38a8a5f0eaa 0x26da066c19d0792 0x1e743f9401b8036) (w 0x166438b87151536 0x1cb463d87f081a3 0x3b543e340d78b32 0x2a2a06cc975103e))) (q (q (w 0xaca06fcd590302 0x60405c40e1849e 0x22440f087571ab2 0x10a4359838906de) (w 0x300c06f40b98c0a 0x55c11d80b9026e 0x189c5ad82f7097a 0x169445e8435178a)) (q (w 0x3842ab85fb11d2 0x18141d286b28173 0x370c15b830281c7 0x15bc0718191075a) (w 0x3842ab80d90172 0x17ec0f1806f187a 0x2e600d88e90b4a 0x292472f811504c5))))) (q (q (q (q (w 0x1d543ae8715152e 0xbdc00184030042 0x1bf41c481e3011a 0x38c15b835e81c7) (w 0x136447485fb176e 0x246a071c01b0172 0x201c489890f0b26 0x21543af82f718c2)) (q (w 0x3644f880790f4e 0x140c071855718e2 0xac447480b909b2 0x23d203cc01b0b4a) (w 0x61c1a78e97000a 0x149425e80df03be 0x1acc474838906de 0x155c01086050852))) (q (q (w 0x38417b83290322 0x78c0378b5b07be 0x1e400d85a50bf6 0x10c21480e880df) (w 0x17ec19783350322 0x14bc29988e904ce 0x1bc13f83410ace 0x6c15885a500f2)) (q (w 0x12a417f89908087 0x1e60c585be80df 0x31a05cc3130805 0x1f7c48740d98716) (w 0x2dd43c78c5c81bf 0x28444f384c306fe 0x67426f89c702de 0x3b3c52a8c5c81c7)))) (q (q (q (w 0x5bc4f385a506fe 0x1e444ba83c9033a 0x36dc3a880df01c6 0x2e61c680b881c7) (w 0x1ecc12981990579 0x65c64f83db07aa 0x27604d809c81cb 0x27407285a50145)) (q (w 0x2b043f7819b0172 0x1e7c3af871d14ae 0x17043d3879d0f42 0x243c48e88eb0b32) (w 0x178448a88971246 0xf242cc81788147 0x67448388f31202 0xe7c1bf872c8173))) (q (q (w 0xc7460a84c481cb 0x155c3bf85a50e72 0x6744f38b690e32 0x10ec02a40e781ca) (w 0x15bc2a885530a0e 0x169409a89c1108e 0x3940f180e7025e 0x3944ba80e5130e)) (q (w 0x38c34a80a30172 0x28dc31a405591d2 0x943e640a38b82 0x11642318e750136) (w 0xe2c1be83f3018e 0x961e48c5d1ca2 0x27473a83f107a5 0x1d543ad87151582)))))) (q (q (q (q (q (w 0x362012c9f1004a 0x1d7c38e8c5d013a 0x167c03380250f4e 0xc4c18680a30b46) (w 0x16944c786291096 0x2624455801b0d2a 0x14f448983c91322 0x2946b882ea804b)) (q (w 0x28b445686730546 0xe0c16f82f700c2 0x212c010881106fe 0x326c61985510aa6) (w 0x263c2b7862907fa 0x9409785a5038e 0x264447b89890036 0x265c69789130792))) (q (q (w 0x23a4071805512ca 0x72012c01b0086 0x1e7454b87a70e3a 0x295c2ab819e803b) (w 0x16645ba87eb0f2e 0x26c423987410902 0x2634474876f033a 0x18cc012801b0b4a)) (q (w 0x10e5a881e6804b 0x54a02ac43b0691 0x5c5478f550ade 0xa941334017801a) (w 0x1862fd83291176 0x154c2a682df02a5 0x63c6ac8c3480cf 0x10ec38080668137)))) (q (q (q (w 0x12043bf85711d52 0x7401d871904c6 0x204200ec1e303d2 0x7404886cb0e5a) (w 0x78c407806f0136 0x38943a8401d805e 0x7c450f8d590136 0x1c017801d064a)) (q (w 0x1047ae806e800f 0x162200ec80f04c6 0xbe0f18d5913ea 0x38746cc87451d51) (w 0x42400e802f143e 0x1c54587877f0f3a 0x250404f87170e32 0x1416180070042))) (q (q (w 0x31a003c5a50bca 0xef431e8d21079a 0xe04137826b0212 0x1ebc52f877f047e) (w 0x27c15387170e32 0x1d4200ec0051282 0x424017c5c3156e 0x1c6438a877f0f3a)) (q (w 0x3af476b403b83d2 0x279c0dd8811128e 0x11f4017815e80cf 0x19c38a879d0b86) (w 0x74010803b0122 0x169400285e10082 0x3612003c0070aae 0x1e742df83610b4a))))) (q (q (q (q (w 0x13a438b87150fde 0x279c396859909ca 0x25944b3897512de 0x1e0028695000e) (w 0x2bac39b87810839 0x344507401d813e 0x71c4238085033a 0x1ad42f583ab00f6)) (q (w 0x74010833b0d62 0xb0c2a885530876 0x11f200ec041025e 0x6742cc8d8b14b2) (w 0x15bc0e388471082 0x76020801d0aae 0x38841198ead0051 0x2f3c1d5885718b6))) (q (q (w 0x20cc027856f0002 0x744b388a312ea 0x169409a83850706 0x23a40028007025e) (w 0x37c0e1891c8003 0x1794673832b011a 0xc9416b40078586 0x8d438e867f0042)) (q (w 0x216455b88510f4e 0x201c02080070aae 0x244c2cc890f043a 0x762d288e91246) (w 0x164c2b78007100d 0x169409a8041105a 0x243c4918599003a 0x2b400088e91226)))) (q (q (q (w 0x1e26f80ca8003 0x16c15a82c71d19 0x27c010832505e2 0x227c5cd881d010a) (w 0x211424085d117b6 0x1c2d28135137e 0x3a14752899509be 0x1d43458a6d1d36)) (q (w 0x155c07040018002 0x56455b84d91b6e 0x78c47488f7120e 0x23dc4f387150f3a) (w 0x1664044400791d6 0x142014ce25003b 0x23dc00380290b4a 0x20aa003c8eb11e6))) (q (q (w 0x84098880505fa 0x241c39580d10b26 0x169439388e911fe 0x23cc47b85e10a7a) (w 0x1a5444988eb0fce 0xbe67e8cb48053 0x23ac47b8029012a 0xa60008007025e)) (q (w 0xa8c1dc80fb0779 0x1bdc3ce82f100ae 0x295c042801f064a 0xb840cd88050f2e) (w 0x1664068859316ea 0x120401088e9120e 0x285c2d288ff0e56 0x1c0978029120a))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c47988f70bc2 0x444988eb11f2 0x8cc20a40018c66 0x287c1fb40078ff6) (w 0x251a003c007046a 0x9340494029998e 0x71c507882c8077 0xb640e8856f010a)) (q (w 0x4bc0a08135012a 0xb642b38082809f 0x23da02bc41f0bc2 0x25431988eb005e) (w 0x2e3c659803a805f 0xd5c121847b0042 0x23fc042850705be 0x16940e88b7311ee))) (q (q (w 0x4bc017844b0c66 0x23ac47880010bc2 0x19e31987e680b7 0xb642ab801d0b7d) (w 0x279c38a879d003b 0x16c50b863311ee 0x1e2037c8eb0002 0x1a4c38a84e90f3a)) (q (w 0x200c4f3890116d2 0xba42ab88f70fce 0xbc29e82d90c66 0x23ac037869500b6) (w 0x42f088f111f2 0x842db89e6805f 0x1e9c04c871d0dee 0xb640f1801d015e)))) (q (q (q (w 0x1a2c4e28e850896 0x265404b82bf0fc6 0x285c017868b00ea 0x7674d80010c66) (w 0xd6a02dc0ad005d 0x2dac08f8e1f09d2 0x1c5c0ce85071536 0x10441c88251082)) (q (w 0x4d402781c716e6 0x18cc017812f0b4a 0x200c16c856f0aae 0x5c1748623010a) (w 0x16c22581e3003a 0xfe4739404f8002 0x26444cb84e916b2 0x3d401d406f9312))) (q (q (w 0x141c2748c0515be 0x165410189ad138e 0x18c020806f156e 0x29a446c88e908f6) (w 0x1e742e185bf09b2 0x7a438b8715161e 0x14f431985e1009e 0x200c24f82d90aae)) (q (w 0x5c1748623010a 0x16c22581e3003a 0x2adc6b140418002 0x20b451387150f3a) (w 0x188c04280411226 0x5c17485570ade 0x18cc02d82d90896 0x78c000802f003a))))) (q (q (q (q (w 0x29a4059846c8003 0x1da00ec2d9163a 0x170c0ce87a7038e 0xac4182402f96d6) (w 0xc6406a80148083 0x7fc209831f064a 0x13e0058068802b 0x1042000c001004e)) (q (w 0x8d420783a31b72 0xae440283c1136e 0x16643148cdf067a 0x1441538001120e) (w 0x18cc3f388f70042 0x410d88e91202 0xbc4054825a80b7 0x9e465182f7017e))) (q (q (w 0xf4014829d0066 0xf041e78e09109e 0x3445078085136e 0x241c3f3800114fa) (w 0xa631988f700b6 0xa8c23980bf1615 0x21401482b91b9e 0x29f43f380d1141e)) (q (w 0x23dc02d85990002 0x14448386290c66 0xd8455b40299202 0x13a427287ef0f3a) (w 0x7940ac87170e2a 0x16643148029025e 0x23e402881e3120e 0x18cc3f388f71202)))) (q (q (q (w 0x86c47480011432 0xa0c72040298002 0x217c46087010466 0x20ea019c1e30b22) (w 0xeac1d483a305c6 0x219a00ac1e3002a 0x82c00a8687000e 0xa410782050066)) (q (w 0x1694474800100b6 0x56000821a800f 0x116c00480c50cc1 0x26dc1f28daf120e) (w 0x400a863311ee 0x372004c007064e 0x19a014c4f70166 0x13ac0554033802a))) (q (q (w 0xc0428d83cb09ce 0x47c021826105f6 0x20145a38e6d0f1a 0x224c47c8021054e) (w 0xd645ba403d8b32 0xe44269862708f6 0x16e04288f509ee 0x2bac081848504d9)) (q (w 0x2a6c39a83bd16ea 0x1c6415d83cb14be 0x38cc08f80430e2e 0xf419b805b141e) (w 0xf9447b89070b32 0x23e401989b70c66 0x84153801511fa 0x40f180510012)))))) (q (q (q (q (q (w 0x29f2003c5a5000e 0x1e003800b0002 0x600380010edd 0x1e05983250595) (w 0x3984147836d04d1 0x8422280b3000e 0x18042068cea800f 0x194004ca410182)) (q (w 0xea00aca41068a 0x149c4738555029e 0x112c05a8d05006e 0x39e4446403385b2) (w 0xee43e87ff110e 0x1f4053821702ed 0xf6225862309e2 0xf0401e89f709f5))) (q (q (w 0x1fbc1a386d91092 0x1e7c37b8a571582 0x178c3d3879d0f42 0x22345898887156e) (w 0x144000887310fa 0xca01ec2d90aae 0x23a4319803d02ba 0xba402082d9086a)) (q (w 0x1a3c34880950b4a 0xf6000821b0286 0xc9c35f81330811 0x64c66f40438182) (w 0x35a4539405b909e 0x241c2cc805b1dfa 0x169400a88e90042 0x21c44758a7d016a)))) (q (q (q (w 0xca031c8f70002 0xb2019c44b03e6 0x46c402806585ee 0xb6c5208009000e) (w 0xb2003c00110e2 0xfc64440098612 0x2440280b110de 0x1664003802100b6)) (q (w 0x23a42d28ca9120e 0x21c4475890100c6 0x29ca003c8f70002 0x443880b503de) (w 0x1e9c37b8cd6805b 0x155c09e8ab7109e 0x23dc475802d14e6 0xb60008871016a))) (q (q (w 0xe40fc80810191 0x241c016800f016e 0x8453e89b711d2 0x21c42d28051002a) (w 0xf431980070002 0x17ec70d8ca2801f 0xcc77b8a170536 0x3c02188e90b4a)) (q (w 0xf44388633000e 0x37040c840078002 0x3e13985fb1c36 0x561938d610825) (w 0x54458836b0821 0xc9c0ba4015864e 0xce0008142805b 0xf043ff80650821))))) (q (q (q (q (w 0xfd44468dcf0096 0x21e4443887d1626 0x17201cc0510002 0xeac160814b00b2) (w 0x20341958072807b 0x388424b88a50012 0x19140f78c490042 0x2594018806d0586)) (q (w 0x86c487896f12ea 0xf2018c691012a 0x30ca01ec56f0c8a 0x248c1b48a63009a) (w 0xfe34880950436 0x264898009100d 0x1347ae8c490031 0x1a4404a821b0012))) (q (q (w 0x8403680f88033 0x66022803f0032 0x13401080091245 0x646bf85e5063e) (w 0x35a40088e8f0436 0x82004c691012a 0x1b424085990496 0x24744e389911032)) (q (w 0x254008803d0012 0x13ec60040098d22 0x1e7c52b8ac10fde 0x137c6c3879d0f42) (w 0x58c19c40119ab2 0x271c4c8886300da 0xc40048011123a 0x1c31980330072)))) (q (q (q (w 0x2647485a500a2 0x24019800f0435 0x16642bf8d868013 0x23a4483863311ee) (w 0x14447989011b6e 0xe5c01682808023 0x66000887108e2 0x19842f585570ca5)) (q (w 0xb41768117156e 0x189c010879d064e 0x231415182a714ae 0x6442783390906) (w 0x21c447589b7142e 0x14447984810002 0x213a00cc8f70b32 0xa0471a83970672))) (q (q (w 0x3c00a8a7d0042 0x23dc2cc801904e6 0x4447489070c66 0x23ac47985a500a2) (w 0x4003800910e2 0x1a4402682e6800f 0x40038877121a 0x18a42d38c928013)) (q (w 0x463198996801f 0x34b200ac6331321 0x24ac52481af0aae 0x3c3ba87f509b2) (w 0xea007c88710ee 0x221c3198b13067e 0x109a00cc9f7111a 0x2c4c1c98b190796))))))) (q (q (q (q (q (q (w 0x1fbc5fc863310fa 0x1e7c18a830f1582 0x155c2e18be30f42 0x8d43ff89f70032) (w 0x178c538800f1092 0x21ac4398887111a 0x178434a800110fe 0x847ae8856801f)) (q (w 0x1ff4026806d05b2 0x1a4404a885110d2 0xc3c1eb84268033 0x2c6c5838b19062a) (w 0x1e7c56087ef17f2 0x169c27685c10f42 0x225c49188070c52 0x1744008402d922a))) (q (q (w 0xb64407877512ea 0x1a5400c802d009a 0x8a434880950bc2 0x2410d800f045e) (w 0x1694028803311d2 0x5619c80148023 0xb64010896f054e 0x218c4e3804d00da)) (q (w 0x1a4404a8011123a 0x23a410d800f0452 0xcc2d280510012 0xc9c1ae845a8013) (w 0x3e15182a70042 0xa74046832d0321 0x50c2fd8691012a 0x244748ef70002)))) (q (q (q (w 0x82004c5a50436 0x5b401040118182 0xb667a80208033 0x3dc2018cd3f0041) (w 0xb6c150403385b6 0xee03680208073 0x8201ec3450041 0x2ec010403f917e)) (q (w 0xe00180208087 0x82022cd470041 0x96c010404b80e2 0xa6014802080a3) (w 0x8202cc0990041 0x184010401d803a 0x34009834c8043 0x260278008801b))) (q (q (w 0x2f643ba40139952 0x16e114884f004e 0x1c7c696845d0b81 0x1c443ca8a490232) (w 0x9441dd847f0e9e 0x8b441588f9001e 0x64c2d383cf0c26 0x16c4808229109e)) (q (w 0x23c40038013120e 0x23ac0008871004e 0xb644c1400f8012 0x71202dc5570ab2) (w 0x1e9c3ce879f0dee 0x23dc007805b1a5a 0x23ac47489070c66 0x8b44158229109e))))) (q (q (q (q (w 0x21c401388f1000e 0x3e00980090002 0x166c02dcbaf1b15 0x138431988f70326) (w 0x2014009800f11e6 0x1c114822f109e 0x23ac478802710e2 0xb2000c0010012)) (q (w 0xc43878a85008a 0x7fc1108241007e 0x340248222800f 0x1fb41004007800e) (w 0x1d3c3a48a490eaa 0x3606d80288013 0x894568803114c9 0xba4210801c801f))) (q (q (w 0x7600083708027 0x2022014c59918dd 0x1cb406b84ed0116 0xb649d8935125a) (w 0xc600080251211 0x2140458f770411 0x15bc2b380d3105a 0x242401882d90896)) (q (w 0x260c74d891d0002 0x4a01fc76f0d22 0x4e008844b0c46 0x2242022c43f1bed) (w 0xddc1c787d50ebe 0x3c403882d062e 0x243c02281810056 0x242401f88730026)))) (q (q (q (w 0x23a449186290002 0x3a6c2d2891b123a 0x3e3b786911306 0x155c2b783871225) (w 0x260c16c80138c66 0xc1c10d80310d22 0x23a434589211246 0x4484891d001e)) (q (w 0x10d401b80388063 0x2a9201bc2e905b2 0x260c01b890f1bf2 0xc443986910ede) (w 0x248c34586291242 0x169448d890d11d2 0x3c48e80011212 0x4012400f809e))) (q (q (w 0xe62b782d88063 0x6e000801b0285 0x18cc41781350059 0x166402d402d8072) (w 0x1f6c319892d0846 0x29bc43a802d1252 0x6c007821b0076 0x23a449d85a51266)) (q (w 0x2c537402d8002 0xb6000802d007f 0x24b455b89f30069 0xe43198557105e) (w 0x984496404585b2 0x1143ed8d330c66 0xb410d8a6f03c6 0x3c474801b1276)))))) (q (q (q (q (q (w 0x9dc0c640458002 0xdc49487db1eba 0x86c537804510ea 0x24d4493801b001e) (w 0x23a449d85a51266 0x401f802d0002 0xfe319810c805b 0x2cf440f40459082)) (q (w 0x1641c78135010a 0x112c42386330c46 0x2234012803905d2 0x16e00b85a50002) (w 0x29a4408847b0fd5 0xbc26c84ed1e36 0x188c02c8557010a 0xba422582d90c66))) (q (q (w 0x169400080250072 0x5c10d802d11d2 0xec00d86911306 0x16400e4017801e) (w 0x23a42d2844b0c66 0xec34889830436 0x10b46e7401d801e 0x5c70b801d10f2)) (q (w 0x6c474805b0792 0x3c01d821b005a 0x11200bc6911306 0x271c44380250072) (w 0xec3488983002e 0x23a400780010436 0x82200bc02d0036 0x211c4468623010a)))) (q (q (q (w 0xe401b82e90896 0xefc432401d92c2 0x27bc230851f09fa 0x11c23e8d870c56) (w 0x744ba87b51412 0x3b9c22087a70faa 0x3c4e088c7135a 0x169400d869511d2)) (q (w 0xb4183821b0bc2 0x763488983002e 0x22143198035131d 0x254c01c8037107e) (w 0x372402a8052805f 0x13464784610b3e 0x137c23e8d870046 0xc44b687b51c2e))) (q (q (w 0x2a5c5608a49005e 0x1d6c3ae899d0e2a 0x7463088af0eaa 0x3c18386911306) (w 0x5c016801b11d2 0x221a00ec21b0b4a 0xe401b8841007e 0x271c4ab802d0036)) (q (w 0x54431402391d2 0x25bc01888870056 0x2c5c34889830046 0x271c4dd8e93115e) (w 0x23a4007821b003a 0x13c2d28017005a 0x560258020801f 0x3c00080051211))))) (q (q (q (q (w 0xbdc0098002802f 0x144c18923011a 0x6c10d88e90d22 0x1a001c017001e) (w 0x3d347a78d2b0086 0x4001800b002a 0x6c007821b11d2 0x302c1d74003802e)) (q (w 0x2edc13882950592 0x21cc009808d0dfa 0x104046802505ee 0x1a4400289831246) (w 0xc01980170002 0x6c10d88e9001e 0x23da001c04f0b4a 0x23ac4748633011e))) (q (q (w 0xa22002c0030002 0x40c6ad400780a2 0x1bdc52b80a10622 0x1fdc3f682a9003e) (w 0x33458c82b9141e 0x1f9c06b8599010e 0x23fc319862911ee 0x23e444984c10b4a)) (q (w 0x241c1e488711202 0x447688eb11d2 0x323c658400b8006 0x22c402831709da) (w 0x240447489070016 0xc00088ed11d6 0x3e15180fe8017 0x1b64186839b0fed)))) (q (q (q (w 0xf2431485990fae 0x23a465482a3120e 0x18cc2d288f7007a 0x23b447588f91202) (w 0x2e00580030002 0x4e174842f00ad 0x440284ed04f9 0x32c200ac0031202)) (q (w 0x22c009809500d6 0x16944748907002a 0xc002800b11e2 0x199c151839a8017) (w 0x1f5c3fb82f7061a 0xf2431485991632 0x23a4319890711ee 0x169447f800b10e2))) (q (q (w 0x23b447588f91202 0xc01380030002 0x241c03380868017 0x2c006880511d2) (w 0x23fc475800111da 0x74a006c5a50006 0x1c1a18c230102 0x29f40048019076e)) (q (w 0xf2447b88f10b32 0x447688eb120e 0xf400889b70546 0x3443888e90c66) (w 0x1e00585a50006 0x23a006c0291961 0xa400188eb0002 0x18cc47488f7120e)))))))) (q (q (q (q (q (w 0x447688eb000e 0xc013800b0006 0xc0138004800f 0x166400483ba800b) (w 0x18cc1e488f70fce 0x447688e9120e 0x38d4002802711d6 0x21c400185a5000e)) (q (w 0x5440d5400b8006 0xff465a4011817a 0x23ac47c890111fe 0x1c001800111da) (w 0x74c68940138b4a 0x18f41a1808102b6 0x18cc47b85990012 0xf2447f88f1016e))) (q (q (w 0x3fa00bc041120e 0x166414382f90012 0x155c47b805f18d6 0x5c53981ef0c66) (w 0x241c1e488f90022 0x440068a7c8023 0x169471a88e9120e 0xc00088ed11d6)) (q (w 0x14009800b000e 0x21c2003c003004e 0xc00088ed004a 0xac03f400b800e) (w 0x1c0018907002a 0x4476400d8016 0x23a400640118006 0x624483400d8b4a)))) (q (q (q (w 0x29f431988e911ee 0x23ac47985a511fe 0x3400880070006 0xc01380031202) (w 0xc013800a801b 0xc2c0078be88017 0x323c04282f7050e 0x201427081b1073e)) (q (w 0xf2453e80090056 0x120448380290b32 0x2c2d288ff11d2 0x44768005001a) (w 0x23cc01388f911d6 0xc31988f7000e 0x23a40158b788013 0x23ac00088ed0016))) (q (q (w 0x18cc47b800711e6 0x32d2004c0090006 0x23dc0048a7d0052 0x23b4002800d0c66) (w 0xc01388eb0002 0x17040678804800b 0x1e7402484010392 0xa8c71a875f0e26)) (q (w 0x362c061879714ae 0x64c2d288ff0902 0xf1c31988f70b36 0x2c0068005109e) (w 0x9c475800111da 0x16a4001800711e6 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h91 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3899,(R u1 Z8 1),(R u1 Z8 1)⟩,Z778,(R (R Z1630 u31 31) u64 64),Z2681⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,Z970,Z1866,Z3007⟩,⟨⟨(R u1 Z424 1),(R Z4046 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1188,(R Z2061 u112 112),Z3380⟩,⟨⟨Z615,Z4120,Z615,Z615⟩,(R u59 Z1356 59),(R (R Z2297 u47 47) u61 61),Z3686⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u48 Z796 48),(R u98 (R u65 Z1692 65) 98),(R u125 Z2735 125)⟩,⟨⟨Z323,Z3992,Z323,Z323⟩,Z1021,(R u34 Z1910 34),(R u59 Z3081 59)⟩,⟨⟨(R Z484 u2 2),Z4063,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1214,(R u34 Z2131 34),Z3489⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,Z1432,(R u48 Z2342 48),Z3761⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R u18 (R u1 Z836 1) 18),Z1770,Z2793⟩,⟨⟨Z346,(R Z4012 u57 57),Z346,Z346⟩,(R u18 Z1095 18),Z1958,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,Z1234,(R u59 Z2180 59),Z3568⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1500,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3956,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z391,Z4029,Z391,Z391⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2020 48),(R Z3229 u128 128)⟩,⟨⟨Z593,Z4102,Z593,Z593⟩,(R u18 Z1306 18),(R u48 Z2241 48),Z3620⟩,⟨Z723,Z1534,Z2594,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z783,Z1649,Z2691⟩,⟨⟨Z304,(R Z3978 u57 57),Z304,Z304⟩,(R u18 Z983 18),Z1877,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R Z2088 u57 57),Z3424⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1394,Z2309,Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,Z806,(R u34 (R Z1729 u2 2) 34),Z2755⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,Z1043,(R u34 Z1922 34),Z3111⟩,⟨⟨Z498,Z4067,Z498,Z498⟩,Z1218,(R u98 Z2148 98),Z3496⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1438,Z2354,Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3940,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z862 65) 82),Z1781,Z2800⟩,⟨⟨Z350,Z4016,Z350,Z350⟩,(R u82 Z1108 82),(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z543,Z4089,Z543,Z543⟩,(R Z1259 u57 57),Z2205,Z3589⟩,⟨⟨Z695,(R Z4165 u57 57),Z695,Z695⟩,Z1504,(R Z2512 u57 57),Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3960,(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,(R u98 Z1828 98),(R u125 Z2943 125)⟩,⟨⟨Z399,Z4033,Z399,Z399⟩,Z1167,(R u48 Z2028 48),Z3321⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,(R u82 Z1322 82),Z2253,Z3637⟩,⟨(R (R Z749 u31 31) u47 47),Z1541,Z2624,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3908,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u48 Z787 48),(R (R Z1656 u95 95) u128 128),Z2699⟩,⟨⟨Z309,Z3982,Z309,Z309⟩,(R u82 Z999 82),Z1887,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,Z2100,Z3456⟩,⟨⟨Z625,Z4129,Z625,Z625⟩,Z1401,(R Z2324 u111 111),Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,Z814,(R u98 Z1736 98),Z2767⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,Z1063,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,Z1225,(R u98 Z2157 98),Z3536⟩,⟨⟨Z657,Z4153,Z657,Z657⟩,(R Z1442 u91 91),Z2374,Z3797⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3945,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z894 18),Z1792,Z2859⟩,⟨⟨Z375,Z4020,Z375,Z375⟩,(R u82 Z1115 82),(R Z2006 u111 111),Z3177⟩,⟨⟨Z556,Z4093,Z556,Z556⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z707,Z1513,(R u34 (R u18 Z2551 18) 34),Z3830⟩⟩,⟨⟨⟨Z275,(R Z3964 u91 91),Z275,Z275⟩,Z935,(R u98 Z1838 98),(R Z2962 u123 123)⟩,⟨⟨Z404,(R Z4037 u91 91),Z404,Z404⟩,(R (R Z1179 u95 95) u119 119),Z2041,Z3328⟩,⟨⟨Z605,(R Z4111 u57 57),Z605,Z605⟩,(R u82 Z1329 82),Z2265,Z3644⟩,⟨Z755,Z1548,(R (R Z2642 u119 119) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3914,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u48 Z792 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z317,Z3986,Z317,Z317⟩,(R u82 Z1009 82),Z1894,(R u59 Z3074 59)⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,Z1210,Z2115,Z3464⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,Z1411,(R u48 Z2332 48),Z3745⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R Z825 u112 112),(R u98 (R Z1745 u66 66) 98),Z2779⟩,⟨⟨Z342,Z4008,Z342,Z342⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z522,Z4077,Z522,Z522⟩,Z1229,(R u98 Z2163 98),Z3543⟩,⟨⟨Z667,Z4157,Z667,Z667⟩,(R (R Z1470 u31 31) u61 61),(R Z2379 u112 112),Z3803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3950,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z903 82),(R u34 Z1801 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z382,Z4024,Z382,Z382⟩,Z1126,Z2011,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z565,(R Z4097 u57 57),Z565,Z565⟩,(R u18 Z1297 18),(R u48 Z2230 48),Z3616⟩,⟨Z719,Z1527,(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z282,Z3969,Z282,Z282⟩,Z962,Z1850,Z2994⟩,⟨⟨(R u1 Z411 1),(R Z4042 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1184,Z2053,Z3341⟩,⟨⟨Z611,Z4116,Z611,Z611⟩,Z1337,(R Z2275 u112 112),Z3668⟩,⟨(R (R Z774 u95 95) u111 111),Z1606,Z2671,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z780,(R (R Z1631 u31 31) u64 64),Z2682⟩,⟨⟨(R Z294 u66 66),Z3975,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z971 18),Z1867,Z3016⟩,⟨⟨(R u1 Z426 1),(R (R Z4047 u57 57) u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1189,(R Z2062 u112 112),Z3385⟩,⟨⟨Z616,(R Z4121 u57 57),Z616,Z616⟩,(R u59 Z1357 59),(R (R Z2299 u47 47) u61 61),Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3919,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u48 Z797 48),(R u98 (R u65 Z1694 65) 98),(R u125 Z2743 125)⟩,⟨⟨Z328,Z3993,Z328,Z328⟩,Z1023,(R u34 Z1911 34),Z3085⟩,⟨⟨Z486,Z4064,Z486,Z486⟩,Z1215,(R u34 Z2134 34),Z3491⟩,⟨⟨Z646,Z4146,Z646,Z646⟩,Z1433,(R u48 Z2343 48),Z3762⟩⟩,⟨⟨⟨Z176,(R Z3937 u57 57),Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),Z1777,Z2794⟩,⟨⟨Z347,Z4013,Z347,Z347⟩,Z1100,Z1962,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z536,Z4082,Z536,Z536⟩,Z1235,(R u59 Z2186 59),Z3572⟩,⟨⟨Z677,(R Z4162 u57 57),Z677,Z677⟩,Z1501,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3957,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z912 82),(R u34 Z1814 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z392,Z4030,Z392,Z392⟩,(R (R Z1154 u31 31) u55 55),Z2021,Z3317⟩,⟨⟨Z594,Z4103,Z594,Z594⟩,Z1311,(R u48 Z2242 48),Z3632⟩,⟨Z724,Z1538,(R u59 Z2602 59),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u48 Z784 48),(R Z1653 u95 95),Z2693⟩,⟨⟨Z305,Z3979,Z305,Z305⟩,(R u18 Z985 18),Z1880,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z2091,Z3434⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,Z1395,(R u125 Z2310 125),Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3923 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z808,(R u98 Z1731 98),Z2756⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,Z1046,(R u34 Z1923 34),Z3112⟩,⟨⟨(R Z509 u66 66),Z4068,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1222,(R u98 Z2151 98),Z3500⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,Z1439,Z2362,Z3771⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3942,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z864 65) 82),Z1789,Z2801⟩,⟨⟨Z351,(R Z4017 u91 91),Z351,Z351⟩,(R u82 Z1109 82),(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z545,Z4090,Z545,Z545⟩,Z1271,Z2211,Z3591⟩,⟨⟨Z702,(R Z4166 u57 57),Z702,Z702⟩,Z1507,Z2525,Z3827⟩⟩,⟨⟨⟨Z244,Z3961,Z244,Z244⟩,Z922,(R u98 Z1829 98),(R u125 Z2944 125)⟩,⟨⟨Z400,(R Z4034 u91 91),Z400,Z400⟩,(R Z1176 u95 95),(R u48 Z2029 48),Z3323⟩,⟨⟨Z600,Z4108,Z600,Z600⟩,(R u82 Z1323 82),Z2257,Z3639⟩,⟨(R (R Z750 u31 31) u47 47),Z1542,Z2630,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3911,(R u65 Z30 65),(R u65 Z30 65)⟩,Z788,(R (R Z1657 u95 95) u128 128),Z2700⟩,⟨⟨Z310,(R Z3983 u91 91),Z310,Z310⟩,(R u82 Z1000 82),Z1888,(R u59 (R Z3042 u57 57) 59)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1200,Z2102,Z3458⟩,⟨⟨Z628,(R Z4130 u57 57),Z628,Z628⟩,Z1404,Z2329,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,Z815,(R u98 Z1737 98),Z2768⟩,⟨⟨Z336,Z4005,Z336,Z336⟩,Z1071,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z517,Z4074,Z517,Z517⟩,Z1226,(R u98 Z2158 98),Z3538⟩,⟨⟨Z658,Z4154,Z658,Z658⟩,Z1447,Z2375,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3946,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R Z900 u2 2) 18),Z1794,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z377,Z4021,Z377,Z377⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4094,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z714,Z1515,(R u34 (R u18 Z2557 18) 34),Z3831⟩⟩,⟨⟨⟨Z276,Z3965,Z276,Z276⟩,Z936,(R u98 Z1839 98),Z2965⟩,⟨⟨Z405,(R Z4038 u91 91),Z405,Z405⟩,(R (R Z1180 u95 95) u119 119),Z2043,Z3335⟩,⟨⟨Z606,Z4112,Z606,Z606⟩,(R u82 Z1331 82),Z2269,Z3651⟩,⟨(R Z771 u95 95),Z1549,(R (R Z2645 u119 119) u123 123),Z3877⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3915 u57 57),Z88,Z88⟩,(R u48 Z793 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z318,Z3987,Z318,Z318⟩,(R u82 Z1010 82),Z1903,(R u59 Z3075 59)⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,Z1211,(R u34 Z2119 34),Z3465⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,Z1412,(R u48 Z2333 48),Z3756⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3933,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z828 u112 112),Z1746,Z2781⟩,⟨⟨Z343,Z4009,Z343,Z343⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z524,Z4078,Z524,Z524⟩,Z1231,Z2166,Z3553⟩,⟨⟨Z668,Z4158,Z668,Z668⟩,(R (R Z1471 u31 31) u61 61),(R u48 Z2453 48),Z3806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3951,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z906 82),(R u34 Z1802 34),Z2898⟩,⟨⟨Z385,Z4026,Z385,Z385⟩,Z1129,(R u48 Z2013 48),(R u125 Z3210 125)⟩,⟨⟨Z586,(R Z4098 u57 57),Z586,Z586⟩,(R u18 Z1299 18),(R u48 Z2235 48),Z3617⟩,⟨Z720,Z1528,(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R Z964 u91 91),Z1852,Z2995⟩,⟨⟨(R u1 Z420 1),(R Z4043 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1185,Z2056,Z3343⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,(R u59 Z1345 59),Z2276,Z3680⟩,⟨(R (R Z775 u95 95) u111 111),Z1620,Z2678,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3901 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u48 Z781 48),Z1644,Z2683⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,(R u18 Z974 18),Z1872,Z3017⟩,⟨⟨(R u65 Z434 65),(R Z4048 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R Z2063 u112 112),Z3395⟩,⟨⟨Z617,Z4122,Z617,Z617⟩,(R u59 Z1361 59),(R (R Z2300 u47 47) u61 61),Z3697⟩⟩,⟨⟨⟨Z113,Z3920,Z113,Z113⟩,Z804,(R u98 (R u65 Z1695 65) 98),(R Z2749 u119 119)⟩,⟨⟨Z329,Z3994,Z329,Z329⟩,Z1032,(R u34 Z1917 34),Z3091⟩,⟨⟨Z492,Z4065,Z492,Z492⟩,Z1216,(R u34 Z2137 34),Z3493⟩,⟨⟨Z647,(R Z4147 u57 57),Z647,Z647⟩,Z1436,(R u48 Z2344 48),Z3763⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),Z1778,Z2795⟩,⟨⟨Z348,Z4014,Z348,Z348⟩,(R u82 Z1103 82),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,Z1236,Z2198,Z3574⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,Z1502,(R (R u48 Z2461 48) u64 64),Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3958 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z395,(R Z4031 u57 57),Z395,Z395⟩,(R (R Z1155 u31 31) u55 55),(R u48 Z2025 48),Z3318⟩,⟨⟨Z595,Z4104,Z595,Z595⟩,(R u82 Z1316 82),Z2247,Z3633⟩,⟨(R (R Z747 u31 31) u47 47),Z1539,(R u59 Z2603 59),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z785,(R (R Z1654 u95 95) u128 128),Z2696⟩,⟨⟨Z307,Z3980,Z307,Z307⟩,(R u82 Z997 82),Z1881,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2093,Z3439⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,Z1399,(R u125 Z2319 125),Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z809,(R u98 Z1732 98),Z2761⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,Z1051,(R u98 Z1932 98),Z3113⟩,⟨⟨(R Z510 u66 66),Z4069,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1223,(R u98 Z2152 98),Z3521⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1440,Z2364,Z3773⟩⟩,⟨⟨⟨Z194,Z3943,Z194,Z194⟩,(R u82 (R u65 Z866 65) 82),Z1790,Z2802⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,(R u82 Z1113 82),Z1991,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z547,Z4091,Z547,Z547⟩,(R Z1282 u91 91),(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨⟨Z703,Z4167,Z703,Z703⟩,Z1509,Z2537,Z3828⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3962,(R Z270 u2 2),(R Z270 u2 2)⟩,Z924,(R u98 Z1836 98),Z2946⟩,⟨⟨Z401,(R Z4035 u91 91),Z401,Z401⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2031 48),Z3325⟩,⟨⟨Z601,Z4109,Z601,Z601⟩,(R u82 Z1325 82),Z2258,Z3641⟩,⟨Z751,Z1545,Z2636,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u48 Z790 48),Z1659,Z2710⟩,⟨⟨Z314,(R Z3984 u91 91),Z314,Z314⟩,(R u82 Z1007 82),Z1892,Z3071⟩,⟨⟨(R u65 Z452 65),Z4057,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1201,Z2106,Z3460⟩,⟨⟨Z630,Z4131,Z630,Z630⟩,Z1406,(R u48 Z2330 48),Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,Z817,(R u98 Z1739 98),Z2776⟩,⟨⟨Z340,Z4006,Z340,Z340⟩,Z1074,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z518,Z4075,Z518,Z518⟩,Z1227,(R u98 Z2160 98),Z3540⟩,⟨⟨Z659,(R Z4155 u57 57),Z659,Z659⟩,Z1455,(R Z2376 u112 112),Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3948,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z901 82),Z1795,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z378,Z4022,Z378,Z378⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z562 u91 91),Z4095,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨Z716,Z1516,(R u34 (R u18 Z2560 18) 34),Z3832⟩⟩,⟨⟨⟨Z277,Z3966,Z277,Z277⟩,Z941,(R u98 Z1840 98),(R Z2989 u57 57)⟩,⟨⟨Z406,(R Z4039 u91 91),Z406,Z406⟩,(R (R Z1181 u95 95) u119 119),Z2044,Z3337⟩,⟨⟨Z607,Z4113,Z607,Z607⟩,(R u82 Z1332 82),(R Z2270 u112 112),Z3661⟩,⟨(R Z772 u111 111),Z1550,(R (R Z2646 u119 119) u123 123),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,Z794,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z319,Z3988,Z319,Z319⟩,(R u82 Z1011 82),Z1904,(R u59 Z3079 59)⟩,⟨⟨Z471,Z4061,Z471,Z471⟩,Z1212,(R u34 Z2125 34),Z3467⟩,⟨⟨Z634,Z4143,Z634,Z634⟩,Z1413,Z2339,Z3758⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3934,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z829 u112 112),Z1753,Z2782⟩,⟨⟨Z344,Z4010,Z344,Z344⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,Z1232,Z2170,Z3560⟩,⟨⟨Z669,(R Z4159 u57 57),Z669,Z669⟩,(R (R Z1473 u31 31) u61 61),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3808⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3954,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z907 82),(R u34 Z1810 34),Z2904⟩,⟨⟨Z388,Z4027,Z388,Z388⟩,Z1135,(R u48 Z2016 48),(R u125 Z3211 125)⟩,⟨⟨Z588,Z4100,Z588,Z588⟩,(R u18 Z1303 18),(R u48 Z2236 48),Z3618⟩,⟨Z721,Z1529,(R u98 (R u82 Z2586 82) 98),Z3850⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R Z967 u91 91),Z1854,Z3003⟩,⟨⟨(R u1 Z421 1),(R Z4044 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1186,(R Z2058 u112 112),Z3352⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,(R u59 Z1350 59),Z2283,Z3682⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2679,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3902,(R u65 Z24 65),(R u65 Z24 65)⟩,Z782,Z1646,Z2690⟩,⟨⟨Z302,Z3977,Z302,Z302⟩,(R u18 Z981 18),Z1874,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4049 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2064,Z3420⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R Z1362 u31 31),(R (R Z2302 u47 47) u61 61),Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z805,(R u34 Z1720 34),Z2753⟩,⟨⟨Z330,Z3995,Z330,Z330⟩,Z1038,(R u34 Z1918 34),(R Z3097 u64 64)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,Z1217,(R u98 Z2145 98),Z3495⟩,⟨⟨Z648,(R Z4148 u57 57),Z648,Z648⟩,Z1437,(R u48 Z2345 48),Z3764⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),Z1780,Z2799⟩,⟨⟨Z349,Z4015,Z349,Z349⟩,(R u82 Z1107 82),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,Z1247,Z2200,Z3582⟩,⟨⟨Z694,Z4164,Z694,Z694⟩,Z1503,Z2488,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3959,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R Z2911 u128 128)⟩,⟨⟨Z398,Z4032,Z398,Z398⟩,Z1161,(R u48 Z2026 48),Z3319⟩,⟨⟨Z597,Z4106,Z597,Z597⟩,(R u82 Z1319 82),Z2252,Z3635⟩,⟨(R (R Z748 u31 31) u47 47),Z1540,Z2623,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z786 48),(R (R Z1655 u95 95) u128 128),Z2697⟩,⟨⟨Z308,Z3981,Z308,Z308⟩,(R u82 Z998 82),Z1882,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1198,Z2094,Z3445⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1400,(R u125 Z2321 125),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z811,(R u98 Z1735 98),Z2762⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,Z1052,(R u98 Z1936 98),Z3117⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1224,(R u98 Z2154 98),Z3527⟩,⟨⟨Z656,Z4152,Z656,Z656⟩,(R Z1441 u91 91),Z2365,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3944 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z890 18),Z1791,Z2804⟩,⟨⟨Z369,Z4019,Z369,Z369⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R u125 Z3175 125)⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R Z1285 u91 91),(R Z2218 u111 111),Z3595⟩,⟨Z705,Z1510,Z2539,Z3829⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3963,(R Z272 u2 2),(R Z272 u2 2)⟩,Z934,(R u98 Z1837 98),(R u125 Z2955 125)⟩,⟨⟨Z403,(R Z4036 u91 91),Z403,Z403⟩,(R Z1178 u119 119),Z2040,Z3327⟩,⟨⟨Z603,Z4110,Z603,Z603⟩,(R u82 Z1328 82),Z2259,Z3642⟩,⟨Z752,Z1546,(R (R Z2641 u119 119) u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z791,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,(R u82 Z1008 82),Z1893,(R u59 Z3073 59)⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1202,Z2112,Z3462⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1407,(R u48 Z2331 48),Z3741⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,Z820,(R u98 Z1740 98),Z2778⟩,⟨⟨Z341,Z4007,Z341,Z341⟩,Z1076,(R u98 Z1944 98),(R Z3121 u123 123)⟩,⟨⟨Z519,(R Z4076 u57 57),Z519,Z519⟩,Z1228,(R u98 Z2161 98),Z3542⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,(R (R Z1469 u31 31) u61 61),(R Z2378 u112 112),Z3801⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3949,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z902 82),Z1796,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z380,Z4023,Z380,Z380⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4096,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u18 Z1296 18),Z2223,Z3615⟩,⟨Z718,Z1519,(R u34 (R u18 Z2561 18) 34),Z3842⟩⟩,⟨⟨⟨Z281,Z3968,Z281,Z281⟩,Z950,(R u98 Z1841 98),Z2992⟩,⟨⟨(R u1 Z408 1),(R Z4040 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2047,Z3339⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,(R u82 Z1334 82),(R Z2271 u112 112),Z3665⟩,⟨(R (R Z773 u95 95) u111 111),Z1551,Z2647,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3917,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u48 Z795 48),(R u98 (R u65 Z1689 65) 98),(R u125 Z2731 125)⟩,⟨⟨Z320,Z3991,Z320,Z320⟩,(R u82 Z1012 82),Z1905,(R u59 Z3080 59)⟩,⟨⟨Z472,(R Z4062 u57 57),Z472,Z472⟩,Z1213,(R u34 Z2128 34),Z3488⟩,⟨⟨Z639,Z4144,Z639,Z639⟩,Z1418,(R u48 Z2341 48),Z3759⟩⟩,⟨⟨⟨Z172,Z3935,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),Z1765,Z2783⟩,⟨⟨Z345,(R Z4011 u57 57),Z345,Z345⟩,(R u18 Z1094 18),Z1955,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z529,Z4080,Z529,Z529⟩,Z1233,(R u59 Z2173 59),Z3561⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,(R Z1494 u95 95),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3809⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3955,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z909 82),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z389,Z4028,Z389,Z389⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2019 48),Z3222⟩,⟨⟨Z590,Z4101,Z590,Z590⟩,(R u18 Z1305 18),(R u48 Z2240 48),Z3619⟩,⟨Z722,Z1532,(R u98 (R u82 Z2587 82) 98),Z3852⟩⟩,⟨⟨⟨Z289,Z3973,Z289,Z289⟩,(R Z969 u91 91),Z1860,Z3004⟩,⟨⟨(R u1 Z423 1),(R Z4045 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,(R Z2059 u112 112),Z3359⟩,⟨⟨Z614,Z4119,Z614,Z614⟩,(R u59 Z1351 59),Z2294,Z3684⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2680,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
