import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457464 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 126456051843126) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 58827831861259) (lf 5302181903) (lf 139104664576181)) (node (node (lf 114910844559497) (lf 15369715802) (lf 114910844559497) (lf 114910844559497)) (lf 1482805) (lf 1540278906820018198) (lf 3195173)) (node (lf 32437673615371) (lf 103366643826858) (lf 123709890977949) (lf 3309933)) (node (lf 53330676293657) (lf 118211393167559) (lf 1049465172316979368) (lf 105563585773596))) (node (node (node (lf 13490069641) (lf 12483166266) (lf 13490069641) (lf 13490069641)) (lf 11879686315) (lf 62128917192777) (lf 16711884985)) (node (node (lf 10182981059645553156114) (lf 15704342629) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 66526426882073) (lf 3522871)) (node (lf 103914654638235) (lf 106115557187757) (lf 53332555800609) (lf 3539321)) (node (lf 123705863938193) (lf 14027399367) (lf 68727060930605) (lf 10603749406))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 96768768688270) (lf 63227757764691) (lf 2040033)) (node (node (lf 12282175639) (lf 133056611369066) (lf 12282175639) (lf 12282175639)) (lf 35737953558569) (lf 123709622395033) (lf 3260741)) (node (lf 8117414157133615890572) (lf 1581121) (lf 133056343867619) (lf 113259361976336)) (node (lf 1368103) (lf 129207314784459) (lf 7584194609) (lf 13825064995))) (node (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 7852466261) (lf 3211529)) (node (lf 119307280490633) (lf 101717107875993) (lf 120960977551514) (lf 3440987)) (node (lf 35736342749213) (lf 614467) (lf 128108608643271) (lf 113259898847256)) (node (lf 3825606697) (lf 14832738507) (lf 134156727894194) (lf 1876142)))) (node (node (node (node (lf 1630345) (lf 136351656640566) (lf 1630345) (lf 1630345)) (lf 129205167038635) (lf 936862535504150670) (lf 9298276040562678857908)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 118211661586583) (lf 3162407)) (node (lf 102815008792731) (lf 1548349) (lf 121510733389981) (lf 3424627)) (node (lf 106113677910173) (lf 14430052551) (lf 7315742763) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 114912858316945) (lf 1711436585663037532)) (node (node (lf 116560313417877) (lf 16241279077) (lf 116560313417877) (lf 116560313417877)) (lf 1396146124410372118) (lf 66526963769369) (lf 3506491)) (node (lf 103914386186381) (lf 103916399599773) (lf 1585320401054597152) (lf 3391869)) (node (lf 8265006124671624741008) (lf 15638077641) (lf 130307900154029) (lf 123155906297886))) (node (node (node (lf 112161729937549) (lf 15033172035) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605713) (lf 63227757748243) (lf 3162371)) (node (node (lf 14429708439) (lf 16643981424) (lf 14429708439) (lf 14429708439)) (lf 66524279136281) (lf 9150593986187708924056) (lf 3293511)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 893029) (lf 128652524994576)) (node (lf 11745435815) (lf 128657491869899) (lf 62129722695729) (lf 917539))) (node (node (node (lf 113811198828687) (lf 138552290541646) (lf 113811198828687) (lf 113811198828687)) (lf 32439284441139) (lf 16443416787) (lf 3178773)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 53332555817037) (lf 3318163)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 127558852821158) (lf 15369175064)) (node (lf 7046766601) (lf 15906513101) (lf 2007157) (lf 16241770610)))) (node (node (node (node (lf 1368215) (lf 113262180548666) (lf 1368215) (lf 1368215)) (lf 1417261) (lf 1712209) (lf 1693419988130267192)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 12148170901) (lf 118211594469526) (lf 3326251)) (node (lf 102265185861787) (lf 68723839311931) (lf 123709890863261) (lf 3309941)) (node (lf 123705863954585) (lf 15503909063) (lf 129207851638955) (lf 10469900316))) (node (node (node (lf 5033271307) (lf 123158187999296) (lf 5033271307) (lf 5033271307)) (lf 15906349229) (lf 123709085556881) (lf 16980549869)) (node (node (lf 30238650343447) (lf 16912449637) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 123709622509769) (lf 3408193)) (node (lf 103914386137229) (lf 106115557073053) (lf 123709622460577) (lf 3383707)) (node (lf 417827) (lf 8560262142083443769480) (lf 925803) (lf 10604118046))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 133605361377491) (lf 3318163)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 1558296054712647706) (lf 3375437)) (node (lf 720663361889681550) (lf 106115557105825) (lf 1941733) (lf 138548129792016)) (node (lf 15503532199) (lf 7315497035) (lf 1666395641519816754) (lf 12483674170))) (node (node (node (lf 97316511015049) (lf 126458199326806) (lf 97316511015049) (lf 97316511015049)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3490077)) (node (lf 7969822190145161576584) (lf 1531963) (lf 68725718605901) (lf 3473761)) (node (lf 18143888220177) (lf 1745101) (lf 66528037642343) (lf 133051108442136)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 68727597867093) (lf 105565330604086)))) (node (node (node (node (lf 40133852274697) (lf 12483076154) (lf 40133852274697) (lf 40133852274697)) (lf 7315234859) (lf 53331750412305) (lf 16712114393)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 53332287348809) (lf 3359031)) (node (lf 1286173) (lf 68723839311925) (lf 8265136760400524181660) (lf 3408249)) (node (lf 88521223381137) (lf 5973352521) (lf 129207784521898) (lf 11678236702))) (node (node (node (lf 5033385995) (lf 128655746220096) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 1008921229322158224) (lf 1139544861982818492)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 119311441666201) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1859683) (lf 11678122000)) (node (lf 1417385) (lf 50033081278475) (lf 876623) (lf 1425443))) (node (node (node (lf 11745239183) (lf 123159127523406) (lf 11745239183) (lf 11745239183)) (lf 106114751783081) (lf 133055538446547) (lf 3482023)) (node (lf 84122774184073) (lf 136901614297269) (lf 121510733439131) (lf 3490135)) (node (lf 87421510402190) (lf 12953526433) (lf 7047274535) (lf 100065759117336)) (node (lf 15503646887) (lf 7315628109) (lf 134706483716275) (lf 14362722390))) (node (node (node (lf 114908697043081) (lf 136353804124246) (lf 114908697043081) (lf 114908697043081)) (lf 133603213631667) (lf 1761367) (lf 3440927)) (node (lf 50029859676187) (lf 1414163272302936090) (lf 68725987057693) (lf 3162467)) (node (lf 53328528777233) (lf 1630279) (lf 136904835915977) (lf 10469269532)) (node (lf 15637749897) (lf 44535523106831) (lf 112434676557187076642734132) (lf 119858981978166))))) (node (node (node (node (node (lf 1171593) (lf 128655075131446) (lf 1171593) (lf 1171593)) (lf 10994736873683535806474) (lf 114912858300615) (lf 139104664330421)) (node (node (lf 114910844690577) (lf 126458467762266) (lf 114910844690577) (lf 114910844690577)) (lf 7852171315) (lf 119311441748167) (lf 3227941)) (node (lf 50029859659787) (lf 103366643826842) (lf 139103053766869) (lf 3285391)) (node (lf 53330676293649) (lf 127007486189767) (lf 1117020815994978472) (lf 113260167282716))) (node (node (node (lf 11342651529) (lf 133053390143546) (lf 11342651529) (lf 11342651529)) (lf 12684992683) (lf 53331750363153) (lf 136904835801273)) (node (node (lf 99516339658901) (lf 15705350250) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 66526963769429) (lf 3359035)) (node (lf 121506840682651) (lf 106115557187741) (lf 1585320401323098192) (lf 3187075)) (node (lf 123708011454621) (lf 14564270279) (lf 110016382146554406048989228) (lf 113260301500446))) (node (node (node (lf 42333143965709) (lf 13825065027) (lf 42333143965709) (lf 42333143965709)) (lf 96768768655502) (lf 63228026200147) (lf 2040001)) (node (node (lf 14429659287) (lf 136355146301546) (lf 14429659287) (lf 14429659287)) (lf 35737953558553) (lf 136903761928345) (lf 3293509)) (node (lf 1302559) (lf 35738222010417) (lf 133056612303075) (lf 119856431841296)) (node (lf 56628540153895) (lf 129207314800843) (lf 7584161873) (lf 14630469667))) (node (node (node (lf 11745353871) (lf 13825343566) (lf 11745353871) (lf 11745353871)) (lf 864788446912544936) (lf 7852433429) (lf 3244303)) (node (lf 119309428007061) (lf 136901614297257) (lf 120410617757850) (lf 3490139)) (node (lf 53328528793629) (lf 680003) (lf 128108608643239) (lf 117657945423896)) (node (lf 3288670217) (lf 15906480331) (lf 134156727763122) (lf 15436464230)))) (node (node (node (node (lf 1237135) (lf 138550679928886) (lf 1237135) (lf 1237135)) (lf 129205167055019) (lf 114363102478478) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171285) (lf 118761685926086) (lf 3309863)) (node (lf 120407194837147) (lf 35738222026805) (lf 139103053766813) (lf 3506547)) (node (lf 123705863954589) (lf 127008023109831) (lf 7181459531) (lf 15369207836))) (node (node (node (lf 900812294652559497) (lf 113262583201856) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 123709085573321) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 123709622509781) (lf 3522875)) (node (lf 121506572230797) (lf 139100906021037) (lf 15101305041) (lf 3416479)) (node (lf 8265006124671490523280) (lf 15638143177) (lf 1135037413930598604) (lf 15369224222))) (node (node (node (lf 112161730035853) (lf 15435874371) (lf 112161730035853) (lf 112161730035853)) (lf 62126769446957) (lf 120410953392339) (lf 3187075)) (node (node (lf 118209782210711) (lf 16912449648) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 1794139) (lf 3342663)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 958565) (lf 9664593936)) (node (lf 127005338443943) (lf 1679437) (lf 1990771) (lf 16241279011))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 14295916693) (lf 3424537)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 68725987057755) (lf 3375457)) (node (lf 35736342749201) (lf 1679561) (lf 127558852591782) (lf 126454038577176)) (node (lf 11879653543) (lf 14027432077) (lf 68727597867123) (lf 16644423800)))) (node (node (node (node (lf 1630359) (lf 117660227125306) (lf 1630359) (lf 1630359)) (lf 3288703019) (lf 53331750412365) (lf 1693419988130136120)) (node (node (lf 1812111379) (lf 128657893703776) (lf 1812111379) (lf 1812111379)) (lf 16443154611) (lf 1777753) (lf 3211569)) (node (lf 119857371906203) (lf 68723570860085) (lf 139103053717661) (lf 3342709)) (node (lf 106113677910161) (lf 1646665) (lf 129758144512202) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 12885729344) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 123709085524113) (lf 16980549853)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135846) (lf 136904298930391) (lf 3440961)) (node (lf 121506572181645) (lf 139101174472877) (lf 15101272225) (lf 83572547584016)) (node (lf 811043) (lf 1663051) (lf 925799) (lf 133051511095326))) (node (node (node (lf 43432789794827) (lf 16643981379) (lf 43432789794827) (lf 43432789794827)) (lf 11216124826914660876304) (lf 119861130461395) (lf 3326211)) (node (lf 84628054144109948558278664) (lf 66524816023577) (lf 1558296054712582170) (lf 3359063)) (node (lf 87971601793174) (lf 12953559217) (lf 2007269) (lf 85772107743256)) (node (lf 12282355879) (lf 6241787981) (lf 1666395641519685682) (lf 12886327360))) (node (node (node (lf 114908697059465) (lf 128657222615126) (lf 114908697059465) (lf 114908697059465)) (lf 102816619602099) (lf 14832803989) (lf 3522845)) (node (lf 7969822190145161560200) (lf 33539064487963) (lf 68725718605853) (lf 3490145)) (node (lf 35736342732825) (lf 1876173) (lf 66527500754985) (lf 136349643374616)) (node (lf 11879653513) (lf 1695823) (lf 68727597867061) (lf 12214362166)))) (node (node (node (node (lf 1188989886728896521) (lf 15369453626) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 4094042157) (lf 62127843434513) (lf 16712114361)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 66526963769431) (lf 3408183)) (node (lf 33537319477261) (lf 68723839311917) (lf 9298154428528259072156) (lf 3424633)) (node (lf 106113677893785) (lf 7047094345) (lf 1941613) (lf 100066161770526))) (node (node (node (lf 5033517067) (lf 12885819456) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 1008921229187940496) (lf 2072825)) (node (node (lf 10671562903) (lf 136354877866086) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 136903762043033) (lf 3178821)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 843855) (lf 12214255651))) (node (node (node (lf 13892722831) (lf 13825253454) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 1744981) (lf 3514795)) (node (lf 101715094462613) (lf 106115288719529) (lf 120410684874907) (lf 3539287)) (node (lf 1318945) (lf 12953460897) (lf 6913024071) (lf 102264782405656)) (node (lf 1384489) (lf 7315496973) (lf 134706483585203) (lf 14631157850))) (node (node (node (lf 114910844559501) (lf 138552827412566) (lf 114910844559501) (lf 114910844559501)) (lf 102266796671155) (lf 1540279456911474758) (lf 3490079)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 53330676293661) (lf 47834058006599) (lf 136904835915945) (lf 11678220316)) (node (lf 8560118009301034123400) (lf 5436465167) (lf 136905641320661) (lf 123157516910646))))) (node (node (node (node (node (lf 1237129) (lf 12214730806) (lf 1237129) (lf 1237129)) (lf 102816082665643) (lf 114912858300559) (lf 9150688575524852891828)) (node (node (lf 6493974569610265067656) (lf 128657491050586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 119311441748119) (lf 3309861)) (node (lf 50031738740763) (lf 103366643761306) (lf 121510733455517) (lf 3359091)) (node (lf 88521357631641) (lf 13893181639) (lf 1925227) (lf 117658213859356))) (node (node (node (lf 13490135177) (lf 136351925076026) (lf 13490135177) (lf 13490135177)) (lf 11611234445) (lf 62128917192721) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 917605) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828630) (lf 66526963769417) (lf 3391803)) (node (lf 86322065875085) (lf 103916399665309) (lf 1585320401323098144) (lf 3219847)) (node (lf 106113677861009) (lf 15638012103) (lf 139104127639757) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 63228026216531) (lf 1843393)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3342661)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 827491) (lf 123154966773776)) (node (lf 1324114368224616482) (lf 119860593524939) (lf 7584161841) (lf 15435874339))) (node (node (node (lf 13892837519) (lf 133054732320846) (lf 13892837519) (lf 13892837519)) (lf 864788446778294416) (lf 14564368595) (lf 3457297)) (node (lf 119307817394313) (lf 136901614297241) (lf 1810525) (lf 3539291)) (node (lf 18144022437905) (lf 811075) (lf 127008828350631) (lf 119856968712216)) (node (lf 7046832169) (lf 13758980237) (lf 1099011914909499570) (lf 15704899690)))) (node (node (node (node (lf 1368207) (lf 105565599039546) (lf 1368207) (lf 1368207)) (lf 102266259734699) (lf 114363102445710) (lf 66528305946681)) (node (node (lf 7674638256168252850312) (lf 138553095848026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622771) (lf 118761685926038) (lf 3326247)) (node (lf 120409073885339) (lf 35738222026797) (lf 139103322218709) (lf 3539315)) (node (lf 88521357598865) (lf 14430101703) (lf 130307900334283) (lf 126454307012636))) (node (node (node (lf 1006739467) (lf 117660629778496) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 17044108140563) (lf 16643981413) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 136903762043093) (lf 3350935)) (node (lf 121508719730843) (lf 139100906021021) (lf 15101304993) (lf 3506557)) (node (lf 319523) (lf 14564270217) (lf 1135037413930598572) (lf 126454441230366))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 133605092925651) (lf 3227907)) (node (node (lf 14429905047) (lf 136355683172466) (lf 14429905047) (lf 14429905047)) (lf 66524816023605) (lf 51133398278171) (lf 3162443)) (node (lf 88521357615255) (lf 11806208974138999439392) (lf 1876195) (lf 133050571571216)) (node (lf 12282306727) (lf 5436448843) (lf 64329148424243) (lf 16912449571))) (node (node (node (lf 82209907429036952849072140) (lf 123159664394326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878470707) (lf 14832836821) (lf 3522841)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 53332555816989) (lf 3408225)) (node (lf 53328528793617) (lf 1745097) (lf 127008761233574) (lf 128653061865496)) (node (lf 12416524455) (lf 15906611405) (lf 66528306159669) (lf 16912859260)))) (node (node (node (node (lf 1630375) (lf 119859250413626) (lf 1630375) (lf 1630375)) (lf 4094009387) (lf 53331750412361) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 15033303136) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 53332287348821) (lf 3162419)) (node (lf 119859250954395) (lf 68723570860077) (lf 139103053652125) (lf 3252619)) (node (lf 123705863954577) (lf 5436416071) (lf 129758144512170) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 15369502784) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 1008921229322191048) (lf 16980549821)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135830) (lf 123709622509721) (lf 3506497)) (node (lf 121508719730837) (lf 139101174472861) (lf 15101206689) (lf 85771570872336)) (node (lf 434221) (lf 50033081294923) (lf 925775) (lf 136350046027806))) (node (node (node (lf 1216014781417381898) (lf 117661569302606) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 106114751783085) (lf 133055269994707) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 1558295504352788506) (lf 3408215)) (node (lf 87971601793166) (lf 106115288670369) (lf 1892455) (lf 86871619387416)) (node (lf 127005875364007) (lf 7315529805) (lf 1666395090623021106) (lf 1425475))) (node (node (node (lf 114910844559503) (lf 14362214486) (lf 114910844559503) (lf 114910844559503)) (lf 133602945179827) (lf 16443416725) (lf 3359007)) (node (lf 1269787) (lf 1414163272303001642) (lf 68725987057749) (lf 3514795)) (node (lf 53328528777241) (lf 1876181) (lf 66528037642313) (lf 138548666662936)) (node (lf 15637815465) (lf 5436465227) (lf 112434528969722038816768052) (lf 113261912113206)))) (node (node (node (node (lf 10268844169) (lf 126456320278586) (lf 10268844169) (lf 10268844169)) (lf 7315267629) (lf 62128917192781) (lf 16712016089)) (node (node (lf 15944596496403) (lf 15435874405) (lf 15944596496403) (lf 15944596496403)) (lf 16443154581) (lf 53332287348761) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 1843297) (lf 3449251)) (node (lf 123705863938201) (lf 5436416009) (lf 68727060930667) (lf 102265185058846))) (node (node (node (lf 1155085) (lf 133053792796736) (lf 1155085) (lf 1155085)) (lf 96768768688294) (lf 1728595) (lf 2072801)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 123709622493337) (lf 3195205)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 133606435250403) (lf 102264245534736)) (node (lf 1482925) (lf 120410416455883) (lf 7584194665) (lf 12482723875))) (node (node (node (lf 96217938927759) (lf 15369617486) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783057) (lf 7852433491) (lf 3547567)) (node (lf 119307817394327) (lf 106115288719513) (lf 120960977617098) (lf 3359067)) (node (lf 18144022470681) (lf 869298094524989600) (lf 6913024039) (lf 105563317338136)) (node (lf 3288670247) (lf 100344827939109294114947084) (lf 133605898215603) (lf 15033811040))) (node (node (node (lf 97317584773257) (lf 123159932829786) (lf 97317584773257) (lf 97317584773257)) (lf 133053122248883) (lf 1540279456911474710) (lf 3522847)) (node (lf 32437673615379) (lf 103916399648923) (lf 123709890978005) (lf 3342691)) (node (lf 35736342700049) (lf 56630687948871) (lf 128108608430249) (lf 100066027552796)) (node (lf 1400875) (lf 5302214727) (lf 136905641320629) (lf 12214640694))))) (node (node (node (node (node (lf 1368201) (lf 133053121708086) (lf 1368201) (lf 1368201)) (lf 129204361732267) (lf 114363102478534) (lf 9298262528114529304756)) (node (node (lf 7674566190327676371080) (lf 14630649946) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074901) (lf 119311441649815) (lf 3326245)) (node (lf 50031738707979) (lf 102816283967642) (lf 139103053766861) (lf 3391859)) (node (lf 88521357631633) (lf 127008023060679) (lf 7315742795) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 123709085573325) (lf 2072701)) (node (node (lf 116560313385109) (lf 1876080) (lf 116560313385109) (lf 116560313385109)) (lf 1396146674501730326) (lf 53332287234073) (lf 3440955)) (node (lf 103914386186389) (lf 139100906021045) (lf 1585320401323032608) (lf 3375485)) (node (lf 123705863905425) (lf 14564335817) (lf 139104127639725) (lf 119857371365406))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 50033618214931) (lf 138555109933248)) (node (node (lf 12282224791) (lf 16241279088) (lf 12282224791) (lf 12282224791)) (lf 66524279136297) (lf 8265118743802991411352) (lf 3162439)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 860261) (lf 126453501706256)) (node (lf 100617059377319) (lf 128657491853515) (lf 7583965233) (lf 15704342563))) (node (node (node (lf 13892968591) (lf 136353267253326) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 14832804051) (lf 3522833)) (node (lf 119309428007049) (lf 106115288703129) (lf 53332555817045) (lf 3244381)) (node (lf 35736342749209) (lf 630857) (lf 127558852821190) (lf 123155503644696)) (node (lf 7046897705) (lf 14832771277) (lf 133605831098546) (lf 1425520)))) (node (node (node (node (lf 1630351) (lf 12482797626) (lf 1630351) (lf 1630351)) (lf 128655344107691) (lf 113813011087502) (lf 1693419988130267224)) (node (node (lf 7674638256168252833928) (lf 15369764960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 118761685827734) (lf 3244331)) (node (lf 120409073901723) (lf 35738222026781) (lf 123709890928797) (lf 3277173)) (node (lf 106113677910169) (lf 15503843527) (lf 130307900137643) (lf 128653330300956))) (node (node (node (lf 2885787659) (lf 119859653066816) (lf 2885787659) (lf 2885787659)) (lf 12684992653) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 30238247673875) (lf 16644874360) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 119311441764505) (lf 3375425)) (node (lf 103914654638221) (lf 106115557138589) (lf 15101272273) (lf 3539325)) (node (lf 352291) (lf 15638012041) (lf 1135037413527748780) (lf 128653464518686))) (node (node (node (lf 17043571204107) (lf 917571) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446953) (lf 133605361361107) (lf 3293443)) (node (node (lf 963870386419859607) (lf 138554706460786) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953443865) (lf 1558296054712647754) (lf 3342667)) (node (lf 720663361889681550) (lf 12953559225) (lf 1908965) (lf 136349106503696)) (node (lf 127005875314855) (lf 6241755211) (lf 1666395641519816786) (lf 12215238710))) (node (node (node (lf 82209907429036952849055752) (lf 14362124374) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3391773)) (node (lf 7969822186296669536392) (lf 9150449853405433594024) (lf 68725718605909) (lf 3440993)) (node (lf 53330676293663) (lf 1876169) (lf 1908841) (lf 10201464856)) (node (lf 15637749927) (lf 15906480269) (lf 68727329415221) (lf 102266795671606)))) (node (node (node (node (lf 891803995751956616) (lf 123157785346106) (lf 891803995751956616) (lf 891803995751956616)) (lf 3020251149) (lf 62128917192783) (lf 13872496542763149099064)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 66526426882133) (lf 3326259)) (node (lf 119859250970779) (lf 68723570860061) (lf 9298167940976811344076) (lf 3375481)) (node (lf 123708011454623) (lf 5973286983) (lf 129758144315562) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 126456722931776) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 1008921229322190992) (lf 16980484317)) (node (node (lf 30238650327059) (lf 15435956326) (lf 30238650327059) (lf 30238650327059)) (lf 101167352037526) (lf 136903762043081) (lf 3522881)) (node (lf 121508719730829) (lf 139100905971869) (lf 1013430876934635680) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 876647) (lf 138549069316126))) (node (node (node (lf 10671497359) (lf 119860592590926) (lf 10671497359) (lf 10671497359)) (lf 97318524526737) (lf 133055538430163) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 101717107974297) (lf 121510733439179) (lf 3424599)) (node (lf 87971601760398) (lf 12953526449) (lf 7047274567) (lf 11678187544)) (node (lf 15503581351) (lf 5436448781) (lf 134706483716307) (lf 13825851470))) (node (node (node (lf 97316510998665) (lf 133055269191766) (lf 97316510998665) (lf 97316510998665)) (lf 133603213615283) (lf 9003002018649834406036) (lf 3408159)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 68725987057741) (lf 3539297)) (node (lf 35736342732817) (lf 125358554317000) (lf 108807456308923179341512744) (lf 86871887822876)) (node (lf 15637881001) (lf 5436465223) (lf 112434676543674628493180980) (lf 117659958689846)))) (node (node (node (node (lf 11342585993) (lf 128655343566906) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 53331750395921) (lf 16712016057)) (node (node (lf 29139004497941) (lf 15436914790) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 53332555800657) (lf 3506553)) (node (lf 106113677893777) (lf 7047159881) (lf 68727060930637) (lf 105563719991326))) (node (node (node (lf 15944059559947) (lf 136352327729216) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 50033618231379) (lf 2072769)) (node (node (lf 118208171548823) (lf 15704391786) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 136903762026649) (lf 3227973)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 128658297356515) (lf 105562780467216)) (node (lf 125356406571176) (lf 129206509478091) (lf 7584194641) (lf 12885426211))) (node (node (node (lf 113810124972175) (lf 126457662455886) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 6241853525) (lf 3383707)) (node (lf 101715094446217) (lf 136902151184567) (lf 120960977617050) (lf 3391835)) (node (lf 18144022470673) (lf 581699) (lf 6912794663) (lf 10201096216)) (node (lf 3825541159) (lf 14027432139) (lf 134156727894226) (lf 1425509))) (node (node (node (lf 114909770817673) (lf 14630559834) (lf 114909770817673) (lf 114909770817673)) (lf 133053390684339) (lf 1540279456911376406) (lf 3178789)) (node (lf 50029859659795) (lf 102816351084699) (lf 123709890977997) (lf 3211625)) (node (lf 53328528744465) (lf 12027736546106405347394) (lf 1117020816129425608) (lf 102265050841116)) (node (lf 58827831877675) (lf 5302214671) (lf 139104664576213) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a469c4510915 0x217a46ac73904a2 0x1d1a46bc5b30b6a 0x23662d987e300c2) (w 0xefc46dc3a706ed 0x102a46ec40f081a 0x123a46fc40f0742 0xddc1c088e18186)) (q (w 0x16cc3f348e3877e 0x1cc433a48e58fc6 0x514474c6af11cf 0x22442b8889891d7) (w 0x23be254876a91db 0x1dba478c7310d5d 0x23ce46488950952 0x5bc47ac1050289))) (q (q (w 0x23de44587b5104a 0x18447cc4290815 0x1ade32e86b691f7 0x23bc44848fd8696) (w 0x196c35a48ef9176 0x23ba47fc67b0696 0x3d418149018b66 0x197c33a814511ee)) (q (w 0xb0c128834b0d5e 0x1ed43b9874f02de 0x1c7438d49039012 0x2402483c6b3120b) (w 0x238c47980110ada 0x122c24785d70b26 0x18ec2a98493071a 0x24062ff86310c7a)))) (q (q (q (w 0x1d14484c2510695 0x10343d4842d02ce 0x205a485c00b0192 0xe9c264490d820a) (w 0x101c2eb848b121f 0x18c431e863b0b26 0xb4c48549118bfe 0x242e2a983bf06ee)) (q (w 0x23b4489c53d0acd 0x18f444a863b0ade 0x2456005848e91db 0xea41d58917881a) (w 0x237403387dc9233 0x1acc44a890b091e 0x23b430b871b0cae 0x24043b382d30bd2))) (q (q (w 0x17fc31d863d1132 0x1242476c9110aa6 0x12e41bb490b8186 0x164c1df88e31237) (w 0x18c42a9890b0bae 0x15c43f148e38bfe 0x1acc32b871b0c2e 0x1d5c0c082d30696)) (q (w 0x1dcc05889029217 0x235448588090f6a 0x247647387169217 0x2c40b786130292) (w 0x20143d8876f058a 0x3415c890b1192 0x134033805b00ca 0x17a42a988dd090a))))) (q (q (q (q (w 0x247e38e86ee9217 0x248e29489218e36 0xb140b789258c26 0x249e46488050f62) (w 0x1eb2494c16f0a51 0x1bbc494892b8b66 0x15c41698616925b 0x183a30bc7ad0eaa)) (q (w 0x41440e492f8ae2 0xc0c49789319106 0x197c33a814501ea 0x185c0b789290dd6) (w 0x240c49686570e36 0xec4208842d124e 0x2ac00280cd0192 0x17a42ed890b091e))) (q (q (w 0x240431a863f0c76 0x24642b383c311da 0x154c2ff83bf06ee 0x237230bc8e31222) (w 0x19d624584910016 0x185e2ff85530c2e 0x52446ec8e70dd5 0x195c49648e39252)) (q (w 0x1ec2476c92f0e36 0x175c33a49018b66 0x185e2ff85530c2e 0x1bac33ac7310d45) (w 0x10943a346a385f2 0x109439b4903916e 0x1ba4342490b8f62 0x24461b481b70d86)))) (q (q (q (w 0x246630989070695 0x2242493c5b30fc5 0x185a496c8950b66 0x342064617871a) (w 0x15b42b383a91267 0x81c3ec49358706 0x15b42b381ef037e 0x21c249bc5530706)) (q (w 0x180449b89398b66 0xefc1bb859510ea 0x185c2c985530bfe 0xf0c26e49378c62) (w 0x24dc29e89389277 0x160a30bc61710ea 0x101c1d4893783de 0x18ec1c5856d0ace))) (q (q (w 0x24fe2d988b4927b 0x22fc2a98873127a 0x114426e493d8c2e 0x250e1ef88da9283) (w 0x12440058945881a 0xe2c49f49478916 0x22fc2ff8553128e 0x24fe49e861710e6)) (q (w 0x124c21288ed1169 0x3424787490ada 0x1034005805b00ca 0x11441c683c707be) (w 0x22fc2f4893d127e 0x18f4449863b1186 0x238a476c61710e6 0x2fc3a487af0306)))))) (q (q (q (q (q (w 0xe9c1bb84c90852 0x103c203804d0822 0x124424980ab128e 0x14fc2eb838b0916) (w 0x185c449887311da 0x17fc31e863b0aa6 0x15ac0ea87e48c2f 0xb142b788e39006)) (q (w 0x24bc309860f116a 0x14a437786570e36 0x10b41bb48ed8306 0x1d2449fc429127b) (w 0x154c203841111da 0x8440db49478bd2 0x19440e78685037e 0xda440186c3056e))) (q (q (w 0xaec16282cd0aea 0x10fc05588b503ce 0x11fc49786130c1e 0x195c369871b08f6) (w 0x14a437586ef0cbe 0xf2c21487490306 0x154c20883a106ee 0x228442687c70bd2)) (q (w 0xdda0f3c3790936 0x22d401e838307e2 0x1c6c332892f00da 0x1bbc37886570cb2) (w 0x154c0c182510a52 0x1843f2403d8bd2 0x126c01e806d8e92 0x1094036403d809a)))) (q (q (q (w 0x251c0f3840b007a 0x18cc31884dd110a 0x126c45f86010bfe 0x18f4449863b1186) (w 0xe3c45a403d8c2e 0x55a036c8bf0b66 0x109447641e78026 0x238a108c05b0e92)) (q (w 0x24bc30988b5058a 0x14a437786570e36 0x10b41d487490306 0x103420883df06ee) (w 0x8462f485530422 0x22fc2ff803d00da 0x224c31d88c30936 0x251a01ec6170c7a))) (q (q (w 0x196c38f406d8422 0x11ec45a86d9125e 0x17a40368379071e 0x224c01e843d0936) (w 0x18f431d88bf1186 0x249201ec6170bfe 0x2004036c183058a 0x1b43a542118e8e)) (q (w 0x126c10885b3100a 0x18ce2d988ba80db 0x24b403686519192 0x176420884290572) (w 0xddc1df85930816 0xe1400a8013001e 0x18ec2f48553071e 0x196631885ff0c7a))))) (q (q (q (q (w 0x24f2332c65d0cf9 0x16c207840d077e 0x1bc610582448cfb 0x18ec328471f83a6) (w 0x103403387e691c7 0x24f60e982b691db 0xb4c036876f0182 0x239438d86130576)) (q (w 0x104429486ef0cae 0x126c2f485b311da 0x74c472406d8306 0xb4c3b580c1056e) (w 0x195c38d86130576 0x240c10885290dde 0x60c24d85e900da 0x846033871e80db))) (q (q (w 0x17fc32c867d00d9 0x1b631e892d0aa6 0x1d1a38dc2790601 0x238c036874b0b66) (w 0xf430b86590cfa 0x160a036c5530bfe 0x159c2b681ef126a 0x154c32c806d0a7a)) (q (w 0xf630b803d0c76 0x1b61a585c70a51 0x1fbc30bc20b0f9d 0x19f61bc840e8cb3) (w 0x5bc38fc0b911e9 0x23b6187879091c7 0x24d63cc820b0f39 0x251e40e85b31041)))) (q (q (q (w 0x20da4a4c0bb02ad 0x253641d894b8b66 0x1f4a4a7c63f007a 0x15b40f781bf040e) (w 0x18044a783830ace 0x164c1df83770b2a 0x18fc01e88390c62 0x14a2318c5530bfe)) (q (w 0x252a4a7c42502fe 0x20e441d86310a7a 0x22da01ec63f007a 0x51a318c5b10b6e) (w 0x25460b7894b820a 0xaca4a2c945081d 0x254e0e7856b03ee 0x25560b7816b0e89))) (q (q (w 0x1d8c27681850f09 0x149c24d84a910d6 0x15aa4abc15b0a52 0x10bc206495983ae) (w 0x25760ca815692b7 0x9c433f87230d29 0xb141514271836e 0x257e18883448d2b)) (q (w 0x123a14cc2990c11 0x5224b0c3a1074e 0x9ea4b1c1690162 0x19d43574965851a) (w 0xd1c4b4c2f512cf 0x55a4b5c16f0622 0xf0c3c7496d86b2 0x250a4b7c7870f06))))))) (q (q (q (q (q (q (w 0x7542b4497188ca 0xd24474814892e7 0x25de17381be92eb 0x25e6394872b0dd9) (w 0x5524bdc0bf02ad 0xaec079497d80d2 0x260632f872692ff 0x1bca4c1c2e101d1)) (q (w 0x261e35a89858dea 0x195c34e49898a4e 0x1a7646e85268caf 0x262e394872b0d61) (w 0x1cc436e498d8692 0x1aa24c8c6eb131f 0x1cac35249938cb6 0x1b8a4cac6770d4b))) (q (q (w 0x263c39349939326 0x26664c48348932f 0x101a4cdc42b06ed 0x13fc4cd499d8716) (w 0x25de17489769337 0x267e28383bd09c1 0x1f7248dc4af1235 0xdda4d0c85900d2)) (q (w 0x1cc434c49a3884e 0x269648386128d33 0xa9c4d3c6990d5d 0x26ae13382f69353) (w 0x1b5a4d6c65b0d3d 0x26c633c89af8e3a 0x1cc436949b388fe 0x19e24dbc717136b)))) (q (q (q (w 0x75415c49b98cae 0x141e28383769377 0x1fec3fb849b1011 0x26fe4da86ea937b) (w 0x19ea394c72b0e51 0x23c436949c18cb6 0x20c416288988da7 0x1bcc29349c38ff6)) (q (w 0x18f4405465b8cb6 0x271e0348240938b 0x6fa4e4c6bb06d1 0x16d43d148b39166) (w 0x16d441549cb8f62 0x1a1a4e7c83b139b 0x178232ac1b70caa 0x261c1a446878aa6))) (q (q (w 0x274e105859693a3 0x1a6a4eac06902b1 0xaa417b89d78d4a 0x276e29e859493b3) (w 0x1b544eec72b0dbd 0x2a24f0c4d113bf 0x4d614d8473026a 0x278e3d885b10f5d)) (q (w 0x9124f2c1d50ad5 0x16ec3d149e783aa 0x16e43d749e98f5a 0xc3c3cb49eb8f46) (w 0xc3c3c649ed8622 0xc3c41149ef903a 0xc743f649f18f26 0x23fc0a449f38ef6))))) (q (q (q (q (w 0x15342a985de93eb 0x16dc2d988be93ef 0xe9c1ef843a93f3 0x1f924fdc40d081e) (w 0x1faa4fec7e70b62 0x21f24ffc7d90936 0x28063c4889b09e6 0x280e2a883e90b5d)) (q (w 0x28161b683710875 0x1c22503c38f0819 0x282635387098e3a 0x1c12505c3df078d) (w 0x283e3578a0d8e62 0x284605f818502a5 0x284e0dc81bd05dd 0xd1a50ac38d002d))) (q (q (w 0x1a6a50bc62d1316 0x1c1250cc7070e56 0xe3420747059302 0x286e0fb83b09303) (w 0x103250ec7170c29 0x1ca438c4a1f8822 0xd1c4b382f68e33 0x288e39186489443)) (q (w 0x28960db80010cfe 0x1ed2513c4a90c25 0x1cac3834a298bd6 0x28a651487b68e0f) (w 0x192632586490001 0x174a325c0130819 0x8841074a2b8bd6 0xb0c1628772945b)))) (q (q (q (w 0x28c64b382f8945f 0x28ce3e782c50fa5 0x289a32ec65d0d55 0x2ac0ac46ab8592) (w 0x15062a68540944f 0x55a51ac6750e4d 0x63c3b34a3780ca 0x226415089c30592)) (q (w 0x28ee1e1840e9473 0x91251ec9210c29 0x29060e08a3f83fa 0x902521c0150485) (w 0x7cc50a4a458416 0xb143cf41f383d6 0x292613685d4948f 0x1374281c5030a0d))) (q (q (w 0x88c11482408a0f 0x29360f582409497 0x212527c26d05ed 0x1c8c3664a5184c2) (w 0x294e2f588688d9b 0x18524cdc4fd1335 0x23543f34a558ade 0x2966032840e94af)) (q (w 0x20fa52dc5350819 0x12ac1bb4a5d8592 0x297e248848d0702 0x12c4530c381091d) (w 0x299622884e294c7 0xdda533c38b081d 0x13fc26e4a6989fe 0x29b618b878094d7)))))) (q (q (q (q (q (w 0x29be00880150921 0x102a538c46d06ed 0x14d40ab4a7380d2 0x29de00a840e94eb) (w 0x123a53cc1bd04c9 0x25c42474a7b8956 0x12ac258837692e3 0x29f61c684908963)) (q (w 0x184a534c4fd14d1 0x19044184a7f8942 0x10ae21589a29503 0x18ba4d1c069081d) (w 0x1aea32fc65f0e4e 0x1aee1b480011446 0x9a6134826b1449 0xc1a135c2790571))) (q (q (w 0xb0c3ab4a2384f2 0x153429f4a838f9e 0x27464e885248a7f 0x2382542c4250a51) (w 0x11c42ef4a879236 0x2a2e1e184069513 0x512546c50109bd 0x9e42f34a8f8166)) (q (w 0x2a4e2b285409523 0x1aea54ac72b0ced 0x15aa1dac3b50772 0xbe254bc3a90742) (w 0x3dc5478a99932a 0x12ce259848c9537 0x2a7615289b90291 0x181254fc31d068d)))) (q (q (q (w 0xd1a2edc2930bb6 0x197c36e49a5934a 0x26fc294465f899e 0x1b7a551c47f1543) (w 0x134c47a8a95952a 0x10fc35d4aa5820a 0x162c26a4aa7888e 0x1cac38586df0b9e)) (q (w 0x2aa633d86770dea 0x130626084bd06ed 0x51c555c8dd0a51 0x2abe0288419155b) (w 0x1852558c0f70289 0x15c425489239246 0xddc22583c49567 0x23c001808a956b))) (q (q (w 0x2ae61c58490956f 0x91255dc4eb09a5 0x26442924a4d949a 0x3c2054abd89a2) (w 0x89c5018abf880e 0x14e41d985930b32 0x1c2c36f85cf09aa 0x2aa437a872b0fca)) (q (w 0x19ee07a867b0cee 0xaec1a585c50c21 0x1c2c2e98267056a 0x1cc437a86af0e2e) (w 0x3aa554c6dd0dc6 0x14bc29a80a50012 0x102c207877b0856 0x135426883b309e6))))) (q (q (q (q (w 0x2ac05c87cf1552 0x2a3c0a2804d0eae 0x1fac2f5867b028e 0x18f432087e70fda) (w 0x3d422287e10fba 0x194c35686ce8cf7 0x164a554c0010776 0x2b0e1df8ac18b4a)) (q (w 0x17c562c18d02ad 0x9e42f04ac78176 0xc6414283469593 0x552565c3190c56) (w 0x2b3602f81870212 0x61c567c10b02a9 0x2b4e2fd858295a3 0x1f424d6c9ad0db1))) (q (q (w 0xc241824ad58606 0x2b664dc82a495af 0x1b5e36b891f0a49 0x247e23e89b10291) (w 0x512555caab0289 0x2b6e05c89b39366 0x1d5a56ec4150a51 0xcb43bd4adf82d2)) (q (w 0x13ac27687ed15c3 0x73417082b695c7 0x1b16362836895cb 0x15a2573c0ed0ead) (w 0x2b4c574c567002a 0x177c2ff85af0372 0x1d5a569c3710a7a 0x262c3174aeb818a)))) (q (q (q (w 0x2bbe208852695db 0x1b62578c6410fb9 0x1ae435046d98dea 0x122c009848c8d43) (w 0xde4208840695e7 0x2bde0d3853695eb 0x29f41c6800b081d 0x2bee31d89fe95f3)) (q (w 0x1bcc37a872d0c5d 0x2bf618b82f68de7 0x239257fc2ff0419 0x1e62569c7e115a6) (w 0x51a580c73900be 0xada581c52711ba 0x2ba2582c0150026 0x6fc3048b078af6))) (q (q (w 0x14f42ef85e70526 0xddc2d285a911ca 0x149a569c7e115a6 0x5b43cc4b099322) (w 0x16c0328b0b8e72 0x2c3e05c8144961b 0x197a588c1a70ead 0x1ba43884b138766)) (q (w 0xda42fb86c3162b 0x2c660f882b6962f 0x2c6e37789af08f9 0x17f41bb85a9037d) (w 0x73c2b44b1d88d2 0x2c765838b1c963f 0x239429e8ad30fc2 0x2c8e2da87d69643)))))))) (q (q (q (q (q (q (q (w 0x114c1f183e9133a 0x23943f08b2586ee 0x2c543644b2795a6 0x1084144837f0bea) (w 0x148c314847b082e 0x1cac37587270daa 0x197c36e86df0e62 0x89c2cc83b3099e)) (q (w 0x116c22685af0fb2 0x132c2758b2706e2 0x172c3f087df0faa 0x1554569843d0b36) (w 0x182c3f388e50a7a 0x2bfc27046c98c4e 0xf8c1f685a90b32 0x1b7e29e844f06ee))) (q (q (w 0x2c8436485e10fb6 0x18ec3f688e50a7a 0x1b2657887e115a6 0x239235fc6bf06d1) (w 0x2b4c3f084cb164a 0x56c0a0877a95ff 0x10741ee85270236 0x1c3c38186c106d2)) (q (w 0x1c9c31482890bea 0x1b7439886d10dd6 0x16641d984cf0cbe 0x89c11882330932) (w 0x11ac23385af0fb2 0x2bfc1b8845b089a 0x172c3ef87d509d6 0x239429e843d0b36)))) (q (q (q (w 0x1fb4364860b0fce 0x2bc43f08ad30c76 0x1b7c58e85e08237 0x2b4c3f0811b0fb6) (w 0x159a08dc8e50a7a 0x1b262c183dd871e 0x15b21eec53d07b9 0xf740f786d1871e)) (q (w 0x2c8c29e87e10d92 0x46e472811b0fce 0xf762b389370ad9 0x1e62364c9330ad9) (w 0x7404346df95be 0x10ac1df8abe8e63 0x3d4269493786ee 0x29ae1e08a6a95a7))) (q (q (w 0x148a56fc10509a5 0xda2578c47f137e 0xf0426e46c38d86 0x179c149860895ff) (w 0x18fc3e94b158bbe 0xb4c0b98346963b 0x2486490860e9643 0x2c060b781831601)) (q (w 0x324592c05702ad 0x60c3cc8739164f 0x1f42594c15b02de 0x2b8608280f915c2) (w 0x1b72371c6f50dc5 0x2e415246dd91e2 0x11de052847691e3 0x2cae0a9800b02a9))))) (q (q (q (q (w 0x614596c0bb146d 0x2cc61e28592965f 0x3d4599c06502b1 0x28cc1698aea966b) (w 0x241c1a34aeb8fa6 0x2bca59cc615166f 0x2c8c3f34b3b88da 0x1f841ee838f167b)) (q (w 0x122a59fc5df0bf6 0x14f459f4b418716 0x16d43f34b3f91ca 0x2d1651a862c9687) (w 0x2cfc1bb83bf1679 0x239429e85930fc2 0x154c3024b3f8236 0x181e2a986068c0b))) (q (q (w 0x182214cc5530531 0x236446b46098aa6 0x15fe2a7857e91b3 0x160a2c0c54f0b01) (w 0x15442d745838a9e 0x16ae2a885aa8b5f 0x295a2d6c5510b59 0x154c2ed4a578682)) (q (w 0x80e0d782028bb7 0x17da2bbc5470aed 0xd841dd45f78a96 0x17e62a585f88777) (w 0x9ba2fac54b0be9 0x15242d1426f8362 0x7160d681c48b47 0x14ea1bfc35f06fd)))) (q (q (q (w 0x30457241b38366 0x9c60d882708a77 0xed2554c3611551 0xd8c55343b586c2) (w 0x193e3278000954f 0x2329c6530001 0x19fc0db40018c9a 0x19fe34081b68c9b)) (q (w 0x6da340c683036d 0x1af41b441b78d0a 0xda636083688d07 0x19aa337c72b0cdd) (w 0x1bd4338466b8e3a 0x199e35c86668ce3 0x19ca336c6b90cd9 0x1c8c37c46738d72))) (q (q (w 0x1ae639186c68d0b 0x19fa344c7230d11 0x1c94341467f8e4a 0x638a80008d07) (w 0x1afa340c7150d01 0x1c0c1b446bd8e2a 0x193e374864e86d3 0x1a3235fc6e90d85)) (q (w 0x1ab4348468d8d5a 0x1a5e35686968d23 0x6ca329c6ad0ca5 0x150a0d9c54506ca) (w 0x11a42ed45438a9a 0x1ab60ae8a9a8bb7 0x1afa360c16d155d 0x11ec24bc49f092e)))))) (q (q (q (q (q (w 0x1b0e1bc8406893f 0xf141c7864107b9 0x114a363c377089e 0x19041ee86e98722) (w 0x1f8436383710782 0x46c29e8593167e 0x3ec57e46c791ca 0x1e640828a8e8deb)) (q (w 0x56c0ce818b0eae 0x1c0e18783468df3 0xd2a38ac2d3153d 0x1adc1a4471d85a6) (w 0x184c4db847c8e47 0x1cae1de8abe8e4b 0x2a224dbc1090279 0x11a42f34a8988ce))) (q (q (w 0x51c3cc4a9b8bc2 0x2b961e38406955f 0x195257eca9509a9 0x27cc1a44b478636) (w 0x1b1c4fe4b4991aa 0x18bc4cb84d28d8f 0x265e18b84f301f6 0xe2c2b789330ad5)) (q (w 0x2d360ec82b69697 0x18525a7c6530df9 0x178a483c34b120e 0x7042b54b51887a) (w 0x91c3914b538ade 0xc4408687d096ab 0x2a7c1a3877b16af 0x2d661c88490953f)))) (q (q (q (w 0x11f205ec0bd01d9 0x128405984d113be 0x2ac2404b5b888a 0x1e641ee815306f2) (w 0x173c07a80f90a72 0x2d763f0844509a2 0x2d743ec8b411645 0x1c9c4da898f141a)) (q (w 0x14b43e989f30c5a 0x17ac3bd84e50c8a 0x1fb436387e90fd6 0x143c233846d0fce) (w 0xddc28684fd0fb6 0x1c92286c8e50fc2 0x1904286452d816a 0x263c5068b5c8a1b))) (q (q (w 0x1342392c727136a 0x2c8e31686f50b9a 0x2cc23e86d30695 0x1d5c3cc84a105a6) (w 0x6740c588d50fa6 0x1b4e0ad81a10346 0xf7437d8379093d 0x2d6a24fc5390366)) (q (w 0x69c3cc875701f2 0x1c943164b5b832a 0x1fac2f584f3063a 0x1c963e987e7124e) (w 0x103c493c3790901 0x1abc02689b516bb 0x28cc05c834b13ea 0x4f24fac7d30f9e))))) (q (q (q (q (w 0xb4c1848757014a 0x164a5afc34b0692 0x18a41d985390b36 0x283439484cf0b9e) (w 0x2d8635786b1131e 0x19ee0b5867b16bd 0x2d7c18881090fa1 0x1940aa4b5f8692)) (q (w 0x28ca5b2c10916c7 0x1f444af82bb017a 0x5f43ab80a516ca 0x147433d879916be) (w 0x1ce431e87ed0fa6 0x2f63228537085e 0x173c2d9849f11c9 0x2d844da8a0d09e2))) (q (q (w 0x1c943bd80bd0d5e 0x14dc59e842f11aa 0x1f841bb87d50fbe 0x11142c287e70a1a) (w 0x18f43f685eb0c8a 0x2f63f586c70fd2 0x2d6c5b088d50691 0x1b4c3bd89f309e6)) (q (w 0x1fb42f580bd02b6 0x1114322863d0fa6 0x1f9c36387e90fd6 0xc744c6862c817b) (w 0x5dc24fc5eb09e6 0x1c9611385ae8cf7 0x2d6e2c9898d8b32 0x122c5a084030a82)))) (q (q (q (w 0x2bac1698ae696bf 0x1e62573c7d30576 0x5ac18487d1136e 0x257e1a5834512be) (w 0x239429c838b07b9 0x257c3578a0d0b9e 0x2d7c21e846b15ce 0x1ce446a867b0ef6)) (q (w 0xddc29b8b3d085e 0x1f643f3850d0fc2 0x17ac32287d3017a 0x1b1c3f4863d0fda) (w 0x1c543ab495f8fd6 0x235439781a70d6e 0x13cc18e849f0c5a 0x1c560ad85eb0fa6))) (q (q (w 0x24144728b4b0c21 0x1d5c169834b0d66 0x1dec0d0819d11aa 0x56c29a8b3d0e2a) (w 0x1f4c3f685eb12be 0x2f43ec86450c7a 0x1f9c36387e90fd6 0x2d423e40bd93fa)) (q (w 0x23540be834a92bf 0x1f5c35b842f0e72 0x17ac30985b50e42 0x55a4dbc7d305a6) (w 0x1e643e782b9001a 0x2ac05980b504ce 0x26d4506847d0ba6 0xb4c2f586130e2e))))))) (q (q (q (q (q (q (w 0x191431e87d30fda 0x12f43ab84930fd6 0x2f425587d9088a 0x1b1c3f487e106ee) (w 0x14b6164852c897b 0x2f605e85330979 0x12f62d186bf0e01 0x1bfc2bb4ae7843e)) (q (w 0x2d3c0d945778cfe 0x156e2ad85ce8dff 0x1bfa5a5c3c309c1 0x24ec4fe46ff809e) (w 0x2d7e06080ec969f 0x174c2e780970dfd 0x239c5068145028e 0x2d7c15d834b0d5e))) (q (q (w 0x1fa43dc87d513ea 0x25e07a87390fa6 0x29d437fc013081d 0x29d626d806513eb) (w 0x16cc04bc5b1012d 0x136c53a879902d6 0x18f43f685eb0fa6 0x235439c86c70fd2)) (q (w 0x19142868537085e 0x1f841bb846b087a 0x27f25afc4a10eae 0x25c3ab4b618786) (w 0x23944db816b0aaa 0x138453a8b5f0f32 0x2d3c21e846b16c2 0x2cf4217873911aa)))) (q (q (q (w 0x1f4c3f387e106ee 0x18f43f685eb0c8a 0x14dc3f586c70fd2 0x25e05e87db0a1a) (w 0x2afa4dbc44b15e5 0x2d842704a7589b6 0x1f5c5afcb4f14ea 0x1f6404b85351686)) (q (w 0x14343f08377136e 0x2a3a04bc0bd0fb6 0x2d3c59e49b782ca 0x2f43ed809708ca) (w 0x25e28687e106ee 0x244205ec3d11551 0x18aa1e8c5a10b3e 0xf0c5ad450d8e52))) (q (q (w 0x2d3e21e848c967b 0x2c8e27980fb1645 0x134204bc641012d 0x1d5a5adc0f909e6) (w 0x6743e988d50e3a 0x68e0d0815b0346 0x5025b0c7090dc1 0x3c2484b67814e)) (q (w 0x1bec27786be96d3 0x2dae3f081be89df 0x28ca5b6c17b13a1 0x2dbe15d8267056a) (w 0x144e289851506ed 0x2dc62c985390ba9 0x133a5b9c43d099d 0x14f421e85930766))))) (q (q (q (q (w 0x115c2454b75967e 0x2de621e8af296ef 0x23825bdc3870acd 0x2ca43e948e18722) (w 0x2dfe29e8b1496fb 0x2df25c0c53d0b25 0xa142fb4b838c7e 0x11342ef4b858c2a)) (q (w 0x2e143074b878bfe 0x2e261c3856a970b 0x2cfa5c5c6010bc1 0x2e363f08377089e) (w 0x42c5c7c05702a9 0x2e4e1f280869723 0x1b7e06480c30dbd 0x2bca5cac0cd16b1))) (q (q (w 0x25e42924b9788a2 0x2cfa5ccc62d12f3 0x2e6e3f08b7f06da 0x7125cec1d90ad5) (w 0xdac2d74b9f8d16 0x2e042cc811b044e 0xe942b44ba18a7a 0x29542b54ba38ada)) (q (w 0x2c6e58d852494ab 0x2cc25b6c30f16d9 0x2e9629e8b8107c2 0x9f25d3c391091d) (w 0x2ea61838305051e 0xa9234ec69d0289 0x99c13c87cf0592 0x180413b85e09757)))) (q (q (q (w 0xdc422a8a6a8c03 0x2e6c1d98b72975b 0x10f423d4b739742 0x2d265a487d2975f) (w 0x2c863bd89f31641 0x2d225d8c3090c59 0x1ce43bd87d302ee 0x2d245908b109693)) (q (w 0x93c1a24b118fa6 0x17cc2f883d105a2 0x2c422f8c62f0c5a 0x135c5bf45f38346) (w 0x2eba26bc7e11742 0x14e42e74b11936a 0xdb41c38b769643 0x2d2613c82b2870f))) (q (q (w 0x2ece284850506ed 0x164c2cc83ed0e49 0x1a0434782028e4b 0x1a3e0648ba68d03) (w 0x2e3a5dac0c9091d 0x1bcc2934b8f830e 0x2ede27c83170de7 0xae415b828d04fd)) (q (w 0x2eee06381d91773 0x27ca5dec4930a51 0xdda5abc34916ae 0x8325dfc4b7095a) (w 0x16a62c985990b52 0x2e9a5bdc57916f5 0x12fc1bb4bc1819a 0xf9c46d4bc38986)))))) (q (q (q (q (q (w 0x115426e48db88da 0x2f1e1888346978b 0x2b025e4c3110691 0x9f41804ac18782) (w 0x5a40598aa284fb 0x1f4c46a8bc89797 0x2f3e01380f0979b 0x2f461b68371012d)) (q (w 0xbce18482f315a9 0x27422b1c563056d 0x9cc5b54ad58622 0x33415b82b5039e) (w 0x188c2b14b6b8412 0x9e410483008ac7 0x2f4e0c08ad48c47 0x2d325eac0b10289))) (q (q (w 0xf9c1bb4b4d8182 0x2f6613c830297af 0x2f6e2fe82770bc5 0x177a5eec0450109) (w 0x14f45bd4bdf88a6 0x1b0e1d986c296f7 0x552591c3171645 0x1e643bd805f030e)) (q (w 0x2f8607a810501f6 0x263c23d86c3099d 0xdc45e246c3936a 0x2afa5f1cb3d0e4a) (w 0x11945e24be58786 0x159a5f3c8db1276 0x1b7c0ab4be98716 0x5fc3cc873900be)))) (q (q (q (w 0x24ea5f5c15b02d2 0x1945574bed88ca 0x2dac5414aaf809a 0x2f342cb834b0fa2) (w 0x101c21483e911aa 0x1bdc1c583bf0d6e 0x2ca429288e513fa 0x1f5c3f08bbf0976)) (q (w 0x1f4c3f384931686 0x12fc1df83769507 0x2c043ab840b0986 0x1b0c37585250302) (w 0xdfa261c4930fc2 0x194c55486cb06ce 0x134401c8095812a 0xd9e23e847b099e))) (q (q (w 0x148c37589b5131e 0x16cc4fe84c30822 0x2a0c3ec84450b62 0x2d0c3eb87b90faa) (w 0x1fa43e987e70926 0x299c006856a8987 0x2efc1de88e50716 0x18745a187d70fc2)) (q (w 0xf0c5f38abe8d97 0x130c3ed86cb13fa 0x18ec32186210fda 0x1f745a187d70fc2) (w 0x1886113820c8987 0x94e129867f0d25 0x2c2233fc38d122d 0x103c1d984cf0dbe))))) (q (q (q (q (w 0x2ddc2478a0500b6 0x1f745a0838b087a 0xeea349c4110996 0x164a365c9c90d9a) (w 0xa0c2fc46cd8a82 0x1bec0d985cf0baa 0xda61b486bf0e1e 0xe423d809508f9)) (q (w 0x11c4234893a812b 0x1b7e24e895e88e3 0x19fa387c05b0815 0x1f5c47287db0d26) (w 0x1b2a349c4c31686 0x134424c84950072 0x245e4c786c3099e 0xaca4afcabf0fad))) (q (q (w 0x1f3c1338a8383b2 0x19540d982c10baa 0x1b141a5831b0d0a 0x171c32f8acb1392) (w 0x149c24c85bf083a 0x1ee43ea87df0a4a 0x1c2437286b70aaa 0x1c9c4ee86ed0dc2)) (q (w 0x197e22284cf131e 0x197c554cb01140d 0xecc1df837708b6 0x1f842bc861f12be) (w 0x190c3e98b430fae 0x1f9c31d87ed0b0a 0xd2c15d862488b7 0x18a42e385e90cbf)))) (q (q (q (w 0x1bac393852712bf 0x16bc1e589170d5e 0x164c2cc859b044e 0x99c1794acb8b0a) (w 0x17542cf862f01ea 0x283448b872909a2 0x1f7c37586ed131e 0xbce22287d70faa)) (q (w 0x149c212805b0e71 0x2c04565853905e6 0x1f5c3ea87df0816 0x1fb42c284451686) (w 0x16fc4af42f38fce 0x1adc37687270a4e 0x2aa437289dd131e 0x116c17983b3099e))) (q (q (w 0x1f4c3f38b430fae 0x111431d87ed0c86 0xe3c20742f393fa 0x2dc248bcb0108b7) (w 0xc0c10482670b5e 0xc2418887d1060a 0x1b2c1e5859f0c5e 0x25401c8499092a)) (q (w 0x1ca426784d101ea 0x1bb44da898f141a 0x1f7c48b85270dd6 0x1f9c3eb87b90faa) (w 0x16142aa84450fda 0x1e6456387388073 0x6040b781830eae 0x133c4ee86ed0a4e))))))))) (q (q (q (q (q (q (q (q (w 0x11143eb80390766 0x2d0c17989fd0822 0x239431d86430fa6 0x1f743ed86930fb2) (w 0x1e6201cc7e90986 0x299c02680650292 0x1bdc33289fd0786 0x123c20880ab0a4e)) (q (w 0x2ca4472838b0cfe 0x190c3e98b430fae 0xbce1e18be2812b 0x1a4e5a18be50fad) (w 0x1c3e212870f0e71 0x18ba4afcb570fd9 0x2a7c4af85c10686 0x235432f495f8fda))) (q (q (w 0xddc2f4842d0af2 0x10f423383e70b9e 0x1ca44af84e309c2 0x1bac37686b7141a) (w 0x1a4c20885270dee 0xbcc29c8541122e 0xe404a89fd0786 0x18ec32187e70fa6)) (q (w 0x1f745a187d70fc2 0x2aba01cc4c30fd2 0x2ecc270409581ea 0x10f400584908987) (w 0x1494375898f099e 0xefc48d875717d6 0xe2c4ce840d0766 0x124c5a187d70fc2)))) (q (q (q (w 0xdfe1bf847a8cbf 0x17ac30785bd0c51 0xd9e22283668d27 0x257e1b6838116ed) (w 0x2a7e1d985550d99 0x1a4a565c46d17d9 0x1bb43778729120a 0x197c33f4b018a46)) (q (w 0x281232fcb430fae 0x2ca61c58b7700b6 0xad424885db0c71 0xaec5758a330612) (w 0x23542d2834b13a2 0x2e0c3e9805b0876 0x1bdc3f686b70c7e 0x236c1d385231602))) (q (q (w 0x1fac3f08b290926 0x1f5c1c587e70072 0x1fa432f84111686 0x1d5a594c7dd0fb6) (w 0x124c254848f0186 0x18542e2834a96af 0x10f455c8aeb16d7 0x18fc5c184cf0fa6)) (q (w 0x1fb435b898f120a 0x2c0437b86eb0dde 0x299c1d98b570a46 0xe2c32f84111652) (w 0x1fac3ee8b430fae 0x1f9c3f487db0072 0x2d5c5804aeb91ca 0xe43f587e90fba))))) (q (q (q (q (w 0xf0c4ce84110716 0x1f9c5a187d715d6 0xf0c04a84e09653 0x140c005896096e3) (w 0x149c37b866516e2 0x104453387e11706 0x2d0c3eb83c3133a 0x258459487ec92c3)) (q (w 0x25864728aeb0fba 0x1fb431f8aa90fa5 0x1c9c29287e70d26 0x111436186eb0e2e) (w 0x2c02554cb430fae 0x2d0c3eb87e90e1e 0x24ec53a84e08e1f 0x1c3c3f34a758786))) (q (q (w 0xe0c53a85030fda 0x2aa43ed83c3080e 0x2d0c3eb87e90fc2 0x2abc33e470f8fb2) (w 0x138421e80f508f6 0x28ca554c3c31276 0x2a5c46a834b03b2 0x245c5548503085a)) (q (w 0x2c043f6863f0fa6 0x1bdc33286b70fc2 0x263c1b387db0786 0x104429186eb136a) (w 0x1f543dc85850aaa 0x1c3c3f38b430fae 0x27fc47287d90fd2 0xe43f587dd12c2)))) (q (q (q (w 0x1c3e1c589328073 0x1b2246ac5eb0c59 0xea41ee46c98716 0x27f2364c6c9122f) (w 0x93c32a40398072 0x1c6430749618496 0x2c042df85c30c52 0x173415247198bd6)) (q (w 0x2bae05c8148955f 0x133a361c4450d85 0x16142228367153e 0x2df254fc98f136a) (w 0xe0c4894b018c86 0x133c21e8b3f0af2 0x2e841d983c30fb6 0x2d0c3eb88e51653))) (q (q (w 0x2df6375898f0072 0x10325c1c3b30815 0x2f8e1c78bcd80b6 0x1f9c212873911ca) (w 0x1f745be85230822 0x17d25becb430fae 0x27f25f3c6bf0e22 0x2e025bec7eb16fa)) (q (w 0x2e1c08d8377077e 0x2fae29e87e116f6 0x2df25f6c3e114e1 0x197a5bec7eb0c76) (w 0x1f8429e8913122e 0x27f45a187d70716 0x1f7401c8b7d0c16 0x11445cd89fc8cbf)))))) (q (q (q (q (q (w 0x182c01c865f0fb6 0x17a45ef465f96fa 0xf742df836d0c52 0x1bb4393838f0a46) (w 0x2dcc29e89dd131e 0x2d0c3eb87e70fc2 0x245e4fe87ed0996 0x27f45cdc3c31741)) (q (w 0x197c48b87db17df 0x2df43058b430fae 0x197e47287dd0072 0x1f8429e86c91225) (w 0x245e4fe86c98716 0x1f5c01c8b7d0c16 0xe3c1ee4bf19686 0x2fce29e87e106da))) (q (q (w 0x14f45f9803d17bd 0x1f5c3058bdf8b0a 0x2fce4fe84cb1686 0xe0c48983a9080d) (w 0x14f41e18ac1171a 0x2d4e5a9861497eb 0x27f25fbca330695 0x2fcc3ed8bf597ea)) (q (w 0x2df45a187d717e2 0x197e47280390cbe 0x1bac4c78b2913f9 0x2ca65a187d70fd6) (w 0x19fc2088b010a4d 0x3bc15d82a29603 0x76400880070f9e 0x2a6c37282670d42)))) (q (q (q (w 0x46c1bb8b7508d6 0x15b42bc81c1167e 0xefc3ed838f1226 0x27f429e8ba11736) (w 0x2c043ec849d0eae 0x2d0c3eb87e11652 0x2f9a08dc7eb0926 0x18bc314828908c2)) (q (w 0x15e61c2840c8513 0x2e32580c05b085a 0x16c580840b0852 0x46c4724b298786) (w 0x18ec32f80390fba 0x245c4ff411b8fd6 0x23945a187d70c16 0x46c3ee80390cbe))) (q (q (w 0xddc1df88f88073 0x46e3f08b0100b6 0x101a32fc5e91761 0x23f437b48f9877e) (w 0x245e2db87e491fb 0x1f3c1648b53054d 0x2ac47a87990196 0x9ea580c38b1572)) (q (w 0x263c1b34b3f851e 0xd9e29286eb136a 0x197e181865f0bc5 0x2d4e4c78b7311c9) (w 0x1baa5b9c5bf0c5d 0x175254fc525153e 0x1afc3884b7584ce 0x2eac47a87d096fb))))) (q (q (q (q (w 0x126c2944b8d8166 0x2e861bc8a1e9737 0x1bdc207866516e1 0xf0c2088529071a) (w 0x13ac3ed84e514ea 0x2d0c3eb87dd0072 0x16a459e4bab93fa 0x103c0058ba70a82)) (q (w 0xf0c270810d071a 0x2eac24989fd1763 0x1f6c27c877b09ca 0x1f7401c87ed09d6) (w 0x116a5d5cb430fae 0x2f142a08a0500b6 0x2f9e53a83c305e6 0x2d0c3eb8bab13fa))) (q (q (w 0xe427587db09ca 0x2aa25d5c7ed0fba 0x1bdc3758665136a 0x29d420887dd0a52) (w 0x2d0c3eb803909ca 0x287e50f8aaa9553 0x15aa5f8c1d90da1 0x2fe60ec8bf3871e)) (q (w 0x1f5a5fdcaa9122d 0x13ac3ed8b4317de 0x239401c87dd0fda 0x119422b4bab9756) (w 0x10340058ab917fb 0x1f425ffc38b0cfe 0x1634580863915c6 0x25141ee846508de)))) (q (q (q (w 0x199427287e1074e 0x1bbc48286f70d42 0x2b8e1c5840f0fd6 0x16340a28ae10c71) (w 0x2ddc1ee80ab08d2 0x2b8c4af848f15e6 0x103c1df8a870eae 0x199431d8bff0fc2)) (q (w 0xe4272838b0dee 0x1f5c5d587dd0fb6 0x115c57c4ae19686 0x2b8402d8405140a) (w 0x2b865a187d717fe 0x2ae45d38465121d 0x103c1df80c9150e 0x18ec570879900ca))) (q (q (w 0x1f5c1c587e117fe 0x243e3ec8bab1686 0x243c294841117fd 0x1f745a187d70fb2) (w 0x1faa487c8e513fa 0x1f741c5863b16ae 0x243c5a187d711ca 0xf72487cbab0fb2)) (q (w 0x1ce2570c5670756 0xb1404c826f17c2 0x13542ea8a85059a 0x277438386ef00da) (w 0x1b6c36a89af0d6e 0x1a1435c81b306fe 0x1f7c36289c90d2e 0x11145a187d70faa))))))) (q (q (q (q (q (q (w 0x18540558b6e80db 0x2834482847d0baa 0x14e437586ef136a 0x10842ba83dd0a52) (w 0x18fc3e9806d0726 0x161427384e90fc2 0x1fac1d987e70aaa 0x2d0c3eb84070c76)) (q (w 0x1fa43ed890f088a 0x2663ee80391756 0x2eaa137c9210a51 0x1ae41bf46978c76) (w 0x2dd415a437f9392 0x18fc1ee8a330a72 0xe4c2ba86150576 0x2ac34b87eb06fe))) (q (q (w 0x26d4506890508fa 0x104429486eb0dde 0x1f543ef87e10132 0xe427384e91756) (w 0x1fa448784450fba 0x1f9c2aa8b430fb6 0x18fc03687d28133 0xda402d840b0766)) (q (w 0x2a1420884210e72 0x26bc38386ef0a52 0x2641bc847b0daa 0x13a431387d50fbe) (w 0x11143ee803909ce 0x16143ed87e9121e 0x15545d58b430fae 0x1b64385406d8fce)))) (q (q (q (w 0x27f403688e48133 0x1b434b89fe80db 0x1b63ee890f08f2 0x2c3758bbd174d) (w 0x10442078b7111ce 0x13943ee8a750786 0x2d0c3eb838b0072 0x267c04a840e86d3)) (q (w 0x29bc2258377077a 0x123a04ac38b0fc2 0x14a4249837f8022 0xea404a88e70dd6) (w 0x2fa42b6870f0822 0x1f741c583690a86 0x2d0c3eb8bab00da 0x1f7457d8aa8812b))) (q (q (w 0x2543ec8bab00da 0xdda036c8e513fa 0x2fac364409587d2 0x1b45a187d713fa) (w 0x18ec5ef43699756 0x2d0c3eb836913fa 0xda64728bab00da 0x3240058a1f0f31)) (q (w 0x3d41c58ab90156 0x51448e86aa8d2f 0x2ac06687990f9e 0x17a41c084910192) (w 0x14fc5c385df0992 0x3d448d87570d2e 0x137c49d87eb077a 0x1144249863b09ba))))) (q (q (q (q (w 0x13943ee87e1172e 0xda45d5806d0072 0x2eaa26ecb430fae 0x1f5c1b4806d17ea) (w 0x2fec1b4406d9686 0x13743ec806d0fc6 0x1f745d584dd15f6 0x5b4567879880db)) (q (w 0x2f9c5658bb086d3 0x42c08d8b0a89bb 0x1f741e184dd09c2 0x13945a187d713fa) (w 0x1dec27587db00da 0x1f7401c87ed09f2 0x13ac3ed8bef0237 0x1f5c3ee80390fda))) (q (q (w 0x56c1b444dd9686 0x1ce4594891686d3 0x1dec0368b0d06d2 0x13ac3ed811b09f2) (w 0x1f5c3ee80390fda 0xe626e87e31686 0x2c7208dc44508f9 0x11ea1b4c7390306)) (q (w 0x2b1c3cc44dd888a 0x1f4c0c0816f0eae 0x1f7403680390c7e 0x1b41b48b430fae) (w 0x27f201cc7dd0072 0xe8c04b806d877e 0x2f44215895b0816 0xe43f08b430fae)))) (q (q (q (w 0x1a5e2f589a486d3 0x10ac29b805b06d1 0x1f5c0d087e117a2 0x23921b4c0391686) (w 0x1f5c4ad86ab8706 0x1f5c02d80391686 0xda428880971686 0x111448f43698072)) (q (w 0x1b44ce46b98166 0x1f5c5e8842b0962 0x1b601c87e11686 0xf7420383bf0a85) (w 0x2a0c51943dd86d6 0x1b263e9834b0576 0x1a4c0d9857509dd 0x1c5c2e785b10c1e))) (q (q (w 0x1b544da87070e52 0xf2c1ee837909ba 0x11142aa85eb0b96 0x5f416989188797) (w 0x1f641e584c10eae 0x1f7c24988e500da 0x1f5c5e8842b0faa 0x19143e987e11686)) (q (w 0x19043f585eb0fce 0x99c36443cb8072 0x1adc38485d311ca 0xecc26786e50dc2) (w 0xe45e8842b080e 0x295c3f08b430fae 0xf762f587db0fa6 0x1c9c3e883110be1)))))) (q (q (q (q (q (w 0x1b944c78b650d6e 0xecc0b584cf0f32 0x23941c1840707ba 0xe4c4af87d9088a) (w 0x14dc2728511012e 0x1f543ef85cb0796 0x1f5c5e8842b0f72 0x1f9c39c87e11686)) (q (w 0x1fac32287d314ae 0xf2e3ed80390c82 0xe8c572891311c9 0x1f5c5e8842b0756) (w 0x1b1c1b587e11686 0x9ac5fb43dd8072 0x1e64499800b02d6 0x17c418887d100ca))) (q (q (w 0x10345a986af0e4e 0x1ee43ea87df15ca 0xe4c1b587eb0fce 0x1f6c1ee853709ca) (w 0x1ce432287d314ae 0x1fb41e587e90d8e 0x1f845e8842b06d2 0xe43208b430fae)) (q (w 0xf2c3f486c70d56 0xe41b48b430fae 0x19fc3ec43cb8fda 0x10ac2f586130942) (w 0x1f845a187d717a2 0x1f4c32087eb05a6 0x197a1eec0390c8a 0x10f43e880f5099a)))) (q (q (q (w 0x1b4c37c89b7171a 0xf743f4867f0fb2 0x239c34c8729120a 0x1d5c35786b10d66) (w 0x62c0ce81a30f32 0x1f6c1e5815b0a66 0x2d0c3eb8bd10856 0xda439c87ed0fc2)) (q (w 0xe432087eb0fce 0x68c2808b5e8347 0x1f5c01c8bd10856 0xbe20d1c7e11686) (w 0x1b0c3ec43699326 0x2f44215849300da 0x23943f08b430fae 0x2c84392406d8072))) (q (q (w 0x146c3ec83e1088a 0x283403685370cfe 0x1c5431689fd0e4e 0x2f4421587db09e6) (w 0x1dec3f08b430fae 0x19143e989f30fce 0x19043f585eb0346 0x1502036c7ed0072)) (q (w 0x101c39280970706 0x27f453a83c309fe 0x2f4421585cb00da 0x1f845a187d70072) (w 0x25e26b88e480db 0xe8c472891313f9 0x1b43f486c70756 0x2d4c3f243cb8072))))) (q (q (q (q (w 0x1ac4394862f0b3a 0x13cc29b85f30d5e 0x2f4421587db0a36 0x1fb43f08b430fae) (w 0x1fa4363836b0ef6 0x19043f587e700da 0xe432287d313e6 0x234a0d1c3cb0346)) (q (w 0x25c53a43cb8702 0x19043f08bd10856 0x1b43f480390346 0x1b64fe8b430fae) (w 0x1b204bc2670565 0x55a01cc0390c7a 0x7d42c1405f80be 0xf94024406d8756))) (q (q (w 0xf7607d84d08347 0x56c0b081550f35 0x13e45b98526899b 0x2d2c40144d78ff6) (w 0x16c43fc84e50fea 0x17ac24f862d0b6a 0x261426b86411012 0xd2435886b50e52)) (q (w 0x127e18e84cd100a 0x2004266c3c308b5 0x135e2da85b30fea 0x5843ac89490f35) (w 0x2012277c15b02e6 0x15d63fa84ff8b6a 0x200a2f8c38d091d 0x17ce2d884d789ae)))) (q (q (q (w 0x109429384ed0ff2 0x1cec3fd86b5130a 0xd240c8818d100a 0x1aae2d988008d27) (w 0x201420686c3871e 0x75c37887ee8d8f 0x20043e78803061e 0x13bc2d985b10692)) (q (w 0x90c0eb86aa8d93 0x1adc36482470f9e 0x13be27785290dee 0x91c364c2430f9d) (w 0x1be620b88048da7 0x1c3e18483050fdd 0x252238ac4eb15a9 0x1cec3cd875900ae))) (q (q (w 0x56c0c1816f0302 0x16742cb88028e73 0x2f2438747b98b36 0x12d4247470f8692) (w 0x13ac27087f88fa3 0x18c3e747d789ca 0x1f763578bc88fb7 0x1f7e18e84f913a1)) (q (w 0x1f8631d863d1379 0x20223f1c20b1005 0x82c18347e585a6 0x202431d880a8fcf) (w 0x13ac4c48bc88fd7 0x1df408587f88fdb 0x244e0088242921f 0x246612389178f9e)))))))) (q (q (q (q (q (q (q (w 0xf4c34186610035 0x14941cd845d03d2 0x185430980d70a52 0x2414335898508fa) (w 0x1abc35986b5136a 0x1fcc40482d30696 0x1fdc24e81810ffa 0x7a62da87f48037)) (q (w 0x103c330c5910ad9 0x16c43fa88011006 0x91440285b50b66 0x4c00887db0f9e) (w 0x1a0e12e82428cd7 0xecc1db840f0fe9 0x103c21483c6876f 0x1fea490c40d123b))) (q (q (w 0x24ce27684f3138a 0x18ba369c7db0da5 0x7f41204949862e 0x3d432e87cf05f2) (w 0x1df43f7830f048e 0x55c0c987f1030e 0x262639d87db0cd6 0x149c25484f90fd5)) (q (w 0x1b1c3fa47eb8a52 0x1b1e3f584110df2 0x25743fd818d0eb2 0x55c0c3877d02b6) (w 0x1bdc39d87db0cd6 0x25124c4c10f1312 0x29f41c6848f08ca 0x248452287ce933f)))) (q (q (q (w 0x543644921848e 0x1b263ed82471242 0x263c40183b709a5 0x1fac12086eb0416) (w 0x5440284170f9e 0x3d408a86c90fea 0x91c0c6875902b6 0x1b4c0c3877d1266)) (q (w 0x25743fd89890ff2 0x1cec3ed866b02ae 0x13444c887ea876f 0x20143fa843d082e) (w 0x12743fb899f091a 0x1d6407a87ff0926 0x56c4ae87fb031a 0x55c0c3877d1266))) (q (q (w 0x1b2639d87db0cd6 0x1f3c2ce87e30f71 0x2014405831d0c5e 0xecc38e88090c76) (w 0x1adc4c7872909a6 0x149437b86eb0dda 0x132c49981150d92 0x1df40c6875901ea)) (q (w 0x64c3f883b7030e 0x56c39d895d0ff6 0x132e3ed866b02ae 0x1b1a364c6f90fe9) (w 0xc3c1a486b5130a 0x132c3fc810f0fde 0x61c3be818d0eb2 0x1fec0c987f1076e))))) (q (q (q (q (w 0x55c0ad873b12ba 0x20121dbc7db0cd6 0x19ae29384cb884a 0x2e9c3fa85bb1001) (w 0x1b1e3ed87ff133e 0x47c018859f154d 0xc7455d862f09a2 0x1bb4339898f0e52)) (q (w 0x1eec33586f70dd6 0x4243f740318ffa 0x94401887ed0efa 0x1f8424c880b100a) (w 0x124c26586c70fee 0xc60a683b701ea 0x924126828304e1 0xc445e9862d05ee))) (q (q (w 0x2014169890884e3 0x9c4405863b1012 0x1d6455e8447088a 0x1ff408481850fde) (w 0x197435b83b701ea 0x149437687290dee 0x109427742718062 0x1df41db87db100a)) (q (w 0x9c601887f704e2 0x2af4400843d16b1 0x9c44cf87f50b76 0x3d43ed87ff0062) (w 0x23f45424031829a 0x12a4169825104e3 0x18ec3ac8809100a 0x13ac3be880b030a)))) (q (q (q (w 0xc61db803109da 0xc3c34982511009 0x42c3f7877d0356 0x1f6c01887f9021e) (w 0xd0428e83b700d6 0x1df45b687ee8063 0x55c48c8acf021e 0x1040db44cb8fb6)) (q (w 0x34c16582cf0142 0x64334806f01ae 0xee41da864f0c92 0xecc20787f50832) (w 0x2af42698447087e 0x19b44c784cb0ff2 0x149437b86eb0cce 0x3d43fe87bb0fe6))) (q (q (w 0x4c1db89190156 0x1d6406487f7093a 0x1f6c01881570176 0x201416982708033) (w 0x13ac405863b1012 0x1fdc24e83b71232 0x55c05d87590192 0x6600c87db0062)) (q (w 0x1ad440289851509 0x1df43f7830f0692 0x643fc8acf021e 0x2ec3fb8759093a) (w 0xc40ab89190192 0x243a00cc3b70fb6 0x135a018c4f909d6 0x1fbc3be8bb70b3a)))))) (q (q (q (q (q (w 0x202c3ed810f0216 0x1fc440284250c7e 0x201a037c3b70032 0x1fdc4de8b7f153e) (w 0x299c502843b07d2 0x1fd4400840b11be 0x16c440185b50b66 0x1f6c3dd87f30ffe)) (q (w 0xecc321851d00d6 0x1fe4268843d09a6 0x1bac4c780f500de 0xedc40284250a4e) (w 0x1fc431f880b0062 0x1f6c2f940198032 0xbfc2f14031900a 0xecc21e85e90f72))) (q (q (w 0x134c268862d0c5e 0x1ac4403898f0e52 0x3d41a4867b0d5e 0x45418e893304a2) (w 0x202c32088090232 0x1fc41db88050c7a 0x1fe400c87fb0c8a 0x28fc3e740318062)) (q (w 0xc44357867505f2 0x55c3f780111792 0xc43be818b0212 0x18f440580f50fb6) (w 0x1fc41db880504a2 0x6600c87fb0c8a 0x1fea018caed1791 0x5fc3f8806f8c8a)))) (q (q (q (w 0x2ec3ac40a182fa 0x640ad81570142 0x245a00cc7db076e 0x640aa815906b6) (w 0x15ac35540d38fb6 0x90c110826503ea 0x4406987cf048a 0x1f6c00c81590026)) (q (w 0x1b22035c80500d6 0x5640098411081a 0x6fa138c7db0032 0x96c21e865f04ee) (w 0x914121847d040a 0x2f243e788070fde 0x2ac3ff849f09f2 0x4436980d30fe2))) (q (q (w 0x1ac39d81870efa 0x1bac4da86f70d6e 0x9c429486ed0e52 0x56c05d8759093a) (w 0x56406487f702aa 0x6a138c7db0032 0x1b4c138880b0c76 0x34c3f880ab00d6)) (q (w 0x2ec3ac80c90022 0x6e3ed801902b2 0x14d4402840d03d1 0x564009801b0ff6) (w 0x663ed801902aa 0x1fe200dc5b11009 0x404329406b8786 0xc641a340d381fa))))) (q (q (q (q (w 0xa143164271859a 0x2f22142c319068e 0x1f5a166c3111462 0x2dca035c4eb00d6) (w 0xc1435883090e52 0x1fbc30b87390e1e 0x1e6c37184d3020a 0x196438742cf8032)) (q (w 0x1ce416786b51792 0xed630b8304859f 0x1fbc35b86170e1d 0xb3c29387ed0dee) (w 0xecc03588050e72 0x2892035c3c30ff2 0xd1c31781e1043a 0x1eec3f983050612))) (q (q (w 0x1bb439482850ffa 0x1ac30b86f70d6e 0x1fbc07f810301ea 0x263c1d98abb020a) (w 0x1e6c1e187f90dd6 0xc8c1da406b8032 0x1df43f7806b0fe2 0x2aec07a80f9020a)) (q (w 0x1fe41d980190f36 0x1ae375898f0786 0x1f3c39d80610481 0xc241a4824704a2) (w 0x1bdc35b8617060a 0x2b4c31f87f1100a 0x2b7c3f7806b1016 0xf0c3fc86eb131e)))) (q (q (q (w 0x1ae00c879b0766 0x75c2b685910489 0x3fc081864e843b 0x1444287837681ff) (w 0xc2c1658346850b 0xb3e1df88fa8597 0xed6182828f060d 0x16ec40089590f9d)) (q (w 0x1f3a1dbc3ab0746 0x10fe4a283b980ce 0x1fd41d1836d0ffe 0xee420643b7876e) (w 0xee640185b90fea 0xbe2223c4ed1579 0x11942ef449f81ea 0x23e41bb44cb88de))) (q (q (w 0x1aa26bc53d0996 0x1d62277ca8509d6 0x12c426087f70d72 0xc122cfc4930ffe) (w 0x1fbc07a8591065a 0x252c0a3877d15c2 0x202c33289330c76 0x2a1427786f700d6)) (q (w 0x135c403859f0ff6 0x124c3ff85b31002 0x101c00c879b076e 0x1341dc8a8b0ff2) (w 0x1fea26bc805081a 0x2840b687590982 0x643cd87ff09ae 0x1cec03087ce8143))))))) (q (q (q (w 0xdc42ba840d0142 0x135e02c82428143 0x2841bb88f90ae9 0x2861db87ff0772) (w 0xc121dcc1050d81 0x14bc05044ef8416 0x17ce29e84ca8b3f 0x1fbc4a5804d1289)) (q (w 0x1f3c37b89d30cca 0x201439d816d150a 0xddc4a183e90852 0x2841db84930ffe) (w 0x643cd84ff0fea 0x1f3c030843a8c2f 0x12fc3ac4659881e 0x1c64035880902d2))) (q (q (w 0x201c24984eb0a46 0x1ae2d988010be6 0x90437b830916a9 0x164439c89290c72) (w 0x18fc57087f10b1a 0x1f3c035880b0c76 0x101440285b31002 0x185c1b8846f0cb2)) (w 0xedc249859f0ff6 0x1ffc05088db0822 0x643cd84ff0fea 0xd7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(12,12215115830),(13,12214689846),(24,309517654212968340240143351840),(28,174),(30,1139545412208287850),(47,932333094467453073),(53,8670947104626494365750),(54,136355079987377),(55,106115086680118),(74,1067478470241165512),(75,101167352037427),(76,3039575),(94,32947139645564276338475018),(105,15089733922307694649371),(127,14942272563556993196059),(141,12618090910408166268950),(154,14832607381),(209,111611974123661),(217,194620672491619),(219,14905419600110310195234),(226,161635054714919),(243,109412145684622),(244,113261912399926),(249,7933032294136094572686),(257,1342130966025822218),(264,1058459724436398255),(270,8671010157771131052174),(297,277328793864097631546246447120),(308,2028404386284037923462673126932490),(309,1094477526070509718),(311,36574286156395326617550880),(312,11806479223652350337056),(318,8929070911221921120426),(322,1026944424931295389),(324,517249969341432039186687935647780430217282),(332,1135043461982617785),(357,11806208973589042167833),(358,37781330205425513064038426),(359,1058459725644292241),(377,76171255918323485374070991),(435,1282437145588709876344517400990511179273355296),(436,1562782060006162458),(447,118761685827751),(451,8929264583050610270409),(474,102816485294234),(476,29319808829436374502596625),(477,12175328513094859710474),(485,8966104026902922125513),(488,20771479616325677961960456857401491490),(494,12765561280206010277917),(533,1026944424327389391),(543,68916778559838786648719414),(547,29319808829438021958082586),(557,127007486197902),(568,1103511116020621519),(571,73752592536779443454320793),(587,122408203798455938494070850),(591,1414215499172503594),(600,1026944424662982860),(601,1121520016703504534),(606,2271899778577775247328590166507564),(608,1026944424662892697),(609,8412701696994047139994),(613,133605831155925),(614,1058472920723611790),(619,96768768655505),(622,12618090910408166268998),(631,1058449279075868826),(639,12214460470),(641,1139536064883155144),(643,9335079442422691348680),(646,1878069771875745852),(649,1139536064882999453),(662,36574286084332234618626073),(669,12282306713),(671,15705358563),(672,16242229475),(673,16242262243),(685,13651113095330674655303),(689,75264229494205337832972438),(698,13825916982),(699,2271889873848535090615370251567138),(700,114363102470286),(703,136355080093896),(704,128108541313192),(705,136355079848104),(721,13429734148749316948012),(724,8670987640872774353070),(725,138554371817676),(726,138554371817644),(727,138554371571884),(749,136355885244595),(760,118761685901462),(761,1094503917571219669),(762,13724918087124272185396),(763,13724936101522781667380),(764,13724936103172250435636),(768,1139544311555645621),(770,1117027414004367540),(771,1135041812513849524),(772,1135043461982617780),(784,130304611565739),(785,8966176069101918019757),(792,1884267),(793,136354877866097),(804,1751936541212688394),(805,114363102060686),(806,14315123789751604543522),(807,1823994135250616330),(808,16644882552),(809,1842008533760098314),(810,15089887040847405711394),(811,3449143),(813,1932097572630560800),(814,3547451),(816,8671010157771131019430),(818,3547423),(822,3547417),(823,3416349),(824,3514653),(825,3547421),(826,3383611),(830,113813010628679),(831,118761685909711),(832,262473513392650549699564290058),(833,869290946491195534),(834,3187043),(835,133606032556210),(836,3186983),(838,3350823),(839,127008090284191),(840,3350827),(842,11437526296992653131814),(843,309521584070535900715876286496),(844,3383607),(846,29319845686869884500394006),(848,3547447),(849,1589803657770385434),(850,3416379),(853,126456051933238),(854,26296350451642499535708185),(859,3547457),(861,247613398103517356855681761290),(862,14647165200672710262850),(863,14942313105852063088706),(864,3579064710499651502097),(865,932354536487395382),(866,15052993570294320398402),(869,2150183031385254387290908018622474),(870,1090000867968205002),(872,127008761307302),(875,1544788004676763680),(876,3514711),(878,2842945),(879,12618009843415447429145),(881,3514715),(884,1040451374918820039),(888,1058448728514674830),(889,37782916796576829731733536),(890,11585118278274758623261),(895,113813010702478),(897,11806208973589243494429),(898,3121523),(899,3416435),(900,3449203),(906,309514329630174497402702397472),(908,37783396492999085485949016),(909,1094478076094898346),(911,86441553801713007995387935),(913,1950094376806252576),(914,1135036313882042570),(916,3416445),(917,120410483581133),(920,7674566194725924225164),(1000,1013428126947156118),(1006,15200680102428179562528),(1007,37782510927659965920575517),(1010,9150404751430072582169),(1011,1058448728716075162),(1014,309514329630138468605683433504),(1113,1135006073687965820),(1129,1094495120471548102),(1130,14020088512500852293692),(1131,15436726385),(1132,126453434687504),(1133,125359158403281),(1134,2892063),(1135,113813011112078),(1136,127008090284185),(1137,708131022280062442320593084447),(1138,1884334),(1139,3383583),(1140,2629919),(1141,1445673074652561430),(1142,702623118883528763),(1143,9150621011629736509529),(1144,11437373169657520209951),(1145,1117015863091658841),(1146,10551947470165694996502),(1147,5801383230797183359292692140400662),(1148,1058460275534569670),(1150,1589806406348177440),(1151,1292568830941724704),(1152,10604044318),(1153,1035907085978312785),(1154,3449209),(1155,36573843362462369216593952),(1157,711647912471961630),(1158,8264979067335235330075),(1160,2028448957264014187371642338213922),(1161,96768768532622),(1162,118761685827727),(1165,1026940026482163865),(1166,70730204169238078947467406),(1167,26599578134303431016497166),(1169,36573843403007411857326112),(1170,36574286124865180886564896),(1171,1540340479806816278),(1172,12986944725439260139551),(1173,126454441320478),(1174,15436873824),(1175,13872496542763753201752),(1176,8486484160886587252763),(1178,1058439931279917086),(1179,8670996659067816632520),(1180,126458199416918),(1181,1058466873409683663),(1182,101167352111254),(1183,1026937277300465809),(1184,1094495670428688586),(1186,8412692695292820635790),(1187,15436562490),(1188,14020088505352482938909),(1189,10551947470165694996494),(1190,15436611648),(1191,12987016787981636935697),(1192,86441775180659589822799886),(1193,1040440377856114857),(1194,1008885485730537503),(1195,871575682010008341325995057232),(1196,127558852591791),(1197,1013423728900579470),(1199,8929206035155875651785),(1200,123616834470152191827386402),(1201,10551974489564368805902),(1202,102266998014131),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,869296443579613326),(1207,7490080713748104462364),(1208,68916704768359992030445718),(1209,1044962122311065775),(1210,19647258394216945615552526),(1211,1026926830329102489),(1212,1715924790516842528),(1213,968361891486441614),(1214,932341340871843994),(1215,7969714099905478328377),(1216,118211393175694),(1217,55314591967526261657600136),(1218,3514721),(1219,2892097),(1221,3121473),(1222,9298226495469085360330),(1223,3383643),(1224,2892123),(1225,2842939),(1226,2580767),(1227,4612172457219889520669),(1228,29319845686888028388589600),(1229,8412728729038447321295),(1230,1040449725382910154),(1231,1026938926433222798),(1232,1008893737302753358),(1233,932356186829086879),(1235,2629943),(1236,1445686270402805782),(1237,1414228693312036890),(1238,2810167),(1239,3449175),(1240,2810143),(1241,26599578080260235488083990),(1242,3383639),(1243,10551929440373620023313),(1244,2547999),(1245,1040432131183337622),(1246,9150593984536427307062),(1247,2892119),(1248,3514655),(1249,9150593972441799458873),(1251,932341891634380959),(1252,14315123807345938333762),(1253,13825720350),(1254,113262583488576),(1255,13825998912),(1256,29319845722916825407553568),(1257,1062978718233223343),(1258,932341340804694166),(1259,2580791),(1260,18136064257745605194104854),(1261,1094504467595583658),(1262,3416411),(1263,2842967),(1264,1544785255830536218),(1265,15704768542),(1266,1044962120432017583),(1267,1040432130981970062),(1268,126457662914590),(1269,128656686170142),(1270,1134992872366907451),(1271,8486340029205837258813),(1272,8929061886975671803965),(1274,8301976199304429428878),(1275,16309330130),(1276,1917031),(1277,8265118739953760731278),(1278,1917102),(1280,9298167939323382202461),(1281,138554371612844),(1282,123159598211216),(1283,127007553347726),(1284,3039547),(1285,128657491894475),(1286,3383667),(1287,3039553),(1288,968361341596418201),(1289,1116998273120780461),(1290,7933032288087505485960),(1291,37783211921949166198521888),(1292,3039543),(1293,65289669010057027776749704),(1294,1855549573910167608),(1296,19647258443769736931311642),(1297,1094477526070542490),(1298,247607957051759260403119570954),(1299,87421510336535),(1300,9298275992726473170974),(1301,13651153631026661179442),(1302,128655344148651),(1303,1116976274834137143),(1304,1445688469694529562),(1306,3121467),(1307,113810192195734),(1308,74961665682618988334882871),(1309,1058466322848465038),(1310,1589837195895308344),(1312,96216797241383),(1313,109413219557518),(1314,1058448728581857422),(1315,7084261359569871495198),(1316,13651108582383788974135),(1317,103915594293390),(1318,96218677321870),(1319,11585073225236054728730),(1320,58336906516558436010918024),(1321,9298086821201158496334),(1322,113647550331341190040584248),(1324,113813011087519),(1325,1013423728900710542),(1326,9150449786876590481433),(1327,68917073721256414755258518),(1328,972895730905194646),(1329,1013428127551529110),(1330,1094495120404332698),(1331,1040449725315760270),(1332,1026944424931451080),(1333,1058469622188753101),(1334,7084252354570109820987),(1335,14430126247),(1336,1026942225639637192),(1337,936862535503962271),(1339,113813010833550),(1340,864790646137094288),(1341,1013428127954157718),(1342,118211594543254),(1343,13872496542762007986201),(1344,136902083346496),(1346,12987016787981636993041),(1347,1026938926232289433),(1348,133605831188693),(1349,1058466322915647686),(1350,1013430326775750810),(1351,10551929440923711389721),(1352,1094498968359362743),(1353,133056142303399),(1354,2842911),(1355,127007620407462),(1356,1292566082363932698),(1357,133605831123122),(1358,16926990841650492131688462),(1360,1544788004408262688),(1361,29319698144468883111936022),(1362,27808651491856696322809878),(1365,29319698112917294823981078),(1366,29319698112917294823981070),(1367,93696068076206599713513494),(1368,10551803340134145040406),(1369,299615645461932312132019552281),(1370,68916704768358342830153928),(1371,936845490254913676),(1372,1040449725517127830),(1373,12765709902292852490266),(1374,29319845736440270149648410),(1375,13960339658),(1376,1139539913509396685),(1377,1139539913509298381),(1378,716156463458951310),(1380,1099011914909311159),(1381,1058466323519676623),(1382,932347937874485393),(1383,986376289995956366),(1384,986375740105826446),(1387,102815746965565),(1388,1292563883072307222),(1389,26599578080272879938953242),(1390,12986944725439193096224),(1391,12765561280205473407007),(1392,9150625517433354133702),(1395,2271899778577775247328590166507581),(1396,15571149026),(1397,10551929453568162258958),(1399,1585381974309830688),(1400,29319845722928921377816598),(1401,14497276114),(1402,113813010128967),(1403,8302025743848535433361),(1406,1292583126337929242),(1407,1058466873409683661),(1409,29319845686869884500393998),(1410,13356171447),(1411,136904701657257),(1412,1562802403186180128),(1415,10551929453568162258970),(1416,1860102650487038022),(1417,61357597517900201402712124),(1418,76171477315282266889027794),(1419,2515308503280075497729613917339700),(1420,824256049930616982),(1421,29319845722928921511723030),(1423,1044962122311065769),(1425,940939013525403965817992208413),(1426,87971601760401),(1427,118208238706833),(1429,10738720922),(1430,113810192195737),(1431,113810125070489),(1432,8707921672962785788108),(1433,113810125045910),(1434,113810125013019),(1435,1697892797673570336),(1436,36573843362462369485094944),(1437,121510465020114),(1438,9298217483321558556876),(1439,103916332564659),(1440,1040450275608510671),(1442,1418702609883824188),(1443,1012672734756945604285477224482),(1444,1094477526137757862),(1446,127005942538393),(1447,118761685434451),(1448,134156727500883),(1453,12765709898993713274909),(1454,103370795438902506085302294),(1456,3039579),(1457,113810192195738),(1459,544757697290793403921059741836),(1460,118211594076303),(1461,931027628072796158036596424736),(1465,14020088508101262188604),(1467,8929206035155875692742),(1468,14497275987),(1469,9187573052624927908041),(1470,13761721485134651785282),(1471,623996742166823858302160109778),(1472,1094504467595583690),(1473,114363101986891),(1474,931043344219167655751412547668),(1476,1044962121573015718),(1477,1139544311555596466),(1479,87421711761553),(1480,986376289995956369),(1481,62871706699349633019265160),(1482,127008023134391),(1483,133605361385687),(1484,37783211944482009621430304),(1485,12987052816778589241376),(1486,127558852591799),(1487,222108194242599),(1488,113808983597127),(1489,127008761258150),(1490,73450951463264434129682638),(1491,127008090284182),(1492,1089973926376063130),(1494,8929282601297611768013),(1495,1540347076943732806),(1497,1026942225773822109),(1498,118761685827743),(1499,37782916796570231252451357),(1500,1089973376687325334),(1501,1089998115900416159),(1503,1121521666105204940),(1504,127008090284215),(1505,1121521666105114777),(1506,8929215044004330766538),(1507,11806479192865622130720),(1508,11806479192865622065184),(1509,29319698144468883111927833),(1510,114363102445713),(1511,65288783422205408773849233),(1514,10551785325735635533849),(1515,1026942225304133832),(1516,1094478076094898330),(1517,1121529911972421813),(1518,53199119357155448965939336),(1521,127007553347729),(1522,129207314809039),(1524,1044962122311327951),(1526,1026942225639629000),(1528,127008761307319),(1529,127558852665510),(1532,127558852665527),(1534,133055538471123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457464,get4 s2457464 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457464 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd43ff8acb087d 0x1ac3fc40a189fe 0x17ac307406b8142 0x6e00d88028143) (w 0x1194229406b80d6 0x10162758522876f 0x10fe26e844513c1 0x91227fc9bf1251)) (q (w 0x1b0c402458d802a 0x13ac38c406b80d6 0x16262c4862a8b3f 0x185e1218a2d0489) (w 0x1e6a32cc1cb0ad1 0xc4434b465f8032 0x19a6482860e8ccf 0x552035c06b0ae9))) (q (q (w 0x1a4206466b8316 0x1a4e4da8a1c8cf7 0x11ea35cc991099d 0xc02361c4d513be) (w 0xf8c1e246c784ee 0x2e12364c5990b2a 0x1ffc0df46d396fa 0x1c3e12e87ce8df3)) (q (w 0x263238ec009010d 0xdda39ccb810a7a 0x14f42f98ae90756 0x9dc2fe85e08be7) (w 0x1ee60e5823c8bfb 0x4ec09e822f0091 0xb9c17486f8845f 0x1f6e1c183768faf)))) (q (q (q (w 0x10223f0c1790eed 0x2f323f1c38d00b6 0x28c41a447eb871a 0x23ee147833e8fef) (w 0x123a484c9a90695 0x119c5eb490f97fa 0xe8448bc4e309c2 0x177c149827a8743)) (q (w 0x282c20649198bce 0x1032499c9a31243 0x29f44d1894392e2 0xe2c4fd495d871a) (w 0x262622885e692e3 0x11442ef82930bcd 0xa4c13d85e68527 0x75415b429388a2))) (q (q (w 0x1a4064895c8bbf 0x2426161890892bb 0x263618781770691 0xe3453e8465091d) (w 0x16643108592934b 0x26a61d5856a8c43 0x102a4e2c38b0ad9 0x16621d0c40f0742)) (q (w 0x9b42e949df8786 0x27ce13682a293c3 0x15342a78be9113d 0x299c4a18ab893ff) (w 0x120c4a249438716 0xe2c2b54a0b88ca 0xeac1d2848e943b 0x28b611885ae943f))))) (q (q (q (q (w 0x28ce006800f0ad9 0x231a2bfca1f0afd 0x4c2b64a3f884a 0x29d654b843a94af) (w 0xada53ec4111705 0x119c22a4a83818e 0x2a7e0328a0688ab 0x2a9e12282ff0571)) (q (w 0x10601f80411449 0x2aa62ca83e30b31 0x1e22563c0b908f9 0x11c0474ad3863a) (w 0x1e7c0b6873e95ab 0x3dc3c14ae39062 0x1e42572c8110f46 0x2bb641087b101ee))) (q (q (w 0x2a7257cc4f90a49 0x28b41824afb8172 0x20f2516caa90b2a 0x6fa580c74d04ba) (w 0x9540df4b0b9156 0x206c0df4b0d84b2 0x2ec03181569037 0x2c864c2870a963b)) (q (w 0x2ca6120800d0479 0x1eac0df4b43840a 0x2d4e41a81be9697 0xa662f08a9b0531) (w 0x15b25aac38f002d 0x14f42b44b578a7a 0x2d7e14a830096b3 0x2d960f881ed0479)))) (q (q (q (w 0x9f20c6c18d1649 0x119c2294b6d8656 0x9601280ea96df 0x2dc612282070c2d) (w 0x5625bac5a70b29 0x292c1824b7d80c6 0xa345af4a4b840a 0x1064212886296bf)) (q (w 0x13ac27687969703 0x2e160e982449707 0x2aca223c0fb088d 0xa3415c4ab3884a) (w 0x2ace0bf8ab2970f 0x2df25c6c645102d 0x74c15c4bab8192 0x1e1c27c888c9763))) (q (q (w 0x294c4324b839706 0x1b5e36b811a94a7 0x55a364c20b0d91 0x17a45a84bbd8022) (w 0x2f4605a8aa296a3 0x2ba62a6854f15d1 0x202a500cb831401 0x75c1214bd38c7e)) (q (w 0x135a5efca3317af 0x16411d4be18392 0x2f9e12d81c90477 0x2fae218843306ed) (w 0x10e2489c00b1225 0x149a21bc43706d6 0xa40754439882e 0x2fd608684de97df)))))) (q (q (q (q (q (w 0x1e9a5fbc3ab0b05 0xe3c4e54bfb89d6 0x14b6250852c97ff 0x1e62600c61f056d) (w 0x2ffc29e856d03ae 0x300e1e1840a97ff 0x301621780610815 0x5a1d4c3a90b05)) (q (w 0x301e03180c703a6 0x302624d84a10ecd 0x30243b9849d1131 0x21b425487628ee7) (w 0x21523b1c77310f2 0x1db23b9c761093a 0x225a43cc893093a 0xaca604c771093a))) (q (q (w 0xcbc5a54c0b84fe 0x2ffc3d94c0d8662 0x46c04c85d4981f 0x7bc1214099888a) (w 0x5745ea4c1183ea 0x1a4634886ce97ab 0x1ea2367c00b02a5 0x25564aa87370306)) (q (w 0x165a609c3e5027d 0x98437c4c1583fa 0x28c0794c1784be 0x99c2f4829e9833) (w 0x47417b862d0136 0xc5c33786a50e52 0xc3c0bd89988137 0xdac1b884c69333)))) (q (q (q (w 0x1f5e16e87d6898f 0x632571c95515c5 0x3345d8418d8176 0x27de4fb8b149763) (w 0x1b2a58ac49d1795 0x5ec3ef46cb86c2 0xf462a483d08fbf 0x24ca25bc4b712bd)) (q (w 0x694067493380d2 0x198c02a495f8326 0x58c3cb4bcb8002 0x18242f04c1b9136) (w 0x2c5b44c1d9536 0x307e0e98bb896d3 0x15aa610c3c31809 0x139426f4c238026))) (q (q (w 0xe861e183a0984b 0x309e43484190ea1 0x30a639a84190f05 0x83e2c78227041d) (w 0x89e16d82d5037d 0xada615c5511661 0xecc3614c2d8016 0x1e02361c40b06f2)) (q (w 0x2e8c2c14c2f82ea 0x1842064c318ad2 0x83610685949867 0x2162541c1d31505) (w 0x192a20dc7450836 0xc5c46a4c3580ce 0x165455485ae986f 0x22be45781be9873))))) (q (q (q (q (w 0x30ee43e811b10d9 0x65c44b4c3d912e 0x31061058b28987f 0x173a14cc2790531) (w 0x14442584c43888a 0x89e2a68226988b 0x6fa623c54d037d 0x17ac4634c4984e6)) (q (w 0x13cc4444c4b9196 0x11a414f4c4d8f26 0x19c22d429f88d6 0x313e1ad8b2888b7) (w 0x47404e809f0081 0xca46244041823e 0x91204ec307060a 0x4415a409f80b2))) (q (q (w 0x46a15ac2791692 0x346164b498942 0x30e41168594985b 0x314e0ea82b298a3) (w 0x2352612c43d1849 0x2d443164c558e0a 0x1ee43cc4b5189a2 0x278c2d989350f5a)) (q (w 0x1ee21a9c3530f62 0xbc41a9479984b2 0xd4e190831f1696 0x24d63d98bff0f5d) (w 0xa9262bc20b0f31 0x2d946234c5984da 0xb8c6234c5b96be 0x1da40df4c5d85b2)))) (q (q (q (w 0x317e45181be8ed3 0xb7c16d8c471839 0x41407b878685bf 0x7040fe823c98c3) (w 0x5e40ba873298c7 0x319e024814098cb 0x31a607d81050eed 0x204a635c0f90efd)) (q (w 0x31b63ad879d0166 0x31be0b281690e89 0x6fa638c4a90a45 0xeac4694c73911e) (w 0x2fb45cb43a5874a 0x114426f8a65074a 0x2e5e05c82a691a7 0x2dd263ac0f717a9))) (q (q (w 0x186c56442098412 0x59c1a3461b8532 0x16441204ac98586 0x31de1f785ae96eb) (w 0x145a5adca9516b5 0x31e609e8139008e 0x1eb24f0c44513c1 0x8f263dc76b02ce)) (q (w 0x134a155c3010556 0x8b4045436986d2 0x61458e4c7d8466 0xc6618c8b4698ff) (w 0x2d1e1058c511651 0x320627b84f50d89 0x2b72641c1fd1871 0x30415b4add894a))))))) (q (q (q (q (q (q (w 0x321e0ee81c4990b 0x177a368c1d70da1 0x7d40fb8c899226 0x322e4b981d51862) (w 0x32362b48c111861 0x323e16382bf0ca9 0xbea648c5b110e5 0x1740aa4c9383fa)) (q (w 0x325e1678b3c992b 0x326632686890389 0x149a26bc1d709ad 0x19c1214c9b89d6) (w 0x174264fc1d7193b 0x8742074b219642 0x2154033838f1943 0x1f6449c8c910b6a))) (q (q (w 0x143628686b08fb3 0x25a42ac0670c2d 0x90a04bc1d50576 0x3246033893983a6) (w 0x21d249ccc2d1271 0x40432447d98fb2 0x32961df85969947 0x114a653c0f513a9)) (q (w 0x2d4254dc5e71536 0x90a5a8c72913ba 0x109c3954ca9809a 0x326e2128c9a8e57) (w 0x1aea655c1c10d29 0xb423180910732 0x1494293862d07ae 0x47c08e8147028a)))) (q (q (q (w 0x19c44e089850e4e 0x13e417b86a90cea 0x1a72016c31701ee 0xf72048c10509d6) (w 0x11742fc411d89da 0x1176344864c87af 0x293a231c6fd0365 0x328a2fcc6af0cea)) (q (w 0x2dc32446bb81fa 0x32b64c78aba9947 0x1752657c6850365 0x1c4c0d985d107ae) (w 0x193432a868507af 0xf5e37e83d68cab 0x26ac275810516a1 0x8b42cb49ab820a))) (q (q (w 0x7dc58f4b518442 0x185423085f6963f 0xa5415944618c22 0x27e445a45f7851e) (w 0x16e443249f98c62 0xb143be4cb19182 0x32d622285d29967 0x149c24d841910cd)) (q (w 0xd8c24044198a4a 0x90c01c4cb786be 0x91c02681c11973 0xb04126834a9977) (w 0x1ec45ff892a997b 0x2b645874cbf93c6 0x13ac3164ad98172 0x3be24980ee9983))))) (q (q (q (q (w 0x27a64f58bff13d1 0x1bc204fc20b013d 0x19c12249eb8382 0x330e2d8888697ff) (w 0x1064292849b0e9d 0x16e42d888628833 0x1e546148b9a998b 0x23446138b9a9853)) (q (w 0x106620c8c2909f2 0x2e043a084170e95 0x15ee2bd856a9703 0x902613c4eb0dad) (w 0x1f943ac4c2984ae 0x29743ae47e5945e 0x71c1214a5d945e 0x169465241c784b6))) (q (q (w 0xcac1938c72994b 0x33264d88aea998f 0x332e3a782c50e75 0x302a5fdcbfb0f6d) (w 0x151c3074c0b839e 0x2e43fc4ccd8a96 0xf54573486b90d6 0x2d521eac6290c5a)) (q (w 0x74060805b03b2 0x2d56022813e95cf 0x27f2667c0270109 0x1fba668c8e50a7a) (w 0x11c09d4cd3820a 0x335e05180e899ab 0x1cd25e7c2e1179d 0x185266cc17b0306)))) (q (q (q (w 0x53a66dc2c50936 0x2820a7c0bb00ae 0x28643288670936 0x219a659ccb30f29) (w 0x3ca66ec7f5058a 0x11142ea4cdf814a 0x213c4884ce184da 0x2212488c7c9114a)) (q (w 0x3c2671c8c509d6 0x58c3c04ce585de 0x33a6276878099cf 0x1dfa675c221037d) (w 0x5b439a4ced82c6 0x440754cef82c6 0x306e60d87b699e3 0x1f8667787e10e6d))) (q (q (w 0x1e22677c1631561 0x60441d4cf382be 0x5a43ae4cf58ede 0x6043aa4cf782de) (w 0x58c3a94cf982de 0x5d43bb4cfb82d2 0x6fa67dccfb0eaa 0x12a44334cfd914e)) (q (w 0x22040df4cff8ec2 0x340625488249103 0x31943a9817f0e69 0x3406680875a98cb) (w 0x340e46584f90f21 0x21ee3ba849d10f5 0x34160b6817f0ea9 0x341439b81690e65)))))) (q (q (q (q (q (w 0x1d840ba87829a0f 0x1da40ba878a9a13 0x11cc0534d0b837e 0x22ba053c139027e) (w 0x97c1ae48af8c86 0xcbc5854d0d833e 0x34461e186209a1f 0x344e198832f1101)) (q (w 0x345608d89b111e9 0x231a68bc00b04d5 0x309e4658887184e 0x2232686c3311a19) (w 0x123a68cc827020a 0xdc42644d1b95c2 0xb7e16a82de8993 0x346e1c589ff1a35))) (q (q (w 0x30c268ec3a90819 0x155468d4d1f8022 0x302e0dd8c0a9a37 0xd722b3c54f0acd) (w 0x123a0cfc323033e 0xe2c4a24d218716 0x188c29f82989a47 0x2ac447a87868c47)) (q (w 0x73c0fa85689a4b 0x15a63c581be839f 0x349e191819b06b9 0x34a63b7849d10e9) (w 0x34ae39a84250f21 0x34b6208840d1701 0x204a439c87910e5 0x1e1243cc75b093a)))) (q (q (q (w 0x31f2697c753093a 0x16ae2d685ab07d2 0x31da2d6c0c71649 0x153c46942338466) (w 0x31de44f8b0c91a7 0xb225ec5490979 0x6c4134402d82c6 0x9a666686d28363)) (q (w 0x21a2020c1710081 0x3c48740a18142 0x13b439a46d396d2 0x86417a490f8e86) (w 0x31f60598ab096d3 0x1e5a698c0c7146d 0xcbc1ae4d3381f6 0x32de65b88449a6b))) (q (q (w 0x34de3c680fb1105 0x205a69cc1d51861 0x218a69dc8130936 0x235e46b88b70b76) (w 0x34f643884a10ed5 0x20541be82f31021 0x1c5c4da811b08fe 0x31b425085eb125e)) (q (w 0x209c4118821103a 0x1504412875b1026 0xc841058c3886fb 0x23142db88bc9027) (w 0x23042db88b8925f 0x22442dd885898db 0x35062dd88689a7f 0x1ea26a1c5b319f9))))) (q (q (q (q (w 0x1f863f0874519e6 0x2072679c4eb0a49 0x22126a2c81f0b6e 0x1e226a3c8830b6e) (w 0x12c45794d4982ba 0x347a535c45114d6 0x2fa44e28d1b03de 0x2fa607b82f683df)) (q (w 0x9646444d1b862e 0x16d442c4d1f85b6 0x2d3e2498b4e9a97 0x217a61bc4f3186d) (w 0x350445e485f8b72 0x353649587b09a83 0x220c0a4804d1475 0x1bdc08283790cca))) (q (q (w 0x2cc4a78aab162a 0x1eb444887471206 0x235c2d988710ed6 0x21d424d889490e3) (w 0x34ec4124b159192 0x31a463087a69a77 0x35460b68a849a9f 0x24e26a9c26106b9)) (q (w 0xd721acc35b06b2 0x27e4409820b18a2 0x18fc01c854106b2 0x204e10281be86b3) (w 0xd641ab8c4113f1 0x188c16f43598072 0x18fc13c82b5069e 0x9cc58642df86b2)))) (q (q (q (w 0x9ce0ea82b31912 0xd3c11382050555 0x322c2a6827306ae 0x1cca139c03905be) (w 0x309a155c1691a0a 0xaac46b887105e6 0x3534060837d0ec6 0x191405589f9018e)) (q (w 0x9cc31f803904ba 0x27e2155c7d90a82 0x95415b82351872 0xaac2a0863f0072) (w 0x8d406682b68557 0xaac2a089f918a2 0x31da155c0390c7e 0x96412a82751a86))) (q (q (w 0xb7c0e982b285bf 0xe449c80390556 0xb7e2d888c28557 0xaae32282ab1259) (w 0xbce13785b51895 0xbcc1a7c5b51191 0x102c37789050142 0x34b4294856f0752)) (q (w 0x1d8c3ec89e5043a 0x30b406680131a0e 0x191431f8bbb169a 0x150c12e8d1f04e6) (w 0x177c2a68b0d04ea 0x75464582b31912 0x3282050c2ab0072 0x16d442c8c2d0026)))))))) (q (q (q (q (q (q (q (w 0x9d42a180a1112a 0x322c644854d161a 0xaac0ea85df0566 0x235a050c0390c8a) (w 0xd5c0e9824300ce 0x248a139c0a10072 0x17742b78b950ec6 0xae46838b8113ca)) (q (w 0x1640318067001e 0xb7415d86451226 0x89c10385430486 0x34e41ab81d5047a) (w 0x28416d803904e6 0xb7616f88c88557 0x8f411382070556 0xe413981d51a72))) (q (q (w 0x89e05082db06ae 0x81c155c5b11125 0x31cc13981d5047a 0xd5c16d8227112a) (w 0x191401c80a105aa 0x33dc67c879e8143 0x9ce0bf873e844f 0x226046812f0111)) (q (w 0x4be40681810eb5 0xb563e3884d07a1 0x330216dc05d1589 0x2c6a179c4eb12f2) (w 0x138c270843d09ca 0x9ce139875c86b3 0x124c24d848d0fb1 0xf46673879e86fb)))) (q (q (q (w 0x178a311c43d06f9 0x24145b54871889a 0x248e37b86ef0d6e 0x14a42e385c3120d) (w 0x33a441749079246 0x5ec0b787769247 0x5bc3d143d187a2 0x142c26f49399056)) (q (w 0x20dc0b787ac92f3 0x992562c5b313cb 0x2dae5268b1b96a2 0x309e41b85b71071) (w 0x1d8261cc2410071 0x17ac5cc4c778b76 0x217e42f88b49733 0x339e42084f90f01))) (q (q (w 0x21825ccc3171731 0x217e42f85b70b76 0x33a60c181810e65 0x145a682c16f16a5) (w 0x5e439f4d1f9512 0x20d266cccd90f02 0x22ea6a1c7ab02de 0x16dc4614d558b76)) (q (w 0x35566aa88669aaf 0x2a2a6acc18b02ad 0x26326adc3c3122e 0x74c42a498d9462) (w 0x28c60b3876090ab 0x297a438c5ff10e1 0x297e213842b089a 0x2b826aec46b01d5))))) (q (q (q (q (w 0x112c21545678ace 0x2c7e58f8c0a95c3 0x293a504ca09149d 0x167416a4c0b81ea) (w 0x16760bb873285ab 0x1cd26afc4a10ec1 0x1d4a6b0c17302fa 0xe345da459d8b3a)) (q (w 0x358e0e089f2976b 0x2cca6b2c8a706ed 0xa5c0544d678192 0x164a6b4c0eb01e2) (w 0x35842ce4d6b87d2 0x297652e87f08b3b 0x22fa699cd331119 0x24526b0ccc50b6a))) (q (q (w 0x58439a4915801e 0x4142684d6d82d6 0x2a5647a8a951adf 0x341c3b38c6f0f51) (w 0x24e649c885898df 0x341e449816f1071 0x1d226b8c16f105d 0x35c43d34d738306)) (q (w 0x341e68387ae9ae3 0x35d63d381610f0d 0x1e043ae815d0f3d 0x35e60b387529aef) (w 0x35ee41c81810ed9 0x14f41f68a890a35 0x2c4475451b974a 0x15346154ac99592)))) (q (q (q (w 0x30ae6b988928a9b 0x33a43b3817d0e89 0x174064815699d3 0x35f62dd88369ae7) (w 0x347a6bfcd7110f9 0x347e5d2853d07da 0x21826becd7d1055 0x360e6628d819ac2)) (q (w 0x27dc392843d1625 0x2e9429e859b1512 0xc44544c4e511ae 0xc4441d4b139056) (w 0x360c5898a890b6a 0x2c4e68f88d69513 0x360c58986451511 0x221c2da88569513))) (q (q (w 0xa12544ca891627 0x2dec28d8d1f0aa2 0x235c5448d83174a 0x26ae35289aa9513) (w 0x24543984b7b8cee 0x232c2da88688e63 0x232a544ca891a3f 0x2c2456f4d858b6a)) (q (w 0x5846bc4b0982de 0x361e63f80389af3 0x1d026c4cb1d0071 0x362e41587a302d6) (w 0x224a6c6c389150d 0x5843d44d7b9af6 0x363e1e888310f12 0x360c46b86371749)))))) (q (q (q (q (q (w 0x9cc4184a899512 0x259460c427399d2 0x31a417b4c1984f6 0x21742dc88a29b23) (w 0x228e476883a90bb 0x1dda476cd4b1129 0x35dc6bc875502e6 0x360c28d88d69a97)) (q (w 0x204e13b88128a37 0xc0a6bbc913174d 0x2842181c3051026 0xe444ac48138212) (w 0x364e1948c469423 0x15b22bdc1cb0af5 0x2eaa6cac39103ae 0xba46934d978212))) (q (q (w 0x20442da88209b33 0x2ca2544ca891b37 0x17743644d9d848e 0x367e105830115e6) (w 0x28b418385dd15e5 0x15342588d9f025a 0x360c105851b0a22 0xfb41f089d2825b)) (q (w 0x146e2338b3a87db 0x360c09683ed0a2e 0xe2096c0391512 0x18f409643ed87da) (w 0x1ddc0bb87368a2f 0x28b66ce834a8a9b 0x2cee3c8817b1129 0x2a2428d83ed0a31)))) (q (q (q (w 0x1ed21f6c5171b06 0x1e6a28bc89902de 0x99228cc7fb02de 0x884091812b010e) (w 0x24546bb8303048a 0x2a5c1d5857d075e 0x144c01c81d71422 0x18dc5d2832d10ba)) (q (w 0x217c1f68a89025a 0xf144e980388257 0xfb454485150256 0x4b431f812d0c6e) (w 0x4b66b6854c8257 0x230a181ca5310cd 0x1bd21f6c8670b72 0x235228acc37146a))) (q (q (w 0x2c0a28dc2f7146a 0x149a1fac3ff07ea 0x1994375814707f6 0xfd426986e5131e) (w 0xaec1338a2087eb 0x15360ea85df0572 0x15f6157800b0489 0x51231bc00b1709)) (q (w 0x62c3c0485d8cca 0x28d64d884809443 0x294e3c683171039 0x1e3211fc23f0071) (w 0x1dac40e87ad0d5a 0x2a264c983dc8d5b 0x2c0e33b89dd09a1 0x2e160a288f518d5))))) (q (q (q (q (w 0x1b4a5d2c3bd1339 0x190444b46d38016 0x1e4c5688888986f 0x1fa2568c4f909d6) (w 0x23a45e34c6b80c6 0x322401c4d6d9296 0xd241a382bb048e 0x35de12b84d69913)) (q (w 0x51a2f8c0cd0be1 0x43404e4d9d81ee 0x3540498144813b 0x6343a64093815a) (w 0x1ecc0c087710306 0x18fc4674d9f82de 0x1dc40bf874d15a2 0xecc65686ea95a3))) (q (q (w 0x2f8c208840f18e2 0x16d443285b31172 0x31c432188cc98e3 0x1dc4463863f119e) (w 0x55456780f51112 0x4a45288b0a98e3 0x1fa2528c331065e 0x2b446384cad84ba)) (q (w 0x20f40ad80570026 0x1dc40bf874d1b3e 0x9043f44ad18176 0x5d405d877098e3) (w 0x2c2a568cad10f26 0x28c0428d0d04c2 0x2c2a06cc0d901b6 0x9840798da185ce)))) (q (q (q (w 0x2140a088db04be 0x368e45580d9010e 0x10346d2c5b510c9 0x36826d3c07b118e) (w 0x369c1ae8da185d2 0x4c5288da3008a 0x1dc441e800b000a 0x6c2528c7930e9a)) (q (w 0x134c31780350432 0x1ca40a582f705f2 0x1bb4332865d131e 0x13ac29186f70dd6) (w 0x119426f8889020a 0x124c5e183a7098a 0x201c046841101e6 0x22ac06080050186))) (q (q (w 0x2ac28e88511152 0x4dc58588cf03b6 0xc241978131066a 0x11c0cf835d1046) (w 0x1ecc65680451b42 0x98466740358f26 0x4e4198832f1616 0x2c3c9803501b2)) (q (w 0x58c3b8874d14a2 0x2b443d9816902da 0xd66cf883d02b6 0xddc463842d1b49) (w 0x11cc06f808f07ce 0xcc4686813f0272 0x366455825f008a 0xddc46384291b49))))))) (q (q (q (q (q (q (w 0x9c078808f074e 0x2940518b0b04c2 0x52e06c8da11156 0x3a409c80271a1d) (w 0x52e06c8da10296 0x4c40cfcd531615 0x2c2a0edcda10146 0x3a401380771a6a)) (q (w 0x3646d0814b03b6 0x5b40b1874d0f26 0x20f40ad81530f66 0x3a206cc0351b3e) (w 0x4a4092835d00ee 0x52e2058da480ef 0x504038808117da 0xa4585832f06ba))) (q (q (w 0x22ac07480ed004e 0x67a038cda1118e 0x1dc03881270146 0x1643f440719b42) (w 0x67e06f808500ef 0x76e07588db011d 0x16c401c82071181 0x1ce12f807318e2)) (q (w 0x22c291c0610fd1 0x76c2da886500e6 0x3434463819f0282 0x1c412f80450662) (w 0x58c3a687931156 0x367c41e815b02da 0x55a038c0d9006a 0xb6c3f4407398d6)))) (q (q (q (w 0x1c403987b281b3 0x1d32038c03502b6 0x5a40bf87b3164a 0x56c01a80710ee2) (w 0x1c603d8140806b 0x1ce01a8645112d 0x165a0cfcb1d0fd1 0x2cb46d241db87d2)) (q (w 0x5ac0cf87b285b7 0x20f40ad819f8e9a 0x2ec06c4a5180e6 0xb6e0ad82da81b3) (w 0x10341c185b31171 0xd444b88ab050a 0x5843c9852b0a46 0x1cc41e82db0f66))) (q (q (w 0x369401a889714a2 0xefc6d242db918e 0x130446385b11182 0x1eca291c3f11156) (w 0x11c3c9816101b2 0x22ac2608073107a 0x13042918035112e 0x22ac16d815b0a6e)) (q (w 0x52a06cc035112e 0x3641f188c700ee 0x56c16d85370982 0x1de01a88971156) (w 0x50206ccda5118d 0x52e2d782330462 0x225c03b842f01b1 0x3840474077806a))))) (q (q (q (q (w 0x1dc0cf42db8276 0x1de039883d02b6 0x219445c842f153d 0x1d3446385b50b66) (w 0x1dc40b387b302fa 0x225c039883d00ee 0xb5c5854035806a 0x1de1058a4c80e7)) (q (w 0x67e1d383a31515 0x20fa1f1c99109a5 0x148e250849d1502 0x56c0bc85ad0e7d) (w 0x26464da847c8a57 0x2882528c921081d 0x2886275883109e6 0x29fa540c1d50ad9))) (q (q (w 0x8f401c4a8b8bd6 0x2b4622284d4953f 0xe2504ca0913c1 0x19ec01c4b258416) (w 0x31ae034803897db 0x9f2638c3e10789 0x9b44104cad96be 0x34360ea8038999f)) (q (w 0x1fc2687c2450071 0xbe269ac75d016a 0x297210cc21f0432 0x1bc401c421f8fca) (w 0x354e22284d094bb 0x2e166928b851029 0x34962c983df1661 0x28b2564c1671591)))) (q (q (q (w 0x33744154d9f8416 0x1284059847c99bb 0xeec34882029b43 0x85401d83cf0407) (w 0xbec17b8d6f09aa 0x1c34385865d0dc6 0x235a1ddc1050baa 0x30a2348cd830a7a)) (q (w 0x5843c14c29840e 0x2f5607c8bd49b47 0x138a6d3cd9f0071 0x144466a4da98786) (w 0x8c06089828a23 0x335600580ea9307 0x2ca247fc8ff028d 0x1f6a6d5c20504aa))) (q (q (w 0x24fc205840d077a 0x36b621285268fb7 0x2ffa6d7c4ed09a5 0x7942bb4db183ae) (w 0x119c26c845283cb 0x18bc2c384d289b3 0x28f651e8af88aef 0x2b1c62c860d13c1)) (q (w 0x26bc37286a10172 0x1b8622286e10e12 0x20ba563c0c704d5 0x36ce1d983c309a6) (w 0x296c6dac01504d5 0x31c0ac8157022a 0x27d42054db78786 0x31c0ac49f59b6e)))))) (q (q (q (q (q (w 0xbe42cd8c149b6f 0x20322cdc3171292 0x1974394859b1b6a 0x56c29386f70dda) (w 0x103c20880c702ae 0x10322cdc0f50816 0x2b1c00a852b15de 0x166c6d9898f0dd6)) (q (w 0x339c6db80f50f02 0x45442089f51062 0x339c6db859b0786 0x21043c089f51062) (w 0x166e5ff80388a57 0xae413382fb03fa 0x263c6d9840f002a 0x149437b86eb0cba))) (q (q (w 0x2884418875d093a 0x20b40ad818b030a 0x20bc063899f02ae 0x3d4084810b101a) (w 0x21042958db7106a 0x125424c86c48a57 0x288624e852893eb 0x127429489bf0235)) (q (w 0x2636187898c8237 0x2892563c0fb1b5d 0x3540f1821b050e 0x24e06b834b0126) (w 0x78e20f84231391 0x28210dc1610e05 0x28cc4f340a18c86 0xb5c1708cfc850f)))) (q (q (q (w 0x24e0498346883f 0xda2211c8eb068d 0xe1414243698622 0x2bbe2d9888291d7) (w 0x305603080090819 0x1e3a673cd75105d 0xf9438e4cfd8b62 0x130429b4d758982)) (q (w 0x1c76023871c9b5f 0x1842068d751809 0x30540434d75885e 0x30561f080610096) (w 0x231a355c6ab1009 0x30526d9c8b90b66 0x30146ba853711d6 0x95c2178061081a))) (q (q (w 0x2b7c3bf48eb8072 0x1e5256fc7770f0e 0x208260ac83f02c2 0x20c26bac887020a) (w 0x1f9c01c4cf799ee 0x1ca42c482f49b6b 0x2d6c5ea45898d4a 0x2f564ca8d1a96b7)) (q (w 0x316268dc26d18ea 0x269c5e349ad935a 0x2d408d4db798b2 0x205440b875b1046) (w 0x36ee1d3843a9b73 0x21da6dec40108fd 0x2ac0268dbf9286 0x2ac05c8dbe9b83))))) (q (q (q (q (w 0xf7c5c94dbf9156 0x2fbe0cc8bee9727 0x29c26e1c3c311bd 0x3b607480ed075a) (w 0x32e2038c08300e1 0x154431c43ad848e 0x69404745518aa6 0x22440b4876a8aa7)) (q (w 0x59c67b4a718f5a 0x89c3b387a919ef 0xd244c58cc09b8b 0x150c2b689f89317) (w 0xabc13c80390de2 0xab600982ad185a 0x76a025c3e50095 0x14c44fd41db87be))) (q (q (w 0x34a444a42af881a 0x14c65fd87a887cb 0x223a569cad31061 0x106c44a4d299a86) (w 0xfac204441b9702 0x2e0610585948813 0x350e1f284170ee5 0x21f463e89951b21)) (q (w 0x1d9c43687890f52 0x2d423f486d902e 0x313a6e3c49d1b23 0x15e449b4c4f8416) (w 0xf7c20649378856 0x2f545584dc9881e 0x372e12e803897ab 0x17366b785cd1981)))) (q (q (q (w 0x1a944ee872905ee 0x13ac4a581050cee 0xab615682b69983 0x2b8a6e6c9130071) (w 0x9aa6e7c15b1a62 0xe2135c0150026 0x187c2c14dd183a6 0x254e4a9856b152e)) (q (w 0x186c26d863517b1 0xf1c29f8a910bc2 0x191a548c2b504f2 0x44c196832918ba) (w 0x2a6c2c8871b060e 0x103c4a98a911476 0x31c005840d1b92 0xad413c8011019a))) (q (q (w 0x374415c4bd984d6 0x44a5eccbd904f2 0xae451b81cd1b26 0x18dc01c4c5d84f2) (w 0x1c6c1838b5f18ba 0x9ac13c8a3b0b22 0x7644a94c5d856a 0x103c29a8c5d1522)) (q (w 0x9ac13c840d1b92 0xad45ec863d0c36 0x9e60068d1684d7 0x374413c8a5d1b05) (w 0x9ae050827904d6 0x1a1a30dca310f45 0x6f45b64687988e 0x28c60eb8ba292a7))))))))) (q (q (q (q (q (q (q (q (w 0xaca548c49b0a49 0xb8415842ad855a 0xab25b6c0c1039a 0xe2171c1cd05c6) (w 0x1a1c0df4bd980ce 0x26464c886ae8d0f 0x317613082e906b9 0x1e043cf815f0e7d)) (q (w 0xfcc6b0415f825a 0x33de0688cf69a2f 0x31f20d2c1a518b9 0x684288415d82ba) (w 0x31761b58d8c8a23 0x1a02475c1a711d5 0x151c0f24681835e 0x151e17f857c83cb))) (q (q (w 0x2df21b7c36f18b9 0x271c01c457d8176 0xcac1938c46938f 0x7d40338d1c864f) (w 0xcae1c78959193e 0x32a2523ca470f35 0x124c52a4b7d848e 0xe2c691837e94ab)) (q (w 0x102a62ec9c51466 0xf7204ac8df012a 0x111451543dd888a 0x2886510875c98fb) (w 0x127443d84eb0ec9 0x32a623c85290a4e 0x1d9a097c12f102d 0x254268eccfb1a92)))) (q (q (q (w 0x9024a8c31116f6 0x2c43fc4b7b98a2 0xb4c4124d238eca 0x7d43dc4d498eb6) (w 0x1fb43cf46598cb2 0x1ee63d3879d0f6e 0x2ca232dc65b0d51 0x7ac58c4d61840e)) (q (w 0x145e28b883e9633 0x2322523ca470f69 0x3636402883b058a 0x2f1a304c46f0c11) (w 0xc445644d93858a 0x1ec412887369593 0x21a23dcc7b90f3e 0xc744134dd389d6))) (q (q (w 0x185a18ec9ed0efe 0x45c09e4dd583ae 0x215e6e988569baf 0x138a6e9c1870b59) (w 0xc222ac4e108aa 0x16c441d40318622 0x185c0eb8c2689c7 0x376e27188389bb3)) (q (w 0x1a46ec4ddd9b52 0x149a6eccddd021e 0x20c418b81fd0d46 0x13944cd8841048a) (w 0x237c2838411002a 0xf0c6018a3b1276 0x1a441a815b1bb2 0x1e04087880d01ea))))) (q (q (q (q (w 0x185a351cddd0216 0x28dc00880131476 0x1a46ee810f0d46 0x4c51d8dda8d47) (w 0x253246fc06913aa 0x136c207899b871e 0x1a8e46f80690d46 0x9b426a899305f5)) (q (w 0x15b44a648df888a 0x268c00882450b22 0x55c009806902ae 0x99c4dd4dd980d2) (w 0x377e00a86f09bbb 0x9925b5c06916d5 0x20c5b582071632 0x2dae050806902ae))) (q (q (w 0x27bc45e863f106d 0x1bdc32e82f914a6 0x232a529c8910a52 0x1a45214de18c7e) (w 0x7c405480ee9bc7 0x6ac5028a530376 0x251c1ad853504ca 0x3d4041841102b6)) (q (w 0x7f45b88009146e 0x377c6f18015048a 0x235c4fc801300d2 0x3be50284528153) (w 0x2f42529c10b0316 0x63c44a876f07ca 0x1d2c4c6883b032e 0x2a42d988050f22)))) (q (q (q (w 0x20c5b587d914a6 0xde407a84110806 0x377c4a38de3048e 0x28dc0ad838d13f2) (w 0x5412281fd0026 0x22f2054c8d700d2 0x263646584038b66 0x11a44a68639059a)) (q (w 0x114c10781890242 0x2a4601840b022a 0x56c26c824503fa 0x4c51b838d002a) (w 0x1a44fc8ddf128e 0x235c6f1824701ea 0xabc2478a528153 0x2a6a157c157030e))) (q (q (w 0x2a6a234cc67167e 0x96c03881bf051e 0xdd4235859108d2 0x1164229824516e2) (w 0x31c489814d09b2 0x45415780c90022 0x28ec33d89a31b92 0x235c03489f90152)) (q (w 0x3744be40a991ca 0x313446740dd93aa 0x20c40bb8744829b 0x20aa0bbccd90f12) (w 0x2e12157c83b082e 0x32021bac47d1362 0x10562928529082a 0xbd401b82130d01)))))) (q (q (q (q (q (w 0xb4c3da446985ee 0x96c5a544d98eaa 0x75c49549b184ae 0x24ae4f187b1013e) (w 0x2f72529c1d70489 0x264c5274bd1803a 0x14561368514989b 0xe2296c4450a59)) (q (w 0xb9c1ae4b819702 0x20842d8881e99b3 0x3c414b80ea9bc7 0x3e4634877e852f) (w 0x31a6277803881f3 0x3e663080f91029 0x20aa581cb030289 0xe2630c783061e))) (q (q (w 0x5ac39d4de58c2e 0x5ac3a14de78fe2 0x334c3fc4de9905e 0x37ae2d9878c99a7) (w 0x37b63d881610f21 0x37be3da84a10ea9 0xb4c3be80a10f01 0x186c4154df18592)) (q (w 0x37ce1728b4c8c37 0x24a26fac34f10cd 0x19e44d7847f07ee 0x1d4a494c8e70dd6) (w 0x2abc23e4df19be2 0x1232557c9b50d32 0x1d726fbc44d095e 0x5ee3a9876702f6)))) (q (q (q (w 0x36b26fcc1730f11 0x545284dfb89ca 0x37fe03482451bfb 0x2b2e565819f06ed) (w 0x27ae02689eb1019 0x1a844b188f5054e 0x170c30a4e018cca 0x380437b87210a52)) (q (w 0x1d7441f87f1043e 0x20fc254883b0072 0x1fc4058851d19ee 0x31644f54e018eba) (w 0x19943508963054e 0x16c39f49eb8162 0x20ec157894f1806 0x27ac37b85290822))) (q (q (w 0x20fc2548e01105e 0x147467b821f0fe2 0xbe2157c0390eba 0x17401c494f968a) (w 0x2d16030803893d7 0x1ec2363c31f0d8d 0x33de41d874b02d6 0x1e6a642c2e51909)) (q (w 0x1b846b74de79bce 0xe844174e01888a 0x38162f589e09c07 0x35f2703c9590071) (w 0x746784e0989ae 0xa6e14d813e99e3 0x1b3e08586cf159d 0xe84567c5b11071))))) (q (q (q (q (w 0x46c555882f01ea 0x3043ae8dc5093a 0x20c40a188350156 0x27c5dc411b8142) (w 0x253401c883903b2 0x10bc41d811b0b62 0x20f402d840d0822 0x284416899b0142)) (q (w 0x1a8e35180388237 0x1a8c4178923087d 0x127407a883d06f2 0x10fe416818d0eba) (w 0x103403f8c070071 0x2ccc0ca8831087e 0x1e7c0638d311ba6 0x1fe050805b0236))) (q (q (w 0x2840ad8d311b89 0x10fe503894c8237 0x28402d8831085e 0x6340ad8a208d47) (w 0x1892491c0a11a62 0x126c41f82e50bf6 0x138a4cdc0a10926 0x2b9c4a644e38142)) (q (w 0x14740508dc51443 0x14ec2c0899a980f 0x284291875d15ce 0x248c60385288a47) (w 0x2cb460345238a46 0x14ee28e815b0236 0x4541e1844f0a0d 0x31c6e9852b1666)))) (q (q (q (w 0x9ac050805b106a 0x1606510875c8a57 0x1e7c406878102ba 0x2a3c2c0415d8142) (w 0x284406882f020a 0x248e5d9893a8b03 0x1e7c0ae8581089e 0x1bdc332853b0a56)) (q (w 0x24fc27188390a46 0x9ac41a8411085a 0x20b4351843f0142 0x1fe03f80a100b6) (w 0xe8422789230221 0x41426a415d86da 0x138e42a8038887f 0x4143cf80c71665))) (q (q (w 0x18e2291c0a101ea 0x1114420883d007a 0x20ea01ec4d51576 0xf44c786eb150a) (w 0x48c3ae8831093a 0x4540c281210316 0x31c69889d502b6 0x163c1d985850e7e)) (q (w 0x20bc29181d317fe 0xf6050880d0786 0x2db415882d719d5 0xbec3ae82670182) (w 0x20d4332865d136e 0x2532090c1fd0142 0x179c13a81bf039e 0x135421e8445107a))))))) (q (q (q (q (q (q (w 0xf43cf81210dca 0xf0c2c8882f0a46 0x203439f88350766 0x2ffc10380670486) (w 0xf627180a103a6 0x7d413f8b591299 0xb5c15b41218376 0x1d74060812119d6)) (q (w 0xbec35489c1136e 0x203439f883504ce 0x2ffc0fe80670486 0x992090c0a103a6) (w 0x314c4a641238142 0x90c090812303e2 0x74c5ff820700ce 0x29ca090c4e30142))) (q (q (w 0x74c12180c716d6 0x4843cf412380ce 0xf427180a10246 0x3d42918e02807b) (w 0x19c01e80a1106a 0xe427180a1101a 0xf41088038807b 0x486050882d00fe)) (q (w 0x2842a18bf1184d 0x1fc01e812104d6 0x27e201ec0a1105a 0x9ac108854317e2) (w 0x1194075407f8072 0x224c2db88908247 0x9fe30f82ac8423 0x21fc4548c4310dd)))) (q (q (q (w 0x11ea158c54b0a8a 0x31f43a845238936 0x373a295c7430e9e 0x37a43d3453b8142) (w 0x160664e80388a97 0xadc15c81f71891 0x2aac44b454f8a9e 0x1c5444045e78f66)) (q (w 0x127431d8b3d1166 0x1da440d8c4706e6 0x1f6401e81bf18e6 0x91c03f861716e2) (w 0x46c03381d30486 0xc744e8886c86e7 0x8cc2c9461f9402 0x16cc1f242338346))) (q (q (w 0x1f6418e861f0d5a 0x68c20480488d47 0xcec08b86a3014e 0x18ec0d482671476) (w 0x2fe454182b3160a 0xdcc0fa81f1038e 0x185c5b8803d0142 0x91c5ff81fd00fe)) (q (w 0x46c03381d30486 0x20c03d813886e7 0x90c0508265186a 0xadc2fb81bb00ce) (w 0x74c16c82b30522 0x2c1451d811716e2 0x2a0c03381d30c2e 0x4e603f837305b2))))) (q (q (q (q (w 0x127443c8bd50ea9 0x187c436887b1a5e 0x1f6401e8139063a 0x2a0c08d8243048e) (w 0xacc13382b70156 0xdcc16c8b051476 0x19c0e9807f0c2e 0x4e60e98c850c76)) (q (w 0xdce1f383e1157d 0xf865e388e911e9 0x1dd43db8d19151d 0x17de005864a8813) (w 0x27ec00b80810819 0x4e42f880cd071a 0x190403381d30486 0x2e4c3f141398072))) (q (q (w 0x16c1c68a87127e 0x2842d68d29003a 0x187e06089a502b6 0x1c216bc2d719ad) (w 0x24fc05280eb08da 0x2f740228229010e 0x2941c284c488db 0x7344c18bcf002e)) (q (w 0x34a416b846d037e 0x7430f8d311b1e 0x2840ad853b00b6 0xe20e6c0c10272) (w 0x11ac09142d79922 0x46e0e6811a8247 0x20d43d581610f15 0x74475808c839b)))) (q (q (q (w 0x1e0a1c2c42f00b6 0x16d43c8446d8b6a 0x1e2c1c28782898b 0x363c6bc812d02b6) (w 0x11b2096c7770682 0x25ba29dc7910272 0x1394270861f8b6a 0x1e243f685270f0e)) (q (w 0x1ad44c287910c82 0x1e0431d87971792 0x50c17881110c86 0x280456f464b8b0a) (w 0x16c2058c030766 0x104420b8d2b0f06 0x1e4432087890c96 0x1abc4c7814305e2))) (q (q (w 0x1e0431d87971792 0x192e3c88cfd0c86 0xe439a84d71bd5 0x192c351c24704a2) (w 0x192e32187810f22 0x190c3c086a30f21 0x1e2464d861e8d47 0x1ad44c287910c82)) (q (w 0x1e0431d87971792 0x34bc38a461f8c86 0x13143c1896f12ba 0x1e2c30f8735031a) (w 0x18ec3cb86410f12 0x371a262c6430f02 0x25744d1878506f2 0x26d43a9846d0f16)))))) (q (q (q (q (q (w 0x11b63cb8bc90d5e 0x7f45268b1b0481 0x15f40c680f5059a 0x1e243c784c508da) (w 0x18ec3cb87910c82 0x16c403186430f02 0x1ddc35180390f22 0x11b629d877d0c96)) (q (w 0x6040bb818d02f5 0x19043c4846d1b1e 0x13ba236c6430f02 0x36c2262c7e711f6) (w 0x1e0c3c7853b8416 0x1e442da85b10072 0x3ba236c46d0efe 0x3be320840d1476))) (q (q (w 0x11b63c8846d1bd5 0xe230fc57d0071 0x6ec53c464b9496 0x1ab657987d88d47) (w 0x1dec3c1832b0f19 0x1c563c885b50b66 0x1da60608dd1056d 0x1dee3c185bb0f19)) (q (w 0x32323bfc01114ad 0x160a3c2ca3303ae 0x1ab20fcc3af03f2 0x1c521d7c4930936) (w 0x1724315446d88da 0x2a9c0ac4345868a 0x307a2e4c06303a6 0x171c37946ad8182)))) (q (q (q (w 0x261c5e346f38b82 0x1d2412888388e2b 0x27fc6e483768f17 0xa3467547ab8716) (w 0x1f8e54182b91632 0x2a6a3f3c6e3099d 0x8d43f1482d84ea 0x5640c481148fc7)) (q (w 0x1502436c0c902ae 0x29145868b7b0d8e 0x1aec0a2486f8416 0x21e6196871a8d77) (w 0x1344dd8dbf100d 0x239c0a281470156 0xd242da86af10ca 0x30242944881907a))) (q (q (w 0x248e032886c91f7 0x3ca4b7c0131475 0x66416d49838266 0x261e0618d2085b7) (w 0x23324cdc3b31575 0xcac43249a58c76 0x16cc45c863b0b6a 0x21da4dbc7e9118e)) (q (w 0x261e249849b130e 0x231a4ffcc7f0fd1 0x1bc2510c8c10b62 0x288452bc0110016) (w 0xb241534a798fd2 0x16cc19588b8950f 0x149a547c7e91b4a 0x1d340d3889709f2))))) (q (q (q (q (w 0x1dc443283fb00a2 0x2ac46ce8c751b7e 0x201c35489c1130a 0x90c0fe81d505f2) (w 0xc5c0ad87e90482 0x208c4678db301ee 0x231a0d3c7b30f26 0x19d417b82671102)) (q (w 0x1fa41a083490d5e 0x220612380f7062e 0x300c44b829f0855 0x13940a684f91276) (w 0x2f5433b82670136 0x23044328dbf1562 0x201c46385b10b6a 0x284586835506a2))) (q (q (w 0x69c6d98881107a 0x233c0ad87e91156 0x208c3c987b301ee 0x16d403388648137) (w 0x231a0d3c7e9118e 0x69c04d429f8b6a 0x149c61f883c8137 0x1adc37581a78692)) (q (w 0x134c2df86e5131e 0x22240a680fb132e 0x56c20583b31806 0x91c3f48069062e) (w 0x233c3c985b11182 0x3ec1d0888886a3 0x80a1aac8ab01ea 0x134c10b802f0086)))) (q (q (q (w 0x1a944ee811f05f2 0x1bb40d3402f8cde 0x36c2021c15b0d62 0x10c35282f903fa) (w 0x1fa403488c106aa 0x69c266814c834f 0x22e446083510822 0xc5c12385b30b62)) (q (w 0x1fa403488cf0f26 0x16c41aa88c0829b 0x1d3412882cd034f 0x56c0cb8195107a) (w 0x10a0cbc7e900d2 0x19d4352872716e6 0x69c0ad82f90de6 0x7f40cb889709f2))) (q (q (w 0x1a4463814d0482 0x208c3c983170fd2 0x3642021c09b119e 0x10c06c409b8942) (w 0xf0c1c786cc8087 0x53603381171476 0x13403481470f65 0x130410f41978fd2)) (q (w 0x139464486410a6e 0x18bc45c842f059e 0x17042d988c10e9a 0x1fa445585b104a2) (w 0x69e463883d068e 0x92402780ad1449 0x1d340a381450596 0x6740d087b30ee2)))))))) (q (q (q (q (q (q (q (w 0x21443e580430316 0x362021c2f11152 0xd1c0f08043034e 0x19d44e086af0e4e) (w 0xb3418882f90d52 0x10e3138645107a 0x2f940858a030299 0x13ac44483c309c2)) (q (w 0x2b631387e909ca 0x5364638643151d 0x23043c982070159 0x231c37985b109f2) (w 0x27040cb82410fd2 0xc4412382f90d52 0x3640a6883d059a 0xbc43f48043112e))) (q (q (w 0x10c4db88ce8087 0x12a44c387708087 0x1ce1708072832f 0x6863f48a3f1601) (w 0x1dc440380730bbd 0x1fa405580b30172 0x201c10389e680e7 0x2ab405c8073009a)) (q (w 0x225c0a187e90bce 0x80e14689ba834f 0x85e3b884a91349 0x10944328c330e99) (w 0x92620887e9082e 0xf0c1c68067081d 0x268c5498598851b 0x6844f883488597)))) (q (q (q (w 0x263c35b86eb0a4e 0x222456384ed0dca 0x91416583b30786 0x91c01a87e900d2) (w 0x288406c811905e2 0x2f2436e8aba8233 0x23343f289068343 0x85c4f3863b118e)) (q (w 0xd40d088cf1b66 0x20f20d0c7e900d2 0xf0c44481a1029a 0x1a412282cb0766) (w 0x27fc51082470fd2 0x10c0fe81190f26 0x22e2021c0d9006a 0x16d42d988651b62))) (q (q (w 0x4663f4820b118e 0x2754087838f14a1 0x4646588c6d00d2 0x15f208cc7e914f2) (w 0x464411804301ea 0x23ec43b414d8fd2 0x261461a8bab0822 0x20f4161834b0d6a)) (q (w 0xd5440387930312 0x1dc414f8865018e 0x18c0ac8155029a 0x208c02180f51442) (w 0xd43f482470232 0x327c6d940438a3a 0x36402181198fd2 0x13846fd874c8087))))) (q (q (q (q (w 0x22ac1d083c300c2 0x3620a6c0350fd2 0x69c6e041198232 0xd44558aad0bce) (w 0x219402187b30a3a 0x231c2d988b90b6a 0x95c03989b28343 0xde41c5874d10ee)) (q (w 0x1fa40d08249084a 0x46402187b3006a 0x16cc45c85b510ca 0x1cc42e41a1918e) (w 0x1d3443b872f04ae 0x109428f867f0512 0x10442df841d0842 0x1ecc01a88a910a2))) (q (q (w 0x233c24981190086 0x6840cb88cd0c76 0x22e43f485b510ca 0x2b20d3c8c70b66) (w 0x5341e1810d16a2 0x13e437588890f26 0x51434e88e709d6 0x46402187b3006a)) (q (w 0x65c466863b119e 0x22e42da88650342 0x2b60d388c70b66 0x21dc03982071b61) (w 0x124c05680ab1a42 0x16cc43288b90342 0x1ecc3f488c70b6a 0xf0c5a840ad8086)))) (q (q (q (w 0x13bc41181051112 0x10c3d987e90452 0x53605680f50232 0x8e42b5861d00d9) (w 0x21dc4a18d210716 0x22ac2d988b900e6 0x46402187b30fd2 0x1ce46380ab029a)) (q (w 0x1dc41e804d12e9 0xc241478b0b04b2 0x1fa410584ef060e 0x91c02187b3006a) (w 0x53405680f50232 0x16bc2cb403580e6 0x138411b85090a16 0x1e4c44483c30742))) (q (q (w 0xd441180f7020a 0x1ecc3f488ab029a 0x2b407a81190086 0x14a201aca2101b2) (w 0x26bc375847f1742 0x14a2021c67911ce 0x27444c284f503c6 0x1ce5e483110d6a)) (q (w 0x2b60fa81eb0ad5 0x27a06cc42711f1 0xd461b409f83ae 0x219419587e8806b) (w 0xd646380350b6a 0x36ca08cc22918b5 0x4641804035806a 0x4660ea823d18a6)))))) (q (q (q (q (q (w 0x20ec0ea8bff1399 0x273a0a6c0a10416 0x2845d881218242 0x4860508120832f) (w 0x276a0d0c4450775 0x7d46758b53045a 0x2d6429e827517be 0x65c0ea80a1106a)) (q (w 0x7540668bb8832f 0x1f4c0908197029a 0x150c51941218142 0x4840ea86170242) (w 0x244a0a6c0a10fa6 0x814624854f039e 0x25cc0ea8835029a 0x2843e981210a86))) (q (q (w 0x53400989ba829b 0x1f4c09085431502 0x150c143414d8142 0x2843e9814d0242) (w 0x2840908dda829b 0x1dba0d3c94d032f 0x78e3b081cf8b6a 0x14e43b2826d0775)) (q (w 0x3654146843d0eb2 0xe43b08af31782 0x16cc2da876d0ed6 0xcac3b041f58b62) (w 0x16cc2da876b0072 0xe210bc76f0c82 0x115c579423794ae 0x1d84650876a8473)))) (q (q (q (w 0x185c3b785b50b66 0x55c08480110026 0x9263ab8c9500ba 0xde4143cb570069) (w 0xa7e2758368851f 0xb2e27384e91391 0x3722166cd730ead 0x5ea170c4290e3a)) (q (w 0x1d9c67c83410492 0xd20bdc15b19d2 0x31dc3b542499312 0xd464d58034860f) (w 0xd5639d80510fe9 0xda63d18aad10b1 0x1ed43a7816d1131 0x1dbc05a8804882f))) (q (q (w 0x17e0c9805e8843 0x109e542890f0a49 0x12863b380b51879 0x29a2254c0b1042d) (w 0x22ea1d2c12b074a 0x191444c44cd9aae 0x13b63ca8c1502c6 0x37d4277cdb10ca1)) (q (w 0x23421f6c3ed0416 0x19c1f645098c7a 0xdf61be852487db 0x22c12082250095) (w 0x184602842f11d6 0x20ac0ad81cd02be 0x363c6a585b50072 0x7dc079404b9076))))) (q (q (q (q (w 0x20aa0e6c1f90b06 0x58402541f79b46 0x2baa285ccbf08da 0x1bac33289b51b7a) (w 0x15da28fc0b90dee 0x177a2bbc9dd0e52 0x5ec3ae457d8156 0x96c68289b08b2f)) (q (w 0x5ac41b45c184ae 0x2d6c3c845e78e8e 0x232c3b78887100a 0x8a45b3461d8f62) (w 0x59c399422b8456 0x5ac3aa462f8e6e 0x35f20bec62f02fa 0xc4417b462f832e))) (q (q (w 0xaf4234466f820a 0x2a8a0f0c1e104da 0x24a40a4840107f6 0x2ce059849d0803) (w 0xbea234c9db0069 0x114401a46cd93ae 0x9d613a803488a3 0xd213bc2770069)) (q (w 0x178c01a45e18bc2 0x17962f280348bc7 0x181229ec53d0069 0x172c30346058b96) (w 0x150e2e585428c0f 0xd22ecc5d90069 0x175c01a45dd8bba 0x115e2e584568baf)))) (q (q (q (w 0xd22ffc5ff0069 0x113c01a444d889a 0x11662e58458889f 0xd22fdc5fb0069) (w 0x172c2a046dd94ca 0x1c764fb80348a83 0x2dda397cb7f0069 0x172c1c347338b96)) (q (w 0x1cde2e58bba870f 0x2eb23a6c5cb1789 0x132c01a474f8b96 0xf2e1e580348997) (w 0xd225bc5cb096d 0x172c5dc42938526 0x1ce639c80348eaf 0xd22fec5fd0069))) (q (q (w 0xa6401a45f38be6 0x1dc660e80348533 0xd23c9c5cb1895 0x1c6c01a42b5856a) (w 0x1e8e5c580348e37 0xd23d9cbdb0069 0x234c01a47cb9232 0x180630080348fa7)) (q (w 0xd23f2ca9b0069 0x32fc01a47e993d2 0x208e6688034900f 0xd241aca6b0069) (w 0x172c369483790e2 0x20f652f80348da7 0xd2428c5cb163d 0x250401a412b8256))))))) (q (q (q (q (q (q (w 0xc0e2e5830290bb 0x32b2432ca230069 0x172c13e48718b96 0x21de2e58db884fb) (w 0xd2440cb590069 0x1a1c01a426b84d6 0x22262e58ba88d0f 0xd244bc5cb17f9)) (q (w 0x172c4a9427984f2 0x11562e584549153 0xd2455c9510069 0x1b1c01a487990f2) (w 0x20b641680348d8f 0x307a158c5cb0561 0x172c35648b98b96 0x23066fb80348d5b))) (q (q (w 0x5320aec15d0069 0x172c11c414d8b96 0x12862e584a08473 0xd21d2c3a50069) (w 0x1a4401a450b8a16 0x172e665873e806b 0x2252348c8a31041 0x257469f48c78b6a)) (q (w 0x3242e4488f911e 0x1f450a8d828b93 0x7cc6c148cd84ca 0x90c3788205119a) (w 0x18c0648157048a 0x20c33d88d683e7 0x14fc17f85e08cf7 0x6ac33d8a451652)))) (q (q (q (w 0x29bc25d8619112e 0x7cc0eb801506fe 0x2eac0878d970c82 0x6ae03180c902ae) (w 0x81417f86010d0d 0x7ce5228b290a7e 0xc0419386350bc1 0x1adc1628d9e8c33)) (q (w 0x1bdc417888b1a8e 0x3d44478525157a 0x172400c81ab02b6 0x55c299849303ae) (w 0x29bc21e80630192 0x541bf8bab021e 0x6fc11686388b93 0xbf413b85db0aa2))) (q (q (w 0x28040f982350c32 0x14cc44b85c909ca 0x540e4837f14de 0x2eac0878d9703ae) (w 0x6ac03180c902ae 0x360c1c689328357 0x43c0d586f103e7 0x7ca0d5c0631756)) (q (w 0x6ac6278bab021e 0x6ae03180c902ae 0x1bd20f9c0631ba9 0x1f401542359512) (w 0x15ac1d580ad01ca 0x1a3c0ab8243002e 0x32403181d70722 0x1abc34c8c588057))))) (q (q (q (q (w 0x21f424d888a80fb 0xbf6661888481cb 0x5ea09fc117027d 0x16d4408417b8302) (w 0x1e3c0b187ae86ff 0x14ce32287f08757 0x197a264c36b0991 0x5b432f455182d2)) (q (w 0x2ec0a845c98ff6 0x1fec0b1879a82a3 0x176e3be86450032 0x3b61b8847301d9) (w 0x176c3f881610cbd 0x260c29b44738efa 0x1c3c3f845db8982 0x56c07480bb0a32))) (q (q (w 0x54428c87f08c33 0x18640518125182e 0x21c04680470bb6 0x546239815b0ffe) (w 0xd743f8814f0a31 0x11cc0ad8131024a 0x176c03580f28bb7 0x2faa03dc07b02b6)) (q (w 0xfac03d84c119be 0x1ee239815b0ffe 0x176e5f5852f19bd 0x146230cc32f182d) (w 0x18643f886358176 0x3cc07488db00e2 0x1866239815b0ffe 0x305c3f8818d0a31)))) (q (q (q (w 0x2142ed86190146 0x56c3ff815100f6 0x24fc2ba407b88e6 0x1ec02c87ce82a3) (w 0x3ac092814e80f7 0x11cc035815b0176 0x56c1c281e8824b 0x49428c88050ffe)) (q (w 0x11cc02287d70fe2 0x2c042412580f6 0xa5437c81f1029f 0x19042878a130282) (w 0xd0431a847302b6 0x36e03d80db024a 0x56c1738c17029d 0x21c5f58634829f))) (q (q (w 0x53c3f880db0016 0x49403d815b0ffe 0x2fac0ab851881b7 0x29409287ff010e) (w 0x1ac0ad80db01d6 0x7c4047414f88e6 0x14643208beb05de 0x1ffc1a0814f00ae)) (q (w 0x29414b812500f6 0x1ac0ad80db01d6 0x544047405788e6 0x29402b87f1182e) (w 0x49406d80eb052e 0x11cc0ad87ff00d6 0x1e46d74057803a 0xa60148285008e)))))) (q (q (q (q (q (w 0x15c39d86450b91 0x1e400c8de680f3 0x59c299405780ae 0x15c3ac80190f36) (w 0x1e42a887fa80f3 0xcaa03cc0570eb2 0x1f3c2ba86ab0c82 0x36e1d9873880f7)) (q (w 0x3162092c53d168d 0x18420a7c9e11432 0xa8a0a8c2c5166e 0xe8c4d441e9838a) (w 0xbbe0c08df88547 0x165c1778c2f1061 0xe8e67d87a885df 0x11ce3c3816310f9))) (q (q (w 0x16cc42c899d1121 0x16dc40045198b6a 0x30440df45339006 0x172605a8c588aa3) (w 0x150a2edcc551c09 0x111c3c846198416 0x8c07444479042 0x18d60318a528047)) (q (w 0x128208ecc4d0239 0x128636c89850a4a 0x18d233dc4450dbd 0xb141a346878416) (w 0x36c430c86d08df3 0x284438835c8c33 0x1a1c30c8d828e1f 0x29b442046198072)))) (q (q (q (w 0x16cc4534687863a 0x1cec574889e8e77 0x1d662808bf48e77 0x1df6162849b120d) (w 0x37ba3e7c0cd1171 0x11f23ebc0c10272 0x13642b786938d26 0x1f5c09c8bf90f6a)) (q (w 0x2843cf843d0156 0x1e960608d4d0f4a 0x17c235cc6b90a4d 0x1e963d287d7890a) (w 0x1ffe0ad813b02bd 0x21c647a810515f9 0x1fc0058a3b09c5 0x1d8c09d8374911f))) (q (q (w 0x251a0d4c7d90352 0x4ec18e80f90fee 0x1240d48a5b0c7a 0xd2c3b1899081f3) (w 0xacc2c882bb180a 0x71c0df8275105a 0x2dc412381fd01f2 0xe412188550c6e)) (q (w 0x1fc00581170fb2 0x28421e80ab0272 0x2dbc01e80110f4a 0x1164229846b06e2) (w 0x30439d87d7111e 0x116414384e281f3 0x113c1bb413b80fe 0x17dc6e48543152e))))) (q (q (q (q (w 0x1cec005856d1476 0x1f5c07c813b0353 0x2c4ad40f98022 0x3e40608dc502fa) (w 0x3e63eb80a1007a 0x4ee43e8871102d 0x20ea1bac42f15ed 0x4c07c463782de)) (q (w 0x4c51d89f881f3 0xc7440647a58016 0x6a43d246878d0e 0x8ba3d2c0130022) (w 0x2e12117c37108ce 0x7c43ff80f3033a 0x88413281170092 0x2ac4898bff14ae))) (q (q (w 0x22320cec0050022 0x18f43ff8bc910e2 0x239c12380490d5e 0x10f40ce891316e2) (w 0x25341d9880708d6 0x295c4a381170c8a 0x103c1e3828711ca 0x2ac06783b716de)) (q (w 0x4422983710016 0x3e400987a508b2 0x8865778886833b 0x10ec2fb47d790e2) (w 0x114c1b8836d033a 0x23dc41f419d8f4a 0x10441d986b88fff 0x2c00985f7081e)))) (q (q (q (w 0x13fe27f847c8d73 0x18fc4a6482d8936 0x13fc4388d3a90ab 0x239442a8a5702de) (w 0x4414388070156 0xecc2298371078e 0x10440058013081e 0x33c0ce83750bee)) (q (w 0x18ec21e80f90fb2 0x1e941db8b6f08b2 0x21f4416882e911f 0x223c496482d9116) (w 0x2ac31d863f105a 0xf1c0088287100e 0x4c207845306e2 0xdd42fb84110016))) (q (q (w 0x2dbc22c80cf033a 0x3e43ec87a5076e 0x26fc202488f887a 0x22f424d889788fa) (w 0x1a4a44fc5b31176 0x126c2b8895f12fe 0x227c441888b105a 0x232a2b8c7d90156)) (q (w 0x15c44438b15112e 0x15c63ec80ab125a 0x20ec275816f0d71 0x2072349c8871196) (w 0x16cc4a68b0914ae 0x190c20184eb11ca 0x17dc208869315de 0x2c009840f0766)))))))))) (q (w 0x223c2b8892d0c86 0x10441e38287100e 0x4421e85f7081e 0x116400580050026) (w 0xdd4229846b06e2 0x1e940ce83b716de 0x67c0f9019e 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(12,12215115830),(13,15704965174),(17,6789163015433339715732),(18,7969898751338826875028),(20,564568665895151981096003018889),(21,127008022847647),(22,2535548817783202240660741470543901),(23,567608602161276519391595796357003050434577),(24,37782916774043986778521632),(26,15235399794),(28,174),(30,117661637206080),(32,386577386038278515699307387713842374189073),(33,710640149700285549333606301718),(37,864778000343236641),(43,100065826226209),(47,932351236409311377),(53,14564114486),(54,136355079987377),(55,106115086680118),(56,66498631664601462463430801),(57,528139004677211781937263213393462801203217),(59,1058448728514699406),(60,12214255649),(61,15100985398),(62,11843327641718031310870),(63,13893066935),(68,62871116281940435107168392),(72,309514329630138465305336471574),(73,239478555724302879372056982676053456799775627191435274),(74,8744783628215493673102),(75,1040432130981044275),(76,34760233285634986286137366),(77,12618117929805699014681),(78,68916852234211894783967389),(79,1058472918575866001),(80,1581239),(83,56826155070416369027842188),(84,1035943925255495835),(86,127006882013353),(89,29319661214943689786515481),(94,32947139645564276338475018),(103,963886332626845847),(105,15089733922307694649371),(108,1058469621383405766),(109,9298217486069330231371),(110,8006819269330750095513),(114,9150593986729276547159),(118,68916926138282329018409110),(119,616565171852178573245583327374),(124,950373333110866071),(127,14942272563556993196059),(140,69823841746828046554751146),(141,123159195344929),(142,2332717292293651395036583345496090),(144,129208119910464),(145,7859263322892843270280),(146,9298217486068189880434),(149,995415378846400626),(150,5829873731719403937820),(151,8265006138415116664865),(154,14832607381),(156,16711803063),(157,4543799549293695357042302686322710),(159,544759510679549847462653173900),(165,76171071383316655280201876),(166,127005874872384),(167,287236849089221411387440816150),(168,36574286156377732552253472),(174,4766930823712604552256693688451186),(175,864778000343892001),(187,1008911880117420065),(189,1008889885924794401),(190,711652313672458273),(198,10671562897),(203,15503646784),(207,1058466323519627465),(208,2332739577330310879208094925471775),(209,111611974123661),(210,869298093518168209),(211,12886401088),(212,69823546707022453740454039),(213,118210050777247),(216,247607957310063223078939590666),(217,194620672491619),(219,14905419600110310195234),(226,161635054714919),(227,824254950418817166),(230,74961997971732838896312468),(231,10201194520),(237,129206643695786),(240,52174531574135881825911143057186021425),(241,13825671192),(242,277330306866150144393750085666),(243,109412145684622),(244,93702598165047054264844328),(247,1117019716349255887),(249,1053969318881386655),(250,534855082342416739565780066328),(251,7600923335263932129311),(252,16644907145),(257,8523229028602338467990),(260,1139539913509134509),(262,8707921672960638042284),(263,130305752514731),(264,128658297323616),(267,15100739608),(268,1414190210337841178),(269,11806208973589243486237),(270,8671010157771131052174),(271,1116998272919207993),(272,15436824666),(275,864778000075071521),(277,544757696995631995089851752600),(279,64383085141140371361923216),(281,9298217483318403924109),(282,37782326473739374294351901),(283,15772115095),(284,981903480452710515),(285,792729753094504593),(287,96768433111182),(292,1017933926738837618),(297,277328793864097631546246447120),(308,62476231120297846563851675032787419202),(309,12550856818),(311,36574286156395326617550880),(312,11806479223652350337056),(313,1008911879848984609),(314,100617462112370),(315,102816485367922),(316,102816619290738),(318,6936818044912748806259),(319,1121524412870746278),(322,1026944424931295389),(323,1058472919313989746),(324,517249969341432039186687935647780430217282),(326,1058466323385409711),(327,1058472917166080071),(329,8338914727845095194738),(331,7969808679346279465096),(332,76171477238698530483658866),(333,66497598520821549844570252),(335,309514329630111447007919161370),(337,127008157278374),(341,128657893761120),(342,102816686727334),(343,5030619471559233034823523358998559),(344,1666451723256750181),(346,102816686727282),(357,117269494288334069109948482),(358,7932820615056862617624),(359,1058459725644292241),(362,579393721486876025016562384936),(363,13893034160),(365,4462667441651053929332178511077516),(366,16644915320),(367,136355146301553),(368,7637875372410832822414),(369,136901748514985),(375,1008911880117485601),(377,37783211944481459865616416),(382,15705260122),(385,9298276019114752237646),(387,126457662865432),(396,123617277192009961460531234),(398,1135009371148263485),(403,1139535512979595432),(405,136354945687727),(418,7708107968795989421022639869624376),(423,16643981391),(424,1032479775902164654429017956383),(425,869298644481982494),(426,7600878292668978028559),(428,542278793642921171429886263318),(435,1282437145588709876344517400990511179273355296),(436,4543769830269976613703121300045838),(439,14430052505),(441,14832754893),(446,106393220434204796455190560),(447,113262180835386),(450,8412728721337906045073),(451,8523377665534265466995),(464,8670996655768945770638),(465,8264852999535111446558),(466,70428341721281187605495922),(468,136355079921832),(469,8633787881006215995425),(470,11141234737),(471,115456841883737),(474,102816485294234),(476,29319808829436374502596625),(477,2332739577330310856690096788619295),(485,8080646800015688802418),(488,864778000343506977),(490,517249969260297448407461202620828797698114),(491,8276139231400080858977336694308914),(494,104576326562183576145059869),(496,309512515282083774287235506198),(497,1589821252104175642),(498,1008923974476628057),(502,1116995523670302840),(506,29319845736435318991872026),(512,240186967199484584104573526038),(513,138553901154417),(514,12987070831177367224400),(516,5801393134317497642352485331558432),(522,8276094665860160089353458796740640),(523,9150593953747551846433),(524,7140032177226189398194071995605024),(525,123159127916625),(527,833266547921461360),(528,819738702582046743),(529,19647258430245742634549270),(531,871575679870109442291643645984),(533,1026944424327389391),(539,123159329751184),(540,12987016787981905813536),(543,12765556771658043711519),(547,460560846853634004508767567904),(550,118211795902578),(551,120410819158130),(552,120410953375858),(554,986405979695562867),(555,119860996235379),(556,119861130453107),(557,127007486197935),(558,10884029392041627942946),(560,931043344219167655751412285492),(561,224307486441571),(564,1062978720179241074),(566,1277980),(568,1103511116020621519),(569,8265123215508592926751),(571,73752592536779443454320793),(587,122408203798455938494070850),(591,1414215499172503594),(592,583961764442307558823894739001171610361888),(596,1013393482733314071),(600,1026944424662982860),(601,1121520016703504534),(603,9187460451637516640371),(606,277331515939597768003812868140),(608,1026944424662892697),(609,8412701696994047139994),(610,623992811276126011666770133146),(611,1008925627905581208),(612,1117015867454496920),(613,124259378307186),(614,136355147202680),(619,127005405601937),(620,9150296712868308394014),(622,12618090910408166268998),(625,128656753508535),(630,1116978477548183583),(631,1117006518786801784),(639,240186967199498103152007438358),(641,1139536064883155144),(643,9335079442422691348680),(644,136354542354552),(645,864778000343646241),(646,1445724207648178236),(648,8301958157414907936913),(649,1139536064882999453),(650,37783396492986988307603485),(651,9150593972440189042721),(652,8265109733304529985632),(653,309521584070553912365539541018),(655,106690950599804599530684447),(657,12618117935304398225478),(661,7505115550092362133623752429551632),(662,36574286205931623916429337),(664,9298167939323516395550),(665,128658296979510),(669,1058472919918141615),(670,129208120270962),(671,15705358563),(672,15436898419),(673,15705333875),(675,6899906540717217112215),(677,8043645194136902647841),(678,4685689757393953241241532473016346),(679,8597025012095827361942),(680,8597209658031483486350),(681,62871263855890825760309384),(685,13651113095330674655303),(689,75264229494205337832972438),(691,1117019716349272262),(692,810742502202245148),(698,13825916982),(699,126035128862779262621941786),(700,114363102470286),(701,1121523314097250473),(702,1040432681274695703),(703,1117020816129319062),(704,13892976806),(705,136355079848104),(708,126035128903319903525101618),(710,109413152407694),(715,1008911879848075288),(717,13892927654),(718,702645114417717281),(719,37783396492999085485940824),(721,13429734148749316948012),(724,8670987640872774353070),(725,9298226494914899878030),(726,100616052662417),(727,138554371571884),(736,475423383278404302773246763041),(740,93695994163116321169399833),(741,9150449851753615007760),(742,517286689366230118061172669833153459150879),(747,134705409843314),(748,134705409581170),(749,2535600816705977789725482202652727),(750,124808731189362),(751,1040432681274695830),(752,134155586650226),(753,134154512908402),(754,1099002567986659442),(755,8486367044206531452959),(760,118761685901495),(761,8671010171516301705330),(762,13724918087124272185396),(763,13960339607),(764,11843327642267988451354),(765,136905641074802),(766,1121520564580032626),(767,139104664330354),(768,1139534963089514610),(770,1117027411990839411),(771,1135041810500321395),(772,1135043461982658740),(779,1053944579131490446),(780,127006143668339),(781,7600923336368410181665),(782,623987672972327153182689853522),(783,10671571097),(784,1058470170803519662),(785,675606471069343827),(791,113262584062016),(792,1884267),(793,136354877866097),(794,127005338452127),(795,864752707616120863),(804,1751936541212688394),(805,102815948292238),(806,14315123789751604543522),(807,1823994135250616330),(808,16644882552),(809,1842008533760098314),(810,4125806661722910743014263376384913609589063714),(811,3449143),(812,1040455770481967273),(813,1418687215110324256),(814,3547451),(815,12214255646),(816,8671010157771131019430),(818,3547423),(819,309521584070535900715809177632),(820,1896081971361939544),(821,1013397337870123150),(822,3547417),(823,94905288935630121780789279),(824,3514653),(825,3547421),(826,3383611),(829,103367400765086945107173401),(830,113813010628679),(831,118761685909711),(832,32040223802813787805122570),(833,869290946491195534),(834,3187043),(835,1135012671697158205),(836,3186983),(838,3350823),(839,127008090284191),(840,864793393506418749),(842,11437526296992653131814),(843,309521584070535900715876286496),(844,3383607),(846,29319845686869884500394006),(848,3547447),(849,105565264421008),(850,3416379),(853,15436529718),(854,837770147750158451),(859,3547457),(860,62567482518667067573026848),(861,963203791195364248659031220246),(862,14647165200672710262850),(863,14942313105852063088706),(864,3579064710499651502097),(865,4219253764885110406635521900691482),(866,15052993570294320398402),(867,869297544567799922),(868,8670987648019868377263),(869,262473514573395310948597170186),(870,1400651923061030938),(871,120407261962397),(872,127008761307311),(873,119861197004915),(875,284755528881373903497283764246),(876,3514711),(878,986406529451376754),(879,12618009843415447429145),(880,859166961513258265664530341919),(881,3514715),(884,1040451374918820039),(888,1058448728514674830),(889,37783101264017565484982304),(890,11585118278274758623261),(892,11806461178467179749408),(895,113813010702478),(897,11806208973589243494429),(898,3121523),(899,3416435),(900,3449203),(903,58337607614447471222325363),(906,13023964301730452537376),(908,37783396492999085485949016),(909,846779546565165170),(910,9298276030116244635762),(911,86441553801713007995387935),(913,1950094376806252576),(914,1135036313882042570),(916,3416445),(917,123709756661965),(919,623996741871657937073956601970),(920,65289927295978364233457804),(921,8043753311868605218931),(923,1040433780786192499),(924,9298217486069330952306),(925,229),(934,8117553798412569755763),(935,8670983144970533838963),(939,837770147146154099),(940,1013430326775996573),(945,1117015867252736089),(948,12349530265),(952,9298276030114096889970),(953,7896134288640320413774),(957,126457662898204),(958,36574175444400187866800160),(959,15503999127),(962,136354945843375),(965,8633940996796946661425),(969,1134973634403524720),(972,1040437628540108969),(977,1139534962686836850),(981,69823399137573463825432678),(985,1121511768487010418),(988,41875103907943642026640147687741325342),(997,1017928976990388338),(999,968376186748395635),(1000,1013428126947156118),(1001,1049459124130234482),(1003,569518307554043250642151268374),(1004,1753174),(1005,69823878784447326914224270),(1006,15200680102428179562528),(1007,4612122915974116933661),(1008,1008893188419747873),(1009,68915524023598193443070102),(1010,1017933376915914866),(1011,1932094823784398922),(1012,113260301795358),(1013,118211460325521),(1014,309514329630138468605683433504),(1019,19647258443765338347929626),(1023,5801383230797404846343258486087702),(1027,10604134430),(1033,968376734893449369),(1037,837768498281513018),(1041,15235137650),(1050,8670996659068286460018),(1051,1139528917520367730),(1054,68917073721255864999002226),(1064,8523413677836462268531),(1066,16980426816),(1067,9298140911124588765262),(1070,990912328974811250),(1071,15705358542),(1074,842273747041992818),(1077,8043744286519219970071),(1078,8043748796172604792974),(1079,623992812678263218750029684878),(1080,27506087995559712257204246),(1081,8634085150470546735193),(1083,37222805907830878543908830464879026208),(1084,9334894775044075135090),(1085,9298122867041077305433),(1088,1058473471284396146),(1092,842273197286178931),(1105,864776897878794299),(1108,9334894774494520754291),(1109,309519467786282299260091490318),(1111,869293695673106552),(1113,1135006073687965820),(1116,837770147750133875),(1120,968391028141899890),(1123,15033172047),(1130,14020088512500852293692),(1131,1884366),(1132,126453434687504),(1133,125359158403281),(1134,2892063),(1135,284753715308100463677694885914),(1136,127008090284185),(1137,708131022280062442320593084447),(1138,1884334),(1139,3383583),(1140,2629919),(1141,8412728721339046895761),(1142,15034073184),(1143,9150621011629736509529),(1144,11437373169657520209951),(1145,1117015863091658841),(1146,10551947470165694996502),(1148,1058460275534569670),(1150,1589806406348177440),(1151,19647110820264355939172366),(1152,10604044318),(1153,1035907085978312785),(1154,3449209),(1155,36574175444400737622622240),(1156,19647073926779507122053142),(1157,711647912471961630),(1158,8264979067335235330075),(1160,33853022344527157685223464),(1161,11812593815),(1162,14497276047),(1163,8412701700842472407194),(1165,1026940026482163865),(1166,70730204169238078947467406),(1167,26599578134303431016497166),(1168,8634058125027915120782),(1169,8043748803869656170655),(1170,36574286124865180886564896),(1171,1540340479806816278),(1173,842269348190101534),(1174,15436873824),(1175,138554170458236),(1176,8486484160886587252763),(1177,8634058125027579388063),(1178,1040418382992457758),(1179,8670996659067816632462),(1180,8265069192108837552161),(1181,1058466873409683663),(1182,101167352111254),(1183,1026937277300465809),(1185,8523422700980246069390),(1186,8412692695292820635790),(1187,15436562490),(1188,14020088505352482938909),(1189,10551947470165694996494),(1190,15436611648),(1191,37783211921946417352228890),(1194,1008893187613794337),(1195,871575682010008341325995057232),(1196,127558852591791),(1197,1013423728900579470),(1198,1026938926433427615),(1200,123616834470152191827386402),(1201,10551974489564368805902),(1202,102266998014131),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,869296443579613326),(1207,1058466322848080014),(1208,69823731201489187250503822),(1210,19647258394216945615552526),(1211,1026926830329102489),(1212,1139531116342124698),(1213,968361891486441614),(1214,932341340871843994),(1216,118211393175694),(1218,3514721),(1221,309520072249192106574746091552),(1222,16913318012),(1223,3383643),(1225,2842939),(1226,2580767),(1228,29319845686888028321480733),(1229,12766061198457352970266),(1230,1040449725382910154),(1231,1026938926433222798),(1232,1008893737302753358),(1233,932356186829086879),(1235,2629943),(1238,12654984380961251581974),(1239,3449175),(1242,3383639),(1244,2547999),(1245,1040432131183337622),(1246,9150593984536427307062),(1248,3514655),(1249,9150593972441799458873),(1250,1040455773166624934),(1251,113811266027679),(1253,13825720350),(1254,113262583488576),(1255,13825998912),(1257,1062978718233223343),(1258,932341340804694166),(1260,18136064257745605194104854),(1262,3416411),(1263,1058470171944542378),(1264,111829918476942290041921591),(1265,15704768542),(1266,8486367051903113371681),(1269,10671497359),(1270,1134992872366907451),(1271,8486340029205837258813),(1273,11437499272096421175334),(1274,123314123386405015691821122),(1276,1917158),(1277,8265118739953760731278),(1278,1917102),(1280,1135030266030686301),(1282,123159598211216),(1283,127007553347726),(1284,287236849089221411937397956634),(1285,8412692696942356586638),(1286,3383667),(1287,3039553),(1288,127558852731055),(1289,1116998273120780461),(1291,37783211921949166198521888),(1292,3039543),(1293,65289669010057027776749704),(1294,1044962121573064870),(1295,128107534688406),(1299,87421510336535),(1300,9298275992726473170974),(1301,13651153631026661179442),(1302,11806704430571753766944),(1303,1116976274834137143),(1304,127008761258159),(1305,15503999119),(1306,1292580927314640918),(1307,113810192195734),(1308,74961665682618988334882871),(1309,1058466322848465038),(1310,309521583664748076135027572765),(1312,96216797241383),(1313,109413219557518),(1315,9150449851754554531870),(1316,13651108582383788974135),(1317,842269349196808334),(1318,96218677321870),(1319,11585073225236054728730),(1320,1053962173465280654),(1322,113647550416927178166837304),(1323,129205167054999),(1324,113813011087519),(1325,1013423728900710542),(1326,129205166981262),(1328,972895730905194646),(1329,1013428127551529110),(1331,1040449725315760270),(1332,1026944424931451080),(1335,14430126247),(1336,8486511167094544711713),(1337,936862535503962271),(1338,8523404683283000508560),(1339,113813010833550),(1341,1013428127954157718),(1342,113808983597131),(1343,13872496542762007986201),(1345,101167352111263),(1347,11437526291493953937430),(1349,113643639274792352479641625),(1350,1013430326775750810),(1352,12987052816778924843040),(1354,27808651527885493341773846),(1356,1292566082363932698),(1358,16926990841650492131688462),(1359,11812552870),(1360,1544788004408262688),(1361,29319698144468883111936022),(1362,27808651491856696322809878),(1364,129207784546474),(1365,29319698112917294823981078),(1366,29319698112917294823981070),(1367,1022573837773095336522956595222),(1368,10551803340134145040406),(1369,36574175471427282584936465),(1370,68916704768358342830153928),(1371,936845490254913676),(1372,1040449725517127830),(1373,12765709902292852490266),(1374,29319845736440270149648410),(1376,1139539913509396685),(1377,1139539913509298381),(1378,8486367051903851569185),(1379,12765583798203610259485),(1380,37781330205429360616488985),(1381,8670996655769617293516),(1382,932347937874485393),(1383,128655746277440),(1384,12765664862997775466522),(1385,8265006121920630620221),(1386,62871706577752443885592712),(1387,102815746965565),(1388,26296202859679909463449626),(1389,26599578080272879938953242),(1390,12987052816778052313120),(1392,68917073739273562312286415),(1393,1008911880251637793),(1394,7600896314770914394139),(1395,1040445325658235025),(1397,10551929453568162258958),(1398,837756402579406875),(1400,29319845722928921377816598),(1401,14497276114),(1402,113813010128967),(1404,12987070831177165439005),(1405,26296202859679909463449614),(1407,1058466873409683661),(1409,27808651527870649867649046),(1411,136904701657257),(1414,1026926829993599151),(1415,10551929453568162258970),(1416,1860102650487038022),(1417,14631419994),(1418,1117015867252408409),(1419,2515308503280075497729613917339700),(1420,100617193595030),(1422,96218006151321),(1424,1589834447854518322),(1425,940939013525403965817992208413),(1426,15772115115),(1427,118208238706833),(1428,11812593834),(1429,10738720922),(1430,113810192195737),(1431,113810125070489),(1432,8707921672962785788108),(1433,113810125045910),(1434,113810125013019),(1436,36573843362462369485094944),(1437,1008892085954682913),(1438,9298217483321558556876),(1439,103916332564659),(1440,1040450275608510671),(1441,102816149790893),(1442,13892722831),(1443,1135036313881764015),(1444,103367622207080622914215958),(1445,810742502202261534),(1446,127005942538393),(1447,118207567044691),(1448,129206173704365),(1450,66497856833787026402918545),(1454,103370795438902506085302294),(1455,102816753819818),(1456,3039579),(1457,113810192195738),(1458,101716571013289),(1460,11585046203638290464813),(1463,121510666354899),(1464,837765749569536142),(1466,8670992143371145175182),(1468,14497275987),(1470,96218407903247),(1472,129758144512187),(1473,1135026963334570077),(1474,86446239720617418101612566),(1475,833266548525547670),(1476,1044962121573015718),(1478,106115355115578),(1479,87421711761553),(1480,986376289995956369),(1482,127008023134391),(1483,11437373169657520111647),(1484,2535600816706162261670368614023197),(1485,12987052816778589241376),(1486,127558852591799),(1487,222108194242599),(1489,127008761258150),(1490,8523382168583667310797),(1491,127008090284182),(1495,1540347076943732806),(1496,118209782366383),(1497,1026942225773822109),(1498,118761685901471),(1499,37782916796570231252451357),(1502,91819959640206),(1503,1121521666105204940),(1504,127008090284215),(1505,1121521666105114777),(1507,11806479192865622130720),(1508,11806479192865622065184),(1509,23576488605835282576695306),(1510,114363102445713),(1512,53199119357155449502834830),(1513,106115086909494),(1515,127005405601934),(1516,1695887),(1518,53199119357155448965939336),(1519,127008761053359),(1520,96768768680081),(1521,127007553347729),(1522,129207314809039),(1523,96218677321873),(1524,11584825526706189361181),(1525,1026944424327389329),(1526,114363102445727),(1527,65289410557456870878118033),(1528,127008761307319),(1529,127558852665510),(1531,136355079987368),(1533,9298140884736309698590),(1536,1121524412602171542),(1537,1058466322915647630),(1541,11585253399457786454071),(1542,7121294485151041167390),(1543,1058472916629209118),(1544,128104850071694),(1545,66498484158208914712928410),(1548,534846318737317434148089176200),(1549,9298167906338033598497),(1552,8670983144970063831185),(1553,127558852329623),(1554,120406858768467),(1555,128658297061440),(1556,1058442131310518414),(1557,8634085111984552419361),(1558,12349530255),(1560,1117019716348870822),(1562,114363102257303),(1564,11812552846),(1565,846818694760842776950768074774),(1568,129205167063215),(1570,8412728729038313152669),(1571,124806650757288),(1572,8412557571359201657000),(1576,1135036313881682090),(1577,1040432681274720431),(1579,8671010152272834715817),(1580,11437499272096421175318),(1581,8375664084311025746090),(1582,8523422707028097401039),(1583,1053941280395296874),(1584,7600923335263932358715),(1585,96768767647783),(1586,702645114417979425),(1587,544755279439118145865691332752),(1588,129205234262170),(1589,13892837519),(1591,1008893188151312417),(1592,121510666289355),(1593,1008905284121591904),(1596,41875225666782005104206695762565955729),(1597,8486213926217247629345),(1599,96217939026073),(1600,123315045737123898500644930),(1601,1135036313881641003),(1603,161635054788647),(1604,11806956639297712128032),(1605,1117019716348993711),(1607,123617129618052973334986786),(1608,113811735838895),(1609,1414224295198343194),(1611,76170997623370207697690769),(1612,30831297983199158429081634),(1613,106390084321065885076029457),(1614,113811266068646),(1615,127007485984943),(1617,117570471175457090184601610),(1618,1139539912234213546),(1619,932341340804661275),(1620,871585958027008451779867836448),(1621,11437733493362508881970),(1623,213862125977699),(1625,9150404801458388541468),(1626,13651113095329869389874),(1627,188030850195478),(1628,11812520078),(1629,3288653839),(1630,11806208971389213605905),(1632,2535585955985303143781221217329166),(1634,1687659),(1635,9335061411529963667552),(1636,12654858277971051143182),(1638,206716307021912),(1639,837732760126152755),(1641,8043618185727237677083),(1642,7969714099905478385800),(1644,7121289988699447361689),(1645,113643491624268673533354039),(1646,9150512907648506642489),(1648,111829881506892948957519927),(1649,9298212975316300472413),(1650,41210449345230768672792641907717226632),(1651,8043645194137707954209),(1653,1026919682966642856),(1654,6862891410292029530143),(1655,10551974491763392094230),(1656,7969745628951496261777),(1657,12987070831177367224352),(1658,864774698855833633),(1659,864777999538323489),(1661,711654513232846881),(1662,128653330358300),(1663,9150512885652569923662),(1664,9150422813660022513722),(1665,1134992875521319005),(1667,8634085138376321482785),(1668,7600761203479598972961),(1669,54408008319310178454085665),(1670,15503646887),(1671,11409866894),(1672,8670987648569691291822),(1673,8043649714780571410522),(1674,284753715345052498618726211606),(1675,1917007),(1677,37783174879836731571675161),(1678,8264852999535111446559),(1679,16913121404),(1680,1040450275608486038),(1681,8043600154838469697559),(1682,8707921672962785812686),(1683,7121285486749087408281),(1686,891791900586811473),(1687,7895909108658951888924),(1689,9298140883638609731611),(1690,7084369463005371957271),(1691,8486484144393913065499),(1692,9150625516330956480680),(1693,9150593984536695742522),(1694,8486466127797655748697),(1695,126458871267424),(1696,138553901826172),(1697,67707742032707874103959633),(1698,128658297012282),(1700,9150422813657874776121),(1701,864778000343957537),(1702,15436333086),(1703,981871590654828571),(1704,12987016787981636984849),(1705,12765664863547799822362),(1706,136354878570616),(1708,1013397337870090382),(1709,71032804604059206840533146),(1710,65289853522512868277403784),(1711,7600743172038122463310),(1712,129204428857517),(1713,11437733490063571353655),(1714,116561924391024),(1715,118211392823450),(1716,65289816399338940839149704),(1717,1058470171273437386),(1718,309512515282083774287235506190),(1719,12765561280206010277919),(1720,8043645194133748531233),(1722,981886980864598043),(1723,127005338476689),(1725,8634085138375918829601),(1726,126457663193152),(1727,8265123235304366096417),(1728,15705161834),(1729,1917134),(1730,16912449615),(1731,10671595673),(1732,10738720921),(1733,7600923336367873310753),(1734,1116998272918880313),(1735,1008911880251736097),(1737,96718677800160054364004384),(1738,127008761372847),(1740,7121285482350571135129),(1741,13825949754),(1743,96722736381154319414001696),(1744,12618117929806504124441),(1747,11806974655895244832800),(1748,1058466323049865370),(1749,106115422871725),(1750,12987016787981905428497),(1752,127007485976746),(1754,129205167079578),(1755,309519768837001462063827255318),(1757,1008925627570028688),(1761,1058466322848489614),(1762,1008911880251703329),(1763,12618009843414642122777),(1764,113813212414094),(1765,12953460881),(1766,1441943),(1768,1499303),(1771,544759510679549847462653173908),(1772,71032029719193326229643328),(1773,15705047104),(1774,1040432130981806131),(1775,1058455326389821582),(1776,12953026672),(1777,15704997946),(1778,128655344058510),(1782,711654510548230177),(1784,702645112874147868),(1785,136904701304985),(1786,16644685944),(1790,1053962173465026702),(1791,8634058125026035843231),(1792,299616249518986732075724759071),(1794,916113412467674390415538610231),(1795,15571148998),(1796,7600923346265558884416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457464 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1134244893f1799 0x33a0cec73b019e 0x13ac35c43758186 0x201c3eb8946876f) (w 0x103c1d9803914ae 0x31bc008800b050e 0x10f4055819d06ea 0x1ae20cec0cf0912)) (q (w 0x15c63d487a717f6 0x6743998a050cfd 0x1a4e06784850912 0x251c2d98871110d) (w 0x224235cc2370156 0x1ae444188bd076e 0x1224005840f0766 0x15c621e80cf0ae2))) (q (q (w 0x343a09dc2370275 0x442b889c50b22 0x33c244800b081e 0x1ae610e80388ae3) (w 0x221c20785b31106 0xabe157879e8f4b 0x18fc10f87ff120e 0x87e055803914ae)) (q (w 0x18fc16480931075 0x1f243b788c90206 0x1ec440288a5109e 0x19b44c784d5043e) (w 0x1bdc37586b70cca 0x23ba049c0ab0a52 0x23cc20785b30d72 0x1e9420783b30126)))) (q (q (q (w 0x4ec3d440938016 0xecc2b8863b0126 0x1fac0058411081e 0x3e421e80ab06ea) (w 0x1a4c0678489033a 0x1e740b4875a8127 0x5a40fa876e8277 0x16cc35c8a7083eb)) (q (w 0x1d920fac1f50f62 0x239210fc7a702d2 0x1c43878591138a 0x7d409d8a570646) (w 0x37140ad846b19f6 0xdd43f5800b081e 0x4404984670d26 0x67424284890e66))) (q (q (w 0x264c26a413b819e 0x205c1848105149e 0x21f468e82371bae 0x103c1d9813b0f52) (w 0x56c03c83750016 0x11ac07c843d0126 0x12240ce873308ce 0x28ea049c0cf090a)) (q (w 0x33c24480930016 0x444e289f88127 0x33c04984510a86 0x12240058a508277) (w 0x24e06780930276 0x2c5288ae10819 0x1cec04980cf0912 0x200468d88bc8277))))) (q (q (q (q (w 0x11b42d989470f5a 0x18f429a822f0c3a 0x1134235842f087a 0x1cec37882170856) (w 0x28ec3788117043a 0x30c01c840d081e 0x3e4008813b0016 0x24e04980cf0912)) (q (w 0x136c37f40cf8192 0x33c22c853512fa 0x1dc207cc09300d2 0x1a8c2c8820b04f6) (w 0x327412289a314a2 0x24c03480110026 0x10bc322863d0c82 0x1cec21580f9089e))) (q (q (w 0x24c06385f70072 0x4ee063809281f3 0x67644985b11129 0x24b20fac0f90786) (w 0x114c1b883c7050e 0x4400981f508b2 0x1f620fac0f908f2 0x7d604981f50192)) (q (w 0x17dc23e84111541 0x10f405587d90ec6 0x6a4490421d81f2 0x4c04980650022) (w 0xedc3b2422f93f2 0x26d423e86df10f6 0x18ec65480190dd6 0xf0c2068411043a)))) (q (q (q (w 0x1f640328013045e 0x10f405581f5019e 0x24c05d813b0126 0x33e009809314b2) (w 0x15b422c853d078d 0x103c06480110352 0x24c03280131b92 0xbbc56680a88353)) (q (w 0x1d8c32180ef1656 0x194067815b01f2 0x24c05d80c90026 0x3d426a82208153) (w 0x11f436a89dd02aa 0x56c21e80ab0152 0x32406787d900ca 0x2a61d983c70126))) (q (q (w 0x6a405484db16c5 0x194009840f1b92 0x24e067815b0126 0x1cec24384af1289) (w 0x33e22b812a8153 0x246a077c73b06ed 0x1cec28140f98e76 0x55639d842a8257)) (q (w 0x2ad20d4c73b0961 0x1cec4a241f58e76 0x8be39d84c0843b 0x6fa1bac73b0e5d) (w 0x1cec5df41bf8e76 0xede39d88da86ef 0x2f0a1e3c73b1765 0x1cec4cf442b8e76)))))) (q (q (q (q (q (w 0x116639d895c88a7 0x250a242c73b0a25 0x1cec48b44878e76 0x12c639d85068913) (w 0x17ca260c73b1619 0x1cec50544db8e76 0x141e39d8bea8a07 0x20d2289c73b1891)) (q (w 0x1cec26145718e76 0x17ce39d883c8987 0x29a230ec73b1ab5 0x1cec62246938e76) (w 0xa1639d82848dab 0x23aa04ec73b0139 0x1cec67546df8e76 0x1c3e39d893e8dff))) (q (q (w 0x24da397c73b18b9 0x1cec04a47338e76 0x1e9639d8976812b 0xe823ebc73b0fb5) (w 0x1cec3f143a18e76 0xe1639d83848fb7 0x5723f1c73b10dd 0x1cec565415d8e76)) (q (w 0xe9639d83a48fff 0xa2076c73b01d9 0x1cec2a840298e76 0x1cee05a8a868aa3) (w 0x2e410d88e91561 0xd14308421b82c2 0x272c305832a868b 0x1ec401c85b30f5a)))) (q (q (q (w 0x20761e1845a9003 0x3482416c92b12a9 0xddc41acb410126 0xd8c1b28a48907b) (w 0xd8c1b0843e90df 0x135465387a0887f 0x3d4649443f887e 0x220e1e184890b32)) (q (w 0x10fe1b18361087d 0x148e1b1835f0a45 0x1cba447cdc30961 0x132e29e88350996) (w 0xf0c258819f0795 0xe3410e419f88a2 0x19c22943cb80ce 0x212a44bca570e5f))) (q (q (w 0x6fa44fc84f0b66 0x82c30082090cb2 0x1b42092c53d024a 0x18063ea82098a7a) (w 0x213444f85b51086 0x21bc32cc84f0b62 0x14ec407486f8e16 0x16d4426884310de)) (q (w 0x1f5444f884f0b62 0x229e2d8884c90df 0x1f5444f884f0a76 0x2ac0648cb68a77) (w 0x211c1dd843f0f42 0xd94033838f1476 0x16c442683f306c6 0x213c29d880f04da))))) (q (q (q (q (w 0x1b8c36c889f0faa 0x3640d4443f90de 0x14ee2da884281b3 0x227c300884f087e) (w 0x213c453884f0a76 0xa6662d8298887f 0x1f5229dc53d1915 0x16d4427460180d2)) (q (w 0x121a453c84310df 0x31c4dd46018c02 0x22ee21f87f30faa 0x212a466c5b3109d) (w 0x1f5245dc8cd1176 0x214c3af82e50bbe 0x11ec29180ab093a 0xd8c1af8845196e))) (q (q (w 0x18021afc43f0fe6 0x229c21f87f30196 0x220c40740cb86be 0x211c0878dc31806) (w 0x1a44ea80f509aa 0x213442187d5018e 0x212c2a085b70b76 0x197436c86e30196)) (q (w 0x99c2ea870d0e16 0xd8c1b283611176 0x212432c843f0fe6 0xd861878be88197) (w 0x4ec0a280f51b51 0x7d426f413b8156 0xaec2ef41f58782 0x124c2b780cd0c2a)))) (q (q (q (w 0x11ee0ea8835143a 0x11ec42980cd0ac5 0x210c4e28835143a 0x1b6438b835f10de) (w 0x99c2ea870b141a 0x212432c836306ca 0x1fcc44f87d503aa 0x2df40a44363887e)) (q (w 0xd9635b86650696 0xd9436d8bb106bd 0x26ec62980ab0576 0x32c3d0816f06c6) (w 0x75442480a11052 0x227c3ea843f0fe6 0x20d4255821c8197 0x2ac6ee435f8716))) (q (q (w 0x210c195884a86c7 0x190442785b50b66 0x20c2065c7d50196 0x6fa21fc89b0c7e) (w 0x75c01c42e385c6 0x30c2291c28708f7 0x14f42d781b9002a 0x148c55484690ac7)) (q (w 0x11a631e86410a7a 0x148c32086e906e9 0xe3c59845b78c7a 0x148c29e85b706e2) (w 0x18f41b887388a47 0x16dc23485230b1e 0x14c081814688d3 0x148e46e8cf280a7))))))) (q (q (q (q (q (q (w 0xad417182990071 0x1c6c43c83250652 0x8ee12b823a8533 0xadc1a4854715ad) (w 0x239c15d86af0566 0x134123814711fe 0x65c10586f1047a 0x35ac5f242b383aa)) (q (w 0x3ba15acb3d0786 0xa8c22584c30782 0xa8e5e08b9503b2 0x1dc52583b5037d) (w 0xf0c36e42e38416 0x216455c88908b1f 0x16de44a85b50b66 0xbc46a78a991709))) (q (q (w 0x180654c814485e3 0x1d7439f81650f3d 0x242c3dc416582fa 0x1966082860082fb) (w 0x60e0c188fd1b59 0x32c27484e7162d 0x14f46ca80388dbb 0x23246c988208dd3)) (q (w 0x1c6e465883b100a 0xe6424a85f507a9 0x1ca4375852719e6 0x32c275867711ce) (w 0xf5631d88ca8733 0x1f143d6802d0f19 0x32c44888bd113a 0x1ce627c8b988beb)))) (q (q (q (w 0x19e44d783f71b8d 0x14a428f89ca8e7f 0x13407a82e28ebf 0x5123d0caeb161e) (w 0x2e223dcc2a51372 0x2fdc50847d5943e 0x345c46b803918ae 0x8723f9c4bb07e6)) (q (w 0x2394265838b0da6 0x1fcc43183cb13fa 0x304c261421d895e 0x66c10e810d078e) (w 0x66e07c84b90646 0x24545d3845311ad 0x7ba0cdc19b0186 0x20ea10ec8350976))) (q (q (w 0x225c46b43cb84ba 0x372c1ae44cb91ca 0x203e46e8a908fe7 0x5bc43a80b30edd) (w 0x59c3b740b3912a 0x55429388949053 0x1e4c46448438822 0x2c40b38db6908b)) (q (w 0x18f446548478586 0x1cfc1fd89629093 0x20ec05088050ebe 0x1dbc05983e502d2) (w 0x225443a87b110c6 0x33bc4ca83608e7f 0xfec664847e86c3 0x2e43af83f787ee))))) (q (q (q (q (w 0x1f603e87028ebf 0x1c0e4fe846911c9 0x27e2425c4450469 0x21362058487077e) (w 0x213e37c88e915d5 0x1b7c04680290115 0x11a46c14029885e 0x2d14014408b91ae)) (q (w 0x20846ba8ac88dbf 0x21be18883d490a7 0x1ee243cc70713c1 0x225e4108d7504da) (w 0x108a2bbc5770ced 0x20ec4028d8d0172 0x221c27583d4913f 0x168c0da839887ab))) (q (q (w 0x1afc2c387010e22 0x232c55d83cd0512 0x1a7424c84950c76 0x1ca437583d50a4a) (w 0x2c3c33b88e713ba 0x2e444a8887114a 0x6d6065860b10ea 0x149467982830db9)) (q (w 0xe5448286eb0c26 0x2aac56c867911ce 0x5bc05c8b0f15b6 0x2014452883b1b1a) (w 0xe6c36e42899192 0x18542928cf30506 0x239c48286eb0c26 0x51455587b90cf2)))) (q (q (q (w 0xe6606584968507 0x193a000c0cb0001 0x32c329439b8196 0xf5606586bc879b) (w 0x1b1224bc0cb0d7d 0x32c32445878196 0x3fe06580fe8b47 0x34a1b3c0cb06cd)) (q (w 0x32c13440d38196 0x106065804084d3 0x320225ec0cb0979 0x32c01646158196) (w 0x19260658ca2805b 0x27d20d8c0cb0361 0x32c5e5464f8196 0x105606584148ca7))) (q (q (w 0x1ca35dc0cb0d75 0x32c16540738196 0x235c0928d828197 0x6ae0d58038824b) (w 0x33d40b788130f61 0xb2e44a883b1676 0x69a35ec6e91b05 0x50c68e46bf8142)) (q (w 0x14740bd43a38746 0x33e0678b6e82f7 0x1282115c1bd0455 0x7643ab447988f2) (w 0x2e451a8b0e8943 0x1c0602c80388d8b 0x712388c0630071 0xe2346c5870d1a)))))) (q (q (q (q (q (w 0xdac1e2481396e2 0x153c3208b510b06 0x8f42a0856b1632 0x74c364820b04f2) (w 0xdae033800b001e 0xdac46b84a108d1 0x235a1b5c0670016 0x3c0e983c5850e)) (q (w 0x2c0e9875700ce 0x3d415989ca8a9f 0x57c5a383050a82 0x6fc04e863d0452) (w 0x9e4033806316ca 0x164050836b0d46 0x74c2a7820b047a 0x7c40df409d985a))) (q (q (w 0x2dc45c38243056e 0x27437882b703a6 0x1c84545420b83a6 0x19046a4882506ca) (w 0x74c3ce875b104e 0x19846aa42798fb2 0x3d4445813b08aa 0x2a32159c0ab028a)) (q (w 0x36842048797087a 0x15b469e43659516 0x1d842c886970b76 0x1dd409d84550622) (w 0x3d415983650eca 0x2ac47a81451562 0x2a2c3db43658fb2 0x1f641b287550f6a)))) (q (q (q (w 0x239c4da89050c82 0x4c1a586af0d66 0x304121824704f2 0x82c05580c7019a) (w 0x74c04e86f1048a 0x314c09d830686cb 0xbd416982670eca 0x1abc47386750566)) (q (w 0x7f41888bc90cb2 0x2342159c2bb0156 0x1364159877505a6 0x91413c83650c82) (w 0x31c06680c10026 0x90c123820b0156 0x9e60e9809d0de2 0x9e401ec03d0c5d))) (q (q (w 0x9e610580cd0142 0x20a201ec0a10079 0x186c01e89cb0b6a 0x9e40b2895b0142) (w 0x30400980c70142 0x18f404e820b019a 0x12419d80a6807b 0x372452d81170d46)) (q (w 0x235c31e8a3b12b6 0x31c5b882430142 0xa1c04e86f10182 0x82c0e98013007a) (w 0x74c00983c48093 0x251a053c03d0416 0x29c51d880705e2 0x18f4024850b0d0e))))) (q (q (q (q (w 0x31c009803d050e 0x9140fe820b0156 0x2840e9809d0de2 0x1260668452807b) (w 0x1dba04ec03d0071 0x168c3d880af18fe 0x1a44185864d0c92 0xd043e488a51042)) (q (w 0xbd401b82f6814f 0x2be2fc8348806f 0x30616180b1112d 0x82e05584870fb1) (w 0x208213cc0330d01 0xd041508d8d10de 0xbc6055872e8567 0x270458781450fb2))) (q (q (w 0x20841598a4f0d52 0x8746c142b39aea 0x3043b7854313f2 0x9b46ba8ad90fb2) (w 0x12cc2db421d9042 0x13541eb843d053e 0x16ec02983ff079a 0x2dc055814704da)) (q (w 0xacc431429f828a 0x221c3e48213053e 0x1be435387090dc6 0xa846c68b0f0fb2) (w 0x1abc1a382bd0682 0x1aa44e080390cea 0x35d441080af149e 0xace0278648853f)))) (q (q (q (w 0xaf414f864d04a6 0x51c0a283470582 0x1aa433a89c10d5e 0x1f244528a4f015e) (w 0x3632129cd751042 0x232c1a082a10c76 0x20842c282530622 0x11f46128524853f)) (q (w 0x1abc35a89b5130a 0x1d1c0bf876a860f 0x219c16487608683 0x18c02c8c6e86cb) (w 0x55c2d98a7080b3 0x164121891303ae 0x1d0202cc15b0ede 0x18e5de805d00d2))) (q (q (w 0x18c1b5c5b50e95 0x25b2031c17f02b6 0x174197835d0022 0x22da1e2c3f31c12) (w 0x81c68b43d78396 0x9041e283d7037e 0x18c02e818102b6 0xf2c23685b50b76)) (q (w 0x18c0c081750b6a 0x17e008805e878b 0x5d406887811a12 0x75c46b43d78302) (w 0x7cc613405f80be 0x17c4158dd9159a 0x56c03183c507ae 0x3764415405f8302)))))))) (q (q (q (q (q (q (q (w 0x16c42da8d7b00c7 0x174121825d0796 0xcac1a041f382b6 0x1d043a586430b66) (w 0x17c0f9827302fe 0xdac068851d0302 0x34428e805f03e6 0x272a02fc18102fe)) (q (w 0x5fe12e824300c2 0x5fc0eb890114e1 0x147402f8dc518de 0x17e01c816901a2) (w 0x190c2d9832b0ed5 0x1a40ab80bb0ede 0x2ee02f815b0072 0x56c05d8d8903c5))) (q (q (w 0x16d43a040bb80be 0x2ec4e5816d0e96 0x1d2c0b687b081a3 0x5fe321832a82d3) (w 0x16cc068816d0e8e 0x60605d81690072 0xe40c0817f0f59 0x2ec06881690b66)) (q (w 0xe403188388177 0x18e41d85b10b6a 0xe4571815b1639 0x147405d805f0b2e) (w 0x165c0ad8d8881a3 0x1f2a0b4c51d00be 0x18dc3d8417f8a7a 0x1c2c29087e68303)))) (q (q (q (w 0x15b429c8ce10132 0x2ac06187d9088a 0x5c1368d710766 0x75c03c8a3b081e) (w 0x165c08d838f003a 0x1e74607851d00be 0x5a406880391256 0x9b40d087d883e7)) (q (w 0x15b440680c30a72 0x75c04f8287002e 0xe3c51d8d71003a 0x7cc0b786bf00f2) (w 0x161428e805f0b2e 0x5a4068803907e6 0x60202dc0d100b6 0x147402d89390b6a))) (q (q (w 0x5bc3ce405b82d2 0x5bc42041f3901a 0xcdc03843418f6e 0x1f621b5c3d10b82) (w 0x2ac06182bb029e 0x6fc01380eb01e6 0x11bc23886031ae2 0x2940ad85e90bfe)) (q (w 0x15a0a7c3d1044e 0x180c0a781bf038e 0x30a462081f3044e 0x72c562405780c2) (w 0x29da0a7c0610486 0x6fc19b8639041e 0x90c0c08057029e 0x31040308c290482))))) (q (q (q (q (w 0xdb428e843507a2 0xce40a0405786e2 0x10ac079414f808a 0x264c6a941c785da) (w 0x2ac154420f85f2 0xbb612e84d6844f 0xcde18185b51089 0x20aa1b6cccf1009)) (q (w 0xf16188810507ea 0x215a1e5c0b10f71 0xf4658984eb1b0a 0x177a1ebc2c90795) (w 0x290417d42038406 0x9b41eb43ff8d2a 0x293c4b386f887af 0x10ae32480ca8813))) (q (q (w 0x27044c2805315ba 0x14e27587cd1162 0x1aa434a8c6305f5 0x1b344f944358d3e) (w 0x414406446f83fa 0x9545714471905e 0x7414b447d84ae 0x29407744b38186)) (q (w 0x1486676879c89af 0x17c01c825d00b1 0xe202cc51d18de 0xb3405d454f8656) (w 0x1660ad805f00b2 0x1ba210bc2170ecd 0x1c4443642cd8da6 0x54a2b6c1090216)))) (q (q (q (w 0x15b60ad856d0192 0x1e240b88b270e89 0x16410b815b0ada 0x85e28a846c82e3) (w 0x7ba0b8c64502e1 0xb8441e8a6716ea 0x16cc42c889100c2 0x31e2170c8950b6a)) (q (w 0x974170456d822e 0x191463783a3033a 0xe40b8805902b6 0xf7c24486d280b3) (w 0x3e40238085011e 0x17820b8c0270972 0x10a40b88609006a 0x4c416d84bb01f2))) (q (q (w 0x3a409380f1026a 0x366419a827b0186 0x9840d2802705d2 0x56c05080590376) (w 0xcbc19888b2826b 0x504071891482e3 0xd743d282db808a 0x16417381be85c3)) (q (w 0x139409a82e117a2 0xb8602c815b06ba 0xe8e1978331037d 0xe8a170c13505c2) (w 0x4d40df43a3826a 0x56c1d1835d05ce 0xf1c16d43df80b2 0xf7c00e836f17ba)))))) (q (q (q (q (q (w 0x56c1d1835d00b2 0x119c242856c85b7 0xe8e6eb848d17de 0x3e407383b715a9) (w 0x23a1d1cdd70746 0xf7e09980cf0e1e 0x1dc408b8b55188d 0x123422b83df0c7e)) (q (w 0xe8c05280e301be 0xd74173896505d6 0x16432280c30142 0xbae16d813502b6) (w 0x414136851b115d 0xe8c32187708747 0x2cfc0b8881b188e 0xcbc1988c0d1a26))) (q (q (w 0xb6c1758309066a 0x4d4050807905c2 0x6fc5a1803882e3 0x1640b88d2705ce) (w 0x31ca09acdcb026a 0x5c62b48b4b02c6 0xb6e6b48d5d0919 0x224c170c0611851)) (q (w 0x16d42d8803910b2 0x5c40b182eb912a 0x191402c8135034a 0xe21d1c13508da) (w 0x272c4f182e185c2 0x1640d281710746 0x17421d1c645026a 0x1ed451488d50e0a)))) (q (q (q (w 0x14e42ca87ae87bf 0x190c3d883df0b62 0x148427c880704da 0xc8411182311836) (w 0xc2405080790666 0x1ddc32287a90746 0x18fc19e4223826a 0xe8c09a822306a6)) (q (w 0x224462b80388447 0x22542d888930b66 0x18fc19e846d02c6 0x4d41d1822302e2) (w 0x58c23641718c8a 0x5c41758223026a 0x58c3c841718c8a 0xe2111c8950f62))) (q (q (w 0x272c3d38539192e 0x1ed4136821707be 0xc5c27c85b10f5e 0x1e43d4879d100e) (w 0x190c23682230142 0x4d4322863f1836 0xe417688908463 0x11b411881630b66)) (q (w 0x4d632281350446 0xb9c09a831f0fe5 0x4d602c815b02e2 0x2a624380a91069) (w 0xf1c06780090921 0xdbc39780e901da 0x5b43a440cf8186 0x274c4e585b1033a))))) (q (q (q (q (w 0x68c061872f0336 0x33c633814107de 0x16405182e70072 0x1f84197815b037a) (w 0x8ca076c645026a 0x45c30b885d0a82 0xc50881a301da 0x160c09e8141000e)) (q (w 0x30c1b780cf01d2 0xcbc01c86430c7e 0x6ec0de82e70146 0x4d43f0805902b6) (w 0x89459440cf8c8a 0x504260835d0f4a 0x6fa076c7e102b6 0xcc406187a50046))) (q (q (w 0x1f8402c815b01da 0xe40678645026a 0x12e406180248047 0x1640ad83c7004b) (w 0x8c32281350fc2 0x4f623e803881db 0x14620b1c4c10071 0x5c644a843718e2)) (q (w 0xe341b980f9091d 0x2ec0b8419b8186 0x16401180ed0336 0x1eda011c645026a) (w 0x3b644d875102da 0x123a0b6c0c300b1 0x1640ad80f10012 0x4f41ae417182da)))) (q (q (q (w 0x33c0ad81bf0662 0x33e32281350fc2 0x28cc16685910985 0x7ec11e82430afe) (w 0x190c0ce81c90fc2 0x5c407084b902da 0x8c0ad835d024e 0x164067803904b2)) (q (w 0x33e32281350fc2 0x33e06781350175 0x38c01c89150485 0x33c1ab80590046) (w 0x38c0b6848f002a 0x8e02c8023019e 0x8c0ad871112f5 0x2d84515402380b2))) (q (q (w 0xfac042405989a2 0x56c0ab40cf811a 0x55a070c0c90e22 0xdbc1e341358e22) (w 0x3840118dc51b1e 0xe2406187d082db 0x5b428086931a96 0x21a0b6c0e10046)) (q (w 0x6a40b8c0470e02 0x12d46a5819b82ca 0x8c0ad816d0a6e 0xa6c28841bb81c2) (w 0x15ac46b41bd808e 0x6ec00381f90012 0x14dc25a81650fd6 0x384011815b0c82))))))) (q (q (q (q (q (q (w 0x5c407c416d82da 0x2b8c00e8d8f02b6 0x8c070816d1b8a 0x6fc1c48a1a8377) (w 0x726023804501de 0x724043c915010d 0x12cc07580f1014a 0x2b8c061801d0376)) (q (w 0x56c0b68dc51b1e 0x1cc20b6c0e10046 0xdbc14241bb82b6 0x56c0dd8ae30a6e) (w 0x21a0ddc0e10046 0x59429b82850042 0x8c0ad81bb1b8a 0x8e41d2408781c2))) (q (q (w 0xe2401083b10cfe 0x59429b850f050a 0x384011815b1b8a 0x4cc012402182da) (w 0x722012c537050a 0x12cc07880eb014a 0x30c0128ae3003a 0x8c0ad80870042)) (q (w 0x7416d402181c2 0x846a5815f0186 0x86070802302b6 0x205a012c9e51121) (w 0x740b8408783e6 0x12d407c8d8f15c6 0x84070802302b6 0x37140cd80208267)))) (q (q (q (w 0x8c0998d4b02b6 0x16ac1f8415f81c2 0x6f408b86f10792 0x2adc1158263037e) (w 0x57c00f80070006 0x6a436a80470fd6 0x352c0b2863d0956 0x5b401081331b8a)) (q (w 0x7e070802302b6 0x8c0b287d115c5 0x86002800901c2 0x746e28a7b0a0d) (w 0x8c00480050042 0x235a002c01f01c2 0x304401c4009974e 0x34942a0856b0752))) (q (q (w 0x2400980111b06 0x112c226846b0296 0x12ac31e8af3122a 0x141c218842f050a) (w 0x352c0b286410866 0x7c070802302b6 0x9140f886fe8013 0x45e01c80218486)) (q (w 0x3c43e88915002a 0x56c25a80c3052e 0xe2004c009000a 0x52e0f8813397c2) (w 0x3c40f8813d037d 0xdbc07780cf0966 0x30c07580a5122a 0x2b8c6c78dc5000a))))) (q (q (q (q (w 0x384004815b0046 0xa540a581be819f 0x56c071814f0282 0x3e41f583b71b1e) (w 0x12ec00f8ae30c8e 0x240708dc5019e 0x4cc57140e38046 0x1d40f580168267)) (q (w 0x191c19c81bf0266 0x56c07480a315c6 0xb2a03acdc51b1e 0x159c09f80250b66) (w 0x18e430285d708a2 0x38c07480a300ea 0x363c002815b0906 0xfa41f583b70186))) (q (q (w 0x7c257864701f2 0x3846e280cf0976 0x235a002c0230012 0x30c00284910722) (w 0x371406784af0e1e 0x8c070800915c6 0x96c01c4005803e 0x7e1a0889a8013)) (q (w 0x7da011c70f0815 0x12c6f689cb0b6a 0x362c2da8cf680eb 0x24d40b587488147) (w 0x942d98180819f 0x386049848a804b 0xe2071ca630702 0xe04077407780ee)))) (q (q (q (w 0x172c0b58a468267 0x123c2818490827f 0x2f8c1c7891c8297 0x35ec0c68c2a829f) (w 0x57e28e88391a0e 0x3a4052870f1b01 0x9c042808f0016 0xcbc62f82e904c2)) (q (w 0x2160ad815f0662 0x178c4428ce30bb5 0xe9c077846509be 0x1f6459f800b0112) (w 0xc240508803000a 0xcd44628323103e 0xcc41978c5f04c2 0x71c461860902be))) (q (q (w 0x4a402380f301d2 0x9c04281370262 0xcbc1988c5f05d2 0x2e0af815b066a) (w 0x11462f82e70fe5 0x57c00581a502b6 0xd7412e89fc804f 0x1160af800b02b6)) (q (w 0x2161db80e70aa5 0x21400e8cd517b9 0x97c013815b0282 0x69402282e718be) (w 0x360a042c15f0016 0x29406f808f0e1e 0xb9c62f825f010a 0x2c0d2815b008a)))))) (q (q (q (q (q (w 0x1db2005c02702be 0x2e068800b00be 0x1d240ba818d0ed9 0x2c3c783ab02f2) (w 0x1a404981568017 0x10442068860804f 0x11fc294837907f2 0x19e447389af0dd6)) (q (w 0x14a2022c04d0016 0x1854327847f072a 0xcac45a405f89ee 0x22fc2da85b310c2) (w 0x1a8415240858c86 0x21604280388113 0x21f2047c26d0551 0x1e1c417888d0fbe))) (q (q (w 0x39e6d5803881bf 0x1b12079c2050071 0x1114082887107fa 0xe2094c88b10ce) (w 0x125c37d41318af6 0x57e1578830826f 0xe20b6c71519e5 0x241466641718f0a)) (q (w 0x23d408286790506 0xa2c1ce86dc82eb 0x14946798ccd14fe 0x1bac38b80d501ae) (w 0x2a8c36d89b50cda 0xe206ac0b51b8e 0xa2440340d7945a 0x367c47487a082f3)))) (q (q (q (w 0x704147419b8072 0x6a61718038834b 0x17ac1b3855b09b9 0x28344da84eb088a) (w 0xe20ddccf30dd6 0x13ac54a41bd8396 0x2a0c01c41c7888a 0x7ae12a8d608393)) (q (w 0xe6c34541f38072 0x243443e41c5838a 0x7861a181e083ef 0x34c05741f998b2) (w 0xb7a0fdc31112c2 0x34e2102cb150936 0x32c581422390a2 0x2e42228105115a))) (q (q (w 0x26f4072849b0932 0x1df444342258fb2 0x19740fc8bc88457 0x23a0fcc6b70d42) (w 0x18cc58a408f8172 0x241c3d842318936 0x8ce3cf87b5148e 0x207a11cc0b91a29)) (q (w 0x2214401883911c6 0x9561428536847b 0x209212dc6650291 0x2822094c0b90252) (w 0x33f43c8425f8622 0x98e01085de84c3 0x19da141c80f0e3d 0x2312142c31106a2))))) (q (q (q (q (w 0x3582145c8cb0b62 0x2e42ba428f84ae 0xa6e22e81e8852b 0x98a152cccd1159) (w 0x134101c1d50406 0x2ac2a642638156 0x3160628756855f 0x1a941f080970cdd)) (q (w 0xa6a04bc8f50cee 0x1a7c1a589f303ba 0xc3418580530d6a 0x9b416284090f72) (w 0x13ac3e688b11016 0x1022029c10507ea 0x226c3fd81dd8622 0x25a029c10500a6))) (q (q (w 0x25e0828311055e 0xa6e05c86e90fb1 0x21a2157c0970071 0x204443387f51b26) (w 0x31467f42cb9056 0xb8e391870c85b7 0x8e2173c6c30819 0x80c01c42e98936)) (q (w 0x82e026820a8407 0xbae271853d17e1 0x1d2c1dc80c511e5 0xee2062c1d50b6a) (w 0xc862da874b162a 0x31619080c50071 0xb6c55582631559 0xd8c27f426383aa)))) (q (q (q (w 0x14e4222849b0776 0xe41318c8b0fb2 0x106c08280c510ce 0x3164768d830b0a) (w 0x98e0ea80cd0ead 0x1cfc200841f0af9 0x98c3ec8d77162a 0x98e01c81430b6a)) (q (w 0x241c15d80cd0bbd 0x3360ea886705b6 0x126c1dd83631a29 0x331406687d9088a) (w 0x219c43182230a72 0x31447682630072 0xe404b8d84818b 0x366c0628b12812f))) (q (q (w 0x12941268910818b 0x14602886c111fe 0x123422b846b1bad 0xa7430240cd8332) (w 0x169402386390282 0x66406680f9095e 0x139c27480510e96 0x2ac3ec83f509ca)) (q (w 0xc24451830d0616 0x87444b8ad90ede 0x36341b680c10812 0xd3c0828143100a) (w 0x15541a780530b6a 0x60c027842a808f 0x3343a0825111fe 0x12940558387090a))))))))) (q (q (q (q (q (q (q (q (w 0x31843ec88690926 0x241c3dc87610612 0xf5c204877d03ba 0x219c3fa8cdd04da) (w 0x11c431885b0f82 0x3146cd81050286 0x25a023cb1311da 0x18f4434404f8c7a)) (q (w 0x366c02782af00a3 0x774424404f808e 0x13c6cd8105100a 0x14e1a785b5008e) (w 0x219c3fa81dd00a1 0x13c6cd810500a6 0x34ea023cb13008e 0x2ab2027c493106a))) (q (q (w 0x10c47a4051809a 0x25e41a87d880a7 0x30648384930936 0x150a023c54f008d) (w 0x31601c8223007a 0x19944a582b311e9 0x9b432686550e1a 0x1ee410588fe819b)) (q (w 0xc2c06682c115b2 0x155412880af061a 0x892066c26d020a 0x111411c83bb195e) (w 0x202413688990fb2 0x20d41c580d88333 0x82e356803881b3 0x1e4c1888a0900f2)))) (q (q (q (w 0x23243b7863d1196 0x22544108d75110e 0x140b3816f0fb2 0x16d449c421d808e) (w 0x89610e80470286 0x1c5c39382bb0689 0x1c345068c530d6e 0xeec2e7831104ce)) (q (w 0x18f429c830310d2 0x331401c88670446 0x1f64222837f0b6a 0x89410e8047000a) (w 0x97c43442239626 0x4142da863d0606 0x2c4c00287d906fe 0x874112822300f2))) (q (q (w 0x2b9c6e2421d808e 0x2d72111c14315c6 0xe41d986d900c2 0x1b8462c84d50d3e) (w 0x88c03c89c30172 0x35fc57181f7088a 0x1f640a180870a2e 0x874023800502de)) (q (w 0x1d6a062c0c50447 0x14aa112c73d0dbe 0x4fc31e8c591432 0x1e413680050fb2) (w 0x124c1c18254827f 0x10bc03082e7081a 0x8940828039027e 0x31403c80b9025a))))) (q (q (q (q (w 0x1f640ad8143088a 0x140b3816102d6 0x88c10e83f3008e 0x152c36f8764818b) (w 0x87411180c519ce 0x50c023815b02ce 0x2a42498050808f 0x104447c4051906a)) (q (w 0xe2c054c05101f2 0x20e417487d9106a 0x1fc41eb875d0b62 0x11c441788310d7e) (w 0x21e2062c9cd101a 0x1c7c56c86770c1a 0x364096c7d90472 0x1fc413685b11072))) (q (q (w 0x20bc4e680c5029a 0x532062c80d08e2 0x15c41c413f808e 0x7c05285b106d6) (w 0x184275840b0046 0x13946e28ae31062 0x23c464786fc8047 0xc541dd86a10366)) (q (w 0x381450485b10e1a 0x8c31e88410bd6 0x380456880390766 0x4fc03c826d0dc2) (w 0x12c22289cd07e6 0x20ec06280050fb2 0x20bc238880d107e 0x50c02387bf1066)))) (q (q (q (w 0xd464540238aaa 0x1ba458a40478072 0x36346c1829b02ea 0x208444a8047100a) (w 0x22c01188c9110e 0x14ec01c404b8046 0x3162da804a80af 0x1fd43be86bd0fb1)) (q (w 0x11c062886710b2 0x8c04580230096 0x12c01182ea8097 0x4fe030814e818b) (w 0x12c0a6c6d10071 0x172a0a7c0230a7a 0x2aac021842500c2 0x241a10ec10511ea))) (q (q (w 0x378a111c7fb137a 0x19c4fd4225829e 0x20d41c5824d827e 0x2c5414442558072) (w 0x8c44a82550fb2 0x4140a780c50096 0xb1400d4255844a 0x97c48382aa84bf)) (q (w 0xaaa131c8350926 0x1f6412f82230efa 0x12c12a82df04c6 0x2122111c14f018a) (w 0xd7c3ec889f0622 0x314025803900ce 0x9561118225020a 0xe42d8813f0f15)))))) (q (q (q (q (q (w 0xd7c12f804d11fe 0x18f4462413f820a 0x6c05c85b107c2 0xb7c09f87d904be) (w 0x53c112822304aa 0x1f6209fc0c50096 0x21f40f7814f8efa 0x222c44384690a7a)) (q (w 0x31409f87f905fa 0x273c025c0230096 0x4fe0258196818b 0x126c01c821d02e9) (w 0xa6c41881ef0fb2 0x20bc01184690a7a 0x31441d883f101a 0x2b3c025813f0fe2))) (q (q (w 0xe2025c04b1076 0x231c49c40c59916 0x12c011814308d2 0x4fe025816f1b06) (w 0x22045d184d70399 0x5320bac4db0a7a 0x4fc011821d8a7a 0x22542d88d068447)) (q (w 0x1c0a112c16f0286 0x33dc3b7802900c2 0x59c0a1850b02b6 0x1db4030802884ab) (w 0x9542d88703019e 0x59c09f8223044a 0x50c025850b02b6 0x16c41840cf8046)))) (q (q (q (w 0x12c067802308d2 0x8e067883b159e 0x12e20984f70a4d 0x130a02dc0ab174d) (w 0xf3430a40cf83ea 0xa8c10580b2827f 0x8c0a180f515da 0xb4c5a6876e8167)) (q (w 0x239c357834b0576 0x7543ab80ab028a 0x1d5a059c0b30072 0x91c01c81d51226) (w 0x2ce1a785b50166 0x1f645d3839114a9 0x75c62c88f10156 0x1acc01c8699120a))) (q (q (w 0x1a520fac34b0d5e 0x175438686a1190e 0xe6c37e868b0366 0x2bb44bc843d01a6) (w 0x50c07a810101fa 0x1d2a111c7c90b0a 0x124c5fb86c117c2 0x75c1c88ba70ad6)) (q (w 0x1ee401c87d90156 0x7d4123822315b2 0x8c1b688051b1a 0x2cc2da8555069e) (w 0x1ab43b040b39b36 0xb6c3ec41f585a6 0x241a111c8670936 0x218c0ea822303ea))))) (q (q (q (q (w 0x16c62c41d590ce 0x10f41d7405b8d32 0x7a434d87070baa 0x193434286890366) (w 0x1be4125824f0616 0x124c02d86af0696 0x9b43be89070fb2 0xe40ea87f519ba)) (q (w 0x218c42d87c110ce 0x366c2c285550166 0x100202dc8ed0c8e 0x16c02b40b38936) (w 0xa54059834e80af 0x8c02b82930fb2 0x2ce463805b0a7a 0x53a0eac0f50fed))) (q (q (w 0x218c02b87f50526 0x14f4059886710b2 0x9ba02bc02300b6 0x153c02b405b8ade) (w 0x2ce05c8db680af 0xf0c0a7c45b0071 0x7d602b89ce83d3 0x1420d3c057034d)) (q (w 0x12e430e841101ea 0xf0c41a838b133a 0x2aac57a8ada80a3 0x126c05c835901ea) (w 0x1fc40af80510fb2 0x20c441f8143034e 0x8c0fa83c300ae 0x14f422d8d1080a3)))) (q (q (q (w 0x8c0fa83c300a2 0x361202bc09d00a3 0xe443e8415f9b6e 0xb140af80ab0952) (w 0x18aa0d3c05100f6 0xc4439481510b7a 0xb2c18188690d62 0x18f40d388630fea)) (q (w 0x15c6fa80511b36 0x7d631e8050834f 0x1ec05c82c502bd 0x3374059886880f7) (w 0x366c0fa807b0fea 0x15c6fa81a70fb2 0x6e4106405780a2 0x7641438c310ac6))) (q (q (w 0x14ec29e86210782 0x144059c63d00f7 0x5fa0afc0570046 0x26d4493417f889e) (w 0x1c6c0eb86af050e 0xdd421e85b50072 0x1f6414a817f0c7a 0x15c0af853d0526)) (q (w 0x12020d3c0510046 0x1a644da8b97034a 0x1fd466e82cb0d5e 0x18f41ba843d034e) (w 0xa4c3ec829502fe 0x14402b853d02be 0x273c01181e90046 0x231a028c02303d2))))))) (q (q (q (q (q (q (w 0x1440a1893902de 0xe0c216840680af 0x24c00e812282bf 0x57c1e3893b0e9a) (w 0x56c01180570786 0x2b8c6c78dc5000a 0x5d202bc14300a2 0x14f403d81d91582)) (q (w 0x7443d18ce480f7 0x136c0ba8c190022 0x191c03d853d1582 0x37140ad8023003a) (w 0x1440a18ae31b1e 0x308c075405780ae 0x2940e6801d19e2 0x8bc29b84330a0e))) (q (q (w 0x73c30d401d8a02 0x59c0ad80a3003a 0x1d3c0a1816108da 0x15c0118051000a) (w 0x14200ec02303d2 0x16a203dc1430146 0x14dc26d87850782 0x2cc0bf807b0a0e)) (q (w 0x15c236850102b6 0x14f4011805102c2 0x113c0aa407b803a 0x7403d893b17ca) (w 0x58402b846d0a02 0x7a44e780510046 0x1f1c09f401d8046 0x746c140239142)))) (q (q (q (w 0x161c251841480a3 0x23a025c04b15ba 0x40434c839b173e 0x15e1a480af0d5e) (w 0x17da03dc5430299 0x28e07a8aab0822 0xb040ff82010361 0xc3c1b0821b0c02)) (q (w 0x1802052c0b901ee 0x28a059c1fd01ea 0x28e05588350926 0x28c3e98a6f1439) (w 0x27f2051c4511572 0x146028801d0656 0x10d2075c0610fad 0x23fc4e08123848e))) (q (q (w 0x70c13c413f9296 0x1a6433a869505f6 0x5d6028894682bf 0x126c68a80ab1171) (w 0x4fa0d2c7cf0fb2 0x9b409fc105058a 0x32ec2378240834f 0x57c357834b048e)) (q (w 0x229445b81a7009a 0xc3418588e50b0a 0x88408282c50812 0x19d41ff415f84da) (w 0x13a42c341a78d32 0xd2c2e389610a4e 0x1340d386af0dd6 0x1f1425184a5027e))))) (q (q (q (q (w 0x57c2d98907113a 0x9b416284090616 0x41447281a50d56 0x5d4328892d0442) (w 0x9440c1413f80a2 0x1f6458a8bae82bf 0x28ec4c084b106f2 0x60e1e180671b86)) (q (w 0x11ac3fb830900e1 0x44409584b10876 0x370c04a824701ea 0x2f940338c9108aa) (w 0x164c56087ff0be2 0x15041e1859903fa 0x1b6c32e888280e3 0x19c0c18dc31806))) (q (q (w 0x1df414687d88257 0x1c4355826d0256 0x1504328894711ca 0x50c09f892d11ae) (w 0x1c602889f900a2 0x263c39485cd0cdd 0xc4435786b10cea 0x9c416886808257)) (q (w 0x285c3fe80330426 0x262c0ee894f0256 0x17ac08284eb1982 0xbcc110413f8622) (w 0x6c63e78038834b 0x1f640d8813f0441 0x17ac18881a50936 0x235a09fc0510ca2)))) (q (q (q (w 0x251c4c6813f056a 0x161403880510a82 0x24bc09fc051125a 0x1332038c05100e2) (w 0x217a0d2c051027e 0x162401141b989c6 0x1ac408080fd073e 0x7740a88667142e)) (q (w 0x14cc13682c51b26 0xc440d285eb0372 0x14409f8d4500e2 0x8e028813f0422) (w 0x8c028863d1319 0x4fe286834680e3 0x1944162803d0d55 0x13ea0a8c9f911ca))) (q (q (w 0x864373810501ee 0x16f41cf84bd07aa 0xf6433a89050c22 0x117c35786b30a92) (w 0x199c5e38a17027e 0x251c188863102a2 0x147403886510bd6 0x2f2011c0510046)) (q (w 0xbec55d86290066 0x19743718727028e 0x1c343858a0d0cca 0xb1c340403389d6) (w 0x27cc17d8abb0076 0x1bac350865d131e 0x146c18a83130dee 0x253201dc4eb04da)))))) (q (q (q (q (q (w 0x8e011807180a2 0x8205ec71308c1 0xae2010c93d03a6 0x860e9802104ea) (w 0x3de5cd841117c9 0x99c12485710a7d 0xe8209fc6a505ee 0x2d3c679415180ce)) (q (w 0x239c4ee86eb09a2 0x14a0d2c4eb0cee 0x843ec80ab0936 0x88449680670092) (w 0x8631e88d711ca 0x12645185b313dd 0x52c41b8ca50265 0xbe4026826703fa))) (q (q (w 0x239c33a814705ee 0xd1c21186af0156 0x25842e280bc80a7 0x2f644e87c5116e) (w 0x10341df83811ac9 0x32f448841338816 0x139c274874b094a 0x1044421870f0a52)) (q (w 0x2f42d980670266 0x241435786eb0696 0x239446b867911ce 0x48a05ec2c513f2) (w 0x1abc41b834b04ce 0x239447389c1017a 0xbc40a240bd858a 0x14c185830d017a)))) (q (q (q (w 0x4144fc88e511ae 0x5e2029c6ab058a 0x14c3ec82310efa 0x8c3288143125a) (w 0x5d408280510d56 0x194401082210c7a 0x2634028802302ea 0x3d4183402180a2)) (q (w 0xaec09d893c80a7 0x60c3be89070d56 0x1bdc3758665136a 0x18f449680f70936) (w 0x23944fc819f0fb2 0x84028865111ae 0x86028898d0046 0x2f607c8a6101dd))) (q (q (w 0x48e01086270c8d 0x3ba099c03d13f1 0x17cc07188c1109a 0x2e425487d9096a) (w 0x35b41f0804d0156 0x48c09986ab058a 0xe446b82210ca2 0x840ba802300a2)) (q (w 0x4ce026814681c7 0xe82029c0530845 0x3d41ac413b809a 0x3d409d414b828a) (w 0x163c07a813e82f3 0x213c0bc8b0e827f 0x1ac4473813f0fb2 0xf43558d930d5e))))) (q (q (q (q (w 0x23944fc86510246 0x8418880e311ae 0x86011805102ea 0x13ac0488a7d1549) (w 0x8601080708047 0x840b780511259 0xa446c88b6807b 0x50c2f3878d18f6)) (q (w 0x235c0b0816b02b6 0x1dbc1c28cf68053 0xf446b80290b66 0x59c0ad80510286) (w 0x86028894d0042 0xa6160824f0695 0x2b9201ec72509c1 0x3002028c0f5019e))) (q (q (w 0x76444082870026 0x2462d887c680e3 0x33e0ef81ad0389 0x38e0ce853d0f09) (w 0x316407e80cf0551 0x23740a540cf84da 0x348c4a5875a8247 0x20d424384bb009a)) (q (w 0x2ac05c80b10fb2 0x20d425687aa827f 0x191443e414b8aaa 0xe541e9868c82c3) (w 0x11fc29485250882 0x1ba0b3c91f054a 0x126c091406f8142 0x15d2091c3c301ee)))) (q (q (q (w 0x77c0b3416b8142 0x195c4d786eb011e 0x2a7433c88e7120a 0x59e13680b915d6) (w 0x1a7c0bac9851aa1 0x3f408080cf0ca6 0x18fc181860e819f 0x2aac33c85c3120a)) (q (w 0x1f0443180cf161e 0x15540b381430ebe 0x5e62a78df50172 0x5ac0bc849b1be9) (w 0x14a20bcc7d90a9e 0x34ec28f80b907ee 0x14740bc88110fde 0x5e63ec854f0142))) (q (q (w 0x219a0c1c64511d9 0x5e40c1419f9abe 0xd40b841798a9e 0x34c1c98586835b) (w 0x1f0442d814300a2 0x170c33486788373 0x7160a18369028e 0x1c8434186a11ac5)) (q (w 0x147449286130836 0x2e9c0368958839b 0x7140268bd70722 0x139427b84f50372) (w 0x360c43188690e32 0x5e401c863f066e 0x2ac28e8df5035a 0x6cc590406d8a9e)))))))) (q (q (q (q (q (q (w 0x1d2a025c6fd0096 0x12c06986c105da 0x16d43e488a51196 0xcdc662855500da) (w 0x15d413680390c7e 0x153c6fa81ad0142 0xd941b7805080db 0x37d40a18a9d038a)) (q (w 0x160a028cd8310c6 0xe441b7895904b2 0x1340e6836517ae 0x21a438c84e500a2) (w 0xe431f833710c6 0x2842ba826d02f2 0x153c28e8df5035a 0x2da4315405180da))) (q (q (w 0x323c3528729062a 0x5260a48a9d0cee 0x5241fd80d31555 0x1f2445288cb0096) (w 0x37d403680510b6a 0x18fc19b8cc50aaa 0x6b4050857504da 0x238467f404b8a9e)) (q (w 0x238447940518926 0x12c24980510b6a 0x153c0d681790a3a 0x153c0c1854f1b36) (w 0x16140dd8bd28097 0x202400d89bd0ff2 0x14628e80a10f76 0x1b644382e91191)))) (q (q (q (w 0x1f0c02180cf161d 0xfcc0b38239009a 0x126c0cc40cf8172 0x1b42d880cf01ca) (w 0x147405087d900a2 0x2a43b7405187e6 0x20d46ba88c907ae 0x1b60f785430716)) (q (w 0x17543a181750e15 0x2ae4030843d0776 0x20d424983f3090e 0x1846dd40a98072) (w 0x33e41a8a67133a 0x174444685eb1115 0x1a6c4e0870711ea 0x28740e082a90d3e))) (q (q (w 0x33c2c8879917ee 0x2a405580c30992 0x161403680390c7e 0x1ac29c854304da) (w 0x284028883503de 0x14628e804b0aaa 0x1ae31f859f104d 0x209440a804f1042)) (q (w 0x14628e804b00a2 0xdd455d837101b5 0x2af4375843d131e 0x18fc40584eb19e6) (w 0x6c4de87f919a6 0x1b628e804b0142 0xa2c10285230e3d 0x18fc104851d05fa))))) (q (q (q (q (w 0x12c3ec806d0072 0x934411406d80a2 0x20d41c581ef0a7a 0x14428e804b00da) (w 0x1b410e8de280db 0x1c64434405180a2 0x18fc1e883f510c6 0x14458981051bea)) (q (w 0x126c094406d8096 0x21a45bc80588153 0x18fc1e883f510ce 0x1b424980a90fb2) (w 0x2c4c0b5810504da 0x1446cd804b00a2 0x4b2028c051035a 0xb7408281ef04da))) (q (q (w 0x1b617e85431bc6 0x6cc1e7845f026d 0x21c454a83970a8a 0x111411c86c50776) (w 0xfcc05c8161020a 0x30c55c40a984da 0xeec1eb843d0ece 0x36443e81f71132)) (q (w 0x2a43ec81ef0a72 0x16141f9855504da 0x12c028806f00da 0xe2025c051171a) (w 0x1914028804b01c6 0x12c02881828097 0x14604588ec8097 0x41437b8d2304b5)))) (q (q (q (w 0x12a036caad0a52 0x1a84047404b8c86 0x22e279823480df 0xe4368881d0a85) (w 0x13542c580988153 0x111400582050dc2 0xbf40ce82dd020a 0x9b400287d90172)) (q (w 0x336204cc0a100f2 0x90c0e581bf1a26 0x87c12e80611852 0x30e0ad887d0176) (w 0x7f42c983b311bd 0xb3c61482410b5e 0x143ec825d00c2 0x33e31f80a100f2))) (q (q (w 0x1c2c1cc86d91875 0x3b47008e0509e2 0x18fc067841701a2 0x151408280b90286) (w 0x2642c284450776 0x9b400287d907e6 0x6cc37d80a100f2 0x50c06184450776)) (q (w 0xfcc00287d90aaa 0x1614050807904da 0x85c60d40cf8132 0x33c23984ed0c7e) (w 0x33e05080790286 0x13c410806b102d 0x11ca027c825102a 0x14e40d081430186)))))) (q (q (q (q (w 0x9b404c80cf0b0a 0x1e400287d9009e 0xe41f980a10096 0x13e32286430152) (w 0x23b4035c2ed0175 0x191401c804f0096 0x2e0058892809f 0x67204cc6430a9d)) (q (w 0x12c01c820900d6 0x9745ef406b809e 0xd447680bb0072 0x12e027804b00d6) (w 0x12a027c2ed0071 0x1634207404b8c8a 0x10e46d6805480d7 0x41e686630c2a))) (q (q (w 0x15602589f88003 0x41446b81510441 0x2a602a804b01ea 0x48a061c28d11ad) (w 0x194406187d90172 0x12c35588d70c86 0x188c02c40c38142 0x9b445e84eb0e32)) (q (w 0x24b4055863f0b66 0x28435586430ca2 0xaa410a8c9880b3 0x1a9432b8a4f05f6) (w 0x19dc33c82c7057e 0x1f1402c81450f72 0x1aac13685b3113a 0x16632186510142)))) (q (w 0x10f42ae803b06f9 0x13ac01985d30ba2 0x9b42c288cb0f26 0x2dc05588a50f92) (w 0x88446b83f30c7e 0x1aac3218651116e 0x338142 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,479138344104275398406549013151618129059850),(2,1761313),(4,11879653521),(5,128657893703713),(12,12215115830),(13,15704965174),(14,9150643533478849101855),(15,9298167925029865488417),(16,136352328269855),(17,4198810400709563766922617561538582),(18,8486511185786644996129),(19,950373332574011551),(20,11806425149669825126432),(21,127008022847647),(22,309515236545769524621889232925),(23,567608602161276519391595796357003050434577),(24,37782916774043986778521632),(25,2620650656830293157469358048216337031469678615),(26,15235399794),(27,1414163272303001611),(28,174),(30,9298217483321558515866),(32,47189622319123981246824399612898648081),(33,710640149700285549333606301718),(34,710648308621402374773447770127),(35,1117019715006816370),(36,69520319015320778973880379),(37,127006546542623),(39,15503728785),(40,119860592787552),(41,436958948710481234456654919306464085663766),(42,128655813984287),(43,10505680474750054669412210551738883693013318754322),(44,38219848616447165271004144529372864538),(45,70424393627088876133285920),(47,67797768039999964398932169738355474454),(49,105563854987328),(53,932356185285542030),(54,36225154660049913781514436500005314574),(55,130870463116266168224366623),(56,1121525515335164018),(57,64470093344386203849759068954793607185),(58,927847086959067169),(59,129205167005838),(60,12214255649),(61,128658364293235),(62,284745856257174233466464870422),(63,13893066935),(66,15705055338),(67,8265006138415519318049),(68,1950089428668399638),(69,4612095891077415190557),(71,93695994163116321102151711),(72,15704399907),(73,14161666199),(74,1067469673812541582),(75,127008090218582),(76,15503843521),(77,12618117929805699014681),(78,15772426423),(79,1058472918575866001),(80,1581239),(81,571994494771501847447356047391),(82,17780452924770279123413677870332239901),(83,30908100600998149182582123385996894218),(84,7121280978193804943387),(86,127006882013353),(87,284745856294081232413839851546),(89,51687297549436662562676758),(93,106112536551457),(94,7933054828629254676630),(96,571990864525631769989467275296),(97,581898014274033608346258636831),(98,136354945843383),(101,14315123814493904920648),(102,11601353006101201503134279967886823547722038141069315061047313),(104,9664471073),(105,1842004685469507611),(106,164715609056293214608402239853931062886425),(107,1441245343609454624),(108,1058472921126330575),(110,8006819269330750095513),(111,623989487689375270816709279792),(112,972895730905170071),(115,12953542829),(117,8523382166934332498065),(119,14228750536),(121,12550774955),(123,871580820129416288927610495008),(124,119311441690777),(127,1824007879146070043),(139,101716906524814),(140,69823841746828046554751146),(141,123159195344929),(142,2332717292293651395036583345496090),(144,129208119910464),(146,113262248452210),(149,6510963002542203947807878729392159),(151,8265006138415116664865),(152,136904701427881),(153,1288108110657085466),(154,10738720918),(156,16711803063),(157,1058466322848104463),(158,1008903634921177121),(159,389324404664698830578083149166215768039447),(165,9187518998432672448654),(166,15503999183),(167,15503843530),(170,123709286916303),(174,581898015011997952938223976562),(175,4169401060404111015953),(177,12953485489),(178,864778000075456545),(180,105563787370529),(182,309514329630174497402702463008),(184,16644890850),(187,1008911880117420065),(189,83569393803297),(190,5111707020012651614580096152895518),(191,71032915284526946693070962),(192,864777997390716961),(198,10671562897),(203,15503646784),(205,581888338956221946707763789855),(206,15705309280),(207,9150512885652033036366),(208,2332739577330310879208094925471775),(209,111611974123661),(210,710642567847198789508945674266),(211,8377068488243220769338017951662106),(212,129205166882958),(213,14429937823),(216,118209983733875),(217,194620672491619),(218,41376765168363263384443223655139500058),(219,14905419600110310195234),(222,15503532199),(223,12081004712),(227,2535585955985303265378411156332566),(228,12349530271),(234,46848273857044879218393120),(237,129206643695786),(240,6368961373795884011951493940174897),(241,13825671192),(242,277330306866150144393750085666),(243,109412145684622),(244,129208120205519),(245,129205569708205),(249,15772164269),(251,8265123232001669980187),(252,71947000857817277339220382600986361878),(253,4560672553392917500976819464418758313734570015),(257,127005875159182),(261,102266863558771),(263,284754017687187867269845041178),(270,129208120107122),(272,15436824666),(275,1396198901304148006),(277,539778430713542864487787716640),(280,74961887327304886010978391),(281,614076294640216583453972627486),(282,37782326473739374294351901),(283,15772115095),(284,284753715345052498620269723679),(285,788225053955506321),(286,47524647472957889377966116950988480543),(287,96768433111182),(297,36225235698085299616916780016313040927),(304,15704752156),(308,7626493056676983223126425174900808),(309,12550856818),(313,1008911879848984609),(314,100617462112370),(315,102816485367922),(318,6936818044912748806259),(319,1121524412870746278),(321,2454411750218125035474440857845791),(322,710615365687965782955581202463),(325,16913350780),(326,1058466323385409711),(327,129204361732241),(331,7969808679346279465096),(332,842273747042017394),(333,8671010108833265868823),(335,39050494402023955194540573574253772831),(342,102816686727334),(343,571983611118188938019704406047),(344,1666451723256750181),(346,1135036313882026191),(358,1058472920656568463),(359,1058459725644292241),(362,579393721486876025016562384936),(363,13893034160),(368,129206509215889),(369,1670871199909281824),(375,1008911880117485601),(376,118211392954391),(382,15705260122),(387,794823699591872109683300106262),(396,123617277192009961460531234),(398,1135009371148263485),(403,1139535512979595432),(411,1135043459364593779),(424,1032479775902164654429017956383),(426,7600878292668978028559),(435,156547503123621811077211596800599508926496),(438,837769593967476787),(443,136903762043084),(464,1058466322848104590),(470,11141234737),(474,102816485294234),(477,2332739577330310856690096788619295),(482,34231515423619814515075923824446013471),(483,121510733349021),(485,16926990841650492131721241),(488,1135026966690013277),(494,104576326562183576145059869),(496,309512515282083774287235506198),(497,1589821252104175642),(498,1008923974476628057),(502,1116995523670302840),(513,138553901154417),(514,12987070831177367224400),(516,299616248522722925113529073690),(524,7140032177226189398194071995605024),(525,123159127916625),(528,819738702582046743),(529,19647258430245742634549270),(531,871575679870109442291643645984),(543,123153624596544),(547,460560846853634004508767567904),(551,120410819158130),(553,118211392749710),(556,118211392954527),(561,224307486441571),(566,1277980),(571,73752592536779443454320793),(572,71284395073505132211378290059744043040),(573,1892519),(591,1414215499172503594),(592,1040433780786118771),(600,1139531116342493384),(603,9187460451637516640371),(609,986399382491603098),(610,623992811276126011666770133146),(611,1008925627905581208),(613,129208053063867),(620,9150296712868308394014),(622,12618090910408166268998),(631,1117006518786801784),(644,136354542354552),(649,842273747646120104),(650,37783396492986988307603485),(662,36574286205931623916429337),(664,9298167939323516395550),(670,129208120270962),(671,15705358563),(672,15436898419),(673,15705333875),(675,6899906540717217112215),(679,16644890831),(680,1049437680969285774),(698,13825916982),(699,86745039725303814443991066),(700,114363102470286),(704,13892976806),(705,136355079848104),(707,1837523629186318408),(717,13892927654),(718,702645114417717281),(726,100616052662417),(727,138554371571884),(740,93695994163116321169399833),(748,134705409581170),(750,124808731189362),(753,134154512908402),(754,1099002567986659442),(762,623991301299312499258460430386),(765,136905641074802),(766,1121520564580032626),(771,1135041810500321395),(778,15053106169082507141192),(779,1053944579131490446),(780,127006143668339),(783,10671571097),(792,1884267),(794,127005338452127),(805,102815948292238),(808,16644882552),(811,3449143),(813,1418687215110324256),(814,3547451),(815,12214255646),(818,3547423),(819,309521584070535900715809177632),(821,1013397337870123150),(823,94905288935630121780789279),(824,3514653),(825,3547421),(826,3383611),(829,103367400765086945107173401),(830,113813010628679),(832,32040223802813787805122570),(833,869290946491195534),(834,3187043),(835,1135012671697158205),(839,127008090284191),(842,11437526296992653131814),(844,3383607),(846,29319845686869884500394006),(848,3547447),(849,105565264421008),(850,3416379),(853,15436529718),(859,3547457),(860,1058472919649796238),(861,117578587760863920963969046),(866,26297162157928485549760538),(867,869297544567799922),(868,8670987648019868377263),(869,262473514573395310948597170186),(871,120407261962397),(872,127008761307311),(875,284755528881373903497283764246),(881,3514715),(889,37783101264017565484982304),(890,11585118278274758623261),(892,11806461178467179749408),(896,1187983),(899,3416435),(904,1302671),(908,37783396492999085485949016),(910,9298276030116244635762),(911,86441553801713007995387935),(916,3416445),(917,123709756661965),(921,1058469621718966414),(923,1040433780786192499),(924,309521584070576445756839034909),(925,11437526309087280939033),(927,8265105228602438516848),(940,1013430326775996573),(945,1117015867252736089),(948,12349530265),(953,7896134288640320413774),(957,126457662898204),(958,36574175444400187866800160),(959,15503999127),(965,8633940996796946661425),(972,1040437628540108969),(985,1121511768487010418),(1002,1040449724912812182),(1003,8523382166934332252302),(1004,1753174),(1005,6752305564330484818070),(1006,15200680102428179562528),(1007,4612122915974116933661),(1009,76170997641370311213834382),(1010,1017933376915914866),(1011,1932094823784398922),(1012,113260301795358),(1014,309514329630138468605683433504),(1024,10604191774),(1027,10604134430),(1033,102266192576654),(1046,67706745768919601726627870),(1050,127008090284239),(1054,1121523315238363340),(1059,37783174906860529969782809),(1061,309519769833269774274917711901),(1062,7933036814230812278926),(1063,299607786041985620508739362830),(1065,539798076791228337436114542617),(1066,16980426816),(1070,990912328974811250),(1071,15705358542),(1074,842273747041992818),(1077,8043744286519219970071),(1081,8634085150470546735193),(1083,37222805907830878543908830464879026208),(1085,9298122867041077305433),(1092,842273197286178931),(1095,76473229046743719797670030),(1105,864776897878794299),(1108,9334894774494520754291),(1109,309519467786282299260091490318),(1120,968391028141899890),(1131,1884366),(1132,126453434687504),(1135,284753715308100463677694885914),(1136,127008090284185),(1138,1884334),(1139,3383583),(1142,15034073184),(1143,9150621011629736509529),(1144,11437373169657520209951),(1145,1117015863091658841),(1146,10551947470165694996502),(1151,19647110820264355939172366),(1153,1035907085978312785),(1154,3449209),(1155,36574175444400737622622240),(1156,19647073926779507122053142),(1169,8043748803869656170655),(1170,36574286124865180886564896),(1174,15436873824),(1176,8486484160886587252763),(1177,8634058125027579388063),(1178,1040418382992457758),(1187,15436562490),(1188,14020088505352482938909),(1190,15436611648),(1195,871575682010008341325995057232),(1197,1013423728900579470),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1207,1058466322848080014),(1208,69823731201489187250503822),(1210,19647258394216945615552526),(1213,968361891486441614),(1214,932341340871843994),(1218,3514721),(1222,16913318012),(1223,3383643),(1225,2842939),(1226,2580767),(1228,29319845686888028321480733),(1229,12766061198457352970266),(1230,1040449725382910154),(1232,1008893737302753358),(1233,932356186829086879),(1235,2629943),(1238,12654984380961251581974),(1242,3383639),(1248,3514655),(1251,113811266027679),(1253,13825720350),(1255,13825998912),(1260,18136064257745605194104854),(1262,3416411),(1263,1058470171944542378),(1264,111829918476942290041921591),(1269,10671497359),(1270,1134992872366907451),(1276,1917158),(1278,1917102),(1280,1135030266030686301),(1282,123159598211216),(1283,127007553347726),(1287,3039553),(1289,1116998273120780461),(1299,87421510336535),(1300,9298275992726473170974),(1303,1116976274834137143),(1304,127008761258159),(1305,15503999119),(1307,113810192195734),(1308,74961665682618988334882871),(1309,1058466322848465038),(1310,309521583664748076135027572765),(1313,109413219557518),(1318,96218677321870),(1319,11585073225236054728730),(1324,113813011087519),(1326,129205166981262),(1337,936862535503962271),(1338,8523404683283000508560),(1359,11812552870),(1364,129207784546474),(1365,29319698112917294823981078),(1367,1022573837773095336522956595222),(1369,36574175471427282584936465),(1373,12765709902292852490266),(1377,1139539913509298381),(1379,12765583798203610259485),(1385,8265006121920630620221),(1388,26296202859679909463449626),(1389,26599578080272879938953242),(1393,1008911880251637793),(1397,10551929453568162258958),(1400,29319845722928921377816598),(1404,12987070831177165439005),(1405,26296202859679909463449614),(1407,1058466873409683661),(1409,27808651527870649867649046),(1411,136904701657257),(1415,10551929453568162258970),(1416,1860102650487038022),(1417,14631419994),(1418,1117015867252408409),(1422,96218006151321),(1425,940939013525403965817992208413),(1426,15772115115),(1428,11812593834),(1430,113810192195737),(1431,113810125070489),(1433,113810125045910),(1434,113810125013019),(1436,36573843362462369485094944),(1437,1008892085954682913),(1438,9298217483321558556876),(1442,13892722831),(1443,1135036313881764015),(1444,103367622207080622914215958),(1446,127005942538393),(1448,129206173704365),(1455,102816753819818),(1457,113810192195738),(1472,129758144512187),(1473,1135026963334570077),(1479,87421711761553),(1480,986376289995956369),(1485,12987052816778589241376),(1486,127558852591799),(1490,8523382168583667310797),(1498,118761685901471),(1499,37782916796570231252451357),(1502,91819959640206),(1507,11806479192865622130720),(1508,11806479192865622065184),(1516,1695887),(1523,96218677321873),(1526,114363102445727),(1529,127558852665510),(1537,1058466322915647630),(1541,11585253399457786454071),(1552,8670983144970063831185),(1558,12349530255),(1562,114363102257303),(1564,11812552846),(1571,124806650757288),(1576,1135036313881682090),(1580,11437499272096421175318),(1581,8375664084311025746090),(1584,7600923335263932358715),(1586,702645114417979425),(1588,129205234262170),(1589,13892837519),(1591,1008893188151312417),(1592,121510666289355),(1601,1135036313881641003),(1604,11806956639297712128032),(1613,106390084321065885076029457),(1615,127007485984943),(1621,11437733493362508881970),(1625,9150404801458388541468),(1626,13651113095329869389874),(1628,11812520078),(1629,3288653839),(1635,9335061411529963667552),(1645,113643491624268673533354039),(1648,111829881506892948957519927),(1649,9298212975316300472413),(1658,864774698855833633),(1663,9150512885652569923662),(1664,9150422813660022513722),(1665,1134992875521319005),(1669,54408008319310178454085665),(1670,15503646887),(1671,11409866894),(1672,8670987648569691291822),(1679,16913121404),(1686,891791900586811473),(1687,7895909108658951888924),(1689,9298140883638609731611),(1690,7084369463005371957271),(1691,8486484144393913065499),(1695,126458871267424),(1696,138553901826172),(1697,67707742032707874103959633),(1702,15436333086),(1706,136354878570616),(1708,1013397337870090382),(1715,118211392823450),(1719,12765561280206010277919),(1722,981886980864598043),(1726,126457663193152),(1727,8265123235304366096417),(1729,1917134),(1731,10671595673),(1732,10738720921),(1735,1008911880251736097),(1737,96718677800160054364004384),(1741,13825949754),(1747,11806974655895244832800),(1752,127007485976746),(1754,129205167079578),(1755,309519768837001462063827255318),(1761,1058466322848489614),(1762,1008911880251703329),(1764,113813212414094),(1765,12953460881),(1766,1441943),(1768,1499303),(1772,71032029719193326229643328),(1773,15705047104),(1775,1058455326389821582),(1776,12953026672),(1777,15704997946),(1778,128655344058510),(1784,702645112874147868),(1785,136904701304985),(1786,16644685944),(1790,1053962173465026702),(1791,8634058125026035843231),(1795,15571148998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457464 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9417d863f1905 0x16401981450cee 0x1504110892d03d6 0x30c05086ab04da) (w 0x12c02a80a9125a 0xee17888d68067 0x22f40118c9b11b1 0x19c01140598b66)) (q (w 0x239c37580591196 0x235c31f803b028a 0x9a42ab89028077 0x13ac1ca8061120a) (w 0x10c33c84e909ce 0x2c3c1418adb1556 0xec3ec82310172 0x88401986430ca2))) (q (q (w 0x235c49686ab0186 0x15402580a10152 0x290c51d40338072 0x2ec46b825d00c2) (w 0xe401980550096 0x103a01dc04b125a 0x1bac1bc898f1336 0x10e275840515e2)) (q (w 0x378202ac63f1179 0x104402180550b66 0x194424d8007011a 0x18408282430c86) (w 0x235c472822104ba 0x2e4025815b0176 0xcc03c80050fb2 0x12c496803b0142)))) (q (q (q (w 0x370c0ae80ee8067 0x12c01989468077 0x3e407080bc8067 0xca021c0ef0702) (w 0x157c04d40338c8a 0x12e2d9876f0e76 0xf0c0138069111d 0x1a45de861680ab)) (q (w 0x326c41040598072 0x18640a873d104e 0x16451b806512dd 0xef41f3885c80cb) (w 0x153c3d64067974a 0xcc32187b10b66 0x25c3d6406580ca 0x1c642d984930936))) (q (q (w 0x1ed43d887b70a62 0x1ea4321863f100e 0x1c72046c0650066 0x28140fe859111be) (w 0x268c34182450766 0x30d400980110fb2 0x1a407a81571246 0x8844a3897d004e)) (q (w 0x26e31f864311ca 0x190c04680650a9e 0x28432f808d00b2 0x23646b80658066) (w 0x272a02ec05d0d05 0xac01c40a98066 0x106c02d8df48057 0x4c02e87630ad6))))) (q (q (q (q (w 0xe401581d7163a 0x2a431f8337026a 0x23b4046864300ca 0x1943f4405b80ca) (w 0x55a02ec03300b6 0xd4046c77f1466 0x16c02e806511ae 0xe464f87ac80b7)) (q (w 0x1ec402d85b306b6 0x370c21d405d8066 0x29ca032c06914e6 0x34442c98b3d07d2) (w 0xf0c03240b78786 0x13e438c40658072 0x2ee4108827104a 0x18fc05b81e90a81))) (q (q (w 0x1722061c05d017b 0x33e44587650592 0x23ba05dcd010175 0x22f206dc493106a) (w 0x1bdc32e82211646 0x1bb439486eb131e 0x3844b8883481c3 0x16cc23680db084e)) (q (w 0x33c4c783dc81b7 0x11e4213869f0dd6 0x1a406d87d90ec6 0x11b405d8b830072) (w 0x232c28a8886819f 0x11b405d80cf1192 0x33e25b814a8177 0x1cf421288770fb2)))) (q (q (q (w 0x38429340db928e 0x3865c189030f1a 0x127443d884b0ec9 0xd9a071cb831a5e) (w 0x1a02072c7870ef2 0x316415485ef03be 0xbd401b862d0b42 0x1d9418b8949016a)) (q (w 0x3941ee826d111a 0x1c2c396898f0562 0x11e4375869f0d52 0x33c3ec80e3084e) (w 0x1a406d826d01c2 0x2e0c1f985b30072 0xfc25386ca806f 0x2b1c57c894907b6))) (q (q (w 0x1b8c4c28727023e 0x110c35486750ce2 0xc5c11a80fb0dea 0x1d2c3c888cb110e) (w 0x2084452836d0ede 0x18fc5c180bb006e 0x16141f980a10186 0x1740c48193031e)) (q (w 0x2684067403780b6 0x2264222892d0fb2 0x226c5008515046a 0x9b405e887d0c7e) (w 0x62401b88170f12 0xde1f9805b00ba 0x18c201fca730071 0x2142a189fd0da2)))))) (q (q (q (q (q (w 0x1760548037806e 0x21667f85b511e5 0x249439c82c90ee9 0xcdc23680851bea) (w 0x63c31f8d9b0c86 0x1740c9841b0312 0xdc476803700b6 0x1e546f88ab2806f)) (q (w 0x17639a87530f1a 0x2edc16485bd1479 0x17445e88ef0ed6 0x3d4513405d8b66) (w 0x1a841538041010b 0x1bdc2ac85730ce6 0xb2418b8af9147a 0x232c68188f3116e))) (q (q (w 0x22943b7874b0f22 0x239403486510f92 0x240c02e404191ae 0x19444a380410b66) (w 0x17629e81708083 0x63c0c981890082 0xdc02d8033100e 0x23b2020c6430c7e)) (q (w 0xdc020892d043a 0x360a020c9f9006f 0xdc020805b8a9e 0x104432d40378c86) (w 0x1dd433d888c8083 0xe408a897c80d3 0x2ee10380388153 0xe205ec2570071)))) (q (q (q (w 0xb3c01c40c3949a 0x38622c803881b7 0xe2071c9330071 0x2ca401c40e597ce) (w 0x3e6364803881db 0xe208fcc5b0071 0x151c01c41239842 0x4b66d880388253)) (q (w 0xe209bca310071 0x376401c40dd81ba 0x5266ef80388287 0xe20a5cdff0071) (w 0x2d1c01c41518fb6 0x5863f1803882bb 0xe20b3c4c50071 0x46401c409f813e))) (q (q (w 0x5ae1f680388233 0xe20b8c4ef0071 0x154401c4175851a 0x60e31a803882f3) (w 0xe20c4c82d0071 0x49401c418f8476 0x64e3cc8038824b 0xe2053c0a70071)) (q (w 0x15401c4027804e 0x1ae035803880ab 0xe20ccc28f0071 0x69c01c40eb81d6) (w 0x1600287d88073 0x27820d3c0331a99 0x28ec04d41ad9452 0x56c63581570026))))) (q (q (q (q (w 0x26e46b81a7006e 0x6e60ad8d8918c9 0xdc0ad805910bd 0x26404dc09b034e) (w 0x14e4670853c8133 0xdc02780d0834f 0xde04c88ed0136 0xdc05080330cbd)) (q (w 0x124c24e80968067 0xce3228032806f 0x3532027c1c113b1 0x160204bc0330042) (w 0x296402a8083002a 0x2b0c1e18065007e 0xcc4a640558a82 0x26d402587d880cb))) (q (q (w 0x1abc6b3861f0d32 0xb14204834701ea 0x34b447985288133 0x55c00a8185030e) (w 0xd2c1238dcd1972 0x29a04dc6af0dd6 0x1a5462c81070386 0xc3404d86990072)) (q (w 0xcc2d980990092 0x31ac496826d058a 0x3d402484088133 0x2fc4bd8b33030a) (w 0x1df448387d911de 0x8846358099116e 0x25c0198947125a 0x2cb40bd4099858a)))) (q (q (q (w 0x264053c15b125a 0x194404b805500ca 0x2ac59a405591ae 0x124c5da87d88133) (w 0x2fe16289070efa 0x1bac25883791621 0xf0c07b8dc31476 0x2cbc02540d18936)) (q (w 0x1c5c02486a1136a 0xcc66d8b390e42 0x45430f4049858a 0x41e3b780f7965e) (w 0x221c024855701aa 0x3843ec8b1501a2 0x15449680bf116e 0x31ac03282c5128e))) (q (q (w 0x19404b80a7012e 0xcc32388d70ca2 0x10e46080428093 0x27b403e80990811) (w 0xe8202ac2c50f2e 0x127a04ccc6b0216 0xf0c1d0806b03fa 0x1066018041017f)) (q (w 0x3622068c63d0091 0x11d42f240d58322 0xcec13d88df0282 0x7f41d981a30b22) (w 0x103c4ad850f0d46 0x37343ec8d0f1026 0x32400880130e66 0x3564013822101ea))))))) (q (q (q (q (q (q (w 0xcc0c580990cd6 0x235c63582a1128e 0x34dc279802e804f 0xbe45e87470f1a) (w 0x12c3ec80c908a5 0x2a40c88195005e 0x19d44da80bf0442 0x1be435786b10d32)) (q (w 0xfcc6358027063a 0xcc4a3894d11ae 0x12404b80d10b0a 0x12401380a8805f) (w 0x25c068802f02b6 0x48c2ce402791ae 0x1246c488d70132 0x19404b802f02b6))) (q (q (w 0x24c2013c651004e 0x2b6457d80f50276 0x12631d8026805f 0x88407a83c30985) (w 0x123c3378a4f0702 0x1abc05584bb0cea 0x2f1c6db87d90ed6 0x22f40178311108e)) (q (w 0x9b402480270bea 0x353446b8033129a 0x94c0fe89de805f 0x16cc465831112d6) (w 0x15040248585005e 0x2534496894704da 0xbe6a688d70066 0x13ac025c6f3015d)))) (q (q (q (w 0xc442d982211262 0xa7c2018033129a 0x235c6a6802f056a 0x124019892d129a) (w 0x1fb2017c9470a82 0x13ac37980310b7e 0x2a62d988bd0622 0x2ac33a8c0b1665)) (q (w 0xc445e38db70d5e 0x2fc1618106817f 0x2dc11080a91196 0xbc496894d11ae) (w 0x15040248033128e 0x25340b78d4c805f 0x2de0178033125a 0x56c0198d89025d))) (q (q (w 0x19405388d68193 0x9c320802f016e 0x2de3208026805f 0xde457f843d0d89) (w 0x1f6407a8111078e 0xe846e18a3b0076 0x201c46b8bd902ea 0x2134021403b805e)) (q (w 0x149c05587d90822 0x1bb43b78023161e 0xd44429804d0cee 0x2a427581051156) (w 0x2634188803b0442 0x19449688d7100e 0x2dc0178049128e 0x10427c846c8047))))) (q (q (q (q (w 0x5b2017cc6b0132 0x3dc1f2876f0586 0xbc11080a901c2 0x253446b898d0622) (w 0x124019892d128e 0x8e01386410046 0x36241398b9105dd 0x29c6a6402f82b6)) (q (w 0x24b44a688d702de 0x9c32080230066 0x9e16183ca8047 0xee41881c7105d) (w 0x10638f89950cdd 0xee3cf80b90075 0x1b6c16180b50111 0x472021c0690eea))) (q (q (w 0x2cbc34387971a66 0x226c44684450086 0x10e13680331082 0x1d7469a849d0dad) (w 0x209a024c781165e 0x32ec5e440438086 0x195c3578aeb011e 0x1aa435386751382)) (q (w 0xb0c05a8db680cb 0xd1c4d388f080d3 0x1ea424d82328113 0x8ac445408f8f6a) (w 0x153c011409990fa 0x2a600e89ca814f 0x102205bc0330046 0xac05b40d181f6)))) (q (q (q (w 0x108205bc023014e 0x24943758aaf0c3e 0xb1424d8b9b0efa 0x2e3c20d88ed1bea) (w 0xa844e7808f0216 0xcc011801d014e 0x1f4388808481c3 0x1df445187910812)) (q (w 0x3844768df5058a 0x366c3ec89cf011e 0x8c00e80a70542 0xe404d40858066) (w 0x23b44f58b8f01ea 0x79201ccdf5058a 0x137466d830d06f6 0x26d448286f90696))) (q (q (w 0x1bac37785ed0d6e 0x106c5cd89250dee 0x1df43e488630072 0x23b46fa82c50936) (w 0x264047826d0aaa 0x366c3ec89cf010a 0x8c019801d014e 0x1df422340398542)) (q (w 0xe44768df50936 0x273c0428099088a 0x2dc01980a70fb2 0x36401980a88073) (w 0xe4011802b0046 0x6b45078d92810b 0x7a43d3863d0f6e 0x1e7c4e587b50fb2)))))) (q (q (q (q (q (w 0xcc011801d0f3a 0x366a047c0850072 0x20aa04cc0230a9e 0x26e41d85b50a9e) (w 0x1d82053c18b0d9d 0x2ac05a81530322 0x1e0c204807d01ea 0x25a203ec2c518c2)) (q (w 0x228c0c186f903fa 0x29c6fa807d0b6a 0x2a613687d90a9e 0x67c333863d1a3d) (w 0x26b45a440b79bea 0x2dc2da876f0842 0x153c6fa8b131b12 0x15205bc2a10316))) (q (q (w 0x2fc28480bf0c7a 0x228c068879080ab 0x37d4589807d0b6a 0x234202ac0b700aa) (w 0x2cbc31e8cb30116 0xb144458df5088a 0x26c0548055145e 0x8c047809904da)) (q (w 0x2143ec80390066 0x20043da40398542 0x760198023003a 0xcc02ac16911d9) (w 0x8c01c801d0a9e 0xcdc29681e280fb 0x36240538b130c7a 0x5cc0f140859bea)))) (q (q (q (w 0x2142a7846d01aa 0x742a7807d00c6 0x140ad80230066 0x174011401d8072) (w 0x7b40df401d803a 0xe607882971426 0x8c25d883511d9 0x7dc0138767003a)) (q (w 0x205c13680331062 0x17631d801c804f 0x149c6a1818d0835 0x13e4354898515f2) (w 0xcc343846d05ea 0x211c47081e280c7 0x366c01589cb139e 0x20f402e80331a3e))) (q (q (w 0x1f6011801d06ee 0x216a042c1e90045 0x15c0f088a50b6a 0x293c16081af01fa) (w 0x5bc032808905ea 0x196188826d0b0a 0x361c03181fd0305 0x272c017806903c6)) (q (w 0x366c4e7826d00ca 0xcc04288ed1a3e 0x1f64011805d0aaa 0x53a031c07d005f) (w 0x18e01180630782 0x211c0f184bb11c1 0x347c6cd89cf1396 0x7401980658056))))) (q (q (q (q (w 0x18c017805d0046 0x161c18c834880c7 0x126424a841d0b8e 0x13ac01483670a4e) (w 0xa40b480868053 0x1b944c786b70dd6 0x20542758445099e 0x20344108817104e)) (q (w 0x161401987bd1032 0xa602e80230aaa 0x8a01dc03b1081 0x684446407d829a) (w 0x1bcc02b408f8f6e 0x7ec2ea805f0892 0xb0436d86f70e1a 0x21ac04481f9057a))) (q (q (w 0x221c43f87a70f86 0xc4413682a10fb2 0x1ec437982e280af 0x15c02084eb034e) (w 0x9b43ec85550b0a 0x21f202fc3110a72 0x23c02f87a90082 0x9b43ec85850076)) (q (w 0x16440c1805f8a72 0x8c02e803300fa 0xfcc3ec83b30052 0x264c17a407d80c6) (w 0x1e7c2988311099e 0x111413688df020a 0x1c2c29887e68133 0x165429c81a70776)))) (q (q (q (w 0x7c222809903fa 0x7e13685851afe 0x31ac0ab80130d71 0xa403e815b003e) (w 0x18c02e80330766 0x7e3ec802307e6 0x2bac240804d0cf9 0x1bdc3758665136a)) (q (w 0x40c365841d0a4e 0x1f61f980b91606 0x53a043c0c9010d 0x8c00e883d003e) (w 0x12a00fc05d0b5e 0xf441e28253020a 0x23b468f89cf1396 0x366c2c280331626))) (q (q (w 0xddc347404b80ba 0x78c6c3846c8133 0x1114034c0690116 0x2c4c13680990fb2) (w 0x366c0258d1f139e 0x18c011801d0066 0x272a04cc01f00ba 0x23b44e7816f02d2)) (q (w 0x7e019801f0132 0x1e7409f80ff0d39 0x1a1c18d8b2f036e 0x1adc332875b0692) (w 0x1bdc15e82c30582 0x184212815f04a2 0x209c40a873d09d6 0x20644068821102e)))))))) (q (q (q (q (q (q (q (w 0x8c15080330f7a 0x5f43d44061803a 0x104403640998066 0x9c24984bb009a) (w 0xa8441a80cf133a 0x118a013c01d0046 0x21f43e1805703f6 0x15e443887f111a)) (q (w 0x22c446580cd0ea1 0xa0402b80410f9a 0x17c01d8b07037e 0xcc04c80270fb2) (w 0x182c01185550b0a 0x9b41df83f3003a 0x18c00f80db00c2 0x83c06f405f80ba))) (q (q (w 0x2cbc07a86871402 0x189424984c701ba 0x99435181f10c0e 0x15842b28cb9048e) (w 0xcc0ed859303fa 0x33c01f8a5901b6 0xefc1b88c6b012a 0x17c63580cf0fb2)) (q (w 0x18c02e801d00c2 0xfe011801f01b6 0x2b8c1398b2f02ed 0x7c01980db007e) (w 0x11140348d1e803f 0xac3ec89cf1626 0xcc6cd804b04da 0x273a01fc05d0046)))) (q (q (q (w 0x5bc4e5404b8066 0x12e02a804b11da 0x18c019801f007e 0xefc0138098803f) (w 0x8c41e802b01b6 0x9e042805d003a 0x122015c033101a 0x1f6401d84450116)) (q (w 0x20bc13684eb0056 0xcc40688311082 0xae042805d0542 0x126424a83b300f9) (w 0x1f6422283670052 0x36c4e3883d0f3a 0x205403084eb017a 0x20644108817104e))) (q (q (w 0x8c2aa85850f7a 0x2ec1f9805d003a 0x9c014c085003e 0x2c0c24c80ca804f) (w 0x41411c80b90d0a 0x23c3db84450366 0xee13688b1111a 0x10404482bd00ad)) (q (w 0x10618887d904da 0xec02082e102f9 0xac3ec801f0aaa 0x9c1f980290b0a) (w 0xcc011805d010a 0x226c02087a88077 0x8c2aa85850076 0xa4015808500ba))))) (q (q (q (q (w 0x89c599403b804e 0x2bc35780f50d32 0xc4412381c11792 0x31ac02189c71a1e) (w 0x9b401387d90076 0x2ec042802b0052 0x194013c01f00ba 0xcc011801d00ba)) (q (w 0x9e013803f005e 0x8fc37281c100dd 0x4f43cf8b451ade 0x50c275844515c6) (w 0x20344188841105e 0x140ad805d0066 0x7c05d8063004e 0xae01980868053))) (q (q (w 0x2b8c09e8b451871 0x8fa017c1690176 0x2d1405c81f7009e 0xcc571813d0f52) (w 0x60c01580bb000a 0x9b4017889b0622 0xcc05d80290056 0x9c00f805d0046)) (q (w 0xcc025400580c6 0x743208005004e 0x7e011821d000b 0xf0455480b30079) (w 0x9c09b80ee804f 0x14f40bf8d1f0622 0xa6c00f8d9b139e 0x7431d8585126a)))) (q (q (q (w 0xcc1508023000a 0x347c14288f4804f 0x273c01380511626 0xa6c00e863b0066) (w 0x161449a801f1b36 0x366a013c023000a 0x7540ac4029803e 0x60c3bf83ad03fa)) (q (w 0x347c188847b0e22 0x18ec0198029139e 0x14011801d0a7a 0x273a00fc01f004e) (w 0x140118033043a 0x9c0b788ec804f 0x1410e8585126a 0x14f4046801f0046))) (q (q (w 0x7c0ad80050046 0x82002c01d0c82 0x144fc401d8c82 0x140198dda803f) (w 0x1403d8d828047 0xcc00e4027803e 0xa60198646803b 0x2cec67a8b2f0301)) (q (w 0x360c00585b1112a 0x146f1402b9bb6 0xe2c6e4883c805f 0x1402d403b98d6) (w 0x12ec41a403d803e 0x10631d803c807f 0x141425f844f08ed 0xa2a021c0eb0bf6)))))) (q (q (q (q (q (w 0xbf2024c0050082 0x1ebc16180b107c2 0x20f401d876d00ce 0x2baa01dcd83007e) (w 0x40447389850002 0x108c35786b501fa 0x22840488311178e 0x16c401d87d90172)) (q (w 0xf4011801f0092 0x60028027005e 0x11b42f182670059 0x1f5c02185fb089e) (w 0x34c587402d968a 0xc4357861511ce 0xb54016878b1792 0x126424a80010582))) (q (q (w 0x22840488d830066 0x1242d8803b0fb2 0xbc01e8023003e 0x2f1a025c005004e) (w 0x1aea027c31100a6 0x1d244ba8073008a 0x2284188802d0f16 0x12c15e8000805b)) (q (w 0x360c019802d0932 0xec3ec80b90122 0x8c00f80490b62 0x14013802f007a) (w 0x239c37987dc8003 0xa84019823d19c6 0xb62d88311000a 0x21cc3b682c3009d)))) (q (q (q (w 0x10405c802d0002 0x1242d8803b0fb2 0xbc01e8023003e 0x2662000c005004e) (w 0x13e437980310b7e 0x1e2c484402d8622 0x16405a81c1030e 0x984597876d1bca)) (q (w 0x449a8c6b005a 0xcc2d8803b0fb2 0x8c01e802f004e 0x146c18049003e) (w 0x10c1de8a748003 0x9840a7847b140e 0x22fc45280a517b2 0xb66c1803f0fb2))) (q (q (w 0x35d438f84eb0aed 0xfc3ec802d05fa 0xc4400f803d004e 0x360c011802f0092) (w 0xb60028001117e 0xdc02780a30fb1 0x1dbc16180b110a6 0x8c0178027005a)) (q (w 0x146c18049003e 0x11ec6f240238002 0x401187b118d6 0x67400f80051b06) (w 0x14019802b000a 0x4320803c8003 0x1623d8bf28003 0x166a00fc0010d55))))) (q (q (q (q (w 0x31c6e882d702a2 0x8e00080970032 0x1362013c0010031 0x1ea406082bb169a) (w 0x1e6c3d887b50f3e 0x8c01980210002 0x9c06382028057 0x8e011802b18d6)) (q (w 0x7e00f802b8272 0x6a016c63b0045 0x4ac5e4402f83d2 0x202c18884eb0de6) (w 0x1e6c01787f9005a 0x1fc43f788050ff6 0x4e400f80010066 0x8c09c80270046))) (q (q (w 0x8c10e801a8047 0x6e0158001003e 0x400d811b00f1 0x432f801d0037) (w 0x153c4fc801b013a 0x272a00dc01b0c82 0x7600d80330042 0x86014801f8c76)) (q (w 0x8e00d80010ae9 0x6c01981211af9 0x82c3b940298046 0x2ac0a280f5060e) (w 0x239c0d887d90942 0xc442da8c890d5e 0x366c4e582af1626 0x1cfa015c01b11ae)))) (q (q (q (w 0x235c01581b11be6 0x8c0148d1f11da 0x8600f801b0042 0x8c323807111ad) (w 0x6c019801f0042 0x235a00fc01b1b06 0x8600d80230e6e 0x9c00f4023803e)) (q (w 0xae00d88d68053 0x72415c8275022d 0x7c6e880c70e22 0x7200fc0230052) (w 0xac00d80470042 0x190400dc01d004e 0x56c2d6401d803e 0x37141728768803f))) (q (q (w 0x400e80790066 0x8600d86410036 0x7c13982e50391 0x190400080790066) (w 0x600e801b0042 0x2c941e18bd900d5 0x200dc8d70002 0x9dc000401d9112)) (q (w 0x8618f8000803f 0x2011c3250001 0x4340004027964a 0xae08780008053) (w 0x2016c2ff0001 0xc8c000402f8212 0xce18080008063 0x201bc3050001))))))) (q (q (q (q (q (q (w 0x3cc000403b865a 0xfe1948000807b 0x2020c5fd0001 0x2974000404381f2) (w 0x11e3258000808b 0x2024cb5f0001 0x1ecc000404b8a26 0x14608f8000809f)) (q (w 0x2029ccc70001 0x9f4000405590ca 0x166634800080af 0x202dcdb50001) (w 0x1dc000405d9702 0x1866d3800080bf 0x2031c0e70001 0x9ac00040658252))) (q (q (w 0x1a6193800080cf 0x2036c2ad0001 0x524000406f9152 0x1ce363800080e3) (w 0x203bc15d0001 0x59c000407982c2 0x1f613f800080f7 0x203fc07f0001)) (q (w 0x27c0004085846e 0x22608c8000810f 0x2045c3b50001 0x1d64000408d82d6) (w 0x2460d58000811f 0x204ac6190001 0xa6400040978312 0x26e0d480008133)))) (q (q (q (w 0x204fc4cb0001 0x66c00040a3824a 0x29606181be8003 0x6c4fc4047808e) (w 0x29e03b89f88037 0x11a054c02713f1 0x2a4023c08b17b2 0x2ac22940af91ae)) (q (w 0x239c0a38145009a 0x18400086af0fb2 0x3534355894d058a 0x5c407a80770c7e) (w 0x2bc05489f90a82 0x7cc5ec80a48157 0x27c3ec407380e6 0x1aac4a682c50002))) (q (q (w 0x2ac03981711a9a 0x2f646fe40018152 0x44fc40738b36 0x27e00f80a48003) (w 0x1504012863f014d 0x66404f8032814b 0x363c571803b168a 0x1e4012409f8c7e)) (q (w 0x1ca012c09f17b2 0x405280250036 0x3a2012c8d70152 0x12601380850092) (w 0x18ec012c0251259 0x1cc2a080a680e7 0x6940998452813f 0x109446c840a814b))))) (q (q (q (q (w 0x104455d81b50766 0x2e433b869d13ba 0x13ac05287d9161e 0x3534355898d0442) (w 0x9c023808501ea 0x9404f80730036 0x2532023c8d713f2 0x1e7a039c64302de)) (q (w 0x11c03980970c86 0x72012c92d004a 0x15040214047804e 0x166c34c8caa80e7) (w 0x35c01986af04ce 0x1fc0124097858a 0x6c2a08043013f 0x15404c8112814b))) (q (q (w 0x9400d8027014a 0x6c04f885e8037 0x27e401580468037 0x20c0ab40258036) (w 0x18fc5f6808504ca 0x3144116807100be 0x17403989c718d6 0x944fc8541004e)) (q (w 0x79c07140258036 0x1c4404d404798d6 0x6c01589f900ab 0x186162806080bb) (w 0x280403c84d301bd 0x9c03583b310aa 0x1adc030898f18d6 0x126c4ab86f70dd6)))) (q (q (q (w 0x6402e80910fb2 0x3b4123802f01ea 0x21451b817100aa 0x1c45f68411004e) (w 0x10fa030c01b18d6 0x14e3138053012e 0xd3435b86e509a5 0x280403c8ad31062)) (q (w 0x21f451c80531136 0xecc0428a3700c2 0x31ac0b8806b0186 0xbc07a801900ba) (w 0x6c02a80ed048e 0x31c431c4019804e 0x176462385a716a2 0x14e0348033003e))) (q (q (w 0x35543bd849b0fbd 0x1e469f8d411afa 0x10c388805f00a6 0xbc07682470032) (w 0x2443ec802700aa 0x6602e80250036 0x14fc029c02d0fc9 0x38c04880131666)) (q (w 0x9402e80190296 0x6600c885f0036 0x56c02a8b6310bd 0x11a012c01b0032) (w 0x21442f4047810a 0x6e44f58157008e 0x56c02e8025005e 0x55a012c01b0032)))))) (q (q (q (q (q (w 0x34fc023cc6b008e 0x17400c815b004a 0x11442f40198036 0x6c03f87111ba2) (w 0x4c07140198032 0x4e6358b330136 0x6c009805510bd 0xf8c110402580ba)) (q (w 0x104431d8a010a4e 0x1c40358bed0766 0x644fc8c6b004e 0x9401780f500ba) (w 0xd402140558036 0x217c02a805d00e6 0x217a01ac92d00aa 0x1560ad804700e6))) (q (q (w 0x3624008818f1a15 0x1043f2802d01ca 0x27ac0ab80850a7e 0x1540ad80910372) (w 0xbc00c803500ba 0x2a008c01b004a 0x216409a80850b72 0x56c02e80470022)) (q (w 0x3b2005c01b006a 0x15e407740118452 0x113c26f401982aa 0x2f6400c401b89fa) (w 0x66005801b0e56 0x1ec03b85dd011d 0x3454f81630452 0x16c02c808b0c7a)))) (q (q (q (w 0x217c00580270136 0x18f403b400d8032 0x6600589f90a82 0xd5200dc6a3067d) (w 0x235a012c147161e 0x1c02240018002 0xe40b240038006 0x54206895b0a5e)) (q (w 0x19145ec859b0006 0x40ad800b010a 0x240b24001804e 0xfc0288c4701d2) (w 0x1e0ad8023024e 0x19044fc800111ad 0xac00640018016 0x2fb2006c0190002))) (q (q (w 0x5663580710a6a 0x5429f80530295 0x24400580470026 0x235c00680190002) (w 0x404e800a8003 0x2f4025400193f2 0x153c00040098012 0x16c006cd830017)) (q (w 0x150c0a680008027 0x560138d83004e 0x7400cc0270019 0x640088036803b) (w 0x6f42cd80a28023 0x4c00f8011037e 0x460008019003a 0x992009c12d0001))))) (q (q (q (q (w 0x3b431f806f015a 0x11ec687800f010e 0x160a00ec0010032 0x11ec3ea8e07015a) (w 0x840b1401f810a 0x23b200dc2290036 0x9447386eb0832 0x15c35186451396)) (q (w 0x7400f87d90036 0x21c23d8d0f001e 0x3d4000802901da 0x6e00580190022) (w 0x760318021188d 0x18fc01d86a300ad 0x272c42789ce803f 0x8618480310aea))) (q (q (w 0x2c4c19b87071969 0x99c4e581470cee 0x1f6400f80210066 0x343c026808d059a) (w 0x21c23d811301da 0x3d4000800b0036 0x3600680190022 0x191463780030091)) (q (w 0xd740198dcb0522 0x1dc6238051003a 0x431f819300c6 0x1c02b401b82b6) (w 0x21c04280030d46 0x4014804301da 0x4400d80750036 0x360c005800d0032)))) (q (q (q (w 0x2c05140038016 0x14461640038006 0x9c54f80370452 0x34340628543008a) (w 0x272a003c0010006 0x27415d8ae311fe 0x1c07a8065056e 0x13412380090b36)) (q (w 0x9c0228a9f0112 0x34340cb80a10a86 0x19c0008003018a 0x8a402b40038006) (w 0x4c432182650d46 0x343c54f8701001e 0x4001801508f6 0x4c41c780a2800f))) (q (q (w 0x1c001803d037e 0x1c05180130002 0x5c04086a28013 0x2f642c08a070126) (w 0x2e051847b071e 0x2402780010c86 0x2e72003c0070006 0xb6408b800f00fa)) (q (w 0x1c686800300da 0xf40c140038002 0x28a003c0030002 0xc00080950a9e) (w 0xc04a80008013 0x5e400280a2801b 0x1c44000800d000e 0x2c02740038006))))))))) (w 0x2400686430006 0x2 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h95 h97 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457464 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4044,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1043,(R u55 Z1977 55),Z2998⟩,⟨⟨Z398,Z4126,Z398,Z398⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),Z2359,Z3816⟩,⟨Z796,Z1777,(R Z2696 u120 120),Z3946⟩⟩,⟨⟨⟨(R u67 Z174 67),(R Z4061 u120 120),(R u67 Z174 67),(R u67 Z174 67)⟩,(R u82 Z1103 82),Z2028,(R u128 Z3116 128)⟩,⟨⟨(R Z484 u2 2),Z4143,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1341,Z2233,Z3579⟩,⟨Z700,Z1528,Z2448,Z3864⟩,⟨Z818,(R u98 Z1826 98),Z2768,Z3967⟩⟩,⟨⟨⟨Z261,Z4078,Z261,Z261⟩,(R (R Z1179 u95 95) u119 119),Z2067,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u67 Z546 67),Z4159,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1399,Z2267,Z3637⟩,⟨Z723,Z1606,(R (R Z2538 u81 81) u97 97),Z3906⟩,⟨Z917,Z1886,(R u55 Z2863 55),Z3993⟩⟩,⟨⟨⟨Z336,Z4109,Z336,Z336⟩,Z1225,(R u34 Z2131 34),Z3352⟩,⟨Z606,Z1428,(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),Z2623,Z3928⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4048,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1058,(R Z2006 u111 111),Z3017⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R u18 Z1306 18),Z2211,Z3498⟩,⟨Z647,Z1500,Z2364,Z3837⟩,⟨Z806,(R u67 Z1781 67),(R u55 Z2704 55),Z3952⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R u82 Z1113 82),Z2041,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4147,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3595⟩,⟨Z705,Z1534,(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z828,(R u98 Z1837 98),Z2789,Z3972⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4085,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1196,Z2080,Z3317⟩,⟨⟨(R u67 Z556 67),(R Z4163 u120 120),(R u67 Z556 67),(R u67 Z556 67)⟩,Z1404,Z2275,Z3649⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨(R u67 Z949 67),(R (R Z1904 u69 69) u97 97),Z2872,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z346,Z4113,Z346,Z346⟩,Z1236,(R u98 Z2151 98),Z3412⟩,⟨Z612,Z1437,Z2331,Z3756⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨(R u18 Z986 18),(R u98 Z1943 98),Z2965,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4053,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1076,Z2011,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨(R (R Z665 u69 69) u73 73),Z1504,Z2370,Z3848⟩,⟨Z810,(R u67 Z1792 67),Z2745,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4070,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1120 82),Z2052,(R u128 Z3214 128)⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,(R Z1388 u95 95),Z2254,Z3615⟩,⟨Z714,Z1540,Z2479,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u63 (R u55 Z2808 55) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,Z1202,Z2102,Z3326⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1412,(R (R Z2299 u47 47) u61 61),Z3671⟩,⟨(R Z772 u111 111),Z1646,(R u98 (R u82 Z2586 82) 98),Z3917⟩,⟨(R u67 Z953 67),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z385,Z4118,Z385,Z385⟩,Z1259,(R u98 Z2160 98),Z3456⟩,⟨Z616,Z1447,Z2337,Z3761⟩,⟨Z788,(R u98 Z1739 98),Z2652,Z3937⟩,⟨(R u82 Z1007 82),Z1955,Z2977,Z4035⟩⟩⟩,⟨⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R u18 Z1083 18),Z2020,(R u128 Z3109 128)⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2228,Z3572⟩,⟨Z671,Z1513,Z2377,Z3859⟩,⟨Z814,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4074,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,(R Z2062 u120 120),(R Z3228 u125 125)⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3620⟩,⟨Z718,Z1546,Z2488,(R Z3900 u23 23)⟩,⟨(R u82 Z906 82),Z1867,(R u63 (R u55 Z2820 55) 63),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4105,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1213,(R (R Z2116 u73 73) u97 97),Z3335⟩,⟨Z593,Z1424,Z2309,Z3722⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1651 128),(R u55 Z2601 55),Z3923⟩,⟨(R u67 Z963 67),(R u34 Z1922 34),Z2947,(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z392,Z4122,Z392,Z392⟩,Z1274,Z2170,Z3463⟩,⟨Z622,(R (R Z1471 u31 31) u61 61),Z2345,Z3765⟩,⟨Z792,Z1746,Z2681,Z3941⟩,⟨(R u82 Z1012 82),Z1965,Z2991,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4045,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R Z1046 u23 23),Z1985,Z3010⟩,⟨⟨Z399,Z4127,Z399,Z399⟩,(R u18 Z1297 18),Z2198,Z3491⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),Z2361,Z3823⟩,⟨Z797,Z1778,(R Z2699 u120 120),Z3949⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4062,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1107 82),Z2029,Z3117⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3589⟩,⟨Z701,Z1529,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z819,(R u98 Z1827 98),Z2776,Z3969⟩⟩,⟨⟨⟨Z262,Z4079,Z262,Z262⟩,(R (R Z1180 u95 95) u119 119),Z2070,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u67 Z547 67),Z4160,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1400,Z2269,Z3639⟩,⟨Z724,Z1617,(R (R Z2539 u81 81) u97 97),Z3908⟩,⟨Z926,Z1892,(R u55 Z2865 55),Z3997⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4110 u120 120),(R u67 Z343 67),(R u67 Z343 67)⟩,(R Z1230 u120 120),(R u34 Z2137 34),Z3385⟩,⟨Z607,Z1429,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2624,Z3929⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4049,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1064,(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R u18 Z1308 18),(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨Z648,Z1501,Z2365,Z3840⟩,⟨Z807,Z1789,(R u55 Z2712 55),Z3954⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4067,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),Z2042,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1369,Z2250,Z3596⟩,⟨Z706,Z1535,(R u128 Z2475 128),Z3875⟩,⟨Z829,(R u98 Z1839 98),(R Z2800 u120 120),Z3974⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4091,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1197,Z2091,Z3318⟩,⟨⟨Z557,(R Z4164 u120 120),Z557,Z557⟩,Z1406,Z2276,Z3651⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),(R Z3914 u120 120)⟩,⟨Z950,Z1905,Z2912,Z4011⟩⟩,⟨⟨⟨Z353,Z4114,Z353,Z353⟩,Z1247,(R u98 Z2152 98),Z3434⟩,⟨Z613,Z1439,Z2332,Z3758⟩,⟨Z785,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2966,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4054,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1077 18),Z2013,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1323 82),Z2223,Z3546⟩,⟨(R (R Z666 u69 69) u73 73),Z1507,Z2374,Z3849⟩,⟨Z811,Z1799,(R (R Z2747 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4071,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),Z2055,(R u128 Z3215 128)⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R (R Z1389 u95 95) u123 123),Z2255,Z3616⟩,⟨Z715,Z1541,(R u128 Z2480 128),Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u63 (R u55 Z2811 55) 63),Z3978⟩⟩,⟨⟨⟨Z315,Z4099,Z315,Z315⟩,(R Z1205 u23 23),(R (R Z2112 u73 73) u97 97),Z3327⟩,⟨Z587,Z1413,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1647 128),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R u67 Z960 67),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z386,Z4119,Z386,Z386⟩,Z1262,(R u98 Z2161 98),Z3458⟩,⟨Z617,Z1453,Z2339,Z3762⟩,⟨Z789,(R u98 Z1740 98),Z2656,Z3938⟩,⟨(R u82 Z1008 82),Z1958,Z2978,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4058,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u18 Z1087 18),Z2021,(R u128 Z3110 128)⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,(R u82 Z1331 82),Z2229,Z3574⟩,⟨Z685,Z1515,Z2380,Z3860⟩,⟨Z815,(R u34 Z1811 34),Z2753,Z3964⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4075 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),(R Z2063 u120 120),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u67 Z543 67),Z4156,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1394,Z2259,Z3632⟩,⟨Z719,Z1548,Z2511,Z3901⟩,⟨(R u82 Z907 82),Z1875,(R u63 (R u55 Z2823 55) 63),Z3983⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4106,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1214,Z2117,Z3337⟩,⟨Z594,Z1425,Z2320,Z3724⟩,⟨Z777,(R u128 Z1652 128),(R u55 Z2606 55),Z3924⟩,⟨Z970,(R u34 Z1924 34),Z2948,(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z395,Z4123,Z395,Z395⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2351,Z3773⟩,⟨Z793,Z1751,Z2682,(R Z3943 u23 23)⟩,⟨Z1021,(R u55 Z1968 55),Z2994,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4046 u120 120),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1051,Z1988,Z3015⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R u18 Z1303 18),Z2200,Z3495⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),Z2362,Z3833⟩,⟨Z804,(R u67 Z1779 67),Z2700,Z3950⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4063,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1108 82),Z2031,(R Z3121 u123 123)⟩,⟨⟨Z498,(R Z4145 u120 120),Z498,Z498⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3591⟩,⟨Z702,Z1532,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z820,(R u98 Z1828 98),Z2787,Z3970⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),Z2076,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,Z1401,Z2270,Z3641⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z1900 u69 69) u97 97),(R u55 Z2866 55),Z4005⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4111,(R u67 Z344 67),(R u67 Z344 67)⟩,(R Z1234 u120 120),(R u98 Z2145 98),Z3395⟩,⟨Z609,Z1430,Z2329,Z3741⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z2636,Z3930⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R Z2963 u125 125),(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4050,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1070 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),Z3087⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3506⟩,⟨Z654,Z1502,Z2367,Z3841⟩,⟨Z808,(R u67 Z1790 67),Z2732,Z3955⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4068,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,Z1370,Z2252,Z3613⟩,⟨Z707,Z1536,(R u128 Z2477 128),Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R Z2801 u120 120),Z3975⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1199,Z2093,Z3321⟩,⟨⟨(R u67 Z558 67),Z4165,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1407,Z2283,Z3661⟩,⟨Z751,(R Z1632 u64 64),(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨(R u67 Z951 67),(R u34 Z1906 34),Z2922,Z4015⟩⟩,⟨⟨⟨Z377,Z4115,Z377,Z377⟩,Z1248,(R u98 Z2154 98),Z3439⟩,⟨Z614,Z1440,Z2333,Z3759⟩,⟨Z786,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2969,(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4055,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1081 18),Z2016,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4137 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2224,Z3553⟩,⟨(R (R Z669 u69 69) u73 73),Z1509,Z2375,Z3854⟩,⟨Z812,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4072,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R Z2058 u120 120),(R u128 Z3216 128)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R (R Z1390 u95 95) u123 123),Z2256,Z3618⟩,⟨Z716,Z1542,(R u128 Z2481 128),Z3896⟩,⟨(R u18 Z894 18),Z1854,(R u63 (R u55 Z2814 55) 63),Z3979⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),Z4103,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,Z1210,(R (R Z2114 u73 73) u97 97),Z3328⟩,⟨Z588,Z1421,(R (R Z2302 u47 47) u61 61),Z3718⟩,⟨(R (R Z774 u95 95) u111 111),Z1649,Z2594,Z3919⟩,⟨Z961,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z389,(R Z4120 u120 120),Z389,Z389⟩,Z1265,(R u98 Z2163 98),Z3460⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),Z2341,Z3763⟩,⟨Z790,(R u98 Z1742 98),Z2664,Z3939⟩,⟨(R u82 Z1009 82),(R u55 Z1961 55),Z2989,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4059,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1089 18),Z2025,(R u128 Z3114 128)⟩,⟨⟨Z460,Z4141,Z460,Z460⟩,(R u82 Z1334 82),Z2230,Z3575⟩,⟨Z694,Z1516,Z2435,Z3861⟩,⟨Z816,(R u34 Z1812 34),Z2755,Z3965⟩⟩,⟨⟨⟨Z247,Z4076,Z247,Z247⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,Z1395,Z2262,Z3633⟩,⟨Z720,Z1551,Z2525,Z3902⟩,⟨(R u82 Z910 82),Z1880,(R u55 Z2860 55),Z3985⟩⟩,⟨⟨⟨Z334,Z4107,Z334,Z334⟩,Z1216,(R u34 Z2125 34),Z3339⟩,⟨Z598,Z1426,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z778,(R Z1653 u95 95),(R u55 Z2607 55),Z3925⟩,⟨(R u18 Z971 18),Z1929,Z2958,(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z396,Z4124,Z396,Z396⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨Z630,Z1479,Z2356,Z3774⟩,⟨Z794,Z1763,Z2683,Z3944⟩,⟨Z1023,(R u55 Z1970 55),Z2995,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4047,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z3016⟩,⟨⟨Z401,(R Z4129 u120 120),Z401,Z401⟩,(R u18 Z1305 18),Z2205,Z3496⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),Z2363,Z3835⟩,⟨Z805,Z1780,(R u55 Z2703 55),Z3951⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u82 Z1109 82),Z2039,Z3177⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4146 u120 120),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3593⟩,⟨Z703,Z1533,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨Z821,(R u98 Z1836 98),Z2788,Z3971⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1182,Z2077,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u67 Z555 67),(R Z4162 u120 120),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1403,Z2271,Z3642⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z948,(R (R Z1903 u69 69) u97 97),(R u55 Z2869 55),Z4007⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4112,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1235,(R u98 Z2148 98),Z3399⟩,⟨Z611,Z1432,Z2330,Z3745⟩,⟨Z783,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R (R Z4030 u23 23) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4051,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1074 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z660,Z1503,Z2368,Z3847⟩,⟨Z809,(R u67 Z1791 67),Z2736,Z3956⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4069,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1119 82),Z2046,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,Z1381,Z2253,Z3614⟩,⟨Z711,Z1538,(R u128 Z2478 128),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R Z2805 u120 120),Z3976⟩⟩,⟨⟨⟨Z302,(R Z4095 u120 120),Z302,Z302⟩,Z1200,Z2096,Z3325⟩,⟨⟨(R Z561 u73 73),Z4166,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1411,(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨(R Z771 u95 95),(R u128 Z1645 128),(R u98 (R u82 Z2583 82) 98),Z3916⟩,⟨Z952,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z379,Z4116,Z379,Z379⟩,Z1256,(R u98 Z2157 98),Z3452⟩,⟨Z615,Z1442,Z2335,Z3760⟩,⟨Z787,(R u98 Z1737 98),Z2647,(R Z3936 u120 120)⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2972,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4056,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1082 18),Z2019,(R Z3097 u64 64)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),Z2226,Z3561⟩,⟨(R (R Z670 u69 69) u73 73),Z1510,Z2376,Z3858⟩,⟨Z813,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4073,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R Z2061 u120 120),(R u128 Z3217 128)⟩,⟨⟨Z524,(R Z4154 u120 120),Z524,Z524⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3619⟩,⟨Z717,Z1545,(R Z2483 u111 111),Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u63 (R u55 Z2817 55) 63),Z3980⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4104,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1211,(R (R Z2115 u73 73) u97 97),Z3333⟩,⟨Z590,Z1423,Z2307,Z3719⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1650 128),(R u55 Z2600 55),(R Z3922 u23 23)⟩,⟨(R u67 Z962 67),(R u34 Z1918 34),Z2946,(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z391,Z4121,Z391,Z391⟩,Z1268,Z2166,Z3462⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),Z2343,Z3764⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3940⟩,⟨(R u82 Z1011 82),(R u55 Z1964 55),Z2990,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4060,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u18 Z1094 18),Z2026,(R u128 Z3115 128)⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,Z1337,Z2231,Z3578⟩,⟨Z695,Z1527,Z2446,Z3863⟩,⟨Z817,(R u34 Z1813 34),Z2767,Z3966⟩⟩,⟨⟨⟨Z249,Z4077,Z249,Z249⟩,(R Z1178 u119 119),Z2065,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z545,(R Z4158 u120 120),Z545,Z545⟩,Z1398,Z2265,Z3635⟩,⟨Z721,Z1552,(R (R Z2537 u81 81) u97 97),Z3903⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1881,(R u55 Z2862 55),Z3987⟩⟩,⟨⟨⟨Z335,Z4108,Z335,Z335⟩,Z1222,(R u34 Z2128 34),Z3341⟩,⟨Z605,Z1427,(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R u55 Z2613 55),Z3926⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z397,Z4125,Z397,Z397⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z631,Z1490,Z2357,Z3794⟩,⟨Z795,(R Z1769 u3 3),(R Z2694 u120 120),Z3945⟩,⟨Z1032,(R u55 Z1974 55),Z2997,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
