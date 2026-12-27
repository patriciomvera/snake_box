import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2577883 : Store4 := (node (node (node (node (node (lf 155655) (lf 1745091) (lf 1007679) (lf 155655)) (node (lf 87421577519247) (lf 62128917192781) (lf 95667712540696) (lf 87421577519247)) (node (lf 1400875) (lf 53332555817037) (lf 917539) (lf 1400875)) (node (lf 65424767508519) (lf 7449960551) (lf 128656685744206) (lf 65424767508519))) (node (node (lf 113810124972175) (lf 7047028807) (lf 3326245) (lf 113810124972175)) (node (lf 53328528777233) (lf 7852466261) (lf 102265050841116) (lf 53328528777233)) (node (lf 11879686315) (lf 6376054863) (lf 13087719478) (lf 11879686315)) (node (lf 66524816023605) (lf 67627683307571) (lf 14630715482) (lf 66524816023605))) (node (node (lf 118209782210711) (lf 129206509478091) (lf 3318163) (lf 118209782210711)) (node (lf 1859747) (lf 118761685926086) (lf 13087522846) (lf 1859747)) (node (lf 35737416622121) (lf 958565) (lf 12483076154) (lf 35737416622121)) (node (lf 103366643761306) (lf 8121147495) (lf 983152) (lf 103366643761306))) (node (node (lf 102815008792731) (lf 1695823) (lf 85771570872336) (lf 102815008792731)) (node (lf 819750800968704162) (lf 119311441764505) (lf 1335360) (lf 819750800968704162)) (node (lf 133603213615283) (lf 128108407095464) (lf 14362894422) (lf 133603213615283)) (node (lf 4228243487) (lf 545000433077911608) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 2617434119) (lf 1026937276964864194) (lf 909375) (lf 2617434119)) (node (lf 87421510402190) (lf 114912656949392) (lf 13087473688) (lf 87421510402190)) (node (lf 129204361732267) (lf 53332555702301) (lf 1335416) (lf 129204361732267)) (node (lf 4353710854812276670486) (lf 7449927727) (lf 119861129461846) (lf 4353710854812276670486))) (node (node (lf 7674638256168252850312) (lf 7047159881) (lf 3162419) (lf 7674638256168252850312)) (node (lf 88521357631641) (lf 16443416787) (lf 119857237147676) (lf 88521357631641)) (node (lf 1433647) (lf 436900847076114464) (lf 12214599734) (lf 1433647)) (node (lf 101717107875993) (lf 133605898215603) (lf 983136) (lf 101717107875993))) (node (node (lf 117659959279767) (lf 1053955576194228418) (lf 3342697) (lf 117659959279767)) (node (lf 1482915) (lf 118211594469526) (lf 10603986974) (lf 1482915)) (node (lf 35737416572945) (lf 1892455) (lf 12483231802) (lf 35737416572945)) (node (lf 35738222026797) (lf 7986896983) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 102265185861787) (lf 4058707078566841466894) (lf 100065222246416) (lf 102265185861787)) (node (lf 3825541159) (lf 67626206978123) (lf 13825064995) (lf 3825541159)) (node (lf 1089973376486105250) (lf 129758144512202) (lf 1876163) (lf 1089973376486105250)) (node (lf 292768064398032928) (lf 8255266907) (lf 292768064398032928) (lf 292768064398032928)))) (node (node (node (lf 95118293082253) (lf 98531217785703672605851654) (lf 3227907) (lf 95118293082253)) (node (lf 35736342749209) (lf 133605092925651) (lf 10201333784) (lf 35736342749209)) (node (lf 1053937981860438178) (lf 14832853149) (lf 119858445107246) (lf 1053937981860438178)) (node (lf 101167352037526) (lf 62129856716849) (lf 14362214486) (lf 101167352037526))) (node (node (lf 30238650343447) (lf 13490512009) (lf 3195205) (lf 30238650343447)) (node (lf 1335331) (lf 1761367) (lf 10469900316) (lf 1335331)) (node (lf 4058562945784431820814) (lf 106993846205060452603936802) (lf 12214730806) (lf 4058562945784431820814)) (node (lf 67624059232299) (lf 133605831098546) (lf 917605) (lf 67624059232299))) (node (node (lf 119309428072601) (lf 7315529805) (lf 3309941) (lf 119309428072601)) (node (lf 1368103) (lf 53332287348809) (lf 10604118046) (lf 1368103)) (node (lf 97318524493969) (lf 4353927053985891008550) (lf 14630469696) (lf 97318524493969)) (node (lf 11658617006051033448476) (lf 7986667575) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 3394471143134332141588) (lf 114363102445710) (lf 113259361976336) (lf 3394471143134332141588)) (node (lf 7046897705) (lf 4501428942383386017818) (lf 14631067738) (lf 7046897705)) (node (lf 3825639445) (lf 62129722712141) (lf 917571) (lf 3825639445)) (node (lf 811075) (lf 2007277) (lf 811075) (lf 811075)))) (node (node (node (lf 25840603750407) (lf 127008023109831) (lf 3195173) (lf 25840603750407)) (node (lf 53330676293663) (lf 1089990970819895490) (lf 86871887822876) (lf 53330676293663)) (node (lf 7315234859) (lf 6510338135) (lf 11677859886) (lf 7315234859)) (node (lf 35737953558569) (lf 508967238280806448) (lf 14630559834) (lf 35737953558569))) (node (node (lf 47832447049751) (lf 1663051) (lf 3293511) (lf 47832447049751)) (node (lf 811043) (lf 4353854988144777674774) (lf 100066161770526) (lf 811043)) (node (lf 96768768655502) (lf 8929278099347788546210) (lf 113262180548666) (lf 96768768655502)) (node (lf 4501284809600976371738) (lf 16443662549) (lf 133056342933606) (lf 4501284809600976371738))) (node (node (lf 17044376608779) (lf 14832738507) (lf 3187075) (lf 17044376608779)) (node (lf 100617059377319) (lf 66526426882073) (lf 12214255651) (lf 100617059377319)) (node (lf 63225878470707) (lf 1908841) (lf 917568) (lf 63225878470707)) (node (lf 4362592303) (lf 66527500640313) (lf 4362592303) (lf 4362592303))) (node (node (lf 8117414157133615890572) (lf 53331750412361) (lf 9664659472) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 120960977551514) (lf 15435874339) (lf 12416589993)) (node (lf 12685058227) (lf 7584211051) (lf 119860592590926) (lf 12685058227)) (node (lf 1859779) (lf 134156258083004) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 9518817198302440800262) (lf 1679561) (lf 974959) (lf 9518817198302440800262)) (node (lf 87971601793174) (lf 62128917192777) (lf 100065759117336) (lf 87971601793174)) (node (lf 58827831894059) (lf 53332555816989) (lf 1335408) (lf 58827831894059)) (node (lf 4353710855362368127014) (lf 7449960527) (lf 13825343566) (lf 4353710855362368127014))) (node (node (lf 113811198713999) (lf 5973352521) (lf 3162407) (lf 113811198713999)) (node (lf 53330676293661) (lf 5973385237) (lf 10469507100) (lf 53330676293661)) (node (lf 12684992683) (lf 6376054815) (lf 113261912113206) (lf 12684992683)) (node (lf 66524816023593) (lf 63228563054643) (lf 15435874400) (lf 66524816023593))) (node (node (lf 100066162573463) (lf 129207314784459) (lf 3162467) (lf 100066162573463)) (node (lf 10773348927599370633250) (lf 118761685926038) (lf 113260301500446) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 1876195) (lf 126456320278586) (lf 35737416622097)) (node (lf 102816283967642) (lf 8121147479) (lf 16241328242) (lf 102816283967642))) (node (node (lf 120407194837147) (lf 61028331806795) (lf 86871082516496) (lf 120407194837147)) (node (lf 1035923583082487970) (lf 119311441666201) (lf 1597475) (lf 1035923583082487970)) (node (lf 133603213631667) (lf 1925227) (lf 14631329882) (lf 133603213631667)) (node (lf 35738222010417) (lf 8255332459) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 109962438312073) (lf 1630279) (lf 778303) (lf 109962438312073)) (node (lf 1318945) (lf 1728595) (lf 113259898847256) (lf 1318945)) (node (lf 129205167038635) (lf 12839352759550854397980) (lf 13087653934) (lf 129205167038635)) (node (lf 101717107957927) (lf 7449731119) (lf 14362083414) (lf 101717107957927))) (node (node (lf 5570453523) (lf 14027399367) (lf 3277107) (lf 5570453523)) (node (lf 88521357631633) (lf 14295916693) (lf 10469769244) (lf 88521357631633)) (node (lf 61026184060967) (lf 436900846807679008) (lf 12214640694) (lf 61026184060967)) (node (lf 101716906541208) (lf 134156727894226) (lf 15435874405) (lf 101716906541208))) (node (node (lf 1253401) (lf 1053962173263995074) (lf 3244397) (lf 1253401)) (node (lf 1417385) (lf 1777753) (lf 10604027934) (lf 1417385)) (node (lf 62126769446953) (lf 57731273252903) (lf 1597504) (lf 62126769446953)) (node (lf 35738222026781) (lf 7986896951) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 119857371906203) (lf 4058707078016750108686) (lf 102264245534736) (lf 119857371906203)) (node (lf 3825606697) (lf 3468402267056396386330) (lf 13825761358) (lf 3825606697)) (node (lf 4094074931) (lf 129758144512170) (lf 15436636262) (lf 4094074931)) (node (lf 1597507) (lf 8255266875) (lf 1597507) (lf 1597507)))) (node (node (node (lf 112710479126669) (lf 118211393167559) (lf 3285391) (lf 112710479126669)) (node (lf 53328528793625) (lf 133605361377491) (lf 126454038577176) (lf 53328528793625)) (node (lf 1053944578930204834) (lf 14832803997) (lf 11677728814) (lf 1053944578930204834)) (node (lf 100617260679318) (lf 62129454063665) (lf 133055269191766) (lf 100617260679318))) (node (node (lf 47830836387863) (lf 14564335817) (lf 3227973) (lf 47830836387863)) (node (lf 319523) (lf 65426915254355) (lf 10469965852) (lf 319523)) (node (lf 4058562945234340462606) (lf 133606435250403) (lf 12214796342) (lf 4058562945234340462606)) (node (lf 67624059232283) (lf 2007157) (lf 983141) (lf 67624059232283))) (node (node (lf 7969822190145161560200) (lf 5436448781) (lf 3342709) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 66526963769431) (lf 133051511095326) (lf 56628540203047)) (node (lf 97318457409704) (lf 127558852821190) (lf 786496) (lf 97318457409704)) (node (lf 12685107357) (lf 113038991888536552793096246) (lf 12685107357) (lf 12685107357))) (node (node (lf 3394471143134332141580) (lf 113813011087502) (lf 9664462864) (lf 3394471143134332141580)) (node (lf 11879653543) (lf 120410684874907) (lf 1335392) (lf 11879653543)) (node (lf 4094074901) (lf 13429720636300764741676) (lf 1597552) (lf 4094074901)) (node (lf 1630403) (lf 2007229) (lf 1630403) (lf 1630403)))) (node (node (node (lf 43432789794823) (lf 963883583378350274) (lf 3227941) (lf 43432789794823)) (node (lf 35736342732825) (lf 1089990970954113218) (lf 10940022812) (lf 35736342732825)) (node (lf 4094042157) (lf 6510338127) (lf 11677925422) (lf 4094042157)) (node (lf 35737953558553) (lf 508967238012370992) (lf 126458467762266) (lf 35737953558553))) (node (node (lf 100615985504407) (lf 50033081294923) (lf 3162443) (lf 100615985504407)) (node (lf 1368227) (lf 4353854987594686316566) (lf 102265185058846) (lf 1368227)) (node (lf 96218677297294) (lf 827491) (lf 117660227125306) (lf 96218677297294)) (node (lf 102816351084699) (lf 16443662517) (lf 15436021862) (lf 102816351084699))) (node (node (lf 32437673631771) (lf 15906480331) (lf 3219847) (lf 32437673631771)) (node (lf 127005338443943) (lf 66526963769417) (lf 12215148598) (lf 127005338443943)) (node (lf 63225610002451) (lf 66528037642343) (lf 16241279040) (lf 63225610002451)) (node (lf 4362592287) (lf 545000433883349080) (lf 4362592287) (lf 4362592287))) (node (node (lf 1302559) (lf 62128917192783) (lf 85772107743256) (lf 1302559)) (node (lf 15637815465) (lf 120410617757850) (lf 15436374118) (lf 15637815465)) (node (lf 16443154611) (lf 7584211047) (lf 13825212494) (lf 16443154611)) (node (lf 11953940565911115726914) (lf 1007735) (lf 11953940565911115726914) (lf 11953940565911115726914))))) (node (node (node (node (lf 1589410) (lf 1745097) (lf 974943) (lf 1589410)) (node (lf 87971601793166) (lf 62128917192721) (lf 102264782405656) (lf 87971601793166)) (node (lf 90068884532266470469812234) (lf 51133398229021) (lf 16241680498) (lf 90068884532266470469812234)) (node (lf 4353710855362368126998) (lf 7449960495) (lf 133054732320846) (lf 4353710855362368126998))) (node (node (lf 113811198828687) (lf 7047094345) (lf 3211559) (lf 113811198828687)) (node (lf 53330676293657) (lf 7852499029) (lf 13087506460) (lf 53330676293657)) (node (lf 15906218155) (lf 6375989279) (lf 117659958689846) (lf 15906218155)) (node (lf 66524816023577) (lf 4501537042520553046066) (lf 15704342624) (lf 66524816023577))) (node (node (lf 117658348617879) (lf 129207314800843) (lf 3211625) (lf 117658348617879)) (node (lf 1384611) (lf 972895731106496662) (lf 117658348077086) (lf 1384611)) (node (lf 62126769446959) (lf 1908965) (lf 128655343566906) (lf 62126769446959)) (node (lf 1548349) (lf 8121147447) (lf 1548349) (lf 1548349))) (node (node (lf 120409073885339) (lf 4058707078566841499718) (lf 10939924496) (lf 120409073885339)) (node (lf 1035927981128999074) (lf 119311240331416) (lf 1335363) (lf 1035927981128999074)) (node (lf 837769598330101922) (lf 4501501009324950700074) (lf 1597536) (lf 837769598330101922)) (node (lf 292768064666533920) (lf 8255332443) (lf 292768064666533920) (lf 292768064666533920)))) (node (node (node (lf 2885804043) (lf 47834058006599) (lf 549504033107984446) (lf 2885804043)) (node (lf 35736342749213) (lf 63228026216531) (lf 117657945423896) (lf 35736342749213)) (node (lf 129205167055019) (lf 14832853205) (lf 113261375242286) (lf 129205167055019)) (node (lf 101167352135846) (lf 110620845065368920025317422) (lf 15369683030) (lf 101167352135846))) (node (node (lf 117108525703317) (lf 14564270279) (lf 3277117) (lf 117108525703317)) (node (lf 88521357598865) (lf 14832836821) (lf 126454307012636) (lf 88521357598865)) (node (lf 4058562945784431853606) (lf 1859683) (lf 126456051843126) (lf 4058562945784431853606)) (node (lf 1531963) (lf 134156727894194) (lf 15436914790) (lf 1531963))) (node (node (lf 3246879176145877778452) (lf 6241755211) (lf 3244399) (lf 3246879176145877778452)) (node (lf 1482921) (lf 53332287348821) (lf 126454441230366) (lf 1482921)) (node (lf 62126769446929) (lf 4353927054535982596134) (lf 13825065024) (lf 62126769446929)) (node (lf 35738221977629) (lf 7986798679) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 119859250970779) (lf 114363102478534) (lf 9664200720) (lf 119859250970779)) (node (lf 3288670217) (lf 4501428942933745877018) (lf 14362632278) (lf 3288670217)) (node (lf 7852171315) (lf 129207784521898) (lf 15704342595) (lf 7852171315)) (node (lf 581699) (lf 8255135803) (lf 581699) (lf 581699)))) (node (node (node (lf 112161730035853) (lf 127007486189767) (lf 3350935) (lf 112161730035853)) (node (lf 35736342749201) (lf 981902380739748034) (lf 10201464856) (lf 35736342749201)) (node (lf 1053944579064422562) (lf 14832738461) (lf 126455514972206) (lf 1053944579064422562)) (node (lf 1515577) (lf 508967238281003088) (lf 14362280022) (lf 1515577))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3293509) (lf 47832447000599)) (node (lf 352291) (lf 4353854988144777773126) (lf 10603487262) (lf 352291)) (node (lf 96768768688294) (lf 8634112179769926238370) (lf 12482773050) (lf 96768768688294)) (node (lf 4501284810151336230938) (lf 13724904574675183108148) (lf 128658296356966) (lf 4501284810151336230938))) (node (node (lf 1269787) (lf 7315628109) (lf 3252619) (lf 1269787)) (node (lf 88859811084653856798556166) (lf 53332287348761) (lf 10604183582) (lf 88859811084653856798556166)) (node (lf 1466419) (lf 127558852821158) (lf 15435874368) (lf 1466419)) (node (lf 4362592315) (lf 66528440295513) (lf 4362592315) (lf 4362592315))) (node (node (lf 8117414157133615939732) (lf 1712209) (lf 126453501706256) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 120960977617098) (lf 1335397) (lf 12416524455)) (node (lf 7852236853) (lf 15906726093) (lf 16241942642) (lf 7852236853)) (node (lf 1663171) (lf 1941725) (lf 1663171) (lf 1663171)))) (node (node (node (lf 43433863667727) (lf 1035941177416278210) (lf 3260709) (lf 43433863667727)) (node (lf 53328528777241) (lf 5973385299) (lf 95667980976156) (lf 53328528777241)) (node (lf 3288702989) (lf 6510338079) (lf 102266795671606) (lf 3288702989)) (node (lf 66524816023607) (lf 1990771) (lf 128657491050586) (lf 66524816023607))) (node (node (lf 118208171548823) (lf 58829979639883) (lf 3211609) (lf 118208171548823)) (node (lf 1400995) (lf 119311441649815) (lf 10603724830) (lf 1400995)) (node (lf 1450033) (lf 860261) (lf 119859250413626) (lf 1450033)) (node (lf 103366643826858) (lf 1103514964915290292) (lf 15704391786) (lf 103366643826858))) (node (node (lf 50029859676187) (lf 13758980237) (lf 3244411) (lf 50029859676187)) (node (lf 127005875314855) (lf 66526963769369) (lf 12482723875) (lf 127005875314855)) (node (lf 92487031301390908245950482) (lf 108807456308923179341512744) (lf 983104) (lf 92487031301390908245950482)) (node (lf 4228309039) (lf 545000433883349048) (lf 4228309039) (lf 4228309039))) (node (node (lf 88521357615255) (lf 53331750412305) (lf 86871619387416) (lf 88521357615255)) (node (lf 15637881001) (lf 1810525) (lf 15704342563) (lf 15637881001)) (node (lf 16443154581) (lf 7584211023) (lf 13825253454) (lf 16443154581)) (node (lf 1646787) (lf 1007727) (lf 1646787) (lf 1646787))))) (node (node (node (node (lf 2617368583) (lf 1745101) (lf 974911) (lf 2617368583)) (node (lf 87971601760398) (lf 114912858316945) (lf 10201071640) (lf 87971601760398)) (node (lf 102816082665643) (lf 53332555767837) (lf 983075) (lf 102816082665643)) (node (lf 4353710855362368028694) (lf 7449927759) (lf 13825409102) (lf 4353710855362368028694))) (node (node (lf 7674638247921714299016) (lf 5436416009) (lf 3162411) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 14564368595) (lf 113260167282716) (lf 53330676293649)) (node (lf 12685025453) (lf 436900847076180000) (lf 119858981978166) (lf 12685025453)) (node (lf 101717107974297) (lf 4501537041969656250418) (lf 917600) (lf 101717107974297))) (node (node (lf 117659959230615) (lf 981897982156300482) (lf 3309929) (lf 117659959230615)) (node (lf 1417379) (lf 118761685827734) (lf 119857371365406) (lf 1417379)) (node (lf 62126769446957) (lf 2007269) (lf 12483166266) (lf 62126769446957)) (node (lf 35738222026805) (lf 7986896999) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 120409073901723) (lf 4058707078566841499662) (lf 95667175669776) (lf 120409073901723)) (node (lf 3288670247) (lf 1794139) (lf 1597603) (lf 3288670247)) (node (lf 1089971177462849698) (lf 4501501008774590709802) (lf 1597541) (lf 1089971177462849698)) (node (lf 292768064666468384) (lf 8255332411) (lf 292768064666468384) (lf 292768064666468384)))) (node (node (node (lf 5033287691) (lf 56630687948871) (lf 3162371) (lf 5033287691)) (node (lf 53328528793629) (lf 50033618214931) (lf 119856968712216) (lf 53328528793629)) (node (lf 837765199746654370) (lf 14832853197) (lf 117659421818926) (lf 837765199746654370)) (node (lf 101167352135830) (lf 62129856913457) (lf 126458199326806) (lf 101167352135830))) (node (node (lf 1237015) (lf 15638012103) (lf 3178821) (lf 1237015)) (node (lf 88521223381137) (lf 16443449557) (lf 128653330300956) (lf 88521223381137)) (node (lf 4058562945784431853582) (lf 63229100089443) (lf 128655075131446) (lf 4058562945784431853582)) (node (lf 67624059232307) (lf 134156727763122) (lf 15704342629) (lf 67624059232307))) (node (node (lf 3246879176145877778440) (lf 6241787981) (lf 3285391) (lf 3246879176145877778440)) (node (lf 1026919682631073954) (lf 66526426882133) (lf 128653464518686) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 4353927054535982366758) (lf 14362001472) (lf 97318524526737)) (node (lf 35738221912093) (lf 7986798647) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1286173) (lf 114363102478478) (lf 13087408144) (lf 1286173)) (node (lf 7046832169) (lf 4501428942933745811482) (lf 14630469667) (lf 7046832169)) (node (lf 4094107701) (lf 1941613) (lf 15705071722) (lf 4094107701)) (node (lf 614467) (lf 13946292525157864652858) (lf 614467) (lf 614467)))) (node (node (node (lf 1171471) (lf 127008023060679) (lf 3178789) (lf 1171471)) (node (lf 53328528793617) (lf 1089988771796639938) (lf 10201530392) (lf 53328528793617)) (node (lf 4094009387) (lf 6510338139) (lf 128654538260526) (lf 4094009387)) (node (lf 35737953558581) (lf 508967238281003056) (lf 14630518874) (lf 35737953558581))) (node (node (lf 30238650327059) (lf 15638012041) (lf 3342661) (lf 30238650327059)) (node (lf 417827) (lf 4353854988144777773078) (lf 10940039198) (lf 417827)) (node (lf 96768768688270) (lf 8929260084949279064226) (lf 13087752250) (lf 96768768688270)) (node (lf 4501284810151336165402) (lf 13724918087123332661300) (lf 15435956326) (lf 4501284810151336165402))) (node (node (lf 17044376608787) (lf 14027432139) (lf 3342711) (lf 17044376608787)) (node (lf 88859811120682653817520134) (lf 66526426882121) (lf 11678277678) (lf 88859811120682653817520134)) (node (lf 63225610018867) (lf 127008761233574) (lf 15704342592) (lf 63225610018867)) (node (lf 4362592311) (lf 66528440164409) (lf 4362592311) (lf 4362592311))) (node (node (lf 8117414157133615939724) (lf 53331750412365) (lf 9664593936) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 120960977617050) (lf 1876131) (lf 15637749927)) (node (lf 12416622771) (lf 15906726061) (lf 1597560) (lf 12416622771)) (node (lf 1728707) (lf 1941693) (lf 1728707) (lf 1728707)))) (node (node (node (lf 96217938927759) (lf 1035945575462789314) (lf 3309861) (lf 96217938927759)) (node (lf 35736342732817) (lf 7852433491) (lf 100066027552796) (lf 35736342732817)) (node (lf 7315365933) (lf 6376087639) (lf 12214337590) (lf 7315365933)) (node (lf 66524279136281) (lf 67627817787443) (lf 14630649946) (lf 66524279136281))) (node (node (lf 118209782161559) (lf 99740291233316286277107722) (lf 3244381) (lf 118209782161559)) (node (lf 1466531) (lf 118211661586583) (lf 10603749406) (lf 1466531)) (node (lf 35737416622125) (lf 893029) (lf 12483035194) (lf 35737416622125)) (node (lf 103366643826842) (lf 8121147507) (lf 15704457322) (lf 103366643826842))) (node (node (lf 50031738740763) (lf 14832771277) (lf 3342715) (lf 50031738740763)) (node (lf 127005875364007) (lf 103972048106303450790821912) (lf 12483584058) (lf 127005875364007)) (node (lf 92487031319405306755432466) (lf 108807751456828358694338600) (lf 13826023502) (lf 92487031319405306755432466)) (node (lf 4228309023) (lf 545000433883217976) (lf 4228309023) (lf 4228309023))) (node (node (lf 88521357582479) (lf 62127843434513) (lf 10939990040) (lf 88521357582479)) (node (lf 15637749897) (lf 53332555817045) (lf 15704809578) (lf 15637749897)) (node (lf 1499191) (lf 7584210991) (lf 126457662455886) (lf 1499191)) (node (lf 1679555) (lf 1007711) (lf 1679555) (lf 1679555))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9922e2c2930581 0x171e13d837d0636 0x17261bd837d0afd 0x9ba2e5c2330411) (w 0x12115c2730456 0x1452270c54b09c2 0x14622e6c5b706fe 0x17362e6837b0712)) (q (w 0xd420a1c14303d1 0xd6c2d4435181a6 0xa1c13745cf8b46 0x17c29f42878046) (w 0x174e19983528ba3 0xf6a171c2e30411 0xcaa2eac35b0782 0xfb420645d7863a))) (q (q (w 0x2f4060836a8bb3 0xbd22edc3f1000a 0x7e41b445dd848a 0xfc42ed85df83ea) (w 0x178607b83608bb7 0x9c42f1c2570b95 0x15bc27f80048bcb 0x112a2edc5db09ff)) (q (w 0xdcc20d844b88aa 0xdcc22584328bcf 0x43409d437383f6 0x17a6069812c8897) (w 0x12c22f5c14503d1 0xfac29e45ed8396 0xf0c2c745ef87d2 0xe042db45f18782)))) (q (q (q (w 0xf342ca45f386f2 0x14ca2fac5f10b76 0x14922fbc3c307a2 0x17e62fb8595078a) (w 0x14b22f2c5e504e5 0x16ea2fdc3c1078a 0x17ee2fd8533079e 0x11ca2fec103025d)) (q (w 0xcaa2ffc099012a 0x14fc2a4860185a6 0xf641cd46038a76 0x181e0f4832b0c0b) (w 0x10a2304c0bf0009 0x57420b842988b2 0x104044415d8186 0x18360a2812c8c17))) (q (q (w 0xf04307c35b07c1 0x184e06f83548c23 0x18562b084ed0009 0x136e29084db0009) (w 0xca230bc1d503cd 0x137c0024619863a 0x13c400244df8a6e 0x137c03284f18ac6)) (q (w 0x13cc2b280048c37 0x7ec20a84368c3b 0x864136461f8842 0xb8e17082e28c43) (w 0x188e30e83190c29 0x13dc0024625807a 0xbd2313c20909ef 0x148a314c1f503ee))))) (q (q (q (q (w 0x64a315c587078a 0xc3c104462d81be 0x14941698532861f 0x6742d4462f8a52) (w 0x16a2318c5290aa6 0x10aa319c58b0786 0x104e20e815f0826 0x13b62c684ed019d)) (q (w 0x1522217c42f03f5 0x10822c6c53b0786 0x10dc20ac0c3082a 0x13c20b8c1fb02e2) (w 0x222210c61d062e 0xc6429d463580ce 0x2fc0c946378a7e 0x19c27846398176))) (q (q (w 0x7cc0fb82c88c77 0x13840eb84da8c7b 0x15741df855a8c7f 0x147c1e2855c8ab7) (w 0x14a41e285a88c83 0x179e2f380c28c87 0x87a322c33306d5 0xfb42ce421f83e6)) (q (w 0xd5a2f7c5ef0a8a 0x7a2323c1f303f2 0x142c002464983b6 0x18e400244d789ae) (w 0x12325c63d0c73 0x12da275c55f09d6 0x4c2279c4f3063a 0x2ec071464d83c2)))) (q (q (q (w 0xe041bd85bc81c7 0x133402d84ac8c9f 0xe1428c46518a86 0xde428b45198b7a) (w 0x146a28bc51906fe 0x61a287c50f05a6 0x102c0a14519806a 0x194e0ac81b48287)) (q (w 0x2a601e80a90105 0x4ca32ac27504e1 0x116420746578206 0x103e0618003082e) (w 0x125a32cc1210225 0x146a24bc19b033a 0x4ca32dc5490206 0xd0c19b465d81a6))) (q (q (w 0xa141cd43378182 0x67425e465f86b6 0x152c0ce85768cc3 0x19961b783988cc7) (w 0xc3617a830d061d 0x1430e831d0981 0xc40c2430f89e6 0x49c09b431d833e)) (q (w 0x3cc09b41238246 0x187418d84ea81e7 0x13ce0e281e6824f 0x199e0fa81f705f5) (w 0x10ea334c3b307bd 0x15dc002443b88b2 0x19b601284d68cd7 0x1572337c3b307b9)))))) (q (q (q (q (q (w 0xa4c17d4671833e 0x38c07a818e8ce7 0x19d610c827281c7 0x82233bc35b07b9) (w 0x8b41614679855a 0x96612c82f68cf7 0x9ca33ec35b072d 0x11fc002467f804a)) (q (w 0x19a41d7447f8912 0x31606280048cd3 0x70a340c1630325 0x187c061468382c6) (w 0x101420581888c3f 0xd0c19a440581a6 0x1a16142832a866b 0x792343c2930585))) (q (q (w 0x91413646898802 0x19ee33d82c88d17 0x5b41cf84130185 0xffc1fd82b6873f) (w 0x1a3617e83268827 0xec212cc25905f5 0xefc206468f82c6 0xdf413d82668d23)) (q (w 0x2e118800a8d27 0xcaa118c23d06cd 0xb741f0436784fa 0x864164469586b6) (w 0x3ce079813a8d2f 0xf8234cc38b0819 0xf04206469b834a 0x1a7e1ba83688d3b)))) (q (q (q (w 0x84350c0ad010d 0x1a9603180848d47 0xae21cac27b0729 0xd6c1ca46a78072) (w 0x1aae18183268d53 0xae2356c2790655 0x10dc0fd46af841e 0x1ac61c386a8886f)) (q (w 0xc9a359c27b0731 0xcc15c46b58596 0x10d422084508d6f 0xd5235cc1fb076a) (w 0x10cc0fd46bb81ba 0x1af628586088867 0x17861a985e106ad 0xb920dcc05f0371))) (q (q (w 0x1afe16082c9007e 0xb0221ac43503f5 0x82c13446c18432 0x1b160cd81e88d87) (w 0xcd219bc1f9066d 0x2fc0b443358182 0x38605d80e082d3 0xef214ac1f70529)) (q (w 0x30419c4347868e 0x86e0f9821a8673 0xa620b3c0bf02cd 0x2f4087429983ee) (w 0x44e05e8112821f 0x91a088c0bd0221 0x7dc14b424783ea 0xa6e0fb829a852f))))) (q (q (q (q (w 0x872072c0bb01c9 0x2fc0b2421d83e6 0x45605e8114817f 0x9220b2c1f50495) (w 0x7d42f1424983ea 0xd861a283608497 0xd721dec0bd0cb1 0xd041da435d867a)) (q (w 0x8fe0f7823e876b 0xd7a082c0b50209 0xd041db435f867a 0x57e05b815e876f) (w 0x35206bc0b301ad 0x7b410840d58166 0x2e605c83308423 0x572198c5090cd5))) (q (q (w 0xd041cf415d816e 0x2f605e8004873f 0x61218ec1df0639 0xc6415c450983be) (w 0xd9e19283668bc7 0x1a9a32cc31705d9 0x31c002466b87a2 0xe2088002818f)) (q (w 0x30a208c4170185 0x106c06144178832 0x106e20e80c28833 0x7ea061c41f0185) (w 0x11341c641fb8862 0xf4e22b83d2871b 0xfba20ec45d07dd 0x116422143ef88be)))) (q (q (q (w 0x108e22c8422883f 0x105a213c459084d 0x116c0fd441788b6 0xe22a800283f7) (w 0x10ca20cc4550831 0x113c20d443188aa 0x10ce22084388837 0x1221ac4410869)) (q (w 0x32400240bb8176 0x30606080048193 0x12058c0b10009 0x13d4002443989ca) (w 0x110e25b80048883 0x12226c4fb0009 0x140c002444f8a0a 0x115e24d800488ab))) (q (q (w 0x33a002c4650009 0x7c405c40cf89ce 0x15a427b40b98676 0xcd60fc833483e3) (w 0x30219cc3430671 0x138c05840c183f2 0x7ae0f584388163 0x33a21cc5670881)) (q (w 0x130422140cf8ad2 0x110e2b5844c8883 0x1152226c575089d 0x129422b444f8ae6) (w 0x16237800488ab 0xe7a22bc31b0d25 0x25c1b3439f816e 0x1166191866a86cf))))))) (q (q (q (q (q (q (w 0x180a22dc3c10d29 0xb3c21a445d8c6e 0x8f417842cf85ae 0xeb415483b088bf) (w 0x119601c85088553 0x6fa237c3830819 0xf94348449b80c2 0x138e0d2860e896f)) (q (w 0xd72272c435088d 0xd72273c417088a 0xc54104435d81e2 0xa6416043138626) (w 0xee414883aa862b 0xee61dd83ac8523 0xd761ed835d07bd 0xc2a27ac50f0655))) (q (q (w 0x8fa185c431087e 0x3e1348265001e 0xd5211fc4150891 0xcaa117c357045e) (w 0x1940df443184f6 0x7040bc8166887f 0x5841d641678386 0x85c18a41618776)) (q (w 0x58c0c64179840a 0xeee13d8328862b 0x3e007843b085d 0x21221dc4e506bd) (w 0x5dc0b44449802e 0x1b0a272c1930322 0x13de04482c7002e 0x172a125c2a70495)))) (q (q (q (w 0x1a7a12fc2ad04be 0x8641a942ad8486 0x140e14682b489f7 0x43a282c2410411) (w 0x8d42f0410f824a 0x51c0a58414824b 0x159e120826c8a1f 0xd4a2b4c1650c41)) (q (w 0x9d42eb4125824a 0x180e14682b68b97 0x140a31bc609037d 0x84c2e245038792) (w 0x19ae18182ee8427 0x14c21a6c32d0699 0xfa4297469184f6 0x1a3634682f88d27))) (q (q (w 0x5c2348c6910a45 0x3ac08e82530546 0x4ba038c07300e2 0x69429940738202) (w 0x4760a2860681d7 0xdb20b8c10d0385 0x5140f342538666 0x90612082868547)) (q (w 0x702143c06705f5 0xde4298469580ca 0xa9c1d5469f8a5e 0x4340e042af855e) (w 0xabe19982ae8d4f 0x39607980e50275 0x3ce09c83bd0275 0x5921dec0db06a9))))) (q (q (q (q (w 0x96c123425784ae 0x4d2123c36d06d6 0xf2430146c381b6 0xd9608183648c07) (w 0x792363c14d0735 0x1b260e5840b0336 0xec41d5817b017d 0x95e12b82708d97)) (q (w 0x92e138824b058d 0xb24161822d0439 0x1b3e14983b08d9b 0xa4c1d5817b0761) (w 0x103e08b840e82f7 0xa4c0bd80bf0761 0x5ee020864a817f 0x4ea368c0df0321))) (q (q (w 0x19fa369c0bd0176 0x1b4a36ac1f303ea 0x1b6636a86d7804a 0x38236dc30f024e) (w 0x3861a9835701ee 0x43e1b6810f06d1 0x1b7618780410c45 0x1236fc21906ad)) (q (w 0xc3c010866d0286 0x1384052819b0287 0x49c36e84db0c3a 0x1b74312847e8dbb) (w 0x6741984625861e 0x1430e80a70286 0x136c270830f0042 0x1894311864b024e)))) (q (q (q (w 0x1894043830e8c4b 0x27436484e08dbb 0x1a94033845509be 0xf423f84db010a) (w 0x7d413946a58082 0x85c10446c983e6 0x1b7435286228dc3 0x189430e8421061e)) (q (w 0x189610c80e08c47 0xdb2352c1cb09c1 0x1a940da46dd848a 0x11340ac83ff0816) (w 0x137c32584db017e 0x19c03184550182 0x188c03e842100aa 0x109c208407d861e))) (q (q (w 0xffe0a286c4836b 0xc3c03e860b09b5 0x102c1ff84e0884f 0x56420246a58116) (w 0x70c05f84df089a 0x108433380bd0c12 0x1b6c01784d70182 0x109c187807d0c16)) (q (w 0x101603e830f0112 0xd0c1a284fb0b59 0x86406080e08687 0x1454352852c8843) (w 0x182c210803d0926 0x188c20280890db6 0x1a5a03ec07d061e 0x92e10c86750496)))))) (q (q (q (q (q (w 0x113a202c0d3069d 0xb1a03ec12700fa 0x6740a14217842e 0x22c325833109b6) (w 0x1f4093862300fe 0x13fa03ec4e1061e 0xc4417c407f8dba 0x1f430a412780c6)) (q (w 0x514270407d8632 0xc3e304818c8287 0x168a03ec07d0c39 0x96c1b6431981a6) (w 0x9fc363425b86d6 0xc64294442786fa 0xe41e882b68633 0x12f404b846c8a2b))) (q (q (w 0xdf41ca40978aa6 0x16b60a2854c872b 0x182e2a6801d0979 0x188e20584010cd5) (w 0x4d2335c0670385 0xa3432c46978176 0x188e11e86228cb3 0x1104352c1db09c1)) (q (w 0x86e117821a8d8b 0x153a363c33306ad 0xd5236dc555041e 0x3d409a46e38666) (w 0x9f430046e581f2 0x196620086588c03 0x18721bbc37706d5 0x192c04586150c02)))) (q (q (q (w 0x13ac19880050106 0x102c044801f0cda 0x180627081d90d8a 0x102427b840b09e9) (w 0x144c13e808b0816 0x2b4233866d0a1a 0x1b1404180510106 0x22430084e103b2)) (q (w 0x13840eb84db0d8a 0x14401d84da80a3 0x14627081d70d8a 0x9f613e82850b05) (w 0x115426f86230c75 0x119e02a84ff09d6 0x151c2a1865f08d5 0x6f40ea84090a92))) (q (q (w 0x53c0c580df0c3a 0x4dc09d8123027a 0x119a091c63f09c2 0x137c0fa806106da) (w 0x940ea80c1018e 0x14427081230c3a 0x76426b40518d8a 0x146028812389c2)) (q (w 0x18e20c5c3030cb1 0x6a40d38051019e 0x146362863f0076 0x137a181c0cf0179) (w 0x135a204c4e103aa 0x7641818409020e 0x18fc0d481a709c2 0x116c2ac405180a2))))) (q (q (q (q (w 0x121c2aa85530aba 0x168416e848e820f 0x119e00f80048353 0x18fa27ac0410c7d) (w 0x13d627a84f78c96 0x92617d82590491 0x148a286c6670179 0x4341234601841e)) (q (w 0x188e086836c848f 0x1b9231cc37f0735 0x19f2065c0cb0226 0x1a5232cc389028a) (w 0x8b42e9465f83a6 0x4a40704235846a 0x11fc16c83308ba7 0x162c16e848c8d2b))) (q (q (w 0x1852372c6950b2a 0x5a40c6464b8c96 0x80c0b2822a82d3 0x102c200845e82cb) (w 0x8ac123856e8457 0x136c3478575051a 0x75c0fb86d50abe 0x13dc05d80c10c2a)) (q (w 0x154033863b09c2 0x7b4106843a8457 0x29c26441ed867a 0x1aaa21dc5ff08c6) (w 0xe142fe445f811e 0xce60fc833888c7 0x135a27bc1f70175 0x10430a45fd8046)))) (q (q (q (w 0x25e21d80968bff 0x180a21dc3230a29 0xfac1b24515863e 0xffe0eb83fe86cb) (w 0xbc20f6c20f03d9 0xc8c35b4603863e 0x1aae0ec85ea8647 0xeea18fc31f0a05)) (q (w 0xe141b243bb8636 0x10c618d843086cb 0x138a118c3830461 0x87416344e38782) (w 0x5960b2821e843b 0x138204ec09d0945 0x8bc1b041d583aa 0x183c221421f86aa))) (q (q (w 0x183a281c331089e 0x101c35746b7880e 0xec041440b8816 0x8fe11f835e8d5f) (w 0x15ea373c0bb061d 0x180a13fc47304fe 0x33c3694603851a 0x1bae22d85528dd3)) (q (w 0x18f210dc21b06ad 0x102a376c6150bfe 0x33c05d440b85b2 0x1bbe19783a6819f) (w 0xbe2216c41b0859 0x58c0de46f180ca 0x18f411686788de7 0x63233cc2c30592)))))))) (q (q (q (q (q (q (q (w 0x83c261418d81be 0x14660cf85188deb 0x148a37bc0fd061d 0x16d237cc57f01a6) (w 0x118a37dc389070a 0xfac0db446383aa 0x194e1f38652836f 0x123601c80310919)) (q (w 0xd3e06983cf069d 0x123424180330a49 0x14cc06985ba8067 0x1bf603e840c891b) (w 0xa4c12c867905ed 0x9ae192826a84b3 0x103a33cc039030d 0x103e098812d001a))) (q (q (w 0x1462085c10b06ed 0x2340f2437781a6 0xe2c00e864c8dff 0xe2c1c285808c9b) (w 0x83c1c382688e03 0x1c0e030863684d3 0x1c161da850f08a5 0x4b4098800d0209)) (q (w 0x41616d86ac801b 0x35a187c0df061d 0x1e096812f000e 0x1bf2004c00901a9) (w 0x1bdc10f40d586f2 0x1a02309c61301be 0x108c00346ad805e 0x7c04240078822)))) (q (q (q (w 0x95612a83728def 0x10321b9c23908ad 0xaa414a470783aa 0x7542ec47098762) (w 0xa7e14f83b68bb3 0x194a1dbc4230821 0xdf41cc442383aa 0x1c2e1f587068ca7)) (q (w 0xe9a386c41f0171 0x114c05c83a5053e 0x2e62088415083e 0xb7a14fc0330989) (w 0x164a0fdc1fb087a 0x3f435d42df877e 0xf8415083b4874b 0x193c2da441f87ba))) (q (q (w 0x6740f2443d8be6 0x127e0ce849e8b27 0x17ce1e183c90b85 0xace19382b305d9) (w 0xd420e8c42d03a1 0xf442324351841e 0x83416885e2885b 0x1aee1bc859e841b)) (q (w 0x1c3e1c183790b05 0x9f4238827b08ed 0xf441e6852c84fb 0x4de0a781368e23) (w 0x120a0a7c4310a61 0x121a075c49701d6 0x11f224bc4970ce2 0x19c61588033006a))))) (q (q (q (q (w 0x120624381d90901 0x3660a880d90271 0x5461b481f50a09 0x1132282c0390a29) (w 0x674232451587ca 0x6840e780c288cb 0x5142f581e70346 0xc7e105831e8e27)) (q (w 0xaca38ac19d0bd5 0x1692159c40d07f6 0x1cc0de471787d2 0x1ace0a286b280e7) (w 0x1c661c5837f0b05 0x144e2a981d90a25 0x79238dc1d909c1 0xfb4159471d839a))) (q (q (w 0x83c20242b380be 0xe7e015839e880b 0xf6a06ec0dd02d1 0xd4a0b4c341067a) (w 0x1a221a0c1f903e6 0x4ac0c343db832e 0x1c7e02f851c8257 0x193232dc65b0b7d)) (q (w 0xefc2c241818302 0x11961e184648b0b 0x118605180a708c1 0xb7e2f982df0b29) (w 0x16560ce82d307c1 0x12ca1a8c3d106a1 0x6742c3449f893e 0xf3c292464d8a46)))) (q (q (q (w 0x79a292c7110b1e 0x15c430f472183b2 0x1bba2b8c5010b62 0xdd40a8461f8792) (w 0x23c25141518412 0x6e608181b88ddf 0x1132090c1210605 0x14b2181c4db0796)) (q (w 0x13fa391c3cb078e 0x1c9e26f872587d6 0x1ca629c83eb0b01 0x150c2a386770a91) (w 0x83c16985e28cef 0x16841e285268bc7 0x15241f585be8e57 0x133c1f584ba8e5b))) (q (q (w 0x16fc1f485a08e5f 0x14741f5852e8e63 0x14e400e84ba8e67 0x134e1f384d28e6b) (w 0x1cde25d83ed098d 0x1ce628e83c50a91 0x1cee04c8093090d 0x1cf604c80a508f9)) (q (w 0x123e24783ed0909 0x1cfe29883c50b81 0x1d0629383ed0a39 0x161a3a1c20f0b6d) (w 0x15223a2c48b05ba 0x13b23a3c48505ba 0xf0c2c444ed8786 0xf0c2e045898b42)))))) (q (q (q (q (q (w 0x91408747498b22 0x16f41f585468e97 0xc8e10783228e9b 0x1d3e2a183c10a91) (w 0x1d461df83c10b71 0x1b022e1c3c70b85 0x8641a1812509ee 0x3721a1c21f0692)) (q (w 0x170c2dd40cd819a 0xd141a940dd8ea2 0xd4e1df85c0868b 0xb1a2c2c5850b0d) (w 0xfb42bc42c78432 0x8b417245c38a72 0x1792164c2c30592 0xdb2172c27303ea))) (q (q (w 0xf423f45e5817a 0x1d4e01d847e8ea3 0x6da338c17f0ce1 0xc8413441b783aa) (w 0x8c61f4823084d3 0x412190c3d10cf1 0x10422041058636 0x16561e285948637)) (q (w 0x8fa1a8c38706a1 0xf1428c423f867a 0x95619f82548a33 0x117a33cc38b0d65) (w 0xe1c202445f862e 0x1ace0ee8714880b 0x1a620dcc3e90371 0x7740c44325864a)))) (q (q (q (w 0x195e1c286568d33 0x12da30fc3e30c3d 0x77c1904317862e 0x19f61bd867c8643) (w 0x6e2202c3cd0809 0x78419241b983aa 0xc960ec871283c3 0x1332276c4ed0661)) (q (w 0xf9c23546f58dea 0x1c560fb83aa8e27 0x87a281c6950a05 0xb4c29f475581be) (w 0xe1c2c1453b8a76 0xc3a2e4c5c90b6e 0x1afa3abc0df0c8e 0xd0a100c1f30402))) (q (q (w 0x3de27d86df01ee 0x574212800101ad 0xd9206bc0b7082e 0x39c06b833b067e) (w 0x6dc099811b02d6 0xe1408184630372 0xe0c2bf40d780be 0x150c1f6859a8207)) (q (w 0x151c1bd854282bb 0x169c1bd85a2836f 0xcc4169861c8373 0xd0e26984ba8677) (w 0xd9626f83e70899 0x169a212c3e70a8d 0x118e2e0859105a6 0x1692269c53b0a91))))) (q (q (q (q (w 0x164629f853b87d6 0x7406bc1d501ad 0x1d6e34280048eb3 0x8060fe81f70401) (w 0x1d762e0837b0b75 0x1aaa3afc27b04d1 0x1384227847f034a 0x13840d2847e8ec3)) (q (w 0x1cec39e84bc8ec7 0x138405384668e7b 0x1d9e052847e8ecb 0x294242476989c2) (w 0x38c34044858a6a 0x1d8c28140e382c6 0x113c1bd84428a07 0xec3b280868ed7))) (q (q (w 0x13d430a40878116 0x1dbe01f864a8edb 0x63a350c01f0d41 0x116c22147718c12) (w 0x1d6a3b1c47f0ec6 0x11043b1803b0d42 0xb4c30a476383b6 0x21c3b4477389ea)) (q (w 0x76c22087730ec6 0x76e227812309c2 0x18da3b1c3e90aa1 0xdbc1fc477383a6) (w 0x1d8426b47758cb2 0x166c18b85b88ec3 0x12240e98702862f 0x28c052873d08f6)))) (q (q (q (w 0x1d6a23dc4e10ec2 0x15d2244c6af015a 0x6fc05e8163096e 0x117c22a81d30382) (w 0x2f430481c28383 0x11040e084f10cce 0x11ec0ed85cd0912 0xecc17e87748383)) (q (w 0x117e26b85d5064e 0x1454244c1630e11 0x304278840d0a2b 0x117a2dcc03f0bea) (w 0x16e4071831709e6 0x10d2071c4d7028a 0x17541928327054a 0x11542eb82810506))) (q (q (w 0x10e405881eb0882 0x38c03380650886 0x135c27085cd0382 0x1852058c47b03b6) (w 0x11ec32580e3807e 0x1dca058c0b105a6 0x11ec35784990982 0x2c404c80a30116)) (q (w 0xec22041c189c2 0xc960308454862f 0x28c04c81c10882 0x2c622784e10162) (w 0x70626f83ed09e1 0x1a341f5824509fd 0x9ec0e084df09d6 0x1a741ad81450c72))))))) (q (q (q (q (q (q (w 0x9641b2443989ae 0x70423f81f101c6 0x10e416982dd0c2a 0x2c42e684430d3a) (w 0x20a21cc1db09c2 0x29423f8441062e 0x138421c808b0132 0xb4c1618614862f)) (q (w 0x1bbc25e44398596 0x11ee34e844288bf 0x1772279c1db0b9a 0xc4427f84130516) (w 0x13ac03483eb01c6 0xbc3a984df08fe 0x11fc35184ea8b73 0x18a43b845d5800a))) (q (q (w 0x16e42ea80690622 0x18e40ca81a504f6 0x5141ad86ab0d0a 0x11fa2dcc4d70886) (w 0xa4c1b245d581c6 0xb7430a85d50872 0x13cc0e085b905a6 0xd96058831709c2)) (q (w 0x11040e0806308a9 0xd94051809909e6 0x113c058831709c2 0xc5e3b7847e8163) (w 0x7a20edc1db08f5 0x76a1b2c32b0722 0x122422641db8ed6 0x30428a84f08723)))) (q (q (q (w 0x32402581aa88f7 0x80418b86e7018a 0xfb42a842018562 0xd9420643178a6a) (w 0x2ec356841286cb 0x30434781f70516 0xdb412284ea881b 0xf8c27f810d0862)) (q (w 0x11ec169840d089a 0x1822206c0c10c2a 0x176c1d583ad03ee 0x137c1f583e7089a) (w 0x76c0608201081a 0x26424c41db8162 0x130a1d5c45f0146 0xbda206c54d0132))) (q (q (w 0x21c281445f8622 0x21e1e081db0162 0x110a058c2010c29 0x1102043c0b1010e) (w 0x21c058c4e10132 0x26418b408783b6 0x151c1f6859e83b7 0xcc4043844e8403)) (q (w 0x814153821c810f 0x1532102c6cd0532 0x40c2da421d8db6 0xa9e31485e48207) (w 0x40c1c083870b01 0x138405183248207 0x76e0ed8736864b 0x11b21c0c0a308a9))))) (q (q (q (q (w 0x28623084a30142 0xb060fb81f30581 0x1b9c0c9803b0355 0x32406280bb0c12) (w 0x4961a2812488c3 0x11840fe81f30bc1 0x1b7a1a2c0c103e2 0x332236c0bb0182)) (q (w 0x19c414f40cd874a 0xe9601e86a0853f 0x2ec23dc0c5043d 0x3ac0f444898182) (w 0x171416086e08933 0x7e40fb86ca8947 0x13ce36a810e8987 0x16f224bc4970a3d))) (q (q (w 0x15ea281c70f06fa 0x2642ab440d881a 0x2642a845158b4a 0x153405384708b6b) (w 0x1f419445b98af6 0x16d62da84c68bab 0x12a228ac515099d 0x1c1a2eec4c7011a)) (q (w 0x1f435a464b80fa 0xc9e03e83268ce3 0x1bf2346c0990775 0xe0c2ab469d879e) (w 0x16d42cb46a38a9a 0x1c3c28185808d5b 0x15e413d859e8a07 0xbb603e82ec8b03)))) (q (q (q (w 0x154c255808d0991 0x1f42ec43ab8756 0x21e03e80868bb3 0x12a62a880a30951) (w 0xa8a2f6c5ed0ab1 0x4408842a383b2 0x2a603080a88023 0x1a5a088c0bd0379)) (q (w 0x34c2984697827a 0x53432446af8b6e 0x12bc05185568d6b 0x1b363558582895f) (w 0x169a34bc69703d1 0x169a258c4b10146 0x1a4c29346db8d66 0x19de3a786768d27))) (q (q (w 0xbbc03e82630651 0x1f415a426380fa 0xbbe03e832a856b 0xae2175c07d05d5) (w 0x1f415d42b980fa 0xade03e82b68577 0x181a178c07d05e1 0x1f4133432980fa)) (q (w 0x99603e826484cf 0x12da195c07d0d09 0x1f400744b780fa 0x181e03e870a801f) (w 0x11ba159c07d0565 0x1f41b2446f80fa 0x1f603e811c86cb 0x12e208ec1f90e29)))))) (q (q (q (q (q (w 0xae2019c033053e 0x82c15c429f806a 0x1b8614582b68d0b 0x14b2377c20f0575) (w 0x163e2c784cd085a 0xaea034c0690ccd 0x1aaa381c20f051a 0x135a0c0c1450302)) (q (w 0xbf42ea47078d42 0x1c3e0e282a28e17 0x7940ca830f09ad 0x9d417747158546) (w 0x3a6074812c8eb7 0x1f6201840700f9 0x1a096c0f1047d 0xe2c37e400781d2))) (q (q (w 0x8fe1be86fc81d3 0x9aa3b0c1d90df9 0xdfc3b0426b803a 0x8cc116868a8edf) (w 0x8ce12b8272845b 0x116a345c0df06ad 0x10b222dc55d092e 0x5642a3477382b2)) (q (w 0x121c01a851e8eeb 0x3ae0758496806b 0xbc224bc2c10ac1 0x43434b477780be) (w 0x1de60ce83208d2f 0x7a2326c64d0a99 0xccc2e446058c0a 0x42409b477b8a06)))) (q (q (q (w 0x7a41c982ee8213 0x714344413787c2 0x1df61bd86fc8727 0x1bf2273c0ef09cd) (w 0xe242f4477f870a 0xb3416884368bd3 0x5c630481708f03 0x15423c1c43d0df9)) (q (w 0x67429a45dd8bba 0x3140a947858a92 0xf0c37e4153818e 0x167c02f85468f0f) (w 0x1cee39d85528f13 0xa7a3c5c42d0991 0x71c287429f85b2 0xbc614582f08f1b))) (q (q (w 0xaea3c7c2d3064d 0xff409747918072 0x1e4c0d886168f27 0x77c22041b1803a) (w 0x199633283688f27 0x1e560ea81450361 0x1bc23cbc2d30861 0x51431c46f18622)) (q (w 0x1e6e1f384de8f33 0x11343cec3e509e1 0xba617482668f3f 0x1ca37bc63b0ded) (w 0x51438783fd0802 0x126e0e9849a80e7 0x167a1a7c35b069d 0x294177470f86b6))))) (q (q (q (q (w 0x1e8e143879e8f43 0x1cea3d2c5cd0df9 0x1cf424884c90122 0x1cee3cf86fc8123) (w 0x5239ec5f30df9 0x1c6c37e401584ba 0x160a3d3c37f04bb 0x7426645ad8b5a)) (q (w 0x9f413f85a68f53 0x9fe086836a84fb 0x4b23d5c3ed0b2d 0x86a1cbc397044a) (w 0x1e4c37e47ad81be 0x75c270479380f6 0x226336808883af 0x13ac09186d90881))) (q (q (w 0xb4c17746a58d4a 0x58c1f983ac8f5f 0x3040fb868e8f63 0x1ed637987b3817a) (w 0x1ec63da80c10f61 0x13fa191c3fb0645 0x1ede22687b587c6 0x1a3a3dcc4010b25)) (q (w 0xc543db84f70182 0x17740f243158f6e 0x13822a8c4010aa2 0x186c22084550dfe) (w 0x7140d684010c76 0xfa43db86f30d06 0x1ecc18a819509fe 0xfa427843158f6e)))) (q (q (q (w 0xfac2ab45dd89fe 0xa2c33446838a6a 0xb4c29d84d28cd3 0xc54393453b8c2a) (w 0x1a3e06086ce862b 0x70a21fc1d3087d 0xeac37fc0670a1a 0x12ba21fc727087e)) (q (w 0x165a254c4a907d2 0xfa428a44af8e2e 0x12bc254849b0b6a 0x17a221fc43f0e4e) (w 0xe2c135449b83ba 0x12a60ea865684d7 0x1bda257c3ed0eed 0x76430645b5815a))) (q (q (w 0x17a61e8879083b3 0x1a92115c22b0d89 0xe2432e440b8816 0x77e0ef81868c1b) (w 0x6c2273c33d09cd 0x75415941b183aa 0x7661bf81d88567 0x1ad20eec1dd0c19)) (q (w 0xe7c1ef4095812a 0x135a1cfc3fb056e 0x1d8c2ab460d803a 0x13fc1f4863a8caf) (w 0x7142c986568cbb 0x1a4c21f8401037e 0x197437f8731062a 0x104e1698412837f))))))))) (q (q (q (q (q (q (q (q (w 0x15ba0dfc1bf0e4d 0x16422b7c56307d2 0x1cbc01c828b0826 0x104e18a8733037e) (w 0xecc1ef82b10a75 0xfec0ce8413075e 0xc5439986830f6e 0x3041d843af8e5a)) (q (w 0x12e2209c7b70767 0x1e3c294453b8cc2 0xc540a785288cc3 0xac418a862f087e) (w 0x53c19d843a829f 0x13220a7c4130516 0x1322209c4d10862 0x10fc0a7841305a6))) (q (q (w 0x8420a7c331037e 0xac15d42118696 0x19a421d402b8422 0xcec19887b707f6) (w 0x84409b85308423 0x100419d83fb062a 0xcee21f84e10662 0xcec1a5c19d09b5)) (q (w 0xcee2708331062a 0x1384198819d0421 0x84618a833b0a52 0x107c0af80010055) (w 0x104421984530852 0x5ac0e780c3082a 0x10b40f281e901ce 0x60ce80390642)))) (q (q (q (w 0xc2c228871d0769 0x93c1528225086a 0x1e3c17783e107be 0x1edc1ce83fb0802) (w 0x12fc25e82e7087e 0x6fc108853b0996 0x132419882d3062a 0x131a015c1bf0422)) (q (w 0xe7a108c4cf07d2 0xb5c0e7824f81ce 0x77c00081e503d2 0x6741fd8401085a) (w 0x39c0e8430b8072 0x7940f4816b0236 0x5ae01c842d03be 0xe741fd84010616))) (q (q (w 0xebc0d6843f0f6e 0x195c18a8693033a 0x6fc01582110662 0x7461f485af09fa) (w 0x10fc1fd840102d5 0x195c0ce83af035a 0x1a4c0df82110662 0x13f418a802b02d7)) (q (w 0xbaa185c3e90b5e 0x57c182823b051e 0x30c1cf842b059e 0x7340e780e70836) (w 0x10b40ef81e503d2 0x15b40e8830b00ba 0x10041f484fd0b5e 0x10fc3db839d07f6))))) (q (q (q (q (w 0x195c0ce83af035a 0x6fc10880390662 0x17618a802b0d26 0x1664277831502d5) (w 0x7a2073c02b00ba 0x73c00082d7049e 0x1bc2a8842d03be 0x13bc2cc814f01ce)) (q (w 0x674108803900ba 0xcc401586930cae 0x10040df83af035a 0x1edc1ce831507f6) (w 0x1a3c30a4001887e 0x442015c7b70002 0x7dc1d685ef07e6 0xac06087b70762))) (q (q (w 0x176242853e8057 0x1b0a037c3c50df9 0x10c2073c3bd01f6 0xc40ef40fb8e8e) (w 0x53e0d284908223 0x1de04580770755 0x13520afc14d0c09 0x1e1428e416b8a76)) (q (w 0x15640ce85c0837f 0x10c42e041cd8a62 0x122a0e8c5870b52 0x160a108c52307fe) (w 0x1d211dc4d1003a 0x1d0c2c1406d80da 0x14b401c84cc849f 0x14dc1f38574851f)))) (q (q (q (w 0x154c04f8472859f 0x153204fc0a10956 0x151a050c55904f6 0x18241d942d784f6) (w 0x7bc00742eb8526 0x172007c265049a 0xc5c24780a50f56 0x10ec300828e80bb)) (q (w 0xad437a82b7056a 0x15241f685a083df 0x1c61118070849b 0x88e3db83bf0df9) (w 0x9962a383790a89 0x1cea147c3ff09ad 0x72c2a642b78be6 0x1c7c2934305894e))) (q (q (w 0x175403883268617 0x72c0ea861703ca 0x7e40fa836c80e3 0x12aa19dc10d0397) (w 0x1e2c294409b8136 0x9601280e4873f 0x8221d7c5e90a3d 0x153a104c2af046a)) (q (w 0x4a43d242358f5e 0xece2e6825c855f 0x14fa1dac3590f31 0x3041b643bd8f56) (w 0x1e7c122850d07ff 0x113a200c7b10f6e 0x1b24046801700e6 0x138405e8441094a)))))) (q (q (q (q (q (w 0x100431d861b0376 0x9141ff810d09ae 0x1ec43db879f05ce 0xb3c05e4073835a) (w 0x21c1de408d80e6 0x137c1f5807e859f 0x47203fc1c10182 0x1fc04680bd0bb6)) (q (w 0x1cc393836300e6 0x2361bd869c80e7 0x10060a2871b0651 0xd561aa80fd043d) (w 0x3fe11b80ff06c1 0xcc211bc35b0b29 0x841254411878a 0x10560bf85fa8827))) (q (q (w 0x16a20c9c22b0325 0x106e29484910a32 0x16a2214c1d30de5 0x1c2c17a442b810e) (w 0x179a133c2670472 0xdf4325425184a2 0x5de0bb862c85eb 0xd52089c0c70225)) (q (w 0x88c22644338182 0x10ee06984a88447 0x181a21fc3cb0df9 0x1b1c226445186f2) (w 0xbfc180842e890b 0x123e367844c885f 0x106a252c32b08d1 0x10b430a441b8632)))) (q (q (q (w 0xec61d8844c894f 0xcb6145832d0746 0x17021a0c3410ad5 0x14a1d1c5bf06f2) (w 0x14e07f836101fa 0x2de05b80b30d31 0x157a07ec6450899 0x113207fc4c1003a)) (q (w 0xeb422642938526 0xcce199844c875b 0xce21a3c39d068d 0xea42264339873a) (w 0xa661ce82988753 0xa6a14bc39d052d 0x58c226429b873a 0x12a61ce855a82c7))) (q (q (w 0xcda255c6730899 0x1a042264337873a 0xa46148844c897f 0x5e2154c2a90899) (w 0x17142264179873a 0x84e109844c898f 0x139205fc0bf0899 0x1bcc22644cf873a)) (q (w 0xee61dc844c89cb 0x113227ec6cb0899 0x964226450d8d0e 0x5860b0844c84b3) (w 0x113228cc7090899 0xe7416f425384a6 0xc0e1ce830285bf 0x161206ec39d01b9))))) (q (q (q (q (w 0xe74102453b873a 0xd0e1ce8342840b 0x1132066c39d0199 0x130c22644a38946) (w 0x47608e844c8987 0x1cf22a7c6e30899 0x1ec42264551873a 0x15b61ce87a28ab7)) (q (w 0x59a2bac7b30899 0xbac2264167873a 0xade1ce82b685d7 0x1132214c4290899) (w 0xe7439d42098412 0x88e1ce82228b0b 0x9321cec77b0899 0x109a226c741033a))) (q (q (w 0xfcc1d644278b9e 0xbc41d843f38182 0x13ac11e865d00aa 0x1b6412384ff0c76) (w 0xbc630480c100ce 0xc6c26d863f0119 0x197403d8443040a 0x30403386d9048e)) (q (w 0x30410f844f05e2 0x18f2046c0bb018a 0x49416042058102 0x7cc060820501ca) (w 0x1a7422140e5811a 0x3960bd80e4840b 0x3940dd843f0761 0x13fc27583830cba)))) (q (q (q (w 0x30403386d9048e 0x136c0eb808d03ee 0x75c237408d82f6 0x922072c6d909d6) (w 0xcec0b842c18526 0x23407284ff05e3 0xc6e0eb859281cb 0x136a072c41101c9)) (q (w 0xb02072c0e502f6 0x1b6417885dd0f6a 0x1512046c08d01ca 0x14c2072c5390706) (w 0x1682160c51d08a2 0x1bf2178c59705a6 0xe1426b443f8606 0x114635d859c870b))) (q (q (w 0x14e21cbc3970731 0x11be2a3853f0862 0x260c280090305 0x11522a2c0b10ac9) (w 0x1bf2047c61d011e 0x29404d4455870a 0x26c04e85528137 0x28c256409b88fe)) (q (w 0x187204ec5a30aaa 0xdf42a340a38eca 0x14e411f85468b27 0x7f41b083408b3b) (w 0xd861c084e08683 0x1430e80a709c1 0x86e060821a8703 0x191c2d7c0c10c25))))))) (q (q (q (q (q (q (w 0x19b410d45c581be 0xce423d421b8896 0x86e26b86470436 0x2ea23dc33b0175) (w 0xd2410d80db0682 0x8f427540db89ae 0x15431d860309fe 0xb4c1b2421b8f6a)) (q (w 0x1e9c26b423d833a 0x1756058861c8683 0xcc22f3c3890c95 0x3240d545e98782) (w 0x1b9c01f81f7018a 0x11602285f383ee 0x1a9437e86dd0879 0x30405e807304c2))) (q (q (w 0x1140718443079a 0x182428c404583ee 0x114071c29b0182 0xd5a022c5f303ee) (w 0x11627b80450182 0xaea1abc0990ab1 0x31c30a80c509da 0x82c14581f70192)) (q (w 0x1160178045057e 0x1221e6c5910df9 0xfc41d64049808a 0x2f4060860906d6) (w 0x1dac37e43f183ee 0x984352846d0e46 0xfc43ce804503ee 0x2f41ff43f18092)))) (q (q (q (w 0x7dc1f8824507ff 0x1b7c391878287e3 0x11413086a509ee 0xfc414983390f6a) (w 0x7dc23644ed8092 0x136c21e820489ef 0x177402282610d4a 0x12427b83f109da)) (q (w 0x12f40b585ea808b 0x17fc022404989a2 0x1140fb86d6840b 0x187416a87a087e3) (w 0x814022875309c2 0x52276c275040b 0x2c01380290156 0x14010827104de))) (q (q (w 0x113c0a98205050a 0x13b430e80c7018a 0x11401d81f707e2 0x1b6414784da800b) (w 0x1422784e10ea2 0x2e0028047008a 0xf40fb824501c5 0x115200ac0450016)) (q (w 0x182427f83d10056 0x185400a86d909b6 0x984352800b007a 0x2e002804503ee) (w 0x38200ac07f0df9 0xaec30a4027800a 0xa2c017820b057e 0x1415f86150bee))))) (q (q (q (q (w 0x19fc06080268053 0x9e022800b0052 0x70c27f843b09bd 0x9cc00b808106da) (w 0x7dc05e80c10c12 0x9c221800509b6 0x2c014867f09ae 0xc940e1400b808a)) (q (w 0xe2400a80278c3a 0x7dc05e86090016 0x1a9402286d909ae 0x9c03f401584c2) (w 0xa6c1548294804f 0x1bf2023c66b0053 0x304014407f8a2e 0xa43a5807e8053))) (q (q (w 0x9843528027008e 0x7dc05e86090016 0x1b6400a84430c4a 0x2e00280c1008a) (w 0xf3c30a86250885 0x1b64060800b07a2 0x1600284db008a 0x7c415e82e105c9)) (q (w 0x563cd86fc8017 0x1782013c1f105c5 0x7c412f402983e2 0x11e0f88312808b) (w 0xc3203fc1f10495 0x7c412c408183e2 0x3160f884a28157 0x822063c1f102a1)))) (q (q (q (w 0x7c420940e183e2 0x16941bc83cc81c7 0x5462d3853f03aa 0xb1a0a9c19b0221) (w 0x19ba0eac6c1000a 0xccc31241f186b2 0x2041168212840b 0x87a104c293048a)) (q (w 0x58408580e7019e 0xccc05f8333021a 0x7540228620819f 0x39e1bc8792808b) (w 0x137a085c03f099d 0x5c1f3879d0c6a 0x84e21c843082c3 0x13ac22086d30c19))) (q (q (w 0x1ea437c421f802e 0x7d4122821e845b 0x87e0b087b50f3a 0x1792125c33b0da5) (w 0x110400e84eb0d92 0x87c12584d70182 0x5c3da81610f36 0x13ac225860c82c3)) (q (w 0x91400b84410176 0x2ee3da879d07fe 0x1b24285801d09d5 0x1ed405d84c10676) (w 0x2f40b340bb802e 0x2ec020863b0cce 0x1e6c0b083e50f3a 0x58612284aa8177)))))) (q (q (q (q (q (w 0x1ae210fc79d087d 0x92e0f5830105fe 0x7c62a781f10759 0x554068802b0666) (w 0x9661e28185030e 0x18f412fc6090055 0x189c070821684df 0x2f412d42178c7a)) (q (w 0xccc31e8291042e 0xeca12dc26f042f 0x1d6c2d3426f8252 0x86416580270ace) (w 0xe424a8615058e 0x14c42b9802f0062 0x9c4095864884e3 0x14c409487610a2e))) (q (q (w 0x1b12095c2af039a 0x9c6204871b01b6 0x9c40b1818d09ad 0x1b9a0c6c4090e36) (w 0x1b140c682b10dda 0x9c60bd86c4831b 0x92430f828d0ac5 0x5540b184ff0456)) (q (w 0x7dc2b0856b0676 0x9843b88191031e 0x48c138818d0d4a 0x102c22141918812) (w 0x63419885ff0ea6 0x6363628191005e 0x30431d87030721 0x13d43528407005e)))) (q (q (q (w 0x646362840900ce 0x1b1420482610435 0x98419b82470d4a 0xd24362840900ce) (w 0x58c0c9421b8d4a 0x64620481910436 0x146c22782d909c5 0x634028848109c2)) (q (w 0x144a0c8c1910e36 0x1c6c288849d0316 0x1024030806700aa 0x1eb4221418b8d8a) (w 0x13d435282610182 0x62e0c8818b0d8a 0x13d40c580c10721 0x1854362840900ce))) (q (q (w 0x1b120c5c6c509ea 0x15d420441918eda 0x92411884f08327 0x13fc22181f7065e) (w 0x62c3528261017a 0x13d438d80db0202 0x64c204810d0d8a 0x6340ca86b681b7)) (q (w 0x48a0c8c19105b2 0x1c6c35e40db81b6 0x10240c580db0386 0x110c0c885768247) (w 0x182423f80c10f5a 0x1a9413081c3089e 0x63402886c509ea 0x48c0c5840901b6))))) (q (q (q (q (w 0x1bf4028c1d709b6 0x48e028818481b7 0x1ed401581630e99 0x62e12b8674830b) (w 0x15420c6c0990b4d 0x10f406d419180a2 0x75e1dc81aa8327 0xada10dc05106ed)) (q (w 0x564091422b80a2 0x9261e585470463 0xc9c0b682250495 0x175c09183df07c2) (w 0x4c6028813082db 0x4ca097c051025d 0x1440f4413380a2 0x79e02881e683d3))) (q (q (w 0x7920c3c051030d 0x14419441e580a2 0x60e0288182844b 0xa0c4c0510311) (w 0x7ac21a400383d6 0x95e0f584368497 0x32138c051096d 0x7ac207400d80a2)) (q (w 0x7ac12a428f80a2 0xa56028836484ab 0x1a14dc0510931 0x14438a400780a2) (w 0xac60288786855f 0x1e020fdc1eb03f5 0x14434b42b783d6 0x4de0288136857b)))) (q (q (q (w 0x57a163c0510ef9 0x144037415f80a2 0x1c60f5807080df 0x8fa16cc0510b09) (w 0x1443bf423f80a2 0x3a602880e885c7 0x106a0f5c1eb085d 0x14411142e580a2)) (q (w 0x12602880488447 0x167211ec0510479 0x14400a430d80a2 0x260288008802b) (w 0x87a06ac05101a9 0x14412c421f80a2 0x146028812a84b3 0x48a095c50301b5))) (q (q (w 0x96406d431382aa 0xc9619280b08653 0x178a14fc3c3053d 0xf0410d432f8782) (w 0xd3e1bd834e8437 0xc8a0f7c71103dd 0xf0c11e42d585aa 0x6460c88614847b)) (q (w 0x1bec191c7b501b5 0xb06160852e86b3 0x192a0adc15b0311 0x3041534365870a) (w 0xdde14982f6854f 0x36a1c2c28b095d 0x92c22343b38782 0xe64078837106be)))))))) (q (q (q (q (q (q (q (w 0x17d406d40f18736 0xee61c380da86e3 0xf361e5864f01b5 0xf3e0cd80310491) (w 0x10b4017807f0c29 0xf7e2a381590492 0x4aa1e6c3cd0b6d 0xce41e583cd01ee)) (q (w 0x5642168615084a 0xbfc2b843cd8a8e 0xc9c08d80ed0602 0x794113817303d2) (w 0x24c027804d0bae 0x1362ac82dd09a2 0x1382027c245054d 0x7cc0144093814a))) (q (q (w 0xdf4227402983fa 0xccc27e40a589d6 0x46e1bf844e81db 0x5ce05286d909ae) (w 0x2c2113c35709a1 0x26425d42dd82e6 0x43c08a43578a6a 0xa60608028821f)) (q (w 0x198c2164115817a 0x36a1f8c61507cb 0x7d40fb80ff0ada 0x7741e384d70712) (w 0x5c13940ff89ae 0x40426d80ff03ba 0x135c08a844303e6 0x30405e81f5021e)))) (q (q (q (w 0x776043861c81ff 0x152a07fc11501fe 0x34c080844f03b2 0x7d4087857509b6) (w 0x110c07f80c1017a 0x15da087c4d7022a 0xc4403443c78782 0x17642b180698c52)) (q (w 0x1b5408a8443078e 0xffe26f810f017a 0xac2b781bb05f5 0xffc19d83c701b6) (w 0x45422181f503ee 0x1dac08780bd0abe 0x110c1dc82fb822a 0xcec2b743b9822a))) (q (q (w 0x43c1dc83ff8382 0x45422183c7017a 0x12ac1f84407817a 0x15d40aa81bb09b6) (w 0x13fc0fa83e30056 0x36c08780bd0676 0xe1c2038441078e 0x2f408a82fb0886)) (q (w 0xcee1e384428377 0xee605e81150772 0x18741b786b1089d 0xee439385df0aee) (w 0x110c17d80bd0376 0x1aa422741bb822a 0x1c9c2ef857706de 0xbec1c3864b070e))))) (q (q (q (q (w 0xa1c19d84df0886 0x101c0fa81f70376 0x2f42b280bd022a 0xcee3ba85308377) (w 0x10c40b782290259 0x167a096c1e703d2 0x1b420b7c57906fa 0x56418e417782ee)) (q (w 0xd7c12a83948453 0x189a18ec14b028e 0xf9c06d402d805a 0x36a1c3c3cb06bf) (w 0xafc24243b98822 0x177406d43c7842e 0x1fc00581d48797 0xf8e2c880da8017))) (q (q (w 0x168a1f8c74f01b5 0x29e2aa8475014e 0x14fa203c41501b5 0x3e4090435786ae) (w 0xef207cc1390276 0xd8430e412183b6 0xb2c0ea413980c6 0x76e01e87688277)) (q (w 0x105426f85e709ad 0x136c07186d90886 0x136a071c1db02f6 0x135c275838b0772) (w 0x1da4071817b0d42 0x38e1c0861d03b6 0x169a0bdc37d04e1 0x38c2ea41db844e)))) (q (q (q (w 0x89e2fd80da81c7 0xdda1b0c23f0819 0x26c031879b0622 0x176071809100ba) (w 0x38c0e081390155 0x38c3cd805d007a 0xc94041405d8baa 0x22c04d803d0c3a)) (q (w 0x187201ec05d0baa 0xf4054847f0126 0x61a01ec05d0baa 0xc4c015405d8336) (w 0x6240aa832c80c7 0x185a041c0d306a2 0x32c0d540938392 0x2ae0b4816c8153))) (q (q (w 0x135a065c6ab0a61 0x18c06d40e3857a 0x8ac30a4063833e 0x5a631184d68273) (w 0x16fa0b6c5d10b2d 0x61e23182d306f2 0xbb2066c0cd0ea9 0xa3402f85b303d6)) (q (w 0x185417882d305a2 0x6ae1a180da833f 0x12f40b5829509a1 0x7ae21885b68383) (w 0x2ce05a80b30265 0x36a05ac4d308dd 0xdec296422b88a2 0x99406d42bd8a62)))))) (q (q (q (q (q (w 0x7a40a6847285db 0xd4601c84da865b 0xee61dd878f0b0d 0x1522004c3b70011) (w 0xf40c8427184e2 0xe410b86148323 0x176429c43b7805e 0x4ee09d86148813)) (q (w 0x9b2085c10b0e89 0xbbc11c8275063e 0x16a218fc28d095e 0xe7a205c2cb0bae) (w 0x18bc1698159033a 0x103e060868a873f 0x81c11c83850d7d 0x8642b486210406))) (q (q (w 0x81e10c840e8407 0x1002171c2e30aad 0x46409643858e32 0x51433c8639025e) (w 0xefc1a9850704f6 0x135c1c5801d01d2 0xd0208cc3490b8a 0x4642c1853b0b8a)) (q (w 0xd4e1df823e8233 0xe2e2bd85a90b4e 0xc3208cc79d0232 0xbd42e0430d8606) (w 0x5242b842f58606 0xd9e1b381e905b6 0xb0c14c82ab00d9 0x5f41a3406d815e)))) (q (q (q (w 0xdd400983f900f2 0x2bc036802705c2 0xbfc180836708ee 0x18542ec826305fa) (w 0x17b40e481c7005e 0x9242168495038a 0xcec1e78423079a 0x1ec2b98531039a)) (q (w 0x1e7417a805f0606 0x4e3ce82f502f6 0x11c403cc14d03d1 0xbc0bc804700da) (w 0x71418286150596 0x8f414a81230916 0x19340ac82290846 0x160c2af85870a46))) (q (q (w 0x17c181807b0026 0x4e3ce8119061a 0x15ec2d3837d0bb1 0xc0c3ce830d0026) (w 0x5bc06d40138232 0x1e7408c83030026 0xb2c0ea84d28027 0xa540ca830e808f)) (q (w 0x9c41bf84d7008e 0xefc2a385370a7e 0x4c3ce853d0a92 0x16a4195847880db) (w 0x30407b40af8596 0x5e600982df0233 0x135c0bdc0c10199 0x5f62e085d906fe))))) (q (q (q (q (w 0x169c30a8463063d 0x75430a41198232 0x11cc14a82cb05a6 0x1d5a114c1e9029a) (w 0x1ba2114c229032a 0x8c08480d90192 0x33432383390452 0xb641bf84d701be)) (q (w 0x4c3ce817d0232 0x1b6278817900da 0x7a41c681490831 0x8c1b184770bb2) (w 0xf7c1e681c9038e 0x1440e6842309ae 0x151c28085b10f12 0x9843ce83490a62))) (q (q (w 0x14603683030026 0x3260df82950a7d 0x4e40ea82cb0bb2 0x1b418180130f3a) (w 0x11c06440d980a2 0x2e60ac80b8808f 0x71c05c819903d1 0xd240a681e70392)) (q (w 0xe9c386819e8173 0x1e7430a828d0a0a 0x14cc0ac85a90606 0x86432a840a8213) (w 0x11e4011810903aa 0x16cc28385330172 0xdfc26b83790692 0xc0c028804701b2)))) (q (q (q (w 0x2e63ce801300da 0x8f4084c13b0529 0xd2c03c846908e6 0xbc11841198606) (w 0x14a209cc07f09b6 0x18541cf8505052a 0x464011834b0272 0xdfc26b80470172)) (q (w 0x1e7403d805101b2 0x14603683030026 0x149c11e819d0211 0x1442d0859f0b2e) (w 0x1b418180130f3a 0xd82028c18d0027 0xf416f879d00f6 0x3e2028c0510026))) (q (q (w 0x37c011830f034e 0x2440c8837f09ae 0x169c03d80970a8a 0x18c43b9406d8132) (w 0x1ec1ab806d09b6 0xf404c86150f3a 0x4e27080510026 0x135c36881770151)) (q (w 0xbc10b85bd0eb2 0x1ec24a81a5009a 0x167c2a380130692 0xf143a4873f0b4e) (w 0x10cc368404d8b82 0x16f43ac84d701be 0xf14026803f042e 0x160c1a4873f0e92))))))) (q (q (q (q (q (q (w 0x4c2e0859f0a8e 0x36c1ce8612809b 0xf1a028c0e909ae 0x2ac0ef846301a2) (w 0x176428183b701da 0x1340288531039a 0x151c2b985830b4e 0x4c2e0859f0402)) (q (w 0xd541d48212809b 0x37c2a486d10c5a 0x1b401f80fa80db 0x163413d838509ae) (w 0x1b629c85490a7e 0x2a613d812d0735 0x2a428782b707a5 0xc0415781c9038e))) (q (q (w 0x100c1a486190bae 0x161c2d4827b02fe 0x2e62d985070aee 0x95409a83630225) (w 0x51c24b839501be 0xb2c1ea84d7027a 0x4141c2822505fe 0x100c13d83bb0862)) (q (w 0x1b405c861d0786 0x3e6304862c81b3 0x92a07dc55f0b5d 0x68c19380c305fe) (w 0x1aac140828307ae 0x71c07d84d7070a 0x15f42af82af0392 0x2e406c857b09d2)))) (q (q (q (w 0x1e3412b406d80da 0xf5c16d822503ca 0x18642eb82ff0602 0xf1429584d90806) (w 0x18ac39c827b0662 0x184a036c06d0c86 0x6a421840b98666 0x30c01f80f88187)) (q (w 0x16041c284d70ac6 0x16842cb85890e56 0x1a32036c06d0af2 0x2e426b873505d2) (w 0x14fc13d80510bde 0xdf4036807b0a6e 0x146036837d0bb2 0xdfc28180b909ad))) (q (q (w 0x1442af85390bb2 0x962028c4f100da 0x3662f780c3876e 0x152428e81bf047e) (w 0x1b41be85d90026 0x3e6009804d00a2 0x77c15f80d10909 0xe741db821709fa)) (q (w 0x8f430a84090a06 0x15ec2e185230c9a 0x14403680f90b0e 0x36a07cc013009a) (w 0x1684293819d01b2 0x1b402880f902de 0x80a026c04d0026 0xb2c09283330b96))))) (q (q (q (q (w 0x1d242d381d50432 0xdbc07e40518a8e 0x71c00383970202 0xd2415786ab0392) (w 0x2e426b814502fe 0x100c2d985070aee 0x4c026805109be 0xf0c07b861480db)) (q (w 0x134009833300da 0x7a416880f080db 0xd240a682850656 0x3ca06cc2b305fe) (w 0x185406c84790046 0x16fc2d980df040e 0x51400386aa81b3 0x71c06c84d70cb6))) (q (q (w 0x5fc1a482af0392 0x16a42bb85070b66 0x13402884df0806 0x62a003c06d0026) (w 0x1f42d280d7002e 0x81c10184d704ea 0x1c1e186150432 0xd2402884df00da)) (q (w 0x13c4026817f0026 0x37c32380b8800f 0x1b63b784d680a3 0x103a06bc07300a2) (w 0x654368802f0d0a 0x18542d28187052a 0x1cc06d820706f2 0x4c22780d700da)))) (q (q (q (w 0x1e003804d00e6 0x8c03f800b0085 0x2bc1e284a48017 0x1b632182cb0e7e) (w 0x1ec036800b0841 0x1c02685f903aa 0x151c061804680db 0x1342a4851d037e)) (q (w 0x11e009806d000e 0x14055821708c5 0x14c40e684fd076e 0x1c02685c10b4e) (w 0x1fe009833300da 0x2ae19880070695 0x2be294862f0529 0x10b4068815503e1))) (q (q (w 0xccc05783b703be 0x3dc055861507da 0xccc023807f0662 0x1b4003804d0026) (w 0x17bc03682ec808f 0xde42ec407f808e 0x1762061c5bf0157 0x11ca06bc19d0d3e)) (q (w 0xa5426b800b012a 0x75416580d70d56 0x2ac2d2400b80f6 0x185406b80af047a) (w 0x13422780c30016 0x11c2f7806d000e 0xbc409b400b80fe 0xccc2cb80f70c2a)))))) (q (q (q (q (q (w 0x11e2d0819d0b3e 0x149c02385ef0455 0x134003806d0016 0xd5a003c4e10026) (w 0x8fa005c00700f6 0x1ec20685a70c66 0x3ca023c099007a 0xfb4023404d81be)) (q (w 0x1ec35680070016 0xb4029400b800e 0x384199854f045e 0x169c3198340805b) (w 0x264009803d00a2 0x11e0058073000e 0x14541b280230099 0xf41ab80970c66))) (q (q (w 0x1cc003809900f6 0xc82011c0470016 0x135c120802d01a2 0x169c318879306fe) (w 0x2442a28121012e 0x4c03d83ab0116 0x136c2fc800b0132 0x1c01e86150046)) (q (w 0x169c07385148017 0x136c2fc809900f6 0x8c00585ef007a 0x2c42a9400b800e) (w 0x1c005801380f6 0x2e2e284d6800f 0x151c29c83530a91 0xdf405440238f36)))) (q (q (q (w 0x141c1a481c9005b 0x1ec03482af0b82 0x51400540478b82 0x1b9a005c5c1008e) (w 0x1a40f48047832a 0x4d2029c00700f6 0x3a426b80df022a 0x8c1f38053027a)) (q (w 0x8c003800b077e 0xc0c11f844e8017 0x2e01183e70016 0x161c169810b0c29) (w 0x14c023829480a7 0x11e29d858301be 0x22029c3e70f4d 0xc6c0a3814b038e))) (q (q (w 0x148c326815903d2 0x14ec02984d7008e 0x160c2be84e90b0e 0xd2403d80690016) (w 0xe2c01183e7000e 0x1992004c02307ce 0x1cd4005c14506e6 0x8e1be827b00f6)) (q (w 0x2e406784d305dd 0x151c13d802309ae 0xccc00385370a7e 0xf0c07440238012) (w 0xd74152878e808f 0x170413d800a80a7 0xa44062400b803a 0x9dc029857080db))))) (q (q (q (q (w 0x105c22282ef04f2 0xf0c16983490342 0x1a4070806d0c2a 0x140419982ad00f6) (w 0x14e09f81410b62 0xf840f281c709cd 0x4fc02982ef04f2 0x11c3ca81b10a02)) (q (w 0x1b430a82d30786 0x1ec03482ad01c2 0x135c00383330692 0x135c38c800b00a2) (w 0x8c004833300a2 0xb6049802c8017 0x111420b81c707b5 0xb418e81470296))) (q (q (w 0x8fc2eb8619059a 0x141c29985c104f6 0x8341b183490b66 0x17e437080ec805b) (w 0xccc05f861505a6 0x18542fc802d000e 0xd440038333017e 0x1c00580bf0c2a)) (q (w 0x2e01180090666 0x85c01f814f0c91 0x1e540a287a70c66 0x169c2d4805109ae) (w 0xedc12c823e805b 0xb432185290c62 0x8c00585a90b4e 0x1824247400b8012)))) (q (q (q (w 0x2e00584ea8047 0x1cc016c7a7089d 0x5ec26b8331077e 0xbf4027403f8016) (w 0x1463b98614808f 0x11607b81f90089 0xbf4022878f0c29 0x142029c04f048a)) (q (w 0x14a431882a7008a 0xfc19880530a7e 0xfe003800b048a 0x91401f82fb04a5) (w 0x1384003800b04c2 0xfe0ce83288017 0x2c022c0990c39 0x144009800a80a3))) (q (q (w 0x1e3c1dc85c08017 0xcf419f83948027 0xf416f801480a3 0x2428a840d0706) (w 0x36a004c00b00f6 0x1ed400484a90d46 0x88c19840098016 0x33428b40538016)) (q (w 0x1dcc297406d8672 0x1fc1bc844e80ff 0x99430a83a3033a 0x14c036869f01ee) (w 0x26004800b0672 0x155c2ac83790445 0x2600580090aba 0x5c39a804d09ad)))))))))) (q (q (q (q (q (w 0x14e403d829304ce 0x151c13d845d01ca 0x2400585390a7e 0x1a42d7404d800e) (w 0x1a4175405380f6 0xf0c095406d80f6 0x1ca43ca818480ff 0x135c036861500fe)) (q (w 0x24005800700a6 0xf8a026c04d0662 0x103404c86330706 0x1ec026803d0a2a) (w 0xbc091404d8016 0x1bc015825b02aa 0xfe01c803e80a7 0x136c1e2819d00a5))) (q (q (w 0x17e401f84da80a7 0xcc400480530c2a 0x1360058503009a 0x1cc23682b10c29) (w 0x14c2d7851680a7 0x13403d80690016 0x169a026c331000e 0xf1426d405381aa)) (q (w 0x1fe06080be80df 0x134037800b0581 0x8f422740938662 0x1854049803f07fa) (w 0xcc4026806f00fe 0x2c0a880070012 0x1e198804d00de 0x145404c83eb00a5)))) (q (q (q (w 0x134037800706ae 0x138403d800b0662 0x1c06e8014800f 0xc8a004c0070ed6) (w 0x3740c9403f887a 0xe6c08f8250809b 0x6840d181e30cfa 0x1c1f8405386b6)) (q (w 0x16841d9859a80df 0x17e003806f00be 0x12cc188837706e1 0x194203fc05b00aa) (w 0x17c41e0829308be 0x1bc03f80db00aa 0x24003807b00be 0x1c043816c80bf))) (q (q (w 0x1bc18d830a80df 0x17c26f81b3049a 0xc00d845680df 0x58420e85390a8e) (w 0x21c05f833506c6 0x14fc250805900ae 0xa4c255845f0472 0xe26e805505ce)) (q (w 0x14e42a387970a7d 0x1524001861500e6 0x1c004805f00de 0xd6c2ca853e8037) (w 0x185400d851d0a8e 0x1c2a485430006 0xe02f806f0012 0x1a2200dc00703b9))))) (q (q (q (q (w 0x1bbc2c34057893e 0x1cb429982450072 0x7ba02cc3fb0b76 0xc6c297407f85a6) (w 0x14a203fc07f048a 0x185402c807f0f72 0x117c17c83770516 0x6cc00d80570622)) (q (w 0x1bc00183eb00b6 0x1c03d805500be 0x114c20f40038012 0x1c215822680ab) (w 0xf0404385a280af 0x89c02b800701b6 0x1c141004057800e 0xc6c1ee82a1038e))) (q (q (w 0xfec0f4870f07c2 0xfb42cc84ef049a 0x5741678741089a 0x2426f8057000e) (w 0x7940d7812280b3 0x18241d8405b87f6 0x1be121808080bf 0x9a038c0710965)) (q (w 0x9ec007406f80de 0xa742d48013041a 0x14cc107879108b2 0x1c2d985bb0b82) (w 0x15c1fd805905ce 0x7aa03fc2610036 0x1fc30e82d3065e 0x1c036861506a2)))) (q (q (w 0xd8c00480590036 0xbf4188807080db 0x13c2d485070b66 0x122a038c5490b0e) (w 0xc4286867b00de 0x67429c805b005e 0x1a414984db0412 0xd4402d406980f6)) (q (w 0x1be29185390c9a 0xc6c0f481750a1d 0x6fc2a383ef0cee 0x1ee2a084dd0a3a) (w 0x13e02782fd0cc1 0x1ec027819d00b5 0xd8c1738009000e 0xb7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,128654806835287),(1,6862684227115239596059),(2,14161666199),(3,15503671327),(4,12483190815),(5,129208119935007),(6,737845512785097024938428432422),(7,18279035125076699032666660217813532742),(8,8633859946850014077069),(9,927794855726997536),(10,102262501171310),(13,12483747871),(17,1017933926738968690),(18,8486434619096563007647),(19,977399330331181209),(20,1892547),(21,15704932475),(22,8188248111),(25,963870386419859479),(26,819738700904136727),(30,1761313),(31,128658296455283),(34,4362346527),(35,129207314800733),(36,819741996754403358),(38,128658296488051),(39,581898014790524398324131741728),(40,62129185759311),(41,20106865620910914193911110862199267362),(42,123314898244245448703803444),(43,102262769565727),(44,8043618146145557282847),(45,2620635682578318330992771468612639231370846230),(46,4353724365610353369110),(47,124258908389490),(49,70726625091006877292240918),(52,2620635683907546326777687341638050630630375455),(54,71031254586594278049579039),(55,4178636947057521352159209135013919),(56,581898014015481900410457030682),(57,13893034107),(59,8117414156033902870561),(60,508942495779127313),(62,299617459219596615550576746528),(65,292184982321312132606376402966),(67,15436537953),(68,932332544376094766),(70,118210050777247),(71,10469253151),(72,10604445729),(75,10604380193),(77,10470228001),(78,126454307012641),(79,10470162465),(80,113256207884352),(81,96217938911265),(82,1687663),(83,126453501706273),(89,60476293931022),(90,963883582437670944),(91,531454995753885718),(93,118205755318287),(94,1589419),(95,8338914727845095194738),(96,227),(99,8670987644721400709314),(100,3772978833330102016076978070175776),(101,6714907607596005711904),(106,67078129066091),(109,8188248174),(113,71031550081268931524673568),(117,12215058489),(127,11678343283),(129,128658297176175),(131,126454038265912),(135,1425579),(136,4353683833213707083801),(141,909359),(142,16376160370),(145,531455546046693398),(147,120410080534685),(151,495422350444281870),(152,495422350444249102),(153,495421800352890894),(161,7583703087),(169,4353724365610353418265),(173,4353949545591721869331),(174,1035947773545898086),(175,299615645720150700367538290705),(177,102816619585650),(178,70730646931632093518160014),(179,842273197286178931),(180,1058470170803527726),(181,100066161795102),(184,1058452577610752154),(185,1302639),(192,294663884419202946561789394975),(193,531455546046693414),(196,531454995955236886),(201,128658296488054),(213,6862900429039982198814),(218,11031603344631304355874),(219,126456320352314),(220,15435948128),(221,171),(223,102266795671609),(224,450657931371290229989062213662),(229,15772180650),(230,12214730809),(232,113257751445536),(234,127008090284239),(235,8338761585115591278706),(236,508942495175229478),(237,10604118049),(238,1884343),(239,4353683833213707083798),(240,549504031027224607),(242,35738154893344),(244,35737886392352),(246,297137346941367964621597106216),(253,297135835857889432578000748568),(256,119859250684016),(258,71032915266509249380204658),(260,8670956121173276508274),(264,510086307918688286936800813088),(267,1058472920454709362),(269,4464575984431777832985),(270,1035945575864393792),(271,119858982183022),(278,569514684466311547505743290383),(281,1053962173465280654),(282,7895751452434283102240),(283,36574175471427284665638967),(285,927828392173494287),(286,302093943761077187263253110816),(291,8670987648019868377263),(295,1035941171509780551),(300,69820004526785198222139414),(301,1040449721489907826),(302,67078129041455),(303,15705063547),(308,463918595744325646),(309,355825057190502431),(311,126452025442351),(318,13825605713),(319,1062978719843836079),(323,986403780672577695),(327,149740858032515981467977709750960246636550),(328,124259244089458),(329,120410953375858),(331,117661972979827),(333,819738699427610656),(335,544983388365709337),(337,508942496047685664),(339,129207382008010),(340,124259109585010),(342,129207784661197),(346,531473140380483654),(348,531473140380385302),(349,531472590289027094),(350,126456051916854),(355,67078129066087),(356,968390482211307670),(362,37178269419326029202448409),(363,837722862441324602),(366,7449878561),(369,1053909390933360687),(370,8486322012607902048303),(373,120410953236594),(374,1053944575574327354),(393,806209208243904534),(394,15704973435),(395,119859250683968),(396,1035927976296177703),(397,544971293066715168),(400,391843957598109727),(402,102814739865633),(406,5313171252767164399648),(408,120),(409,129208120270962),(410,15705358563),(411,15436898419),(417,837756400364838942),(418,15503646879),(422,8375353294700285845542),(423,4464621029225151258671),(428,1053968764561678383),(431,64878904459323),(440,126458199490670),(448,1179681),(451,63229301055543),(456,8338910223695779127410),(457,851247953900666912),(458,508966138500882511),(459,19940712121438404135620792215157440546),(466,968370137823649937),(469,10604478497),(470,134155586650226),(471,6715006701082532904991),(474,1049400840953536559),(477,508960090381475872),(478,119859250684000),(485,128657491148910),(498,878249759784452127),(505,12685033586),(511,119859855089787),(512,299615645720186729164557377568),(514,3837386685927263756335),(515,126452025376823),(520,974903),(522,15436013623),(531,8486011233446146875409),(532,842273747042017394),(536,508960090113040416),(542,15705358447),(544,1294366),(545,1884262),(548,87971601793039),(551,112),(557,55011733111627424404602905),(559,120410617389210),(560,13020618911),(562,4464503914743112024095),(563,96217938911248),(567,927843783725760544),(573,129205167055015),(580,1892546),(582,1035927977906790439),(583,1017933926738837618),(589,463901001410535466),(591,819740898450939932),(595,963801110274261023),(600,85769423691809),(607,842273746773524594),(609,107214867447922),(611,986407080079966322),(619,1425454),(621,1490998),(623,1523770),(624,64),(626,846779546565165170),(629,1687630),(633,71032730763036967359168671),(637,1044962122311327951),(639,1917034),(644,4353683833214512390166),(647,123616834470152191827386402),(650,128653464518689),(651,15704899695),(658,126458199982199),(674,13087522849),(685,12550856818),(695,128657491779707),(698,102816619520114),(711,69521130654046725679284274),(713,102262031114298),(726,113254932553775),(730,6899870500923605393498),(732,113259361976353),(739,508960089509019718),(740,15436726383),(742,15436464239),(743,126451421356128),(745,1040455772025569327),(749,2007146),(750,15705260155),(751,15839617219),(756,974951),(762,15436791927),(764,14362787959),(765,15436529783),(766,113809185431598),(772,1589427),(773,927828388952268815),(775,4464643552723061112888),(776,544997684231733304),(778,1753174),(780,436899746758787103),(782,96),(784,1040449725382910154),(786,8523413693780991590574),(788,14765744323),(792,12214599737),(795,106665245892762),(800,12214788160),(801,12214788192),(804,292764765326147615),(806,113261912113209),(809,508966136890122288),(811,128657491189824),(812,4464621031976145002543),(814,1053945127813472379),(815,120409073991837),(821,986391134678106271),(822,113810124955694),(824,119303521927200),(830,544997684567400496),(840,927841585306673206),(841,1053962171786944566),(842,10201276503),(845,4464643547774251966489),(851,1058449279075868826),(853,508942495779250208),(854,119857371365409),(855,1035927977369919527),(857,4464621008333423632416),(870,7600409874877156548640),(873,13020553358),(876,13892968607),(877,4464544447139758333984),(878,1058470171944542378),(882,14362542169),(885,4464621029224748613657),(888,120410080764061),(892,8486430115490425069607),(893,128658296397871),(896,128656685785135),(899,716156463458951214),(905,837748703783444496),(912,292766964349526048),(913,126456051982451),(914,15704481851),(918,128655343706232),(920,128657491189880),(921,1053944579600900150),(923,981886983952359454),(924,102266796171322),(931,837753100084912186),(933,8670987648569691291822),(942,15436021871),(943,4169428084752130891790),(944,549504033107746863),(947,83569393803297),(949,1884271),(956,4464503914743111925791),(967,544988887400505376),(971,4464621025927757422624),(974,14630740083),(979,67078129066031),(986,15704481907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577883,get4 s2577883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13a023c0470f1d 0x1854037805b0072 0xc036807100d2 0x2402c801b00ae) (w 0x5540ce84a68007 0x1cb40158733017e 0x15c00d8003066a 0xe004800700b2)) (q (w 0x6da00dc0470c29 0x6e2023c003000e 0xe3c02a404f810e 0x16ac27c85b70a1e) (w 0xdec22740558806 0x71c0ce81e900aa 0x1d7415e819d03ca 0x11c00180070012))) (q (q (w 0x13840038003009e 0x7a2001c4e1008a 0xb5c29c40078296 0x1e0cc80068013) (w 0x17a022c5930a71 0x1440074005800a 0xb3413d83bb041e 0x1d1c237400f85a2)) (q (w 0xbac0078614808f 0x13e14f8490801f 0x13ca02ac1bb0395 0x135a02bc1f903ea) (w 0x4d426b4059821a 0x17e09485cc80b7 0x145a00fc01f09ad 0x1b4c26b40698252)))) (q (q (q (w 0x1be094862480db 0x135a038c24709ad 0x4a43a5407b88ce 0x46094801080ff) (w 0x135a040c6a709ad 0x9fc26b40938b6a 0x2661d284d6812b 0x135a054c6d909ad)) (q (w 0x5c426b4025804a 0x23604684d68157 0x812051c0a309ad 0x11ec26b40af8252) (w 0x2e6094810e8163 0x135a05fc12901fd 0xf430a40c387fe 0x1fe1a6807e818b))) (q (q (w 0x1312066c37b0355 0x1cdc30782d305d6 0x105426880cd058e 0x133426a84c90982) (w 0x3360bf800302d6 0x9141b483f5054d 0x1dac06d40cf866e 0x33e067879d082a)) (q (w 0x33c2e484150029 0x26604c846a819f 0x332068c2090035 0x17c20340d78152) (w 0x1acc068820081b3 0x33402b80cf01b2 0x138436d80d709c2 0x184404e405781ae))))) (q (q (q (q (w 0x57204ec245024e 0x2760ce809d0c22 0x8042588245024d 0x1054169826f013a) (w 0x1fc1de409d818a 0x169c18c85cf01b6 0x17c02b809d0b46 0x33420a817f01ae)) (q (w 0x1b202bc33109c2 0x13840ce807900f6 0x162a02fc0cd00aa 0x17c227404f809e) (w 0x17c051806c80bf 0x17e1988055019a 0x36c18b82eb0469 0x10542a585530142))) (q (q (w 0x1aac02f40798b92 0x33c03c819d089e 0x8741a7407980ae 0x113a03dc5550ab2) (w 0x31403d8443046e 0x15c02f8079007a 0x15ec2e7840480f7 0x31403d85a30b4e)) (q (w 0x15e02f805700f2 0xcc2007c00f0861 0xb4c0e0405780ae 0x185405484d50992) (w 0x1e60e084c880bf 0xb2c03c866d00d9 0xf9c02f407983aa 0x15c005841109be)))) (q (q (q (w 0xa403c405f82fe 0x5fc26f83e700be 0x17e02b800b0822 0x11c05a815f0131) (w 0x151c29a85490192 0x26022853f0012 0x534389801f00d9 0x151c25d800903d2)) (q (w 0x2c29b8535037e 0x15643cb854c8013 0x2200fc55d0aa6 0x10440bf805f06be) (w 0x2602f80a500ae 0x104426482dd01b5 0x15c00583430012 0x137c05283868013))) (q (q (w 0x1e9a004c0090152 0x11620884d10686 0x10442a3837f0029 0x5cc1af40158012) (w 0x240228411002a 0x1222004c0570016 0x240bf80570986 0xae410585d28013)) (q (w 0x5610a85d28017 0xa5a022c36f072d 0xc4422f80750556 0x15e00482ec808f) (w 0x15c01585370c11 0x15e0bf87390012 0x2427f841101a9 0x15c0048725089e)))))) (q (q (q (q (q (w 0xe00184408013 0xcc202bc1650465 0x18241d6405f8786 0x1c1a036c11d0182) (w 0x1a6c248403b8076 0x173c239803b0d2a 0xa01dc5a9084e 0x1d600484db08c2)) (q (w 0xc2b28345010d 0xe00484db00ea 0x7b40fd4009835a 0xe6411080ef07b2) (w 0x12c0288309060e 0xe542e384310776 0x3ac318849f04f6 0xc07181cd0c9a))) (q (q (w 0xdbc1b68239048a 0xcdc32f83ab012a 0x12e00184e100b2 0x6e104801b0661) (w 0x18c400d800f0c99 0x197c1d580e3039a 0xc02c836305ce 0x16ec0ce80e2801f)) (q (w 0x197c00783ab0a5a 0xc02584e100b2 0x9140608168801f 0x19f4227401b8006) (w 0xc19b809506de 0x15fc13d86528097 0xcc409e804b0b46 0xdb41b7805b048a)))) (q (q (q (w 0x16419b80950162 0xfca025c003089e 0x3c02584e502c6 0x6c2e4800300b2) (w 0x6e0558002801f 0xfa025c723007d 0xa01fc723001e 0x194001405180b2)) (q (w 0x16e033800280b3 0xa030c0610005 0x74c0014065837a 0x1d60e1800280cf) (w 0xa03cc1630005 0x1c4001407b897e 0x1fe32f800280e3 0x3204cc6370005))) (q (q (w 0x20400140098012 0x2060498002801b 0xa049c0950005 0x156c0014095850e) (w 0x2862ba8002813b 0xa055c1670005 0xe4400140b18cba 0x3263358002816b)) (q (w 0xa066c3250005 0x10a4001408d811a 0xe3788002819f 0x36a068c5fb0325) (w 0x10f4011852504be 0x8e01f800f066a 0xdc201fc3150099 0x10f401f8079091e))))) (q (q (q (q (w 0x3c0118315066a 0x341fb8092801f 0x1442ee80d0801b 0x182403a4023801e) (w 0x19c035403f8046 0xfc011860900ca 0x304038400f801e 0xfe19b80708047)) (q (w 0x32007c1dd001d 0x3c19b804b00b6 0xfe054803e801b 0x12e046866d00ad) (w 0x12c081879d06e1 0x3c006808d007e 0xcd40028088801b 0x3c006805b0036))) (q (q (w 0x361698330800b 0x74415a823d049d 0xbf417b800d0516 0x17d426d801f0026) (w 0x1402d808d0c2a 0x16c00d825f001e 0x204027400d801e 0x15ec10785a7065a)) (q (w 0x168c2d485530c62 0x1854002800d0a52 0x1600782e7011a 0x1404580a30109) (w 0x3a002c00f00b6 0x140118051004a 0x3c002804b001b 0x40c04683708027)))) (q (q (q (w 0x4e007800d0026 0x67405883930131 0x4c32b86930e62 0x16007800d000a) (w 0x214006c0cd0c39 0x3c002808b0146 0x162c2fa803a800b 0x21c2bd8553011a)) (q (w 0x1400780a9089e 0x3e0178508800b 0x1940e2831b09c1 0x2f419884db0c12) (w 0x1624480048027 0xebc25e401b817e 0x9ba00fc615043a 0x8b2011c0050e46))) (q (q (w 0x5140ec812f0936 0xee3598004804b 0x2200dc01b0155 0x60a004c117036a) (w 0x11a01fc157032e 0x14c299404780ce 0x56a025c52b09b2 0x12c3554037806e)) (q (w 0xaea025c5310e42 0x2e436e404d8106 0x13e3ce8337000a 0x65c0e7804506d5) (w 0xa8c0a281010076 0x155425680250d56 0x93a012c0050b6e 0xe8400f82bb028a))))))) (q (q (q (q (q (q (w 0x9406981890262 0xff43918005016e 0x8c3ce804f00b2 0x6c30a8039066e) (w 0xfc01b828e803f 0x13a41518145000e 0x8ec30586f90afa 0x1400f801d0032)) (q (w 0x8c02783fd0e46 0xbc01382c48033 0x7340a981df092a 0x9ac10581430ab2) (w 0xdb411c82f30b5a 0x34c09881330202 0x6405d80b3004a 0xff43918005055a))) (q (q (w 0x8c3ce804f00b2 0xa8a00cc3370036 0x51400381d90012 0x12d41b1803f09a2) (w 0xe2406984bd0996 0x1c8c0028019099a 0xe241b1804a800f 0x1429881450a5a)) (q (w 0x1c8c1ac80070a3e 0x1240024007800a 0x66355844e8013 0x1224003401d800a) (w 0x7e24481dc800f 0x1640234007800e 0x1c01e808b0756 0x143d381da8047)))) (q (q (q (w 0x1e7400380c50792 0x841c040078046 0x8e0a2829a8043 0x1c00d805b043d) (w 0x6c23080068037 0x6e05e80c8800f 0x1e002811b000d 0x9637c805d0915)) (q (w 0x212013c20f0099 0x34010c08b0042 0x14a416a8482806f 0x85a01dc5090b1e) (w 0x1aac083403f8086 0x3ac003844f007e 0x2a01fc0050122 0x185400380050666))) (q (q (w 0x1abc190400b8bf2 0x41c35584d10a62 0x1b94005809101d6 0x1401f86150066) (w 0x14c435787788017 0x7c005403f8b82 0x122c0cd85228017 0x170412c85308087)) (q (w 0x140f08649028a 0x9c2494045800e 0x14b2013c0050336 0x9c294848305aa) (w 0x48a013c00503c2 0x784015815501d6 0x2c3208047800a 0x153428f84bd0062))))) (q (q (q (q (w 0x3c26d4031890e 0x36c015825b02aa 0x1c002870101d6 0x1160758044801f) (w 0xcc02280430d99 0x244002800b001e 0x1a4403e400f8062 0x140c086430a66)) (q (w 0x142278211089e 0x3e0188091001e 0xbc16482930795 0xcd41488701008e) (w 0x14003800b001e 0x10c088402f89b6 0xbc24585230df2 0x17ec0078031000a))) (q (q (w 0x55401d402f801e 0x140f080270002 0x9e29280330c2a 0x149401380250a45) (w 0x14007802f0066 0x1342005c0310016 0x11f425c819b0d56 0x1404880310016)) (q (w 0x1e400d400b803e 0x30405a400f800e 0x138401e80188037 0x170200cc0eb000a) (w 0x14c424a824f053e 0xb943b380050d56 0x3ac27080050912 0x2a00cc0190c2a)))) (q (q (q (w 0x75a007c019001e 0x1ec0c780c101ea 0x6403c800b0082 0x1c00c801b000e) (w 0x116c2a9400b801e 0x2bc007c4870aaa 0x2c0028007013a 0x274002844f0046)) (q (w 0x540634019800e 0x27400283330552 0x157200ac609000e 0x121c28f85550436) (w 0x185407586ab0037 0x8c01f84d08047 0x1400c86150036 0x2c00a8007013a))) (q (q (w 0x14060806e8033 0x6e003800b013a 0x1aac003809d001d 0x1c04e80eb000a) (w 0x1572007c44f0036 0x274243851f00c6 0x1d8418980008047 0x12000c00500d2)) (q (w 0x185401180010196 0x6400280690066 0x27400785f901d6 0x18a000c091000e) (w 0x5400d8615006a 0x2c04e84db0822 0x742ae8487000e 0x1a4003809d01d6)))))) (q (q (q (q (q (w 0x3e0058005002a 0x27407586eb0ab1 0x15542ae8487000e 0x3ac00e400f801e) (w 0x3e0078007013a 0x3c01080610135 0x622000c00b0002 0x2e2fd8005091a)) (q (w 0xbaa007c1550311 0x176c0364015800e 0x28200cc363000e 0x1200dc0cf000e) (w 0x3c015401d85c6 0x142aa801d01a6 0xe4005400f8072 0x554232802b02aa))) (q (q (w 0x1437d80db0056 0x5430a800f0bf6 0x136c24485fb0032 0x1437d83ca8017) (w 0x2c24485fb0032 0x1fa004c01f0012 0x16418880770022 0x141f480670d5a)) (q (w 0x25c00c85150756 0x14034825d0012 0x31426d83d10032 0x241d5801b0012) (w 0x5c3af4005800e 0x2b4042844309d6 0x3430e86150002 0xdc01e8489089e)))) (q (q (q (w 0x1122000c0050026 0x16e413e826900c2 0xdc00080a7013e 0x14009808b018a) (w 0x600284610912 0x7dc000400583fa 0x260f98000800f 0x2005c1f50001)) (q (w 0xa4000400d83fe 0x152c2008576801f 0x157c2b2827b0a8a 0x4600080a5089e) (w 0x15ba009c0550001 0x2c00081bb06da 0x23c30c40158182 0x30c314800305fa))) (q (q (w 0x36c00580010aca 0x113c2af856504f6 0x3c2b585e9014a 0xe00080110982) (w 0xdbc2bb86590a95 0x15ac227856f0bbe 0x40018095001e 0x29406d800b000e)) (q (w 0x4007856b0bd2 0x4406180da8023 0x15ac2f48003012a 0x2c00080a5001e) (w 0x19c42634003800e 0x18a436e82fd0f6a 0x242b28561018a 0x400181bb0182))))) (q (q (q (w 0x3c009856e801f 0xed4270400f8002 0x15ac31084fb04ea 0x113c00787a70bd2) (w 0x2c06080030ac2 0x5541f2400f8002 0x1cc00985210056 0x130406d80030002)) (q (w 0x3c02f844f06fe 0x17c01640018002 0x404a8015001e 0xa000c00b000e) (w 0x1e005800904e6 0x2c001800904d9 0xc00085fc8013 0x340028289000e))) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h69 h73 h95 h126 h128 h143
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577883 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u98 Z1732 98),(R u63 Z3240 63),(R u1 Z9 1)⟩,⟨Z761,Z2025,Z3922,Z761⟩,⟨Z1023,Z2331,(R Z4009 u120 120),Z1023⟩,⟨Z1350,(R u63 Z2817 63),Z4109,Z1350⟩⟩,⟨⟨Z335,(R u34 Z1802 34),Z3496,Z335⟩,⟨Z792,(R u34 Z2131 34),Z3945,Z792⟩,⟨(R u82 Z1103 82),(R u63 Z2399 63),Z4037,(R u82 Z1103 82)⟩,⟨Z1407,Z2931,(R Z4131 u124 124),Z1407⟩⟩,⟨⟨Z557,Z1881,Z3756,Z557⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2217 u111 111) u123 123),Z3968,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1187,(R u34 (R u18 Z2561 18) 34),Z4057,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3023 63),(R (R Z4163 u120 120) u124 124),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z647,Z1958,Z3896,Z647⟩,⟨(R Z964 u67 67),Z2253,(R Z3988 u96 96),(R Z964 u67 67)⟩,⟨Z1268,(R (R Z2699 u120 120) u124 124),Z4082,Z1268⟩,⟨(R u63 Z1573 63),(R (R Z3096 u64 64) u188 188),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 (R Z1745 u66 66) 98),(R u63 Z3245 63),(R u1 Z102 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2063 u112 112) u120 120),Z3927,(R (R Z776 u95 95) u111 111)⟩,⟨Z1053,Z2344,(R Z4014 u124 124),Z1053⟩,⟨(R Z1367 u155 155),(R u63 Z2824 63),Z4114,(R Z1367 u155 155)⟩⟩,⟨⟨Z404,(R u34 Z1813 34),Z3553,Z404⟩,⟨Z804,(R u98 Z2151 98),Z3951,Z804⟩,⟨Z1129,(R (R Z2459 u64 64) u176 176),(R Z4041 u112 112),Z1129⟩,⟨Z1428,Z2958,(R (R Z4139 u112 112) u124 124),Z1428⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z1901 u69 69),Z3800,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z903 82),(R (R Z2222 u111 111) u123 123),(R Z3972 u112 112),(R u82 Z903 82)⟩,⟨Z1199,Z2594,(R Z4063 u124 124),Z1199⟩,⟨Z1502,(R u63 Z3030 63),Z1502,Z1502⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z1983 u167 167),Z3901,(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z972 18),Z2284,Z3993,(R u18 Z972 18)⟩,⟨(R Z1286 u73 73),(R (R Z2747 u119 119) u125 125),Z4090,(R Z1286 u73 73)⟩,⟨(R (R Z1631 u64 64) u160 160),(R u63 Z3138 63),(R (R Z1631 u64 64) u160 160),(R (R Z1631 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z287,Z1769,Z3321,Z287⟩,⟨Z783,Z2093,(R Z3931 u112 112),Z783⟩,⟨(R Z1072 u69 69),(R u126 Z2365 126),Z4024,(R Z1072 u69 69)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2869,(R Z4120 u120 120),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R u98 Z1829 98),Z3633,Z518⟩,⟨Z830,Z2170,(R Z3957 u120 120),Z830⟩,⟨(R Z1154 u151 151),Z2511,(R Z4046 u120 120),(R Z1154 u151 151)⟩,⟨Z1456,(R (R Z2964 u123 123) u125 125),(R Z4145 u120 120),Z1456⟩⟩,⟨⟨Z610,(R u34 Z1917 34),Z3848,Z610⟩,⟨Z917,Z2228,(R Z3977 u120 120),Z917⟩,⟨Z1214,(R Z2620 u179 179),(R Z4069 u96 96),Z1214⟩,⟨(R Z1525 u62 62),(R u63 Z3037 63),(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨(R Z694 u142 142),(R (R Z2009 u111 111) u119 119),Z3906,(R Z694 u142 142)⟩,⟨(R u18 Z985 18),(R Z2302 u173 173),Z3998,(R u18 Z985 18)⟩,⟨(R u18 Z1302 18),Z2756,(R Z4095 u120 120),(R u18 Z1302 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u128 (R u126 Z3214 126) 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨Z317,Z1789,Z3489,Z317⟩,⟨Z787,(R Z2115 u73 73),Z3940,Z787⟩,⟨(R u18 Z1083 18),(R u63 Z2388 63),(R Z4030 u120 120),(R u18 Z1083 18)⟩,⟨Z1399,(R (R Z2883 u64 64) u184 184),Z4125,Z1399⟩⟩,⟨⟨Z531,Z1852,Z3649,Z531⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2195 u171 171),Z3964,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2539,Z4053,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u126 Z2997 126),Z4155,(R Z1473 u157 157)⟩⟩,⟨⟨Z620,(R u98 Z1936 98),Z3866,Z620⟩,⟨Z948,Z2233,Z3983,Z948⟩,⟨Z1248,Z2647,(R (R Z4075 u96 96) u120 120),Z1248⟩,⟨(R u63 Z1562 63),Z3091,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z723,Z2016,(R Z3916 u124 124),Z723⟩,⟨(R u82 Z1007 82),(R (R Z2326 u111 111) u125 125),Z4005,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2808 63),Z4104,(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u126 (R Z3228 u125 125) 126),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1735 98),(R u63 Z3241 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z773 u95 95) u111 111),Z2028,Z3923,(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,Z2333,(R Z4010 u120 120),Z1038⟩,⟨(R Z1363 u155 155),(R u63 Z2820 63),(R Z4110 u120 120),(R Z1363 u155 155)⟩⟩,⟨⟨Z336,(R u34 Z1810 34),Z3498,Z336⟩,⟨Z793,(R u34 Z2132 34),(R Z3946 u96 96),Z793⟩,⟨(R u82 Z1107 82),(R u63 Z2401 63),Z4038,(R u82 Z1107 82)⟩,⟨Z1412,Z2932,(R Z4135 u112 112),Z1412⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1886,Z3765,(R (R Z559 u67 67) u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2219 u111 111) u123 123),Z3969,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u98 (R u82 Z2577 82) 98),Z4059,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3024 63),(R Z4165 u124 124),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z648,Z1961,Z3897,Z648⟩,⟨(R Z966 u67 67),Z2258,Z3990,(R Z966 u67 67)⟩,⟨Z1274,Z2700,Z4084,Z1274⟩,⟨Z1617,(R u63 Z3135 63),Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1746,(R u63 Z3246 63),(R (R Z191 u66 66) u67 67)⟩,⟨Z777,Z2064,Z3928,Z777⟩,⟨Z1058,(R Z2354 u62 62),Z4021,Z1058⟩,⟨Z1369,(R u63 Z2826 63),(R Z4115 u112 112),Z1369⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1826 98),Z3559,(R u1 Z426 1)⟩,⟨Z805,(R u98 Z2152 98),(R Z3952 u112 112),Z805⟩,⟨Z1136,(R (R Z2460 u64 64) u176 176),Z4042,Z1136⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z2959 u123 123) u125 125),Z4141,(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z565,(R Z1903 u69 69),Z3813,Z565⟩,⟨(R u82 Z906 82),Z2223,Z3973,(R u82 Z906 82)⟩,⟨Z1200,Z2604,(R Z4066 u96 96),Z1200⟩,⟨Z1503,(R u63 Z3031 63),Z1503,Z1503⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z1984 u167 167),Z3902,(R (R Z666 u69 69) u73 73)⟩,⟨(R u18 Z981 18),(R Z2298 u173 173),Z3994,(R u18 Z981 18)⟩,⟨(R u18 Z1293 18),(R (R Z2748 u119 119) u125 125),Z4092,(R u18 Z1293 18)⟩,⟨Z1659,(R u63 Z3139 63),Z1659,Z1659⟩⟩⟩,⟨⟨⟨Z288,Z1777,Z3324,Z288⟩,⟨Z784,Z2102,Z3934,Z784⟩,⟨(R Z1074 u69 69),(R u126 Z2374 126),(R Z4025 u112 112),(R Z1074 u69 69)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2878,Z4121,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u98 Z1836 98),Z3635,Z519⟩,⟨(R u18 (R u1 Z833 1) 18),Z2173,(R Z3959 u124 124),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1155 u151 151),Z2525,(R Z4048 u124 124),(R Z1155 u151 151)⟩,⟨Z1457,Z2965,(R Z4149 u124 124),Z1457⟩⟩,⟨⟨Z617,(R u34 Z1918 34),Z3849,Z617⟩,⟨Z935,Z2229,Z3978,Z935⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2641 u119 119) u123 123),(R (R Z4070 u96 96) u112 112),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u126 Z1536 126),Z3042,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R Z695 u142 142),(R (R Z2010 u111 111) u119 119),(R Z3909 u112 112),(R Z695 u142 142)⟩,⟨(R u82 Z997 82),Z2320,(R Z4000 u112 112),(R u82 Z997 82)⟩,⟨(R u18 Z1305 18),(R Z2778 u62 62),(R Z4096 u120 120),(R u18 Z1305 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u128 (R u126 Z3216 126) 128),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨Z318,(R Z1794 u67 67),Z3491,Z318⟩,⟨Z789,(R Z2116 u73 73),Z3942,Z789⟩,⟨(R u18 Z1087 18),(R u63 Z2390 63),(R Z4032 u124 124),(R u18 Z1087 18)⟩,⟨Z1400,(R (R Z2884 u64 64) u184 184),Z4127,Z1400⟩⟩,⟨⟨Z544,Z1854,Z3661,Z544⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2196 u171 171),Z3965,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z4054,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1490,(R u126 Z2998 126),(R Z4156 u124 124),Z1490⟩⟩,⟨⟨Z621,(R u98 Z1937 98),Z3868,Z621⟩,⟨Z950,Z2240,Z3984,Z950⟩,⟨Z1251,Z2652,(R Z4076 u96 96),Z1251⟩,⟨(R u63 Z1563 63),(R (R Z3092 u64 64) u188 188),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z724,Z2019,Z3918,Z724⟩,⟨(R u82 Z1009 82),(R (R Z2328 u111 111) u125 125),Z4006,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2811 63),(R Z4105 u112 112),(R u82 Z1323 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3237 63),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u98 Z1736 98),(R u63 Z3242 63),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),Z2031,Z3924,(R (R Z774 u95 95) u111 111)⟩,⟨Z1048,Z2338,Z4012,Z1048⟩,⟨(R Z1364 u155 155),(R u63 Z2821 63),Z4111,(R Z1364 u155 155)⟩⟩,⟨⟨Z346,(R u34 Z1811 34),Z3500,Z346⟩,⟨Z796,(R u34 Z2134 34),Z3948,Z796⟩,⟨(R u82 Z1109 82),(R u63 Z2402 63),Z4039,(R u82 Z1109 82)⟩,⟨Z1413,(R Z2934 u185 185),(R Z4136 u112 112),Z1413⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1892,Z3794,(R (R Z560 u67 67) u73 73)⟩,⟨(R u82 Z901 82),(R Z2220 u123 123),Z3970,(R u82 Z901 82)⟩,⟨Z1191,(R u98 (R u82 Z2583 82) 98),Z4060,Z1191⟩,⟨Z1500,(R u63 Z3025 63),Z1500,Z1500⟩⟩,⟨⟨Z654,(R Z1979 u167 167),Z3899,Z654⟩,⟨(R Z967 u67 67),(R (R Z2275 u112 112) u124 124),Z3991,(R Z967 u67 67)⟩,⟨(R Z1282 u73 73),(R Z2722 u181 181),(R Z4086 u112 112),(R Z1282 u73 73)⟩,⟨(R (R Z1629 u64 64) u160 160),(R u63 Z3136 63),(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1751,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u1 Z206 1)⟩,⟨Z780,Z2076,Z3929,Z780⟩,⟨Z1064,(R u126 Z2361 126),Z4022,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z2829,Z4117,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u98 Z1827 98),Z3602,Z498⟩,⟨Z808,(R u98 Z2154 98),Z3955,Z808⟩,⟨(R Z1151 u151 151),Z2488,Z4044,(R Z1151 u151 151)⟩,⟨Z1447,(R (R Z2960 u123 123) u125 125),Z4142,Z1447⟩⟩,⟨⟨(R Z588 u140 140),(R u34 Z1910 34),Z3821,(R Z588 u140 140)⟩,⟨(R u82 Z907 82),Z2224,Z3975,(R u82 Z907 82)⟩,⟨Z1202,(R Z2616 u179 179),(R Z4067 u96 96),Z1202⟩,⟨Z1512,(R u63 Z3035 63),Z1512,Z1512⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z2005 u111 111) u119 119),(R Z3903 u96 96),(R (R Z670 u69 69) u73 73)⟩,⟨(R u18 Z982 18),(R Z2299 u173 173),Z3996,(R u18 Z982 18)⟩,⟨(R u18 Z1297 18),(R (R Z2752 u119 119) u125 125),Z4093,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3140 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1778,Z3328,(R (R Z298 u66 66) u69 69)⟩,⟨Z785,(R Z2112 u73 73),(R Z3936 u120 120),Z785⟩,⟨(R Z1075 u69 69),(R u126 Z2375 126),Z4028,(R Z1075 u69 69)⟩,⟨Z1394,(R (R Z2880 u64 64) u184 184),(R Z4122 u124 124),Z1394⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3639,Z522⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2191 u171 171),Z3961,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2537,(R Z4050 u96 96),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),(R Z2990 u62 62),Z4153,(R Z1470 u157 157)⟩⟩,⟨⟨Z618,(R u34 Z1922 34),Z3854,Z618⟩,⟨Z940,Z2230,(R Z3979 u124 124),Z940⟩,⟨Z1235,(R (R Z2642 u119 119) u123 123),(R Z4073 u96 96),Z1235⟩,⟨(R u63 Z1557 63),Z3079,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z720,Z2011,Z3912,Z720⟩,⟨(R u82 Z998 82),(R (R Z2323 u111 111) u125 125),Z4003,(R u82 Z998 82)⟩,⟨(R u18 Z1306 18),(R u126 Z2787 126),Z4098,(R u18 Z1306 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u128 (R u126 Z3217 126) 128),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨Z320,(R Z1795 u67 67),Z3493,Z320⟩,⟨Z790,(R u34 Z2119 34),Z3943,Z790⟩,⟨(R u18 Z1088 18),(R u63 Z2392 63),Z4034,(R u18 Z1088 18)⟩,⟨Z1401,Z2912,Z4128,Z1401⟩⟩,⟨⟨Z545,Z1866,Z3726,Z545⟩,⟨(R u82 (R u65 Z862 65) 82),Z2205,(R Z3966 u96 96),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,(R u34 (R u18 Z2557 18) 34),Z4055,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3015 u124 124),(R Z4158 u120 120),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z622,(R u98 Z1938 98),Z3869,Z622⟩,⟨Z952,Z2242,Z3985,Z952⟩,⟨Z1259,Z2670,(R (R Z4077 u96 96) u124 124),Z1259⟩,⟨(R u63 Z1571 63),(R (R Z3093 u64 64) u188 188),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z751,Z2020,Z3919,Z751⟩,⟨(R u82 Z1011 82),Z2329,Z4007,(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),(R u63 Z2814 63),Z4106,(R u82 Z1334 82)⟩,⟨(R u98 Z1730 98),(R u63 Z3238 63),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u98 Z1739 98),(R u63 Z3243 63),(R u1 Z100 1)⟩,⟨(R (R Z775 u95 95) u111 111),Z2041,(R Z3925 u96 96),(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,Z2342,(R Z4013 u124 124),Z1051⟩,⟨(R Z1366 u155 155),(R u63 Z2823 63),(R Z4112 u124 124),(R Z1366 u155 155)⟩⟩,⟨⟨Z402,(R u34 Z1812 34),Z3517,Z402⟩,⟨Z797,(R u98 Z2145 98),Z3949,Z797⟩,⟨(R u82 Z1113 82),(R (R Z2458 u64 64) u176 176),Z4040,(R u82 Z1113 82)⟩,⟨Z1423,(R Z2938 u185 185),(R (R Z4137 u112 112) u120 120),Z1423⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z1900 u69 69),Z3799,(R (R Z562 u67 67) u73 73)⟩,⟨(R u82 Z902 82),(R (R Z2221 u111 111) u123 123),Z3971,(R u82 Z902 82)⟩,⟨Z1197,(R u98 (R u82 Z2587 82) 98),(R Z4061 u120 120),Z1197⟩,⟨Z1501,(R u63 Z3029 63),Z1501,Z1501⟩⟩,⟨⟨Z660,(R Z1982 u167 167),Z3900,Z660⟩,⟨(R u18 Z971 18),Z2276,Z3992,(R u18 Z971 18)⟩,⟨(R Z1285 u73 73),(R Z2726 u181 181),Z4089,(R Z1285 u73 73)⟩,⟨(R (R Z1630 u64 64) u160 160),(R u63 Z3137 63),(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1763,Z3317,(R u1 Z207 1)⟩,⟨Z781,Z2077,Z3930,Z781⟩,⟨(R Z1070 u69 69),(R u126 Z2363 126),Z4023,(R Z1070 u69 69)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2866,Z4118,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1828 98),Z3632,Z512⟩,⟨Z814,(R u98 Z2157 98),Z3956,Z814⟩,⟨(R Z1153 u151 151),Z2499,Z4045,(R Z1153 u151 151)⟩,⟨Z1454,(R (R Z2961 u123 123) u125 125),Z4143,Z1454⟩⟩,⟨⟨(R Z590 u140 140),(R u34 Z1916 34),Z3823,(R Z590 u140 140)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2226,Z3976,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,(R Z2619 u179 179),(R Z4068 u96 96),Z1211⟩,⟨Z1514,(R u63 Z3036 63),Z1514,Z1514⟩⟩,⟨⟨Z671,(R (R Z2008 u111 111) u119 119),Z3905,Z671⟩,⟨(R u18 Z983 18),(R Z2300 u173 173),Z3997,(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),Z2753,Z4094,(R u18 Z1299 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3149 u62 62),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨Z300,Z1780,Z3488,Z300⟩,⟨Z786,(R Z2114 u73 73),(R Z3938 u124 124),Z786⟩,⟨(R u18 Z1081 18),(R u63 Z2385 63),Z4029,(R u18 Z1081 18)⟩,⟨Z1395,(R (R Z2881 u64 64) u184 184),(R Z4124 u112 112),Z1395⟩⟩,⟨⟨Z524,(R u98 Z1841 98),Z3641,Z524⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2193 u171 171),Z3962,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2538,Z4052,(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),(R Z2991 u62 62),(R Z4154 u120 120),(R Z1471 u157 157)⟩⟩,⟨⟨Z619,(R u98 Z1932 98),Z3857,Z619⟩,⟨Z941,Z2231,Z3982,Z941⟩,⟨Z1239,(R (R Z2646 u119 119) u123 123),(R Z4074 u96 96),Z1239⟩,⟨(R u63 Z1560 63),Z3081,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z721,Z2013,(R Z3914 u120 120),Z721⟩,⟨(R u82 Z1000 82),(R (R Z2325 u111 111) u125 125),Z4004,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R u126 Z2788 126),(R Z4100 u124 124),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u128 (R u126 Z3218 126) 128),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨Z334,(R Z1796 u67 67),Z3495,Z334⟩,⟨Z791,(R u34 Z2125 34),Z3944,Z791⟩,⟨(R u18 Z1094 18),(R u63 Z2394 63),(R Z4035 u96 96),(R u18 Z1094 18)⟩,⟨Z1404,Z2919,(R Z4129 u120 120),Z1404⟩⟩,⟨⟨Z548,Z1877,Z3745,Z548⟩,⟨(R u82 (R u65 Z864 65) 82),Z2211,Z3967,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1184,(R u34 (R u18 Z2560 18) 34),(R Z4056 u112 112),Z1184⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3019 63),(R Z4160 u124 124),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z634,(R u98 Z1942 98),Z3872,Z634⟩,⟨Z961,Z2247,Z3986,Z961⟩,⟨Z1260,Z2671,Z4080,Z1260⟩,⟨(R u63 Z1572 63),(R (R Z3094 u64 64) u188 188),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z755,Z2021,Z3921,Z755⟩,⟨(R u82 Z1012 82),Z2330,Z4008,(R u82 Z1012 82)⟩,⟨Z1341,(R u63 Z2815 63),Z4108,Z1341⟩,⟨(R u98 Z1731 98),(R u63 Z3239 63),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
